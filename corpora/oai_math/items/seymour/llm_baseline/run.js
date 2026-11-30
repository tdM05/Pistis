#!/usr/bin/env node
// run.js — NAIVE LLM baseline.
//
// WHAT:    the LLM segments the paper into schema-labelled boxes and judges each box's
//          faithfulness against the Lean, producing the box tree the UI renders.
// INPUTS:  chars.txt + lean/*.lean.
//
// COMMANDS:
//   run:     node run.js --level N
//   resume:  node run.js --continue <run-folder> --level N   (deepen an existing run)
//   focus:   node run.js --from <run-id> --box <boxId> --level N   (new run rooted at one box)
//
// FLAGS (name — default — meaning):
//   --level N          1       tree depth to build (0 = root box judged as-is).
//   --model ID         us.anthropic.claude-opus-4-8   which model to call.
//   --mode M           headless   headless = no tools (pure naive baseline);
//                                  agentic  = grant read-only Read/Grep/Glob tools.
//   --lean-build       off     agentic only: also grant Bash (run lake/lean).
//   --retries K        2       clarify retries before a required span/boundary ABORTS.
//   --continue DIR     —       resume+deepen the run in DIR (else a new run folder).
//   --allow-mismatch   off     allow --continue under a different model/mode/commit.
//   --from RUN_ID      —       seed a NEW focused run from a box of run RUN_ID (with --box).
//   --box BOX_ID       —       which box of --from to root the focused run at (level 0 = it).
//   --as LABEL         —       reinterpret the seed box's label (e.g. commentary → definition).

import { execFileSync } from 'child_process';
import fs from 'fs';
import os from 'os';
import path from 'path';
import { fileURLToPath } from 'url';
import { makeCore } from './core.js';

const DIR = path.dirname(fileURLToPath(import.meta.url));
const argv = process.argv.slice(2);
// Code version that produced this run — recorded in state.json so a result is tied to an
// exact commit. A resume (--continue) must match it (else --allow-mismatch to override),
// so you never silently deepen a run with changed prompt/segmentation/judge code. DIRTY =
// the working tree had uncommitted changes, so the commit alone doesn't fully pin the code.
const git = (a) => { try { return execFileSync('git', a, { cwd: DIR }).toString().trim(); } catch (_) { return null; } };
const COMMIT = git(['rev-parse', 'HEAD']);
// dirty = uncommitted changes to THIS experiment's code (the llm_baseline dir), EXCLUDING
// the generated findings/ outputs — a run writes its own tracked findings/tree.level*.json
// mirror, which must not count as a dirty working tree.
const PORCELAIN = git(['status', '--porcelain', '--', '.', ':(exclude)findings']);
const DIRTY = PORCELAIN === null ? null : PORCELAIN.length > 0;
const getFlag = (n, d) => { const i = argv.indexOf('--' + n); return i >= 0 && argv[i + 1] ? argv[i + 1] : d; };
const level = Number(getFlag('level', '1'));
const model = getFlag('model', 'us.anthropic.claude-opus-4-8');
// How each LLM call is made:
//   headless (default) — one-shot `claude -p`, NO tools: the model answers purely from
//                        the inline prompt (the original naive baseline).
//   agentic            — the full Claude Code harness: grant read-only tools so the
//                        model can OPEN the item's files (lean/, chars.txt) to ground
//                        its answer and iterate. Same prompt, same levels — only the
//                        affordances differ, so headless-vs-agentic is comparable per
//                        level. --lean-build additionally grants Bash (e.g. to run
//                        lake/lean and actually check a claim); off by default.
const MODE = getFlag('mode', 'headless');
const LEAN_BUILD = argv.includes('--lean-build');
if (!['headless', 'agentic'].includes(MODE)) { console.error(`--mode must be 'headless' or 'agentic' (got '${MODE}')`); process.exit(1); }
if (LEAN_BUILD && MODE !== 'agentic') { console.error(`--lean-build requires --mode agentic`); process.exit(1); }
// Extra CLI args that turn a call into an agentic (tool-enabled) harness run. Empty in
// headless mode, so the headless invocation is byte-for-byte what it always was.
const AGENTIC_TOOLS = ['Read', 'Grep', 'Glob'].concat(LEAN_BUILD ? ['Bash'] : []);
function modeArgs() { return MODE === 'agentic' ? ['--allowedTools', AGENTIC_TOOLS.join(',')] : []; }
// Pipeline resume: --continue <run-folder> loads an existing run and DEEPENS it to the
// requested --level, reusing every split/verdict already computed (so levels nest and
// nothing is redone). A fresh run (no --continue) starts a new date+model+mode+id folder.
// NOTE: this is DISTINCT from the claude --resume used inside a call for disambiguation.
const CONTINUE_DIR = getFlag('continue', null);
const ALLOW_MISMATCH = argv.includes('--allow-mismatch');
// Focused sub-experiment: seed a NEW run from ONE box of an existing run, re-based so that
// box is the root — level 0 judges it as-is (today's level-0 behavior, just on this box),
// level 1 splits it once, etc. Lets you probe how a single section deepens before a full
// run. --from <run-id> --box <boxId>; optional --as <label> reinterprets the seed box's
// label (e.g. treat a commentary as a definition) so an otherwise-terminal box can decompose.
const FROM_RUN = getFlag('from', null);
const FROM_BOX = getFlag('box', null);
const AS_LABEL = getFlag('as', null);
if (!!FROM_RUN !== !!FROM_BOX) { console.error(`--from <run-id> and --box <boxId> must be given together`); process.exit(1); }
if (FROM_RUN && CONTINUE_DIR) { console.error(`--from (seed a new focused run) and --continue (resume an existing one) are mutually exclusive`); process.exit(1); }
if (AS_LABEL && !FROM_RUN) { console.error(`--as <label> only applies with --from/--box`); process.exit(1); }
// Optional: give the AGENTIC jail a real Lean project (its own toolchain + a BUILT
// Mathlib) so the agent can `lake build` / inspect Mathlib. Pass the project root with
// --lean-project <path>; it's bound into the jail at its own path (read-write — proot
// can't do read-only binds, so point this at a copy/snapshot if you don't want the agent
// able to touch it). Implies the Lean toolchain (~/.elan) bind. Off by default.
const LEAN_PROJECT = (() => { const p = getFlag('lean-project', null); if (!p) return null; const abs = path.isAbsolute(p) ? p : path.resolve(process.cwd(), p); if (!fs.existsSync(abs)) { console.error(`--lean-project: not found: ${abs}`); process.exit(1); } return abs; })();
if (LEAN_PROJECT && MODE !== 'agentic') { console.error(`--lean-project requires --mode agentic`); process.exit(1); }
// The item's own module subdir WITHIN the lean project (e.g. OAI/Combinatorics/
// SecondNeighborhood). Only this subtree's prebuilt oleans are exposed — not the rest of
// the project. Imports resolve via LEAN_PATH; no `lake` config, so nothing else is pulled in.
const LEAN_MODULES = getFlag('lean-modules', null);
if (!Number.isInteger(level) || level < 0) { console.error(`--level must be a non-negative integer (got '${getFlag('level', '1')}')`); process.exit(1); }
// How many clarify RETRIES a step gets before it ABORTS the whole run (so required
// spans/boundaries are never silently dropped — you inspect the transcript instead).
const RETRIES = (() => { const n = +getFlag('retries', '2'); return Number.isInteger(n) && n >= 0 ? n : 2; })();

const NL = fs.readFileSync(path.join(DIR, 'chars.txt'), 'utf8');

// The label tree is the project's EXACT schema (ISA + HASA), via core.js — the same
// logic the original UI uses. We never hardcode or reimplement it:
//   - allowedLabelPaths(root, box) → the full concrete label-PATHS valid as children
//     of `box` (ISA-expanded: e.g. formula → formula.compound-formula.quantified.universal).
//   - isLeafLabel(concrete) → a true terminal (atomic symbol / variable / constant):
//     can't be split further, exactly like commentary.
const SCHEMA = JSON.parse(fs.readFileSync(path.join(DIR, 'schema.json'), 'utf8'));
const C = makeCore(SCHEMA);
const ROOTBOX = { id: 'root', label: [], pieces: [{ start: 0, end: NL.length }], children: [] };
const concreteOf = (labelArr) => C.labelConcrete(labelArr);
const isComm = (c) => c === 'commentary';
const isOrg = (c) => c === 'organizer-section';
const needsMap = (c) => !isComm(c) && !isOrg(c);        // non-comm, non-org = formal → map
const needsVerdict = (c) => !isComm(c);                 // judge every non-comm box
// A box can be split further iff its concrete label is NOT a leaf label and not comm.
const canSplit = (c) => !isComm(c) && !C.isLeafLabel(c);
if (AS_LABEL) {
  const known = new Set([...Object.keys(SCHEMA.ISA || {}), ...Object.values(SCHEMA.ISA || {}).flat(), ...Object.keys(SCHEMA.HASA || {}), ...Object.values(SCHEMA.HASA || {}).flat(), ...(SCHEMA.ROOT_SLOTS || [])]);
  if (!known.has(AS_LABEL)) { console.error(`--as: '${AS_LABEL}' is not a schema label. Known: ${[...known].sort().join(', ')}`); process.exit(1); }
}

// Lean corpus (whole thing handed to each faithfulness judge — naive, no routing).
const leanDir = path.join(DIR, 'lean');
const leanFiles = fs.readdirSync(leanDir).filter((f) => f.endsWith('.lean')).sort();
const leanTexts = {};   // bare filename -> raw file text (span offsets are file-relative)
leanFiles.forEach((f) => { leanTexts[f] = fs.readFileSync(path.join(leanDir, f), 'utf8'); });
const leanBlob = leanFiles.map((f) => `----- FILE: ${f} -----\n` + leanTexts[f]).join('\n\n');

// Paper LaTeX source — authoritative math, given to the judge ONLY to decode the PDF's
// garbled math (flattened scripts, split ≠, …). The judgement stays about the PDF-
// extracted NL; this is reference. Default dir: <item>/segtree/src; override --source-tex.
const TEX_DIR = (() => { const p = getFlag('source-tex', path.join(DIR, '..', 'segtree', 'src')); return fs.existsSync(p) ? p : null; })();
const texSource = (() => {
  if (!TEX_DIR) return '';
  let files; try { files = fs.readdirSync(TEX_DIR).filter((f) => f.endsWith('.tex')); } catch (_) { return ''; }
  files.sort();
  files = files.filter((f) => f === 'main.tex').concat(files.filter((f) => f !== 'main.tex'));   // main.tex first (macros/preamble)
  return files.map((f) => `% ===== ${f} =====\n` + fs.readFileSync(path.join(TEX_DIR, f), 'utf8')).join('\n\n');
})();

// ---- locate: the ONE substring-finder shared by NL boundaries and Lean spans ----
// The model gives a `target` (the exact substring it means) plus a larger `context`
// that contains the target, so we can pin it even when the target alone repeats.
// Returns {ok, start, end} (offsets into haystack) or {ok:false, why}.
function occurrencesIn(hay, sub, lo, hi) {
  const out = []; if (!sub) return out; let k = hay.indexOf(sub, lo);
  while (k >= 0 && k + sub.length <= hi) { out.push(k); k = hay.indexOf(sub, k + 1); } return out;
}
function locate(hay, target, context, lo = 0, hi = hay.length) {
  target = target || ''; context = context || '';
  if (!target) return { ok: false, why: 'empty target' };
  if (context && context.includes(target)) {
    const cocc = occurrencesIn(hay, context, lo, hi);
    if (cocc.length !== 1) return { ok: false, why: cocc.length ? `context occurs ${cocc.length}×` : 'context not found verbatim' };
    const cs = cocc[0], ce = cs + context.length;
    const tocc = occurrencesIn(hay, target, cs, ce);
    if (tocc.length !== 1) return { ok: false, why: tocc.length ? `target occurs ${tocc.length}× inside context` : 'target not inside context' };
    return { ok: true, start: tocc[0], end: tocc[0] + target.length };
  }
  // no usable context → the target alone must be unique
  const tocc = occurrencesIn(hay, target, lo, hi);
  if (tocc.length === 1) return { ok: true, start: tocc[0], end: tocc[0] + target.length };
  return { ok: false, why: tocc.length ? `target occurs ${tocc.length}× (needs context)` : 'target not found verbatim' };
}

// ---- run folder (date+model+mode+id) + transcripts --------------------------
// A RUN lives in findings/runs/<id>/ : tree.json (full internal tree = source of
// truth, carries pipeline flags), state.json (manifest + per-level stats), and
// transcripts/ (one file per LLM call). Per-level UI views are written as
// level<N>.json here AND mirrored to findings/tree.level<N>.json for the viewer.
const RUN_TS = new Date().toISOString().replace(/[:.]/g, '-');
const modelSlug = model.replace(/[^A-Za-z0-9]+/g, '-').replace(/^-+|-+$/g, '');
let RUN_DIR;           // absolute path to the run folder
if (CONTINUE_DIR) {
  RUN_DIR = path.isAbsolute(CONTINUE_DIR) ? CONTINUE_DIR : path.resolve(process.cwd(), CONTINUE_DIR);
  if (!fs.existsSync(path.join(RUN_DIR, 'tree.json'))) { console.error(`--continue: no tree.json found in ${RUN_DIR}`); process.exit(1); }
} else {
  RUN_DIR = path.join(DIR, 'findings', 'runs', `${RUN_TS}_${modelSlug}_${MODE}${LEAN_BUILD ? '-lb' : ''}${FROM_RUN ? `_focus-${FROM_BOX}` : ''}_${Math.random().toString(36).slice(2, 6)}`);
  fs.mkdirSync(RUN_DIR, { recursive: true });
}
const TRANSCRIPT_DIR = path.join(RUN_DIR, 'transcripts');
let SEQ = 0; const FAILURES = [];
function runDir() { if (!fs.existsSync(TRANSCRIPT_DIR)) fs.mkdirSync(TRANSCRIPT_DIR, { recursive: true }); return TRANSCRIPT_DIR; }
// on resume, continue transcript numbering past what's already there (never clobber)
if (CONTINUE_DIR && fs.existsSync(TRANSCRIPT_DIR)) {
  const nums = fs.readdirSync(TRANSCRIPT_DIR).map((f) => parseInt(f, 10)).filter((n) => !Number.isNaN(n));
  SEQ = nums.length ? Math.max(...nums) + 1 : 0;
}
let LAST_TX = null;    // repo-relative path of the most recent transcript file
let LAST_SID = null;   // claude session id of the most recent call (for --resume)
// atomic JSON write (tmp + rename) so a crash mid-write can never corrupt a file.
function writeJSONAtomic(file, obj) { const tmp = file + '.tmp'; fs.writeFileSync(tmp, JSON.stringify(obj, null, 2) + '\n'); fs.renameSync(tmp, file); }
// HARD STOP a step that could not get a required span/boundary after RETRIES retries.
// Prior boxes are already persisted (per-box), so --continue resumes from here; the
// full call-by-call log (initial + every retry) is in the run's transcripts/ for you to
// inspect exactly what the model kept producing.
function abort(tag, msg) {
  console.error(`\n[run] ABORT at ${tag}: ${msg}`);
  console.error(`[run] retries exhausted (--retries ${RETRIES}). Inspect the full log: ${path.relative(DIR, TRANSCRIPT_DIR)}/`);
  console.error(`[run] resume after fixing with: node run.js --continue ${path.relative(DIR, RUN_DIR)} --level ${level}`);
  process.exit(2);
}
// Run claude with JSON output so we capture the session_id (lets us RESUME the same
// session/transcript for follow-ups, e.g. boundary disambiguation). In agentic mode
// `modeArgs()` adds --allowedTools so the SAME call becomes a tool-enabled harness
// run; headless mode adds nothing, so the invocation is unchanged. The claude process
// runs with cwd=DIR so any file tools resolve against the item directory (lean/,
// chars.txt); this is inert for a no-tool headless call.
// ---- agentic sandbox (proot) ------------------------------------------------
// Agentic mode grants the model real tools, so it must NOT be able to reach the repo /
// human ground truth (../pdf_direct_segment/tree.json). OS namespaces (bwrap) are off
// here, so we use proot — an unprivileged, ptrace-based filesystem jail that remaps the
// root for claude AND every process it spawns (shell, lean, lake). The jail exposes ONLY
// resolved copies of the lean files + chars.txt (as /work) plus the minimum needed to run
// claude; the repo is never mounted, so no tool/shell can read it by any path.
const PROOT = (() => {
  for (const c of [getFlag('proot', null), process.env.PROOT, path.join(DIR, 'tools', 'proot')]) {
    if (!c) continue; try { fs.accessSync(c, fs.constants.X_OK); return c; } catch (_) {}
  }
  return null;
})();
let SANDBOX = null;   // built lazily on the first agentic call
function ensureSandbox() {
  if (SANDBOX) return SANDBOX;
  if (!PROOT) { console.error(`[run] FATAL: agentic mode needs proot (unprivileged sandbox) but none found. Put the static binary at ${path.relative(DIR, path.join(DIR, 'tools', 'proot'))} or pass --proot <path> / PROOT=<path>.`); process.exit(3); }
  const base = fs.mkdtempSync(path.join(os.tmpdir(), 'pistis-sbx-'));   // OUTSIDE the repo
  const jail = path.join(base, 'root'), jtmp = path.join(base, 'tmp'), work = path.join(base, 'work');
  const shm = path.join(base, 'shm'), cfg = path.join(base, 'claude-cfg');
  fs.mkdirSync(jail); fs.mkdirSync(jtmp); fs.mkdirSync(shm); fs.mkdirSync(cfg); fs.mkdirSync(path.join(work, 'lean'), { recursive: true });
  leanFiles.forEach((f) => fs.writeFileSync(path.join(work, 'lean', f), leanTexts[f]));   // resolved copies, no symlink
  fs.writeFileSync(path.join(work, 'chars.txt'), NL);
  if (texSource) fs.writeFileSync(path.join(work, 'paper_source.tex'), texSource);   // authoritative math reference the agent can open/grep
  const HOME = os.homedir(); let alt = null; try { const r = fs.realpathSync(HOME); if (r !== HOME) alt = r; } catch (_) {}
  // FRESH, MEMORY-WIPED ~/.claude: copy ONLY auth (+ settings) into a writable throwaway
  // dir. We must NOT bind the real ~/.claude — it holds history.jsonl / projects / sessions
  // / shell-snapshots, i.e. prior conversations that could reveal the ground truth. The
  // jailed agent gets a blank-slate config: it can authenticate but has no memory.
  for (const f of ['.credentials.json', 'settings.json']) { const src = path.join(HOME, '.claude', f); if (fs.existsSync(src)) { fs.copyFileSync(src, path.join(cfg, f)); try { fs.chmodSync(path.join(cfg, f), 0o600); } catch (_) {} } }
  const binds = [];
  // /run/systemd/resolve: /etc/resolv.conf is usually a symlink into it; without it DNS
  // fails inside the jail (EAI_AGAIN) and claude can't reach the API. (On non-systemd-
  // resolved hosts it's absent and /etc/resolv.conf is a real file under the /etc bind.)
  for (const [src, dst] of [['/usr', '/usr'], ['/usr/bin', '/bin'], ['/lib', '/lib'], ['/lib64', '/lib64'], ['/etc', '/etc'], ['/dev', '/dev'], ['/proc', '/proc'], ['/run/systemd/resolve', '/run/systemd/resolve']]) if (fs.existsSync(src)) binds.push('-b', `${src}:${dst}`);
  binds.push('-b', `${shm}:/dev/shm`);   // private empty shared-memory (overrides /dev/shm; no cross-process leak)
  binds.push('-b', `${jtmp}:/tmp`);
  // ONLY the home subtrees claude (and, for --lean-build, lean) needs — both HOME mount
  // aliases (e.g. /u/taddmao and /h/56/taddmao). The real ~/.claude is NOT here; the fresh
  // `cfg` is bound in its place. Nothing else of HOME is exposed.
  // --lean-project (or --lean-build) also needs the Lean toolchain (~/.elan) + lake cache.
  const wantLean = LEAN_BUILD || LEAN_PROJECT;
  const subs = ['.local/bin', '.local/share/claude', '.config', '.nvm'].concat(wantLean ? ['.elan', '.cache'] : []);
  for (const h of [HOME, alt].filter(Boolean)) {
    for (const s of subs) { const p = path.join(h, s); if (fs.existsSync(p)) binds.push('-b', `${p}:${p}`); }
    binds.push('-b', `${cfg}:${path.join(h, '.claude')}`);   // blank-slate ~/.claude (auth only)
  }
  // MINIMAL Lean env: expose ONLY Mathlib + Mathlib's own deps (read from Mathlib's
  // manifest — NOT the project's other ~30 packages) + the item's module oleans. Imports
  // resolve via LEAN_PATH, so the agent uses `lean` directly (no `lake` config → no
  // rebuild, nothing else pulled in). The project's other modules, docs, Main.lean, and
  // unrelated deps are never mounted.
  const leanPathEntries = [];
  if (LEAN_PROJECT) {
    const P = fs.realpathSync(LEAN_PROJECT);
    const pkgRoot = path.join(P, '.lake', 'packages');
    let deps = [];
    try { deps = (JSON.parse(fs.readFileSync(path.join(pkgRoot, 'mathlib', 'lake-manifest.json'), 'utf8')).packages || []).map((x) => x.name); } catch (_) {}
    const pkgs = [...new Set(['mathlib', ...deps])];
    for (const n of pkgs) { const d = path.join(pkgRoot, n); if (!fs.existsSync(d)) continue; binds.push('-b', `${d}:${d}`); const lib = path.join(d, '.lake/build/lib/lean'); if (fs.existsSync(lib)) leanPathEntries.push(lib); }
    // pin the project's toolchain in /work so the agent's `lean` matches the prebuilt
    // oleans (else a default toolchain mismatch → "incompatible header").
    try { fs.copyFileSync(path.join(P, 'lean-toolchain'), path.join(work, 'lean-toolchain')); } catch (_) {}
    // the item's OWN module oleans, exposed alone under a private root on LEAN_PATH
    if (LEAN_MODULES) {
      const oleanSub = path.join(P, '.lake/build/lib/lean', LEAN_MODULES);
      if (fs.existsSync(oleanSub)) {
        const root = path.join(base, 'leanoleans'); const dst = path.join(root, LEAN_MODULES);
        fs.mkdirSync(path.dirname(dst), { recursive: true });
        binds.push('-b', `${oleanSub}:${dst}`); leanPathEntries.push(root);
      }
    }
  }
  binds.push('-b', `${work}:/work`);
  const argvPrefix = ['-r', jail, ...binds, '-w', '/work'];
  const elanBin = path.join(HOME, '.elan', 'bin');
  const env = { ...process.env, HOME, PATH: `${path.join(HOME, '.local/bin')}:${wantLean ? elanBin + ':' : ''}/usr/bin:/bin` };
  if (leanPathEntries.length) env.LEAN_PATH = leanPathEntries.join(':');
  SANDBOX = { base, argvPrefix, env };
  console.error(`  [sandbox] proot jail ${path.relative(process.cwd(), base) || base} — lean/+chars.txt only; repo hidden; fresh (memory-wiped) ~/.claude; private /dev/shm${LEAN_PROJECT ? `; lean env: Mathlib + ${leanPathEntries.length - 1} deps${LEAN_MODULES ? ` + ${LEAN_MODULES}` : ''} (nothing else of the project)` : ''}`);
  return SANDBOX;
}

function runClaude(extraArgs, prompt, tag) {
  const seq = String(SEQ++).padStart(3, '0'); const t0 = Date.now();
  // agentic uses stream-json so we capture EVERY turn (each tool_use + tool_result), not
  // just the final answer — that's the record that proves/shows the agentic behavior.
  // headless (no tools) stays plain json.
  const outFmt = MODE === 'agentic' ? ['--output-format', 'stream-json', '--verbose'] : ['--output-format', 'json'];
  const claudeArgs = ['-p', '--model', model, ...outFmt, ...modeArgs(), ...extraArgs];
  let execFile, execArgs, execEnv;
  if (MODE === 'agentic') { const sb = ensureSandbox(); execFile = PROOT; execArgs = [...sb.argvPrefix, 'claude', ...claudeArgs]; execEnv = sb.env; }
  else { execFile = 'claude'; execArgs = claudeArgs; execEnv = process.env; }
  const raw = execFileSync(execFile, execArgs,
    { input: prompt, encoding: 'utf8', cwd: DIR, env: execEnv, maxBuffer: 64 * 1024 * 1024, timeout: 30 * 60 * 1000, stdio: ['pipe', 'pipe', 'inherit'] });
  let text = raw, sid = null, meta = {}; const steps = [];
  const brief = (x) => { let s = Array.isArray(x) ? x.map((c) => (c && c.type === 'text' ? c.text : typeof c === 'string' ? c : JSON.stringify(c))).join(' ') : (typeof x === 'string' ? x : JSON.stringify(x)); return (s || '').replace(/\s+/g, ' ').trim(); };
  if (MODE === 'agentic') {
    // stream-json = one JSON event per line. Collect assistant tool_use / text and the
    // tool_result from the following user event; the final `result` event has the answer.
    for (const line of raw.split('\n')) {
      const s = line.trim(); if (!s) continue; let j; try { j = JSON.parse(s); } catch (_) { continue; }
      if (j.type === 'assistant' && j.message && Array.isArray(j.message.content)) {
        for (const c of j.message.content) {
          if (c.type === 'tool_use') steps.push({ kind: 'tool', name: c.name, input: brief(c.input).slice(0, 500) });
          else if (c.type === 'text' && c.text && c.text.trim()) steps.push({ kind: 'text', text: c.text.replace(/\s+/g, ' ').trim().slice(0, 800) });
        }
      } else if (j.type === 'user' && j.message && Array.isArray(j.message.content)) {
        for (const c of j.message.content) if (c.type === 'tool_result') steps.push({ kind: 'result', text: brief(c.content).slice(0, 600) });
      } else if (j.type === 'result') {
        if (j.result !== undefined) text = j.result; sid = j.session_id || sid;
        for (const k of ['num_turns', 'total_cost_usd', 'duration_ms', 'duration_api_ms', 'is_error']) if (j[k] !== undefined) meta[k] = j[k];
      }
    }
  } else {
    try { const j = JSON.parse(raw); if (j && typeof j === 'object') { if (j.result !== undefined) text = j.result; sid = j.session_id || null; for (const k of ['num_turns', 'total_cost_usd', 'duration_ms', 'duration_api_ms', 'is_error']) if (j[k] !== undefined) meta[k] = j[k]; } } catch (_) { /* not json — keep raw */ }
  }
  const file = path.join(runDir(), `${seq}_${tag}.json`);
  try { fs.writeFileSync(file, JSON.stringify({ seq: +seq, tag, mode: MODE, leanBuild: LEAN_BUILD, model, when: new Date().toISOString(), ms: Date.now() - t0, session_id: sid, ...meta, steps: steps.length ? steps : undefined, prompt, reply: text }, null, 2)); } catch (e) { console.error('  [transcript] save failed:', e.message); }
  LAST_TX = path.relative(DIR, file); LAST_SID = sid;
  return text;
}
function callLLM(prompt, tag) { return runClaude([], prompt, tag); }
function resumeLLM(sid, prompt, tag) { return runClaude(['--resume', sid], prompt, tag); }
function parseArray(raw) {
  let s = (raw || '').trim(); const f = s.match(/```(?:json)?\s*([\s\S]*?)```/); if (f) s = f[1].trim();
  const a = s.indexOf('['), b = s.lastIndexOf(']'); if (a < 0 || b <= a) return null;
  try { return JSON.parse(s.slice(a, b + 1)); } catch (_) { return null; }
}
function arrayCall(prompt, tag) {
  let arr = parseArray(callLLM(prompt, tag));
  if (arr === null) arr = parseArray(callLLM(prompt + '\n\nREMINDER: output ONLY a JSON array, nothing else.', tag + '_retry'));
  if (arr === null) { FAILURES.push(tag); throw new Error(`[${tag}] no JSON array after retry`); }
  return arr;
}
function parseObject(raw) {
  let s = (raw || '').trim(); const f = s.match(/```(?:json)?\s*([\s\S]*?)```/); if (f) s = f[1].trim();
  const a = s.indexOf('{'), b = s.lastIndexOf('}'); if (a < 0 || b <= a) return null;
  try { return JSON.parse(s.slice(a, b + 1)); } catch (_) { return null; }
}
function objectCall(prompt, tag) {
  let o = parseObject(callLLM(prompt, tag));
  if (o === null) o = parseObject(callLLM(prompt + '\n\nREMINDER: output ONLY a JSON object {"verdict":...,"reason":...}, nothing else.', tag + '_retry'));
  if (o === null) { FAILURES.push(tag); return { verdict: 'unknown', reason: `(judge gave no parseable verdict; see transcripts)` }; }
  return o;
}

// locate one requested span {file,target,context} within its file's text →
// {ok, span:{file,start,end}} (file-relative offsets, 'lean/<name>') or {ok:false,why}.
function locateLeanSpan(e) {
  const file = String(e && e.file || '').replace(/^lean\//, '').trim();
  const txt = leanTexts[file];
  if (!txt) return { ok: false, why: `unknown file '${e && e.file}'` };
  const r = locate(txt, String(e.target || '').trim(), String(e.context || '').trim());
  return r.ok ? { ok: true, span: { file: 'lean/' + file, start: r.start, end: r.end } } : { ok: false, why: r.why };
}
const parseSpanList = (o) => (o && Array.isArray(o.lean_spans) ? o.lean_spans : (o && o.lean_spans ? [o.lean_spans] : []));

// ---- faithfulness judge: one box's NL vs the whole Lean ----------------------
// The model returns: verdict + `lean_spans` (where the CLAIM maps in the Lean — if
// unfaithful, where it IS or where it SHOULD be) + `reason` (one entry per distinct
// error, each {text, span}). A FORMAL box (mustMap) must have >=1 span and each reason a
// span; `[]` is valid ONLY for organizer-section. Any required-but-missing span, or a
// span the model gave that we can't locate, is RETRIED up to RETRIES, then the run ABORTS
// (never a silent drop). commentary isn't judged.
// fill {{KEY}} placeholders. A FUNCTION replacer, so `$$` / `$&` in LaTeX or Lean text
// are inserted literally (a string replacer would treat them as substitution patterns).
function fillTemplate(tmpl, vals) {
  return tmpl.replace(/\{\{([A-Z_]+)\}\}/g, (m, k) => (Object.prototype.hasOwnProperty.call(vals, k) ? String(vals[k]) : m));
}
function judgeText(nlText, label, mustMap, tag, parentBlock) {
  const tmpl = fs.readFileSync(path.join(DIR, 'prompts', 'judge.md'), 'utf8');
  // headless: inline the whole Lean. agentic: give the PATH + file list only, so the
  // model MUST use its tools (Grep/Read/Glob) to inspect the Lean — this is what makes
  // the agentic arm actually behave agentically (otherwise, with everything inline, it
  // answers in one turn and never opens a file).
  const leanBlock = MODE === 'agentic'
    ? `The Lean source is the directory ./lean/ (your working directory is /work). The ${leanFiles.length} files are:\n${leanFiles.join('\n')}\nUse your tools (Grep/Glob/Read) to search and read them — nothing Lean is inlined here; you must open the files yourself.`
    : leanBlob;
  const prompt = fillTemplate(tmpl, { LABEL: label, FULL_NL: NL, NL: nlText, SOURCE: texSource || '(no LaTeX source available)', LEAN: leanBlock, PARENT: parentBlock || '(none — this CLAIM is the top-level box)' });
  console.error(`  [judge ${tag}] NL ~${Math.round(nlText.length / 4)}t vs ${leanFiles.length} lean files${mustMap ? ' (span required)' : ' (org — no span)'}`);
  const o = objectCall(prompt, 'judge_' + tag);
  const v = String(o.verdict || '').toLowerCase();

  // Collect span requests → `pending` (each has a `desc` for the retry + a `sink`). For a
  // FORMAL box: every given span must locate, AND it must have >=1 box span and a span per
  // reason (demanded if missing). For org: spans optional. Unresolved after retries → abort.
  const pending = [];
  const mapSpans = [];
  parseSpanList(o).forEach((e) => { const r = locateLeanSpan(e); if (r.ok) mapSpans.push(r.span); else pending.push({ desc: `lean_spans entry file=${JSON.stringify(e && e.file)} target=${JSON.stringify(e && e.target)} — ${r.why}`, sink: (s) => mapSpans.push(s) }); });
  if (mustMap && !parseSpanList(o).length) pending.push({ desc: `a lean_spans entry for this ${label} — where it maps (if unfaithful, where it is or where it should be)`, sink: (s) => mapSpans.push(s) });

  const reasonReq = Array.isArray(o.reason) ? o.reason : (o.reason != null ? [o.reason] : []);
  const reasons = [];
  reasonReq.forEach((e) => {
    const text = typeof e === 'string' ? e.trim() : String((e && e.text) || '').trim();
    if (!text) return;
    const rr = { text }; reasons.push(rr);
    if (typeof e === 'object' && (e.file || e.target)) { const r = locateLeanSpan(e); if (r.ok) Object.assign(rr, r.span); else pending.push({ desc: `reason "${text}" span file=${JSON.stringify(e.file)} target=${JSON.stringify(e.target)} — ${r.why}`, sink: (s) => Object.assign(rr, s) }); }
    else if (mustMap) pending.push({ desc: `a span for the error "${text}" — the offending Lean fragment, or where the missing thing should be`, sink: (s) => Object.assign(rr, s) });
  });

  // RETRY unlocatable spans up to RETRIES, then ABORT.
  for (let attempt = 1; pending.some((p) => !p._done) && attempt <= RETRIES && LAST_SID; attempt++) {
    const items = pending.map((p, k) => ({ p, k })).filter((x) => !x.p._done);
    const blocks = items.map((x) => `Item ${x.k + 1}: ${x.p.desc}`).join('\n');
    const dp = `Provide the required Lean spans below (retry ${attempt}/${RETRIES}). Each is {file,target,context}: file one of [${leanFiles.join(', ')}], target a verbatim substring of that file, context a larger verbatim substring of it containing target exactly once.\n${blocks}\nReply ONLY with JSON {"fixes": {"<item number>": {"file":...,"target":...,"context":...}, ...}}.`;
    try {
      const o2 = parseObject(resumeLLM(LAST_SID, dp, `judge_${tag}_retry${attempt}`)) || {};
      const fixes = (o2 && o2.fixes) || {};
      pending.forEach((p, k) => { if (p._done) return; const f = fixes[String(k + 1)]; if (!f) return; const r = locateLeanSpan(f); if (r.ok) { p.sink(r.span); p._done = true; } });
    } catch (_) {}
  }
  const unresolved = pending.filter((p) => !p._done);
  if (unresolved.length) abort(`judge_${tag}`, `${unresolved.length} required Lean span(s) unresolved after ${RETRIES} retr${RETRIES === 1 ? 'y' : 'ies'}: ${unresolved.map((p) => p.desc).join(' | ')}`);

  // de-dup box mapping spans
  const seen = new Set(); const spans = mapSpans.filter((s) => { const k = `${s.file}:${s.start}:${s.end}`; if (seen.has(k)) return false; seen.add(k); return true; });

  let verdict = v === 'faithful' ? 'ok' : v === 'unfaithful' ? 'notok' : 'unknown';
  if (mustMap && verdict === 'ok' && !spans.length) verdict = 'notok';   // defensive: formal boxes get a span above, so this rarely triggers
  // a notok formal box always carries >=1 reason; reuse a box span so it's clickable.
  if (mustMap && verdict === 'notok' && !reasons.length) { const rr = { text: 'Not formalized — no faithful Lean counterpart.' }; if (spans[0]) Object.assign(rr, spans[0]); reasons.push(rr); }
  return { verdict, reasons, spans };
}
// Attach verdict (+per-reason spans, +box mapping spans) to a box in place. A formal box
// stores its box-level mapping as box.lean.spans (UI click jumps/highlights), or
// box.lean.none if it maps to nothing. Each reason is {text, file?, start?, end?}. org
// boxes carry no box.lean.
function judgeBox(b, tag) {
  const concrete = concreteOf(b.label);
  const mustMap = needsMap(concrete);
  // the CLAIM is the box's text: all pieces (a box may be DISJOINT), concatenated in order.
  const claim = b.pieces.map((p) => NL.slice(p.start, p.end)).join('\n');
  const { verdict, reasons, spans } = judgeText(claim, concrete, mustMap, tag, parentContext(b));
  b.verdict = verdict; b.reason = reasons; b.transcript = LAST_TX;   // link box → its LLM transcript
  if (mustMap) b.lean = spans.length ? { spans } : { none: true };
}

// PARENT context for the judge: the box this one was split from (label + text), and the
// Lean mapping of the nearest judged ancestor that has one — given as a HINT of where to
// look, explicitly not a constraint (it may be wrong, or coarser than the CLAIM). Without
// it a fragment like "I, J" has no anchor and the model guesses a declaration.
function findParent(node, target) {
  for (const c of node.children || []) { if (c === target) return node; const r = findParent(c, target); if (r) return r; }
  return null;
}
function parentContext(b) {
  const p = PAPER && b !== PAPER ? findParent(PAPER, b) : null;
  if (!p) return null;
  const text = (bx) => bx.pieces.map((q) => NL.slice(q.start, q.end)).join('\n');
  let out = `Label: ${concreteOf(p.label)}\nText:\n${text(p)}\n`;
  let a = p; while (a && !(a.lean && a.lean.spans && a.lean.spans.length)) a = findParent(PAPER, a);
  if (a) {
    const who = a === p ? 'The parent' : `The nearest mapped ancestor (${concreteOf(a.label)})`;
    out += `\n${who} was mapped to the Lean below. This is a HINT of where to look, NOT a constraint — it may be wrong, and it is usually coarser than the CLAIM:\n`;
    out += a.lean.spans.map((s) => { const f = s.file.replace(/^lean\//, ''); return `--- ${f} [${s.start}, ${s.end}) ---\n${(leanTexts[f] || '').slice(s.start, s.end)}`; }).join('\n');
  } else out += '\n(No ancestor has a Lean mapping.)';
  return out;
}

let idc = 1; const nid = () => 'b' + idc++;
function box(labelPath, lo, hi, children = []) { return { id: nid(), label: labelPath.slice(), pieces: [{ start: lo, end: hi }], children }; }
// a box with an explicit (possibly disjoint, multi-piece) region.
function boxP(labelPath, pieces, children = []) { return { id: nid(), label: labelPath.slice(), pieces: pieces.map((p) => ({ start: p.start, end: p.end })), children }; }

// ---- segment ONE contiguous span [lo,hi) into labelled parts ------------------------
// The LLM is offered EXACTLY the concrete label-paths the schema allows as children of
// parentBox (ISA-expanded via core.allowedLabelPaths). It returns, per part, a dotted
// label-path + a `pieces` list. A part may own MULTIPLE non-adjacent pieces (a theorem
// whose proof is printed later), so its box can be DISJOINT. Each piece is an EXACT
// verbatim substring of the REGION, given in one of two forms (see locatePiece):
//   {text, context}                          — the whole piece (short pieces)
//   {start, start_context, end, end_context} — its verbatim first + last words (long ones)
// Covering the REGION is the MODEL's job: the pieces must cover every non-whitespace
// character exactly once. The script only CHECKS (locatable + unambiguous, no overlap, no
// uncovered text, allowed labels) and on any problem re-prompts the same session with the
// list of problems; after RETRIES it ABORTS. Nothing is snapped, extended or relabelled —
// the only adjustment is that whitespace-only gaps between pieces are absorbed into the
// preceding piece (so children still tile the parent exactly for verifyTiling).
// Returns segs: [{ label, pieces:[{start,end}...] }].
function segmentSpan(parentBox, lo, hi, tag) {
  const paths = C.allowedLabelPaths(ROOTBOX, parentBox === ROOTBOX ? ROOTBOX : parentBox);
  if (!paths || !paths.length) return null;               // nothing allowed below → terminal
  const allowedStr = [...new Set(paths.map((p) => p.join('.')))];
  const allowedSet = new Set(allowedStr);
  const tmpl = fs.readFileSync(path.join(DIR, 'prompts', 'segment.md'), 'utf8');
  const parentLabel = concreteOf(parentBox.label) || 'section';
  const guide = C.labelGuide(ROOTBOX, parentBox === ROOTBOX ? ROOTBOX : parentBox) || '  (none)';
  const prompt = fillTemplate(tmpl, { PARENT_LABEL: parentLabel, FULL_NL: NL, SOURCE: texSource || '(no LaTeX source available)', NL: NL.slice(lo, hi), LABELS: allowedStr.join(', '), LABEL_GUIDE: guide });
  console.error(`  [segment ${tag}] [${lo},${hi}) · ${allowedStr.length} allowed label-paths`);
  let parts = arrayCall(prompt, 'segment_' + tag);
  let sid = LAST_SID;   // the session that produced this segmentation (for re-prompts)

  for (let attempt = 0; ; attempt++) {
    const { segs, problems } = checkSegmentation(parts, lo, hi, allowedSet);
    if (!problems.length) return segs;
    console.error(`  [segment ${tag}] ${problems.length} problem(s)${attempt < RETRIES ? ` → re-prompt ${attempt + 1}/${RETRIES}` : ''}:\n    - ${problems.join('\n    - ')}`);
    if (attempt >= RETRIES || !sid) abort(`segment_${tag}`, `${problems.length} segmentation problem(s) after ${RETRIES} retr${RETRIES === 1 ? 'y' : 'ies'}: ${problems.join(' | ')}`);
    const fix = `Your segmentation of the REGION has these problems (retry ${attempt + 1}/${RETRIES}):\n- ${problems.join('\n- ')}\n\nFix them and reply with the COMPLETE corrected JSON array (all parts, same format as before). Rules: every piece is copied VERBATIM from the REGION (same characters, spacing, symbols); every \`text\`/\`start\`/\`end\` occurs exactly once inside its context, and every context occurs exactly once in the REGION; the pieces cover every non-whitespace character of the REGION exactly once (no gaps, no overlaps); labels only from: ${allowedStr.join(', ')}.\n\nOutput ONLY the JSON array.`;
    let next = null; try { next = parseArray(resumeLLM(sid, fix, `segment_${tag}_retry${attempt + 1}`)); } catch (_) {}
    sid = LAST_SID || sid;
    if (Array.isArray(next)) parts = next;   // unparseable reply → same problems, next attempt
  }
}

// Locate ONE piece spec inside [lo,hi). Every target must be found verbatim and
// unambiguously by locate() (context unique in the region, target unique in its context).
function locatePiece(sp, lo, hi) {
  if (!sp || typeof sp !== 'object') return { ok: false, why: 'piece is not an object' };
  const s = (x) => (typeof x === 'string' ? x.trim() : '');
  const hasText = !!s(sp.text), hasSE = !!(s(sp.start) || s(sp.end));
  if (hasText && hasSE) return { ok: false, why: 'give EITHER "text" OR "start"+"end", not both' };
  if (hasText) {
    const r = locate(NL, s(sp.text), s(sp.context), lo, hi);
    return r.ok ? r : { ok: false, why: `text ${JSON.stringify(s(sp.text))} — ${r.why}` };
  }
  if (!s(sp.start) || !s(sp.end)) return { ok: false, why: 'piece needs "text"+"context", or "start"+"start_context" and "end"+"end_context"' };
  const a = locate(NL, s(sp.start), s(sp.start_context), lo, hi);
  if (!a.ok) return { ok: false, why: `start ${JSON.stringify(s(sp.start))} — ${a.why}` };
  const b = locate(NL, s(sp.end), s(sp.end_context), lo, hi);
  if (!b.ok) return { ok: false, why: `end ${JSON.stringify(s(sp.end))} — ${b.why}` };
  if (b.end <= a.start) return { ok: false, why: `end ${JSON.stringify(s(sp.end))} occurs before start ${JSON.stringify(s(sp.start))}` };
  return { ok: true, start: a.start, end: b.end };
}

// Validate a model segmentation of [lo,hi). Returns { segs, problems }: problems is a list
// of human-readable strings (sent back to the model verbatim); segs is valid only when
// problems is empty.
function checkSegmentation(parts, lo, hi, allowedSet) {
  const problems = [];
  const short = (t) => JSON.stringify(t.length > 160 ? t.slice(0, 75) + ' … ' + t.slice(-75) : t);
  if (!Array.isArray(parts) || !parts.length) return { segs: null, problems: ['the reply contained no parts'] };
  const pcs = [];   // located pieces: {pi, k, start, end}
  parts.forEach((p, pi) => {
    const name = `part ${pi + 1}${p && p.label ? ` (${p.label})` : ''}`;
    if (!p || !allowedSet.has(String(p.label))) problems.push(`${name}: label ${JSON.stringify(p && p.label)} is not one of the allowed labels`);
    const specs = p && Array.isArray(p.pieces) ? p.pieces : [];
    if (!specs.length) problems.push(`${name}: has no pieces`);
    specs.forEach((sp, k) => {
      const r = locatePiece(sp, lo, hi);
      if (r.ok) pcs.push({ pi, k, name: `${name} piece ${k + 1}`, start: r.start, end: r.end });
      else problems.push(`${name} piece ${k + 1}: ${r.why}`);
    });
  });
  pcs.sort((x, y) => x.start - y.start || x.end - y.end);
  let cur = lo, prev = null;
  for (const q of pcs) {
    if (q.start < cur) problems.push(`${prev.name} and ${q.name} overlap on ${short(NL.slice(q.start, Math.min(cur, q.end)))}`);
    else if (NL.slice(cur, q.start).trim()) problems.push(`uncovered text ${prev ? `between ${prev.name} and ${q.name}` : `before ${q.name} (start of REGION)`}: ${short(NL.slice(cur, q.start))}`);
    if (q.end > cur) { cur = q.end; prev = q; }
  }
  if (NL.slice(cur, hi).trim()) problems.push(prev ? `uncovered text after ${prev.name} (end of REGION): ${short(NL.slice(cur, hi))}` : 'no piece could be located, so the whole REGION is uncovered');
  if (problems.length) return { segs: null, problems };

  // valid: absorb whitespace-only gaps (into the preceding piece; leading ws into the first)
  pcs[0].start = lo;
  for (let i = 0; i < pcs.length; i++) pcs[i].end = i + 1 < pcs.length ? pcs[i + 1].start : hi;
  const byPart = new Map();   // group back to parts, ordered by first appearance
  for (const q of pcs) {
    if (!byPart.has(q.pi)) byPart.set(q.pi, { label: String(parts[q.pi].label).split('.'), pieces: [] });
    byPart.get(q.pi).pieces.push({ start: q.start, end: q.end });
  }
  return { segs: [...byPart.values()], problems: [] };
}

// segment the whole region covered by `parentBox` (which may itself be disjoint): segment
// each contiguous piece independently and merge. A child unit never spans two parent pieces
// — the grouping that made this box disjoint already happened one level up.
function segmentRegion(parentBox, tag) {
  const pcs = parentBox.pieces.length ? parentBox.pieces : [{ start: 0, end: NL.length }];
  if (pcs.length === 1) return segmentSpan(parentBox, pcs[0].start, pcs[0].end, tag);
  const out = [];
  pcs.forEach((pc, k) => { const segs = segmentSpan(parentBox, pc.start, pc.end, `${tag}_pc${k}`); if (segs) out.push(...segs); });
  return out.length ? out : null;
}

// ---- nested deepening build: ONE growing tree, reused across levels ----------
// The whole paper is a single organizer-section box (depth 0; its allowed splits equal
// ROOT_SLOTS, so it segments exactly like the old root). "Level N" = that box expanded
// to depth N: at each level we JUDGE the current leaves, then SPLIT the splittable ones
// to form the next level. Every box is split once and judged once (when it is first a
// leaf, at its own depth); deeper levels REUSE that work. So levels truly NEST (level N
// is a refinement of level N-1) and nothing is recomputed. `--continue` re-runs this
// over a loaded tree, filling only what is missing.
let PAPER = null;                                  // the whole-paper box (tree root content)
let SEED = null;                                   // provenance of a focused run (--from/--box)
const STATE = { levels: {} };                      // per-level stats, persisted to state.json

function walkDepth(node, d, fn) { fn(node, d); (node.children || []).forEach((c) => walkDepth(c, d + 1, fn)); }

// persist the FULL internal tree + state after every mutation (atomic) → crash-safe and
// resumable to the last completed box.
function persist() {
  if (!PAPER) return;
  const container = { id: 'root', pieces: [], children: [PAPER], links: [], lean: {} };
  const builtLevel = Object.keys(STATE.levels).length ? Math.max(...Object.keys(STATE.levels).map(Number)) : -1;
  writeJSONAtomic(path.join(RUN_DIR, 'tree.json'), container);
  writeJSONAtomic(path.join(RUN_DIR, 'state.json'), { model, mode: MODE, leanBuild: LEAN_BUILD, commit: COMMIT, dirty: DIRTY, seed: SEED, runTs: RUN_TS, builtLevel, updated: new Date().toISOString(), calls: SEQ, levels: STATE.levels, failures: FAILURES });
}

// judge a box once (idempotent). Marks _judged so a resume never re-judges it. Records
// the model/mode that produced the verdict (so a --allow-mismatch resume stays auditable).
function ensureJudged(b) {
  if (b._judged) return;
  if (needsVerdict(concreteOf(b.label))) { judgeBox(b, b.id); b.judgedModel = model; b.judgedMode = MODE; }
  b._judged = true; persist();
}
// split a box once (idempotent). Marks _split; a terminal label, or a split yielding
// <=1 segment, becomes a permanent leaf. Children carry their depth and must tile the
// parent exactly (segmentRegion guarantees a gapless cover).
function ensureSplit(b, d) {
  if (b._split) return;
  if (canSplit(concreteOf(b.label))) {
    const segs = segmentRegion(b, `seg_d${d}_${b.id}`);
    if (segs && segs.length > 1) {
      b.children = segs.map((s) => { const nb = boxP(s.label, s.pieces); nb._depth = d + 1; return nb; });
      verifyTiling(b);
    }
  }
  b._split = true; persist();
}
// children (whose own pieces may be disjoint) must exactly cover the parent's region with
// no gap and no overlap — segmentRegion guarantees this, so a violation is a hard bug.
function verifyTiling(b) {
  const got = b.children.flatMap((c) => c.pieces.map((p) => [p.start, p.end])).sort((a, c) => a[0] - c[0]);
  for (let i = 1; i < got.length; i++) if (got[i][0] < got[i - 1][1]) throw new Error(`tiling overlap under ${b.id} at ${got[i][0]}`);
  const merge = (iv) => { const o = []; for (const [s, e] of iv.slice().sort((a, c) => a[0] - c[0])) { if (o.length && s <= o[o.length - 1][1]) o[o.length - 1][1] = Math.max(o[o.length - 1][1], e); else o.push([s, e]); } return o; };
  const want = JSON.stringify(merge(b.pieces.map((p) => [p.start, p.end])));
  const have = JSON.stringify(merge(got));
  if (want !== have) throw new Error(`tiling mismatch under ${b.id}: children cover ${have} != parent ${want}`);
}

// a CLEAN UI copy of the subtree pruned so depth-`maxd` boxes are leaves. EVERY box keeps
// its OWN verdict/reason/lean(spans)/transcript — including an expanded (internal) node, so
// e.g. a `definition` box still shows its whole-unit Lean mapping even when its parts are
// visible below it. (The UI gates verdict display by label, rolling up composites, so a
// retained verdict on an internal node does not double-count.)
function viewAtDepth(node, d, maxd) {
  const leaf = d >= maxd || !(node.children && node.children.length);
  const out = { id: node.id, label: node.label, pieces: node.pieces, children: [] };
  for (const k of ['verdict', 'reason', 'lean', 'transcript']) if (node[k] !== undefined) out[k] = node[k];
  if (!leaf) out.children = node.children.map((c) => viewAtDepth(c, d + 1, maxd));
  return out;
}
// write the level-N view (run folder + the viewer's default findings/ location) and
// return its leaf stats.
function emitLevel(N) {
  const view = { id: 'root', pieces: [], children: [viewAtDepth(PAPER, 0, N)], links: [], lean: {} };
  writeJSONAtomic(path.join(RUN_DIR, `level${N}.json`), view);
  writeJSONAtomic(path.join(DIR, 'findings', `tree.level${N}.json`), view);
  const vc = {}; let leaves = 0, errs = 0;
  (function rec(n) {
    if (n.children && n.children.length) return n.children.forEach(rec);
    if (n.verdict !== undefined) { vc[n.verdict] = (vc[n.verdict] || 0) + 1; leaves++; if (n.verdict === 'notok') errs += Array.isArray(n.reason) ? n.reason.length : (n.reason ? 1 : 0); }
  })(view.children[0]);
  return { leaves, verdicts: vc, faithErrors: errs };
}

// restore an existing run so we can deepen it without redoing work.
function loadRun() {
  const stored = JSON.parse(fs.readFileSync(path.join(RUN_DIR, 'tree.json'), 'utf8'));
  const paper = stored.children && stored.children[0];
  if (!paper) throw new Error('loaded tree.json has no paper box');
  let maxId = 0; walkDepth(paper, 0, (n) => { const m = /^b(\d+)$/.exec(n.id); if (m) maxId = Math.max(maxId, +m[1]); });
  idc = maxId + 1;                                 // continue ids without collision
  walkDepth(paper, 0, (n, d) => { n._depth = d; }); // recompute depth fresh
  return paper;
}

// seed a NEW focused run from ONE box of an existing run: that box becomes this run's root
// (depth 0), re-based so levels count from it. Its region (pieces, possibly disjoint) and
// label are copied; --as overrides the label (full is-a path via canonPath). Children are
// NOT copied — we deepen fresh from the box so you see current behavior.
function loadSeed() {
  const base = path.join(DIR, 'findings', 'runs', path.basename(FROM_RUN));
  const tj = path.join(base, 'tree.json');
  if (!fs.existsSync(tj)) { console.error(`--from: no run at ${base} (need tree.json)`); process.exit(1); }
  const stored = JSON.parse(fs.readFileSync(tj, 'utf8'));
  let found = null; (function w(n) { if (n.id === FROM_BOX) found = n; (n.children || []).forEach(w); })(stored);
  if (!found) { console.error(`--from: box '${FROM_BOX}' not found in run ${path.basename(FROM_RUN)}`); process.exit(1); }
  const fromLabel = Array.isArray(found.label) ? found.label.slice() : [];
  const label = AS_LABEL ? C.canonPath(AS_LABEL) : fromLabel;
  if (!label.length) { console.error(`--from: box '${FROM_BOX}' is unlabelled; pass --as <label>`); process.exit(1); }
  let fromCommit = null; try { fromCommit = JSON.parse(fs.readFileSync(path.join(base, 'state.json'), 'utf8')).commit; } catch (_) {}
  SEED = { fromRun: path.basename(FROM_RUN), box: FROM_BOX, fromCommit, fromLabel: C.labelConcrete(fromLabel) || null, asLabel: AS_LABEL || null };
  const root = { id: nid(), label, pieces: (found.pieces || []).map((p) => ({ start: p.start, end: p.end })), children: [] };
  root._depth = 0;
  console.error(`[run] seeded from ${SEED.fromRun} box ${FROM_BOX} (${SEED.fromLabel}${AS_LABEL ? ` → as ${AS_LABEL}` : ''}) · region ${root.pieces.map((p) => `[${p.start},${p.end})`).join('+') || '(empty)'}`);
  return root;
}

function main() {
  console.error(`[run] level ${level}, model ${model}, mode ${MODE}${MODE === 'agentic' ? ` (tools: ${AGENTIC_TOOLS.join(', ')})` : ''}${CONTINUE_DIR ? ` · continue ${path.basename(RUN_DIR)}` : ''} · commit ${(COMMIT || '?').slice(0, 10)}${DIRTY ? ' (dirty)' : ''}`);
  if (!CONTINUE_DIR && DIRTY) console.error(`[run] WARNING: working tree is dirty — recorded commit ${(COMMIT || '?').slice(0, 10)} does not exactly pin this run's code`);
  if (CONTINUE_DIR) {
    let prev = {}; try { prev = JSON.parse(fs.readFileSync(path.join(RUN_DIR, 'state.json'), 'utf8')); } catch (_) {}
    const mism = [];
    if (prev.model && prev.model !== model) mism.push(`model ${prev.model} → ${model}`);
    if (prev.mode && prev.mode !== MODE) mism.push(`mode ${prev.mode} → ${MODE}`);
    if (prev.leanBuild !== undefined && prev.leanBuild !== LEAN_BUILD) mism.push(`leanBuild ${prev.leanBuild} → ${LEAN_BUILD}`);
    if (prev.commit && prev.commit !== COMMIT) mism.push(`commit ${prev.commit.slice(0, 10)} → ${(COMMIT || '?').slice(0, 10)}`);
    if (mism.length && !ALLOW_MISMATCH) { console.error(`[run] FATAL: --continue params differ from the run (${mism.join('; ')}). Re-run with --allow-mismatch to override.`); process.exit(1); }
    if (DIRTY) console.error(`[run] WARNING: working tree is dirty — the recorded commit ${(COMMIT || '?').slice(0, 10)} does not exactly pin the code of this run`);
    if (mism.length) console.error(`[run] WARNING: continuing with changed ${mism.join('; ')}`);
    SEED = prev.seed || null;   // preserve focus provenance across resumes (else persist wipes it)
    Object.assign(STATE.levels, prev.levels || {});
    PAPER = loadRun();
    console.error(`[run] continued — reusing existing splits/verdicts, computing only what's missing`);
  } else if (FROM_RUN) {
    PAPER = loadSeed();
  } else {
    PAPER = box(['organizer-section'], 0, NL.length); PAPER._depth = 0;
  }

  // DEEPEN: for each level 0..target, judge the current depth-d leaves, emit the view,
  // then split those boxes to form depth d+1 (idempotent calls skip finished work).
  for (let d = 0; d <= level; d++) {
    const atD = []; walkDepth(PAPER, 0, (n, dd) => { if (dd === d) atD.push(n); });
    if (!atD.length) { console.error(`[run] level ${d}: no boxes at this depth (tree bottomed out) — stopping`); break; }
    atD.forEach((b) => ensureJudged(b));
    STATE.levels[d] = emitLevel(d); persist();
    const s = STATE.levels[d];
    console.error(`[run] level ${d}: ${s.leaves} judged leaf box(es), verdicts ${JSON.stringify(s.verdicts)}, ${s.faithErrors} faithfulness error(s)`);
    if (d < level) atD.forEach((b) => ensureSplit(b, d));
  }

  if (FAILURES.length) console.error(`[run] WARNING: failures ${FAILURES.join(', ')}`);
  console.error(`[run] run folder: ${path.relative(DIR, RUN_DIR)}  (tree.json, state.json, level0..${level}.json)`);
  const dump = (n, ind) => {
    const t = NL.slice(n.pieces[0].start, n.pieces[0].start + 42).replace(/\s+/g, ' ');
    const v = n.verdict !== undefined ? ` ${n.verdict === 'ok' ? '✓' : n.verdict === 'notok' ? '✗' : '?'}` : '';
    console.error(`  ${ind}${n.id} ${concreteOf(n.label)}${v} | ${t}`);
    (n.children || []).forEach((c) => dump(c, ind + '  '));
  };
  dump(PAPER, '');
}
main();
