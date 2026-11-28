# Agentic sandbox — status

## What `--mode agentic` does now
Runs `claude -p` (with tools) inside an unprivileged **proot** jail (`tools/proot`, ptrace-based — works here because OS user namespaces are disabled, so bwrap/Claude's own sandbox can't run). The jail exposes **only**:

- `/work` — resolved copies of `lean/*.lean` + `chars.txt` + `paper_source.tex` (the paper's LaTeX, authoritative math) + `lean-toolchain`; writable scratch for the agent's own scripts.

## NL + the garbled-math problem
`chars.txt` is the PDF's extracted text layer (the exact character stream the spans index into) — math is lossy (`e_s e_j^⊤`→`eseTj`, `≠` split, lost spaces). Spans MUST stay on `chars.txt` (no exact-span mapping exists from LaTeX→PDF). So the judge prompt ALSO carries the paper's LaTeX as `PAPER SOURCE {{SOURCE}}` (from `<item>/segtree/src/*.tex`, `main.tex` first for macros; override `--source-tex <dir>`) — used ONLY to decode what garbled TEXT means; the judgement stays about `chars.txt`. Agentic mode also drops it as `/work/paper_source.tex` so the agent can open/grep it.
- private `/tmp`, private empty `/dev/shm`.
- system dirs (`/usr`,`/bin`,`/lib*`,`/etc`,`/dev`,`/proc`) so bash/python/node run.
- the home dotfolders needed to run claude: `.local/bin`, `.local/share/claude`, `.config`, `.nvm` (both `/u` and `/h` mount aliases).
- a **fresh, memory-wiped `~/.claude`**: only `.credentials.json` + `settings.json` copied in (writable). No `history.jsonl`, no `projects/`, no `sessions/` — the agent cannot read prior conversations/memory.

**Hidden:** the repo, `pdf_direct_segment/` (the human ground truth / `tree.json`), every other item, the rest of home. Verified in a real jail: `cat …/tree.json`, `ls /u/…/code`, `find / -name tree.json`, `cat ~/.claude/history.jsonl` all fail; `/dev/shm` empty.

Headless mode is unchanged (no tools → nothing to jail).

## Lean + Mathlib — MINIMAL env via `--lean-project <path> --lean-modules <subdir>`
The jail exposes only what the item needs, **not** the whole project:
- **Mathlib + Mathlib's own deps only** (read from Mathlib's manifest — `batteries aesop Qq Cli importGraph proofwidgets LeanSearchClient plausible`), **not** the project's other ~30 packages (`carleson`, `iut`, `gromov`, `SphereEversion`, …).
- the item's **own module oleans only** (`--lean-modules` subdir, e.g. `OAI/Combinatorics/SecondNeighborhood`) — exposed alone under a private `LEAN_PATH` root; the project's other modules, `Main.lean`, docs are **not** mounted.
- `~/.elan` (toolchain) + the project's `lean-toolchain` pinned in `/work` (so the agent's `lean` matches the prebuilt oleans).

Imports resolve via `LEAN_PATH`, so the agent uses **`lean`** directly — no `lake` configure, so no rebuild and nothing else is pulled in. Verified in a real jail: a probe importing `OAI.Combinatorics.SecondNeighborhood.Basic` + `Mathlib.Data.Real.Basic` elaborates (`#check (1:ℝ)` → `1 : ℝ`); `carleson`/`iut`/`gromov`/`SphereEversion`/`OAI.lean` all absent; Mathlib source readable; repo hidden.

(Note: `Mathlib.Basic.Real.Basic` in the seymour files is **not** a hallucinated import — this Mathlib renamed `Data.Real.Basic → Basic.Real.Basic`; Lean prints a deprecation hint confirming it. The files build.)

Caveat: proot can't do read-only binds, so the agent runs as your uid and *could* write to the bound Mathlib/oleans — they're your built artifacts; point at a copy if that matters. `~/.config` / `~/.cache` are still whole-dir binds (needed to run claude/lean; narrowable once a real run confirms exactly what's used).

## Seymour IS buildable — use `--lean-project /u/taddmao/code/autoform/math/lean`
The seymour `lean/` files are byte-identical copies of the **`math/lean`** project's
`OAI/Combinatorics/SecondNeighborhood/*.lean` modules (toolchain `v4.34.1`, standard
Mathlib rev `d13f23b`). `Mathlib.Basic.Real.Basic` is **not** hallucinated — it exists at
that Mathlib revision. Mathlib is now built in `math/lean/.lake` (8548 oleans, fetched via
`lake exe cache get`; persisted, so future runs reuse it).

**Verified (no model call):** inside the proot jail with `math/lean` bound as the
lean-project, `lake build OAI.Combinatorics.SecondNeighborhood.AugmentedGraph` →
`Build completed successfully (750 jobs)`, exit 0; Mathlib source is readable; and
`cat …/pdf_direct_segment/tree.json` → "No such file" (ground truth hidden). So the agent
can genuinely build the seymour modules and inspect Mathlib, fully isolated.

Run agentic with:
```
node run.js --mode agentic --lean-build \
  --lean-project /u/taddmao/code/autoform/math/lean \
  --lean-modules OAI/Combinatorics/SecondNeighborhood \
  --level N
```

Caveat: compiling under proot+NFS is slow (~70–90 s per module); Mathlib itself is
prebuilt so it isn't recompiled.

## Re-fetching `proot`
`tools/proot` is gitignored (arch-specific static binary). To restore it on a fresh x86_64 checkout:
```
curl -fsSL -o tools/proot https://github.com/proot-me/proot/releases/download/v5.3.0/proot-v5.3.0-x86_64-static && chmod +x tools/proot
```
(Or point `--proot <path>` / `PROOT=` at any `proot` binary.)

## Flags
`--mode headless|agentic` · `--lean-build` (grant Bash + toolchain) · `--lean-project <path>` (project whose built Mathlib + deps to expose, minimally) · `--lean-modules <subdir>` (the item's module subtree to expose alone) · `--proot <path>` / `PROOT=` (default `tools/proot`) · `--retries N`.

Future (per-item generalization, not built yet): a per-item config supplies `{lean-project, lean-modules}` so this same minimal-env machinery handles every item uniformly.
