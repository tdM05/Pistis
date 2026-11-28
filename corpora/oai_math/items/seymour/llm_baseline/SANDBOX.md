# Agentic sandbox — status

## What `--mode agentic` does now
Runs `claude -p` (with tools) inside an unprivileged **proot** jail (`tools/proot`, ptrace-based — works here because OS user namespaces are disabled, so bwrap/Claude's own sandbox can't run). The jail exposes **only**:

- `/work` — resolved copies of `lean/*.lean` + `chars.txt` (writable scratch for the agent's own scripts).
- private `/tmp`, private empty `/dev/shm`.
- system dirs (`/usr`,`/bin`,`/lib*`,`/etc`,`/dev`,`/proc`) so bash/python/node run.
- the home dotfolders needed to run claude: `.local/bin`, `.local/share/claude`, `.config`, `.nvm` (both `/u` and `/h` mount aliases).
- a **fresh, memory-wiped `~/.claude`**: only `.credentials.json` + `settings.json` copied in (writable). No `history.jsonl`, no `projects/`, no `sessions/` — the agent cannot read prior conversations/memory.

**Hidden:** the repo, `pdf_direct_segment/` (the human ground truth / `tree.json`), every other item, the rest of home. Verified in a real jail: `cat …/tree.json`, `ls /u/…/code`, `find / -name tree.json`, `cat ~/.claude/history.jsonl` all fail; `/dev/shm` empty.

Headless mode is unchanged (no tools → nothing to jail).

## Lean build / Mathlib — `--lean-project <path>`
Pass a Lean project root that has a **built** Mathlib; it's bound into the jail at its own path, plus the toolchain (`~/.elan`) and lake cache (`~/.cache`), with `PATH` including `~/.elan/bin`. Verified in a real jail: `lean`/`lake`/`elan` resolve, `lake env lean --version` runs, Mathlib source is visible, repo still hidden.

Caveat: proot can't do read-only binds, so the agent runs as your uid and *could* write to the bound project — point `--lean-project` at a copy/snapshot if that matters.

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

Run agentic with:  `node run.js --mode agentic --lean-build --lean-project /u/taddmao/code/autoform/math/lean --level N`

Caveat: compiling under proot+NFS is slow (~70–90 s per module); Mathlib itself is
prebuilt so it isn't recompiled.

## Re-fetching `proot`
`tools/proot` is gitignored (arch-specific static binary). To restore it on a fresh x86_64 checkout:
```
curl -fsSL -o tools/proot https://github.com/proot-me/proot/releases/download/v5.3.0/proot-v5.3.0-x86_64-static && chmod +x tools/proot
```
(Or point `--proot <path>` / `PROOT=` at any `proot` binary.)

## Flags
`--mode headless|agentic` · `--lean-build` (grant Bash + toolchain) · `--lean-project <path>` (bind a built Lean project) · `--proot <path>` / `PROOT=` (default `tools/proot`) · `--retries N`.
