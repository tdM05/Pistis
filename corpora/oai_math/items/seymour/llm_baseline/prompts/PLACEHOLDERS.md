# Prompt placeholders

`{{...}}` tokens in `segment.md` / `judge.md`, substituted by `run.js` before each LLM call.

| Placeholder | Used in | Substituted with | Source in `run.js` |
|---|---|---|---|
| `{{LABEL}}` | judge | the box's concrete label being judged (e.g. `theorem`, `organizer-section`, `commentary`) | `concreteOf(b.label)` |
| `{{NL}}` | segment, judge | **segment:** the REGION to split = `NL.slice(lo, hi)`. **judge:** the CLAIM = the box's own text = `NL.slice(start, end)` | a slice of `chars.txt` |
| `{{FULL_NL}}` | segment, judge | the **whole** paper's PDF-extracted text (the PDF text layer), verbatim | `NL` (entire `chars.txt`) |
| `{{SOURCE}}` | segment, judge | the paper's **LaTeX source**, all `.tex` concatenated (`main.tex` first for macros/preamble), each prefixed `% ===== <file> =====` | `texSource` (from `<item>/segtree/src/*.tex`; override `--source-tex <dir>`); `(no LaTeX source available)` if absent |
| `{{LEAN}}` | judge | the **whole** Lean corpus, all `.lean` files concatenated, each prefixed `----- FILE: <file> -----` | `leanBlob` (from `lean/*.lean`) |
| `{{PARENT_LABEL}}` | segment | the concrete label of the REGION being split (so the model knows what it's inside; the root = `organizer-section`) | `concreteOf(parentBox.label)` |
| `{{LABELS}}` | segment | comma-joined list of the concrete label-paths the schema allows as children of this box | `allowedStr.join(', ')` from `C.allowedLabelPaths(...)` |

## Notes
- **Spans are always located in `{{NL}}` / `{{FULL_NL}}`** (the PDF-extracted text) — never in `{{SOURCE}}`. The PDF text is the exact character stream the tree's offsets index into; LaTeX→PDF has no exact char-span mapping, so `{{SOURCE}}` is **reference only** (to decode garbled PDF math).
- `{{FULL_NL}}` and `{{SOURCE}}` are reference (same every call); `{{NL}}` (+ `{{LABEL}}`/`{{LABELS}}`) is the per-call focus.
- Lean/LaTeX are multi-file, so every chunk carries a `FILE:` / `=====` header; a located Lean span's `file` matches one of those headers.
