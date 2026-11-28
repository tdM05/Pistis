#!/usr/bin/env python3
# =============================================================================
# view_transcript.py -- READ-ONLY viewer for one NAIVE-baseline LLM transcript.
# =============================================================================
# Shows the EXACT prompt we sent and the EXACT reply, in a colored, scrollable
# pager — same look as the ablation-study transcript viewer. It never launches
# `claude`, never resumes, never spends budget. These transcripts hold the
# verbatim prompt + the model's FINAL reply (no hidden chain-of-thought — the
# headless CLI returns only the final answer).
#
# USAGE:
#   python3 view_transcript.py <path-to-transcript.json>  [expand flags] [--plain]
# The path is whatever the UI right-click shows (relative to the llm_baseline dir,
# or absolute). DEFAULT = a colored full-screen pager (less) that STARTS AT THE TOP:
#   scroll with mouse-wheel / ↑↓ / PgUp-PgDn / Space,  /=search,  g=top G=end,  q=quit.
#   To COPY text here, hold SHIFT and drag-select (the pager owns the plain mouse for
#   wheel-scroll). Or use --plain:
#   --plain  → print straight to the terminal (no pager) so plain drag-select + copy.
# The big prompt blocks are COLLAPSED by default (whole PDF text, LaTeX source, the
# region/claim box, and the Lean). Expand them with:
#   --pdf   whole ctrl+c PDF text      --tex / --latex   LaTeX source
#   --region  the region/claim box     --lean   the Lean      --full  everything
# =============================================================================
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

# ---- ANSI palette (same scheme as the ablation-study viewer) ----------------
C = {
    "reset": "\033[0m", "dim": "\033[2m", "bold": "\033[1m",
    "user": "\033[1;36m",       # cyan  — the prompt (what the LLM was asked)
    "assistant": "\033[1;32m",  # green — the reply
    "meta": "\033[2;37m",       # dim grey
    "tool": "\033[1;33m",       # yellow
    "hdr": "\033[1;44;97m",     # blue banner
    "sep": "\033[2;34m",
}


def col(key, s):
    return f"{C[key]}{s}{C['reset']}"


def resolve(p):
    if os.path.isabs(p) and os.path.exists(p):
        return p
    for base in (os.getcwd(), HERE):
        cand = os.path.join(base, p)
        if os.path.exists(cand):
            return cand
    return p


# big data blocks in the prompts, keyed by section → the flag that expands them.
SECTION_FLAG = {"pdf": "--pdf", "tex": "--tex", "lean": "--lean", "region": "--region", "other": "--full"}


def _section(line):
    """Start of a big data block. New prompts use `===== HEADER =====`; old ones used a
    standalone `TEXT:` / `LEAN:`. Returns (kind, header_text) or None.
    kinds: pdf (whole ctrl+c text / a REGION/CLAIM), tex (LaTeX source), lean, region."""
    t = line.strip()
    m = re.match(r"^={3,}\s*(.*?)\s*={3,}$", t)
    if m:
        h = m.group(1).upper()
        # check REGION/CLAIM before PDF — their headers mention "PDF text" parenthetically
        if "LEAN" in h:
            return ("lean", t)
        if "LATEX" in h or "SOURCE" in h:
            return ("tex", t)
        if "REGION" in h or "CLAIM" in h:
            return ("region", t)
        if "PDF" in h:
            return ("pdf", t)
        return ("other", t)
    if t == "TEXT:":
        return ("pdf", t)
    if t == "LEAN:":
        return ("lean", t)
    return None


def _is_tail(line):
    """A line that ENDS a data block: the trailing instructions after it (never present
    inside the PDF text / LaTeX / Lean)."""
    t = line.strip()
    return (t.startswith("Reply ONLY") or t.startswith("`") or t.startswith("A SPAN is")
            or t.startswith("For each part"))


def fold_prompt(prompt, show):
    """Render the prompt, COLLAPSING each big data block to a one-line placeholder unless
    its flag is in `show` (a dict kind->bool). A block runs from its header to the next
    header or the trailing instructions. Everything else (the instructions) stays visible."""
    out = []
    i = 0
    lines = prompt.split("\n")
    n = len(lines)
    while i < n:
        sec = _section(lines[i])
        if sec:
            kind, hdr = sec
            j = i + 1
            while j < n and not _section(lines[j]) and not _is_tail(lines[j]):
                j += 1
            body = lines[i + 1:j]
            out.append(col("tool", "  " + hdr))
            if not show.get(kind, False):
                nchars = sum(len(b) for b in body)
                flag = SECTION_FLAG.get(kind, "--full")
                out.append(col("meta", f"    ⟨ collapsed · {len(body)} lines, {nchars} chars · expand with {flag} (or --full) ⟩"))
            else:
                out += [col("user", "  " + b) for b in body]
            i = j
            continue
        out.append(col("user", "  " + lines[i]))
        i += 1
    return out


def render(d, path, show):
    sep = col("sep", "─" * 78)
    lines = [
        col("hdr", " READ-ONLY TRANSCRIPT — verbatim prompt + reply · nothing is running/spent "),
        col("meta", f" file:  {path}"),
        col("meta", f" tag:   {d.get('tag','?')}      model: {d.get('model','?')}"),
        col("meta", f" when:  {d.get('when','?')}   ({d.get('ms','?')} ms)"),
    ]
    # mode line: headless (no tools) vs agentic (harness w/ tools). For agentic runs
    # show how much the harness did (turns) + cost, when the transcript recorded them.
    mode = d.get("mode")
    if mode:
        extra = ""
        if mode == "agentic":
            bits = []
            if d.get("leanBuild"):
                bits.append("lean-build")
            if d.get("num_turns") is not None:
                bits.append(f"{d.get('num_turns')} turns")
            if d.get("total_cost_usd") is not None:
                bits.append(f"${d.get('total_cost_usd')}")
            if bits:
                extra = "  (" + ", ".join(bits) + ")"
        lines.append(col("meta", f" mode:  {mode}{extra}"))
    if not all(show.values()):
        lines.append(col("meta", " big blocks folded — expand: --pdf (ctrl+c text) · --tex (LaTeX) · --region (box) · --lean · --full"))
    lines += [sep, "",
              col("user", "❯ PROMPT") + col("meta", "  — verbatim, exactly what the LLM was asked")]
    lines += fold_prompt(d.get("prompt", "") or "(none)", show)
    # AGENTIC STEPS: the actual tool-by-tool trace (stream-json). Shown by default — this
    # is the evidence the agent explored (each tool_use + its result + any interim text).
    steps = d.get("steps") or []
    if steps:
        ntool = sum(1 for s in steps if s.get("kind") == "tool")
        lines += ["", col("tool", f"⚙ AGENTIC STEPS  — {ntool} tool call(s)" + (f", {d.get('num_turns')} turns" if d.get("num_turns") is not None else ""))]
        for s in steps:
            k = s.get("kind")
            if k == "tool":
                lines.append(col("tool", f"  → {s.get('name', '?')}  ") + col("meta", s.get("input", "")))
            elif k == "result":
                lines.append(col("meta", f"     ↳ {s.get('text', '')}"))
            elif k == "text":
                lines.append(col("assistant", f"  💬 {s.get('text', '')}"))
    lines += ["", col("assistant", "● REPLY") + col("meta", "  — verbatim, the model's final output")]
    for ln in (d.get("reply", "") or "(none)").split("\n"):
        lines.append(col("assistant", "  " + ln))
    lines += ["", sep]
    return "\n".join(lines) + "\n"


def page(text, mouse=False):
    if not sys.stdout.isatty():
        sys.stdout.write(text); return
    # Default: NO --mouse, so the terminal keeps the mouse and you can drag-select
    # + copy. --mouse trades that for wheel-scroll inside less.
    cmd = ["less", "-R"] + (["--mouse", "--wheel-lines=3"] if mouse else [])
    try:
        p = subprocess.Popen(cmd, stdin=subprocess.PIPE)
        p.communicate(text.encode("utf-8", errors="replace"))
    except (BrokenPipeError, KeyboardInterrupt):
        pass
    except FileNotFoundError:
        sys.stdout.write(text)
    finally:
        if sys.stdout.isatty() and mouse:
            sys.stdout.write("\033[?1000l\033[?1002l\033[?1003l\033[?1006l\033[?1015l\033[?1l\033>")
            sys.stdout.flush()


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if not args:
        print(__doc__); return 1
    path = resolve(args[0])
    try:
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
    except FileNotFoundError:
        print(f"not found: {args[0]}"); return 1
    full = "--full" in sys.argv
    show = {
        "pdf": full or "--pdf" in sys.argv or "--nl" in sys.argv,   # --nl kept as alias
        "tex": full or "--tex" in sys.argv or "--latex" in sys.argv,
        "region": full or "--region" in sys.argv,
        "lean": full or "--lean" in sys.argv,
        "other": full,
    }
    text = render(d, path, show)
    # Default: colored full-screen pager starting at the top. --plain dumps to the
    # terminal (for easy plain drag-select + copy).
    if "--plain" in sys.argv or not sys.stdout.isatty():
        sys.stdout.write(text)
    else:
        page(text, mouse=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
