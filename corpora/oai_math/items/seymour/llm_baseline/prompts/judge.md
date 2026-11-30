Is this {{LABEL}} from a math paper faithfully formalized in the LEAN below?

Blocks below: WHOLE PDF TEXT and PAPER LATEX SOURCE are reference only (the PDF math is garbled — flattened scripts, split symbols — so read it via PAPER LATEX SOURCE). CLAIM is what you judge. LEAN is what you check it against.

===== WHOLE PDF TEXT (reference) =====
{{FULL_NL}}

===== PAPER LATEX SOURCE (reference) =====
{{SOURCE}}

===== CLAIM — a slice of WHOLE PDF TEXT; this is what you judge =====
{{NL}}

===== PARENT — the box this CLAIM was split from (context only; do NOT judge it) =====
{{PARENT}}

===== LEAN =====
{{LEAN}}

A span is {"file","target","context"}: `file` = a Lean file's name (as listed in LEAN), `target` = a verbatim substring of that file, `context` = a larger verbatim substring of it containing `target` exactly once.

`lean_spans`: where the CLAIM maps in LEAN — EXACTLY the Lean text that expresses what the CLAIM says, at the CLAIM's own grain. Not coarser: do not span a whole declaration when the CLAIM is only one input, one hypothesis, one formula, or one proof step. Not finer: do not span just a name or one conjunct when the CLAIM is a whole theorem. Examples: a whole theorem/lemma/definition → the ENTIRE declaration from its `theorem`/`lemma`/`def` keyword through the end of its body, including the whole `:= by …` proof; an `inputs` CLAIM → the binders and/or `variable` lines that introduce exactly those objects; a condition → that hypothesis binder; a conclusion → the goal expression; a name → the declared name; a proof step → the tactic line(s) that do that step. Use PARENT's Lean mapping as a hint of where to look — the CLAIM's span usually lies inside it, but map where the CLAIM actually is, even if that is elsewhere (e.g. a `variable` line above the declaration). If the mapping is spread over non-adjacent places or several files, give one span per piece (the list may be disjoint). If unfaithful, map where it IS (wrong) or where it SHOULD be. Give at least one; use `[]` only if the CLAIM is an organizer-section.
`reason`: one entry per distinct error, each a one-sentence `text` plus a span (the offending LEAN, or where the missing thing should be); [] if faithful.

Reply ONLY with JSON: {"lean_spans": [{"file","target","context"}, ...], "verdict": "faithful"|"unfaithful", "reason": [{"text","file","target","context"}, ...]}
