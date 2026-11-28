Is this {{LABEL}} from a math paper faithfully formalized in the LEAN below?

Blocks below: WHOLE PDF TEXT and PAPER LATEX SOURCE are reference only (the PDF math is garbled — flattened scripts, split symbols — so read it via PAPER LATEX SOURCE). CLAIM is what you judge. LEAN is what you check it against.

===== WHOLE PDF TEXT (reference) =====
{{FULL_NL}}

===== PAPER LATEX SOURCE (reference) =====
{{SOURCE}}

===== CLAIM — a slice of WHOLE PDF TEXT; this is what you judge =====
{{NL}}

===== LEAN =====
{{LEAN}}

A span is {"file","target","context"}: `file` = a Lean file's name (as listed in LEAN), `target` = a verbatim substring of that file, `context` = a larger verbatim substring of it containing `target` exactly once.

`lean_spans`: where the CLAIM maps in LEAN. Map the COMPLETE Lean unit, never a fragment: for a theorem/lemma/definition, span the ENTIRE declaration from its `theorem`/`lemma`/`def` keyword through the end of its body — including the whole `:= by …` proof and all its lines — not just the statement, a sub-expression, one conjunct, or the bare name. If the mapping is spread over non-adjacent places or several files, give one span per piece (the list may be disjoint). If unfaithful, map where it IS (wrong) or where it SHOULD be. Give at least one; use `[]` only if the CLAIM is an organizer-section.
`reason`: one entry per distinct error, each a one-sentence `text` plus a span (the offending LEAN, or where the missing thing should be); [] if faithful.

Reply ONLY with JSON: {"lean_spans": [{"file","target","context"}, ...], "verdict": "faithful"|"unfaithful", "reason": [{"text","file","target","context"}, ...]}
