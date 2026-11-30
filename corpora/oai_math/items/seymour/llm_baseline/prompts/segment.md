The REGION below is a `{{PARENT_LABEL}}`. Split it into parts that together cover all of it. Label each part with one of: {{LABELS}}
`commentary` = narrative prose that asserts no formalizable mathematical claim (motivation, citations, section transitions); it is exempt from formalization and is not checked, so use it only when you are certain no other label fits.
`organizer-section` = a container of multiple sub-parts that will be split further at a deeper level; NEVER label a single sentence as `organizer-section`. Use it (when available) if you are unsure how to label a multi-sentence span.

Label structure — each label's `has-a` sub-parts (what a box with that label is decomposed into one level deeper; the dotted name is its `is-a` classification). Pick the label whose structure matches the part, and keep ALL of a unit's sub-parts in that one part — e.g. a `theorem` has both a statement and a proof, so if its proof is printed elsewhere (after intervening lemmas), give the theorem part a piece for each (see pieces below). Actively LOOK for every sub-part a label has; but a sub-part the paper genuinely omits (e.g. a theorem stated without proof) is simply absent — do not invent a piece for it.
{{LABEL_GUIDE}}

WHOLE PDF TEXT and PAPER LATEX SOURCE below are reference only (the PDF math is garbled — flattened scripts, split symbols like ≠ — so read it via PAPER LATEX SOURCE). You segment ONLY the REGION.

===== WHOLE PDF TEXT (reference) =====
{{FULL_NL}}

===== PAPER LATEX SOURCE (reference) =====
{{SOURCE}}

===== REGION — a slice of WHOLE PDF TEXT; this is what you segment =====
{{NL}}

Each part is a list of `pieces`. A piece is one contiguous, EXACT substring of the REGION — exactly the text of that part, nothing more and nothing less. Normally a part has ONE piece. When a part's text is not contiguous — e.g. a theorem whose proof is printed later, after intervening lemmas, or a definition's inputs `I, J` and `T` scattered through one sentence — give it MULTIPLE pieces (one per contiguous span) so the unit stays ONE part.

COVERAGE is your job: across all parts, the pieces must cover EVERY non-whitespace character of the REGION exactly once — no gaps, no overlaps. Small connecting words ("a", "where", "and", "then", punctuation) must go into the part they read with; they may not be left out. (Whitespace between pieces needs no covering.) Your output is checked and any gap, overlap or ambiguous location is sent back to you to fix.

Give each piece in ONE of two forms, all strings copied **verbatim** from the REGION (same characters, spacing, symbols — do not normalize):
- SHORT piece (up to about a sentence): `{"text": "<the whole piece, verbatim>", "context": "<the piece plus some surrounding words>"}`
- LONG piece: `{"start": "<its first few words, verbatim>", "start_context": "<those words plus surrounding words>", "end": "<its last few words, verbatim>", "end_context": "<those words plus surrounding words>"}` — the piece runs from the start of `start` through the end of `end`.

Each context must contain its text exactly once and must itself occur exactly once in the REGION — include enough surrounding words on BOTH sides to make that certain (a side may be empty only where the piece touches the start or end of the REGION).

Reply ONLY with a JSON array: [{"label": "<one of the labels>", "pieces": [<piece>, ...]}]
