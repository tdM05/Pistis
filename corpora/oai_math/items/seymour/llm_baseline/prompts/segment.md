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

Each part is a list of `pieces`. Normally a part has ONE piece. When a single logical unit is split across non-adjacent spans of the REGION — e.g. a theorem whose proof is printed later, after intervening lemmas — give it MULTIPLE pieces (one per contiguous span) so the whole unit stays ONE part. Every piece marks where that piece BEGINS; the pieces of all parts, in reading order, must tile the entire REGION.

For each piece give where it BEGINS as two strings copied **verbatim** from the REGION (same characters, spacing, symbols — do not normalize): `target` = the exact text at the piece's start; `context` = a larger REGION substring containing `target` exactly once.

Reply ONLY with a JSON array: [{"label": "<one of the labels>", "pieces": [{"target": "<verbatim start of the piece>", "context": "<larger verbatim window containing target>"}]}]
