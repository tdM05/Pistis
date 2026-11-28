The REGION below is a `{{PARENT_LABEL}}`. Split it into consecutive parts covering all of it. Label each part with one of: {{LABELS}}
Use `commentary` only if you are certain there is no other appropriate label and use `organizer-section` if you are unsure, and it is one of the available labels.

WHOLE PDF TEXT and PAPER LATEX SOURCE below are reference only (the PDF math is garbled — flattened scripts, split symbols like ≠ — so read it via PAPER LATEX SOURCE). You segment ONLY the REGION.

===== WHOLE PDF TEXT (reference) =====
{{FULL_NL}}

===== PAPER LATEX SOURCE (reference) =====
{{SOURCE}}

===== REGION — a slice of WHOLE PDF TEXT; this is what you segment =====
{{NL}}

For each part, give where it BEGINS as two strings copied **verbatim** from the REGION (same characters, spacing, symbols — do not normalize): `target` = the exact text at the part's start; `context` = a larger REGION substring containing `target` exactly once.

Reply ONLY with a JSON array: [{"label": "<one of the labels>", "target": "<verbatim start of the part>", "context": "<larger verbatim window containing target>"}]
