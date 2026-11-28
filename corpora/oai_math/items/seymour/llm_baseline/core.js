// ─────────────────────────────────────────────────────────────────────────────
// core.js — pure label/validation logic, NO DOM. Shared by ui/app.js (browser,
// via <script type="module">) and tools/*.js (node, via a tiny loader). All rules
// come from schema.json; this file is only the algorithms over them.
//
// Usage: const C = makeCore(schema);  then C.boxIssues(box, {root, chars}), etc.
// Tree-walking helpers (walk/find/parentOf) take the root explicitly so there is
// no hidden global state.
// ─────────────────────────────────────────────────────────────────────────────

export function makeCore(schema) {
  const { ISA, HASA, ROOT_SLOTS, LABEL_SHORT, DERIVED_SYM, CONDITIONS, COUNTED_SLOT } = schema;
  const SYM_KINDS = schema.SYM_KINDS || {};
  const COMMENTARY_ANYWHERE = schema.COMMENTARY_ANYWHERE !== false;

  // ── tree helpers (root passed in) ──
  const walk = (n, fn, d = 0) => { fn(n, d); (n.children || []).forEach((c) => walk(c, fn, d + 1)); };
  const find = (root, id) => { let f = null; walk(root, (n) => { if (n.id === id) f = n; }); return f; };
  const parentOf = (root, id) => { let p = null; walk(root, (n) => { if ((n.children || []).some((c) => c.id === id)) p = n; }); return p; };
  const pieces = (b) => b.pieces || [];
  const regionLen = (b) => pieces(b).reduce((t, p) => t + (p.end - p.start), 0);

  // ── label classification ──
  const isAbstract = (l) => l in ISA;
  const isComposite = (l) => l in HASA;
  const isLeafLabel = (l) => !isAbstract(l) && !isComposite(l);          // has-a base
  const labelConcrete = (path) => (path && path.length ? path[path.length - 1] : null);

  const ISA_PARENT = {}; for (const k in ISA) for (const c of ISA[k]) ISA_PARENT[c] = k;
  const canonPath = (label) => { const p = [label]; let x = label; while (ISA_PARENT[x]) { x = ISA_PARENT[x]; p.unshift(x); } return p; };

  // is label l the slot, or an is-a subtype of it (descend)?
  const labelSubtypes = (l, slot) => { if (l === slot) return true; const k = ISA[l]; return k ? k.some((c) => labelSubtypes(c, slot)) : false; };
  // a child counts as `slot` if its CONCRETE label IS-A slot (slot on its ancestry)
  const childCountsAs = (child, slot) => { const c = labelConcrete(child.label); if (!c) return false; return canonPath(c).includes(slot) || labelSubtypes(c, slot); };

  // all full paths of CONCRETE labels reachable by refining `slot`
  const pathsUnder = (slot, prefix) => {
    let base = prefix && prefix.length ? prefix : [];
    if (!base.length) { const c = canonPath(slot); if (c[0] === 'symbol') base = c.slice(0, -1); }
    const p = [...base, slot];
    if (!isAbstract(slot)) return [p];
    return ISA[slot].flatMap((c) => pathsUnder(c, p));
  };
  // has-a slots of a box = union of HASA over every label in its is-a path, + commentary on composites
  const hasaSlotsOf = (box) => {
    const out = []; let composite = false;
    for (const l of (box.label || [])) { if (l in HASA) composite = true; (HASA[l] || []).forEach((s) => { if (!out.includes(s)) out.push(s); }); }
    if (composite && COMMENTARY_ANYWHERE && !out.includes('commentary')) out.push('commentary');
    return out;
  };
  // valid label-paths for a box given its PARENT box (null parent/root → ROOT_SLOTS)
  const allowedLabelPaths = (root, parentBox) => {
    const atTop = !parentBox || parentBox === root || parentBox.id === 'root';
    const slots = atTop ? ROOT_SLOTS : (parentBox.label ? hasaSlotsOf(parentBox) : null);
    if (!slots) return null;
    return slots.flatMap((s) => pathsUnder(s, []));
  };
  // human-readable guide to the labels allowed for a box's children: for each allowed
  // dotted path (the dots ARE its is-a classification), the sub-parts a box with that
  // label decomposes into one level deeper (its has-a). Tells the segmenter what each
  // label MEANS structurally — e.g. that a `theorem` has a statement AND a proof, so the
  // two should stay one (possibly disjoint) part even when textually apart.
  const labelGuide = (root, parentBox) => {
    const paths = allowedLabelPaths(root, parentBox);
    if (!paths || !paths.length) return '';
    const seen = new Set(); const lines = [];
    for (const p of paths) {
      const dotted = p.join('.'); if (seen.has(dotted)) continue; seen.add(dotted);
      const leaf = p[p.length - 1]; const has = HASA[leaf] || [];
      let rhs;
      if (leaf === 'commentary') rhs = 'prose; not formalized, not checked';
      else if (!has.length) rhs = 'atomic — no sub-parts';
      else { const rep = has.includes(leaf); rhs = (rep ? 'contains any number of: ' : 'has: ') + has.join(rep ? ' / ' : ', '); }
      lines.push(`  ${dotted} — ${rhs}`);
    }
    return lines.join('\n');
  };

  // ── display ──
  const lblShort = (l) => LABEL_SHORT[l] || l;
  const derivedSymbol = (root, box) => {
    const c = labelConcrete(box.label); const map = c && DERIVED_SYM[c]; if (!map) return null;
    const par = parentOf(root, box.id); const pc = par && par.label ? labelConcrete(par.label) : null; const sym = pc && map[pc];
    return sym ? { sym, reason: `${c} inside ${pc} ⇒ ${sym}` } : null;
  };
  const labelTag = (root, box) => {
    const path = box && box.label; if (!path || !path.length) return '';
    const a = lblShort(path[0]); if (path.length === 1) return a;
    const ds = box.id ? derivedSymbol(root, box) : null;
    return a + '.' + (ds ? ds.sym : lblShort(path[path.length - 1]));
  };

  // ── geometry (char intervals) ──
  const mergeIntervals = (ivs) => {
    const s = ivs.slice().sort((a, b) => a.start - b.start); const out = [];
    for (const iv of s) { const last = out[out.length - 1]; if (last && iv.start <= last.end) last.end = Math.max(last.end, iv.end); else out.push({ start: iv.start, end: iv.end }); }
    return out;
  };
  // coverage of a box by its children's pieces: {covered,total,gaps}
  const coverageOf = (box) => {
    const own = mergeIntervals(pieces(box)); const total = own.reduce((t, p) => t + (p.end - p.start), 0);
    const kid = mergeIntervals((box.children || []).flatMap((c) => pieces(c)));
    let covered = 0; const gaps = [];
    for (const p of own) {
      let cur = p.start;
      for (const k of kid) { if (k.end <= cur || k.start >= p.end) continue; const a = Math.max(k.start, cur), b = Math.min(k.end, p.end); if (a > cur) gaps.push({ start: cur, end: a }); covered += Math.max(0, b - a); cur = Math.max(cur, b); }
      if (cur < p.end) gaps.push({ start: cur, end: p.end });
    }
    return { covered, total, gaps };
  };

  // ── validation: issues for ONE box (not recursive) ──
  // `root` is optional; it is only needed to validate a definition-application box
  // (whose completeness lives on an outgoing kind:'def' link, not in its children).
  const boxIssues = (box, root) => {
    const out = [];
    // a ⊥ box is an auto, formal-side Lean-only piece (no NL span, no label by
    // design) — it is not subject to NL structural validation.
    if (box.bot) return out;
    if (!box.label || !box.label.length) { out.push('unlabelled'); return out; }
    const concrete = labelConcrete(box.label);
    // A FOLDED definition-application is complete iff it links to a def (kind:'def')
    // AND every one of that def's inputs is bound and every condition discharged.
    // (Needs root to see the link + the def; without root we can't judge it.)
    // Complete iff it links to a def (kind:'def') AND, for every one of that def's
    // inputs/conditions, it CONTAINS an evidence child pinned to that slot (child.slot):
    // input-evidence carries the coref `var` of the argument; condition-evidence just
    // marks the discharging fact (its own span). The def-app's OWN span must also be
    // covered by its children like any box (a bare "supported on T" with no child
    // covering it is flagged, same coverage rule as everything else).
    // def-app-SPECIFIC checks (need root for the link+def); these are ADDED to `out`,
    // then we FALL THROUGH to the normal checks below (child-allowed, coverage, …) so
    // nothing is bypassed. Without root we can only skip the link-dependent part.
    if (concrete === 'definition-application' && root) {
      // A def is applied by NAMING it: the def-app must CONTAIN a `name-evidence` child
      // that spans the NL word(s) calling the def and links (kind:'def') to the def's
      // `name` box. The applied def is resolved from THAT link — no name, no application.
      const ev = (kind) => (box.children || []).filter((c) => c.label && c.label[0] === kind);
      const slotOf = (e) => { const l = (root.links || []).find((x) => x.from === e.id && x.kind === 'def'); return l ? l.to : null; };
      const nameEv = ev('name-evidence');
      if (!nameEv.length) out.push('no name evidence — map the word(s) that name the definition');
      else {
        const nt = find(root, slotOf(nameEv[0]));
        if (!nt) out.push('name evidence not linked to a definition');
        else { const def = nt.label && nt.label[0] === 'name' ? parentOf(root, nt.id) : nt;
          if (!def) out.push('applied def is missing');
          else {
            const dslot = (k) => (def.children || []).find((c) => c.label && c.label[0] === k);
            const inpSlot = dslot('inputs'), condSlot = dslot('conditions');
            const defInputs = inpSlot ? (inpSlot.children || []).filter((k) => isVariable(k)) : [];
            const defConds = condSlot ? (condSlot.children || []).filter((c) => isFormulaish(c)) : [];
            const inpEv = ev('input-evidence'), condEv = ev('condition-evidence');
            defInputs.forEach((di, i) => { const e = inpEv.find((x) => slotOf(x) === di.id); const nm = di.var || ('#' + (i + 1));
              if (!e) out.push(`input ${nm}: no evidence box`);
              else if (e.var == null) out.push(`input ${nm}: evidence has no variable`); });
            defConds.forEach((dc, i) => { if (!condEv.find((x) => slotOf(x) === dc.id)) out.push(`condition #${i + 1}: no evidence box`); });
          } }
      }
    }
    if (isAbstract(concrete)) out.push('incomplete label (ends abstract)');
    for (const c of (CONDITIONS[concrete] || [])) {
      const n = (box.children || []).filter((ch) => childCountsAs(ch, c.slot)).length;
      if (n < c.min) out.push(`needs ${c.min === c.max ? c.min : c.min + '+'} ${c.slot} (has ${n})`);
      else if (c.max != null && n > c.max) out.push(`too many ${c.slot} (${n}, max ${c.max})`);
    }
    const slots = hasaSlotsOf(box);
    for (const ch of (box.children || [])) { const head = ch.label && ch.label[0]; if (head && !slots.some((s) => labelSubtypes(head, s))) out.push(`child “${head}” not allowed here`); }
    const cslot = COUNTED_SLOT[concrete];
    if (cslot) { const have = (box.children || []).filter((ch) => childCountsAs(ch, cslot)).length;
      if (box.count == null) out.push(`specify number of ${cslot}s (have ${have})`);
      else if (box.count !== have) out.push(`declared ${box.count} ${cslot}${box.count === 1 ? '' : 's'}, have ${have}`); }
    if (box.children && box.children.length && !isLeafLabel(concrete)) {
      const cov = coverageOf(box); if (cov.gaps.length) { const pct = cov.total ? Math.round(100 * cov.covered / cov.total) : 100; out.push(`children cover ${pct}% (${cov.gaps.length} gap${cov.gaps.length > 1 ? 's' : ''})`); }
    }
    // ARITY CONSISTENCY: a relation/function symbol is one symbol in the language, so
    // every occurrence must supply the SAME number of arguments. If this relation /
    // function-application uses an authored symbol that appears elsewhere with more
    // args, flag it (e.g. real_matrix(D,J,I) elsewhere but real_matrix(D′) here).
    if ((concrete === 'relation' || concrete === 'function-application') && root) {
      const symTag = concrete === 'relation' ? 'relation-symbol' : 'function-symbol';
      const argc = (b) => (b.children || []).filter((c) => { const cc = labelConcrete(c.label); return cc !== symTag && cc !== 'commentary'; }).length;
      const symC = (box.children || []).find((c) => labelConcrete(c.label) === symTag);
      const nm = symC && symC.sym != null && symC.sym !== '' ? symC.sym : null;
      if (nm) {
        const here = argc(box); let want = here;
        walk(root, (n) => { if (labelConcrete(n.label) !== concrete) return;
          const s = (n.children || []).find((c) => labelConcrete(c.label) === symTag);
          if (s && s.sym === nm) want = Math.max(want, argc(n)); });
        if (here !== want) out.push(`${concrete === 'relation' ? 'relation' : 'function'} ‘${nm}’ takes ${want} argument${want === 1 ? '' : 's'} elsewhere but has ${here} here`);
      }
    }
    return out;
  };
  const allIssues = (root) => { const out = []; walk(root, (n) => { if (n === root) return; const iss = boxIssues(n, root); if (iss.length) out.push({ id: n.id, box: n, issues: iss }); }); return out; };

  // ── variable naming / scope ──
  // A VARIABLE's identity is its name (v0, v1, …), matched within its SCOPE unit.
  // Scope unit = nearest enclosing definition / theorem; else the top-level box
  // under root. (Links are NOT used for variable coreference; same name = same var.)
  const SCOPE_LABELS = new Set(['definition', 'theorem']);
  const scopeOf = (root, box) => {
    let x = box, last = box;
    while (x && x !== root) { const c = labelConcrete(x.label); if (SCOPE_LABELS.has(c)) return x; last = x; x = parentOf(root, x.id); }
    // no def/theorem ancestor → the top-level box (direct child of root) it sits under
    return last;
  };
  // both a `variable` TERM (used occurrence) and a `variable-symbol` (the bound
  // symbol after ∀/∃) carry variable identity and share the var-name namespace,
  // so coreference across binder + uses works (∀x. P(x) → both x are the same name).
  // A variable is: a `variable` term, the `variable-symbol` after a binder, OR an
  // `input-evidence` — which IS a variable (the argument supplied to a def-application,
  // a real occurrence in this unit's scope) that additionally HAS a kind:'def' link to
  // the def input slot it fills. So it coreferences by `var` like any other variable.
  const isVariable = (box) => { const c = labelConcrete(box.label); return c === 'variable' || c === 'variable-symbol' || c === 'input-evidence'; };
  // every variable name currently used inside a scope (for freshness / coref view)
  const varsInScope = (root, scope) => { const names = {}; walk(scope, (n) => { if (isVariable(n) && n.var != null) names[n.var] = (names[n.var] || 0) + 1; }); return names; };
  // next fresh v{N} not used in the scope
  const freshVarName = (root, scope) => { const used = varsInScope(root, scope); let i = 0; while (used['v' + i]) i++; return 'v' + i; };

  // ── non-logical symbol identity (GLOBAL signature) ──
  // A relation/function/constant symbol has an AUTHORED identity (box.sym), like
  // a variable's name — but global across the whole document, not scoped. The
  // language's signature is the set of distinct sym values in use. Two symbol
  // boxes are the SAME symbol iff they carry the same sym string.
  // symKind(box): which signature bucket ('rel'|'fn'|'con') this box's symbol
  // falls in, or null if it carries no authored symbol.
  const symKind = (box) => { const c = labelConcrete(box && box.label); return (c && SYM_KINDS[c]) || null; };
  const isSymbolBox = (box) => symKind(box) != null;
  // the printed/authored name of a symbol box. Prefer the authored box.sym; else
  // fall back to the slugified span text via slugFn(box) (caller supplies it, as
  // core has no text source); implicit boxes with no authored name → '∅'.
  const symNameOf = (box, slugFn) => {
    if (box && box.sym != null && box.sym !== '') return box.sym;
    if (box && box.implicit) return '∅';
    return (slugFn && slugFn(box)) || '∅';
  };
  // the global signature in use: {rel:{name:arity}, fn, con}. Arity is read from
  // the symbol's structural parent (relation/function-application child count,
  // definiendum from its definition's inputs); constants are arity 0. When the
  // same name appears with differing arities we keep the max and note nothing —
  // that's a (separate) validation concern, not a naming one.
  const signatureInUse = (root, slugFn) => {
    const sig = { rel: {}, fn: {}, con: {} };
    const bump = (bucket, name, ar) => { if (name == null) return; sig[bucket][name] = Math.max(sig[bucket][name] || 0, ar || 0); };
    walk(root, (n) => { const k = symKind(n); if (!k) return; const nm = symNameOf(n, slugFn);
      let ar = 0; const par = parentOf(root, n.id); const pc = par && labelConcrete(par.label);
      if (k === 'rel' && pc === 'relation') ar = (par.children || []).filter((c) => labelConcrete(c.label) !== 'relation-symbol' && labelConcrete(c.label) !== 'commentary').length;
      else if (k === 'fn' && pc === 'function-application') ar = (par.children || []).filter((c) => labelConcrete(c.label) !== 'function-symbol' && labelConcrete(c.label) !== 'commentary').length;
      else if (labelConcrete(n.label) === 'name' && pc === 'definition') { const inp = (par.children || []).find((c) => c.label && c.label[0] === 'inputs'); ar = inp ? (inp.children || []).filter(isVariable).length : 0; }
      bump(k, nm, ar); });
    return sig;
  };
  // existing names of a given kind ('rel'|'fn'|'con') across the document — the
  // dropdown/datalist options for coreferencing a symbol (like var options).
  const symNamesOfKind = (root, kind, slugFn) => { const s = signatureInUse(root, slugFn); return Object.keys(s[kind] || {}).sort(); };
  // all boxes that CO-REFER with `box` (should flash together on click):
  //  variable → same var-name within the same scope (def/theorem)
  //  symbol   → same kind + same resolved name, document-wide
  //  else     → just itself
  // slugFn resolves a symbol's name when box.sym is unset (see symNameOf).
  const coreferentsOf = (root, box, slugFn) => {
    if (!box) return [];
    if (isVariable(box)) { if (box.var == null) return [box]; const sc = scopeOf(root, box); const out = []; walk(sc, (n) => { if (isVariable(n) && n.var === box.var) out.push(n); }); return out; }
    const k = symKind(box); if (k) { const nm = symNameOf(box, slugFn); const out = []; walk(root, (n) => { if (symKind(n) === k && symNameOf(n, slugFn) === nm) out.push(n); }); return out; }
    return [box];
  };

  // ── FOL rendering (Bilaniuk Def 5.2/5.3, extended with ∧∨∃↔ abbreviations) ──
  // Render a box to a FOL formula as a flat TOKEN LIST (not just a string), so
  // callers can render it richly (color by kind, subscripts) or flatten it to
  // text. `symText(box)` returns a symbol box's printed name (highlighted span
  // text, slugified) — supplied by the caller since core has no text source.
  // Collects the signature (relations/functions/constants with arities) and free
  // variables into `sig` as a side effect.
  //
  // Token = {t, s} where t ∈ var|rel|fn|con|logic|punct|sp and s is its text.
  //  var  — variable name (vᵢ)           rel  — relation symbol
  //  fn   — function symbol              con  — constant symbol
  //  logic— ∀ ∃ ¬ ∧ ∨ → ↔ =             punct— parens / commas
  //  sp   — a single space               .impl=true marks an implicit (∅) symbol.
  // Returns {str, tokens, sig}: str = tokens joined verbatim (back-compat).
  const INFIX = { conjunction: '∧', disjunction: '∨', implication: '→' };
  function toFOL(root, box, symText, sig) {
    // sig.rel/fn/con = the PRIMITIVE signature (irreducible dictionary). A
    // definiendum is NOT primitive — it's a defined, condition-guarded
    // abbreviation (eliminable, like δ-reduction), so it goes in sig.defined,
    // kept separate from the primitives.
    sig = sig || { rel: {}, fn: {}, con: {}, defined: {}, vars: new Set() };
    if (!sig.defined) sig.defined = {};
    // identity-bearing tokens carry `box` (the id of the box they came from) so
    // the UI can flash all co-referents on click, like the variable chip.
    const bid = (b) => (b && b.id) || null;
    const V = (s, b) => ({ t: 'var', s, box: bid(b) }); const REL = (s, impl, b) => ({ t: 'rel', s, impl, box: bid(b) });
    const FN = (s, impl, b) => ({ t: 'fn', s, impl, box: bid(b) }); const CON = (s, impl, b) => ({ t: 'con', s, impl, box: bid(b) });
    const L = (s) => ({ t: 'logic', s }); const P = (s) => ({ t: 'punct', s }); const SP = { t: 'sp', s: ' ' };
    const Q = (s) => ({ t: 'logic', s });
    // flatten token-arrays, inserting `sep` (a token array) between them
    const join = (arrs, sep) => { const o = []; arrs.forEach((a, i) => { if (i) o.push(...sep); o.push(...a); }); return o; };
    const rec = (b) => {
      const kids = (b.children || []).filter((c) => labelConcrete(c.label) !== 'commentary');
      const c = labelConcrete(b.label);
      // authored identity (box.sym) wins; else slug the span via symText; ∅ if implicit
      const symOf = (x) => symNameOf(x, symText);
      switch (c) {
        case 'variable': case 'variable-symbol': { const v = b.var || '?'; sig.vars.add(v); return [V(v, b)]; }
        case 'constant': { const s = symOf(b); sig.con[s] = 0; return [CON(s, b.implicit, b)]; }
        case 'external-citation': case 'implicit-external-reference': { const s = symOf(b); sig.con[s] = 0; return [CON(s, b.implicit, b)]; }
        case 'function-application': {
          const fsym = kids.find((k) => labelConcrete(k.label) === 'function-symbol');
          const terms = kids.filter((k) => k !== fsym);
          const f = fsym ? symOf(fsym) : '∅'; sig.fn[f] = terms.length;
          return [FN(f, fsym ? fsym.implicit : true, fsym), P('('), ...join(terms.map(rec), [P(','), SP]), P(')')];
        }
        case 'relation': {
          const rsym = kids.find((k) => labelConcrete(k.label) === 'relation-symbol');
          const terms = kids.filter((k) => k !== rsym);
          const r = rsym ? symOf(rsym) : '∅'; sig.rel[r] = terms.length;
          return [REL(r, rsym ? rsym.implicit : true, rsym), P('('), ...join(terms.map(rec), [P(','), SP]), P(')')];
        }
        // FOLDED application of a definition. The def it instantiates is the target of
        // its kind:'def' link; the arguments are its `input-evidence` children, each
        // pinned to a def input (child.slot) and carrying the argument's coref `var`.
        // Render defName(arg1,…) in the def's input order. Body NOT inlined.
        case 'definition-application': {
          const nameEv = (b.children || []).find((c) => c.label && c.label[0] === 'name-evidence');
          const nlink = nameEv && (root.links || []).find((l) => l.from === nameEv.id && l.kind === 'def');
          if (!nlink) return [REL('?undef', true, b)];
          const _t = find(root, nlink.to); const def = _t && _t.label && _t.label[0] === 'name' ? parentOf(root, _t.id) : _t;
          const nameBox = def && (def.children || []).find((c) => c.label && c.label[0] === 'name');
          const nm = nameBox ? symNameOf(nameBox, symText) : '?';
          const inpSlot = def && (def.children || []).find((c) => c.label && c.label[0] === 'inputs');
          const defInputs = inpSlot ? (inpSlot.children || []).filter((k) => isVariable(k)) : [];
          sig.defined[nm] = defInputs.length;
          const inpEv = (b.children || []).filter((c) => c.label && c.label[0] === 'input-evidence');
          const slotOf = (e) => { const l = (root.links || []).find((x) => x.from === e.id && x.kind === 'def'); return l ? l.to : null; };
          const argToks = defInputs.map((di) => { const e = inpEv.find((x) => slotOf(x) === di.id);
            if (e && e.var != null) { sig.vars.add(e.var); return [V(e.var, e)]; } return [P('∅')]; });
          return [REL(nm, nameBox ? nameBox.implicit : true, nameBox), P('('), ...join(argToks, [P(','), SP]), P(')')];
        }
        case 'equality': { const terms = kids.filter((k) => labelConcrete(k.label) !== 'equality-symbol'); return [...rec(terms[0]), SP, L('='), SP, ...rec(terms[1])]; }
        case 'negation': { const f = kids.find((k) => isFormulaish(k)); return [L('¬'), ...(f ? rec(f) : [P('?')])]; }
        case 'conjunction': case 'disjunction': case 'implication': {
          const fs = kids.filter((k) => isFormulaish(k)); return [P('('), ...join(fs.map(rec), [SP, L(INFIX[c]), SP]), P(')')];
        }
        case 'universal': case 'existential': {
          const q = c === 'universal' ? '∀' : '∃';
          const vb = kids.find((k) => isVariable(k)); const body = kids.find((k) => isFormulaish(k));
          const v = vb ? (vb.var || '?') : '?'; sig.vars.add(v);
          return [Q(q), V(v, vb), SP, ...(body ? rec(body) : [P('?')])];
        }
        case 'theorem': { const st = kids.find((k) => k.label && k.label[0] === 'statement'); return st ? rec(st) : [P('?')]; }
        case 'statement': {
          // ∀ inputs, (conditions) → conclusion. Same shape as a def body, but the RHS
          // is the conclusion directly — there is no name↔ biconditional.
          const head = (k) => k.label && k.label[0];
          const inputs = kids.find((k) => head(k) === 'inputs');
          const conds = kids.find((k) => head(k) === 'conditions');
          const conclB = kids.find((k) => head(k) === 'conclusion');
          const ivboxes = inputs ? (inputs.children || []).filter(isVariable) : [];
          ivboxes.forEach((v) => sig.vars.add(v.var));
          const concl = conclB ? rec(conclB) : [P('?')];
          const condArr = conds ? (conds.children || []).filter(isFormulaish).map(rec) : [];
          const core = condArr.length
            ? [P('('), ...join(condArr, [SP, L('∧'), SP]), P(')'), SP, L('→'), SP, ...concl]
            : concl;
          const pre = []; ivboxes.forEach((vb) => pre.push(Q('∀'), V(vb.var, vb)));
          return ivboxes.length ? [...pre, SP, ...core] : core;
        }
        case 'conclusion':
        case 'body': case 'formula': case 'atomic-formula': case 'compound-formula': case 'quantified': case 'connective': case 'atomic-term': case 'composite-term': case 'term': {
          // abstract wrapper: should have exactly one concrete child to render
          const only = kids[0]; return only ? rec(only) : [P('?')];
        }
        case 'definition': {
          const head = (k) => k.label && k.label[0];   // name/inputs/conditions/body are top-label slots
          const name = kids.find((k) => head(k) === 'name');
          const inputs = kids.find((k) => head(k) === 'inputs');
          const conds = kids.find((k) => head(k) === 'conditions');
          const bodyB = kids.find((k) => head(k) === 'body');
          const nm = name ? symOf(name) : '∅';
          const ivboxes = inputs ? (inputs.children || []).filter(isVariable) : [];
          const ivars = ivboxes.map((v) => { sig.vars.add(v.var); return v.var; });
          sig.defined[nm] = ivars.length;   // defined abbreviation — NOT a primitive relation
          const lhs = [REL(nm, name ? name.implicit : true, name), P('('), ...join(ivboxes.map((v) => [V(v.var, v)]), [P(','), SP]), P(')')];
          const rhs = bodyB ? rec(bodyB) : [P('?')];
          const condArr = conds ? (conds.children || []).filter(isFormulaish).map(rec) : [];
          const bicond = [...lhs, SP, L('↔'), SP, ...rhs];
          const body2 = condArr.length
            ? [P('('), ...join(condArr, [SP, L('∧'), SP]), P(')'), SP, L('→'), SP, P('('), ...bicond, P(')')]
            : bicond;
          const pre = []; ivboxes.forEach((vb) => pre.push(Q('∀'), V(vb.var, vb)));
          return ivboxes.length ? [...pre, SP, ...body2] : body2;
        }
        default: { const only = kids[0]; return only ? rec(only) : [CON(symOf(b) || '?', b.implicit, b)]; }
      }
    };
    const tokens = rec(box);
    const str = tokens.map((t) => t.s).join('');
    return { str, tokens, sig };
  }
  const isFormulaish = (b) => { const c = labelConcrete(b.label); return c && (c === 'formula' || canonPath(c).includes('formula') || c === 'body'); };
  // can this box be rendered as a FOL formula at all? (vs commentary / a bare
  // symbol / an organizer — those have their own view in folView)
  const isFolable = (b) => { const c = labelConcrete(b && b.label); return !!c && (c === 'definition' || c === 'theorem' || c === 'statement' || isFormulaish(b) || canonPath(c).includes('term') || canonPath(c).includes('formula')); };
  // does `box` or any descendant have a structural issue? (a half-labelled
  // subtree can't render a meaningful formula — folView suppresses it)
  const subtreeHasIssue = (box) => { let bad = false; walk(box, (n) => { if (boxIssues(n).length) bad = true; }); return bad; };

  // ── FOL VIEW: box-kind dispatch, shared by UI + CLI ──
  // Returns a view descriptor describing how to present `box` in the FOL tab.
  // Every part is {label, items:[{tokens,id?}]}: a single formula/term is one
  // part with one item; a LIST slot (conditions, inputs, …) is one part whose
  // items are its members — NOT fused with ∧. Kinds:
  //   {kind:'none',  reason}                           commentary / nothing
  //   {kind:'error', issues:[{id,tag,msgs}]}            subtree has issues → suppress
  //   {kind:'formula', tokens, sig}                     a single formula/term
  //   {kind:'list',  title, items:[{tokens,id}], sig}   a slot's members, listed
  //   {kind:'parts', title, parts:[{label,items}], sig} a definition, broken out
  //   {kind:'group', title, parts:[{label,id,view}]}    an organizer's members
  // `symText(box)` supplies printed symbol names (see toFOL).
  function folView(root, box, symText) {
    const c = labelConcrete(box && box.label);
    if (!box || !box.label || !box.label.length) return { kind: 'none', reason: 'unlabelled — no FOL' };
    if (c === 'commentary') return { kind: 'none', reason: 'commentary — no formula' };
    const kidsOf = (b) => (b.children || []).filter((k) => labelConcrete(k.label) !== 'commentary');
    // organizer: list each member's own FOL view (recurse one level)
    if (c === 'organizer-section') {
      const parts = kidsOf(box).map((k) => ({ label: k.label ? labelTag(root, k) : k.id, id: k.id, view: folView(root, k, symText) }));
      return { kind: 'group', title: 'organizer — ' + parts.length + ' member(s)', parts };
    }
    // suppress on errors anywhere in the subtree we'd render
    const issues = [];
    walk(box, (n) => { const m = boxIssues(n, root); if (m.length) issues.push({ id: n.id, tag: n.label ? labelTag(root, n) : 'unlabelled', msgs: m }); });
    if (issues.length) return { kind: 'error', issues };
    const sig = { rel: {}, fn: {}, con: {}, defined: {}, vars: new Set() };
    // definition: show each slot broken out (conditions kept as a LIST). No
    // synthesized "whole" biconditional — the parts ARE the content.
    if (c === 'definition') {
      const head = (k) => k.label && k.label[0];
      const kids = kidsOf(box);
      const name = kids.find((k) => head(k) === 'name');
      const inputs = kids.find((k) => head(k) === 'inputs');
      const conds = kids.find((k) => head(k) === 'conditions');
      const bodyB = kids.find((k) => head(k) === 'body');
      const parts = [];
      const nm = name ? symNameOf(name, symText) : '∅';
      const ivs = inputs ? kidsOf(inputs).filter(isVariable) : [];
      ivs.forEach((v) => sig.vars.add(v.var));
      sig.defined[nm] = ivs.length;   // defined abbreviation — NOT a primitive relation
      parts.push({ label: 'name', items: [{ tokens: [{ t: 'rel', s: nm, impl: name ? name.implicit : true, box: name && name.id }], id: name && name.id }] });
      if (inputs) parts.push({ label: 'inputs', inline: true, items: ivs.length ? ivs.map((v) => ({ tokens: [{ t: 'var', s: v.var || '?', box: v.id }], id: v.id })) : [{ tokens: [{ t: 'punct', s: '— none' }] }] });
      if (conds) { const cfs = kidsOf(conds); parts.push({ label: 'conditions', items: cfs.length ? cfs.map((f) => ({ tokens: toFOL(root, f, symText, sig).tokens, id: f.id })) : [{ tokens: [{ t: 'punct', s: '— none' }] }] }); }
      if (bodyB) parts.push({ label: 'body', items: [{ tokens: toFOL(root, bodyB, symText, sig).tokens, id: bodyB.id }] });
      return { kind: 'parts', title: 'definition', parts, sig };
    }
    // theorem: render its statement broken out (same parts view as a def).
    if (c === 'theorem') {
      const st = kidsOf(box).find((k) => (k.label && k.label[0]) === 'statement');
      if (st) { const v = folView(root, st, symText); return v.kind === 'parts' ? { ...v, title: 'theorem' } : v; }
    }
    // statement: name / inputs / conditions / conclusion broken out (like a def, but
    // the last slot is the conclusion — a claim — rather than a definiens body).
    if (c === 'statement') {
      const head = (k) => k.label && k.label[0];
      const kids = kidsOf(box);
      const name = kids.find((k) => head(k) === 'name');
      const inputs = kids.find((k) => head(k) === 'inputs');
      const conds = kids.find((k) => head(k) === 'conditions');
      const conclB = kids.find((k) => head(k) === 'conclusion');
      const parts = [];
      const ivs = inputs ? kidsOf(inputs).filter(isVariable) : [];
      ivs.forEach((v) => sig.vars.add(v.var));
      if (name) parts.push({ label: 'name', items: [{ tokens: [{ t: 'rel', s: symNameOf(name, symText), impl: name.implicit, box: name.id }], id: name.id }] });
      if (inputs) parts.push({ label: 'inputs', inline: true, items: ivs.length ? ivs.map((v) => ({ tokens: [{ t: 'var', s: v.var || '?', box: v.id }], id: v.id })) : [{ tokens: [{ t: 'punct', s: '— none' }] }] });
      if (conds) { const cfs = kidsOf(conds); parts.push({ label: 'conditions', items: cfs.length ? cfs.map((f) => ({ tokens: toFOL(root, f, symText, sig).tokens, id: f.id })) : [{ tokens: [{ t: 'punct', s: '— none' }] }] }); }
      if (conclB) parts.push({ label: 'conclusion', items: [{ tokens: toFOL(root, conclB, symText, sig).tokens, id: conclB.id }] });
      return { kind: 'parts', title: 'statement', parts, sig };
    }
    // a name slot clicked directly: just the definiendum symbol
    if (c === 'name') return { kind: 'formula', tokens: [{ t: 'rel', s: symNameOf(box, symText), impl: box.implicit, box: box.id }], sig };
    // a single formula / term / theorem
    if (isFolable(box)) { const r = toFOL(root, box, symText, sig); return { kind: 'formula', tokens: r.tokens, sig }; }
    // a composite slot clicked directly (conditions, inputs, proof, …): list its
    // renderable members — each shown on its own, NOT conjoined.
    const kids = kidsOf(box);
    const renderable = kids.filter((k) => { const cc = labelConcrete(k.label); return cc && (isFormulaish(k) || canonPath(cc).includes('term') || canonPath(cc).includes('formula') || isVariable(k)); });
    if (renderable.length) return { kind: 'list', title: c || 'items', items: renderable.map((k) => ({ tokens: toFOL(root, k, symText, sig).tokens, id: k.id })), sig };
    return { kind: 'none', reason: (c || 'this box') + ' — nothing to render' };
  }

  return {
    schema, ISA, HASA, ROOT_SLOTS, LABEL_SHORT, DERIVED_SYM, CONDITIONS, COUNTED_SLOT, ISA_PARENT,
    walk, find, parentOf, pieces, regionLen,
    isAbstract, isComposite, isLeafLabel, labelConcrete, canonPath,
    labelSubtypes, childCountsAs, pathsUnder, hasaSlotsOf, allowedLabelPaths, labelGuide,
    lblShort, derivedSymbol, labelTag,
    mergeIntervals, coverageOf, boxIssues, allIssues,
    scopeOf, isVariable, varsInScope, freshVarName, toFOL, folView, isFormulaish, isFolable, subtreeHasIssue,
    SYM_KINDS, symKind, isSymbolBox, symNameOf, signatureInUse, symNamesOfKind, coreferentsOf,
  };
}
