// ES module. Shared label logic + schema loaded from ../core.js and ../schema.json
// (the single source of truth, also used by tools/inspect.js).
import { makeCore } from '../core.js';
const SCHEMA = await fetch('../schema.json').then((r) => r.json());
// ───────────────────────────────────────────────────────────────────────────
// PDF-direct segmentation. The PDF is the source.
//
// GLOBAL CHARACTER SEQUENCE: after rendering, we walk every page's text layer
// in reading order and concatenate the glyphs into one string CHARS. CHARMETA[i]
// records, for character i, which page + a function to get its rect, so a span
// of character indices can be drawn as highlight rectangles. A box piece is just
// {start,end} into CHARS. This index is deterministic → exact.
// ───────────────────────────────────────────────────────────────────────────

let CHARS = '';            // the whole paper as one character sequence
let CHARMETA = [];         // CHARMETA[i] = {page, x, y, w, h} glyph rect (PDF.js viewport px)
let pageEls = {};          // page -> {wrap, hl}
let PDF_SCALE = 1.4;

// data: box = {id, pieces:[{start,end}], children}
// ROOT also carries ROOT.links = [{from, to}] — directed arrows between any two
// nodes (by id), drawn on the PDF from the source region to the target region.
let ROOT = { id: 'root', pieces: [], children: [] };
let levelId = 'root';      // CURRENT NODE — new boxes are added as ITS children.
                           // The tree structure is AUTHORED via this, not guessed
                           // from character containment.
let selId = null;          // blue selection = extend/remove target
let curSel = null;         // {start,end} current char-index selection
let linkFrom = null;       // when non-null we are in LINK MODE: node clicks
                           // STAGE a pending target (linkTo) rather than commit.
let linkTo = null;         // pending target id (staged, not yet confirmed). Lets
                           // you scroll/search for the right node; confirm commits.
// ── Lean mapping ───────────────────────────────────────────────────────────
// Each NL box MAY carry box.lean describing how it maps to the Lean source:
//   {file, start, end}  — a char span [start,end) into that .lean file's text
//   {none:true}         — explicitly mapped to nothing
//   (absent)            — not yet mapped
// plus optional ok:true|false (the faithful / not-faithful judgement). The Lean
// side mirrors the NL tree: the mapping hangs off each box, saved with the tree.
let LEAN_FILES = [];       // list of 'lean/…/X.lean' paths (from /lean-files)
let LEAN_FILE = null;      // path of the file currently shown in the Lean pane
let LEAN_TEXT = '';        // raw text of LEAN_FILE (char offsets index into this)
const LEAN_CACHE = {};     // path -> text
let leanCurSel = null;     // {file,start,end} current selection inside Lean pane
let dirty = false;
let WIREFRAME = false;     // wireframe mode: draw highlights as own-color outlines, no fill
let JUNK_MODE = false;     // junk mode: n/e operate on all uncovered text under the level
let DRAG_ID = null;        // id of the tree row currently being dragged (reparent)
let RSPLIT = 0.5;          // right column vertical split: FOL sub-pane's fraction (0..1)
let FOL_PIN = null;        // if set, the FOL view shows THIS box id regardless of selection
let idCounter = 1;
const freshId = () => 'b' + (idCounter++);
const COLLAPSED = {};
const MOD_OPEN = {};   // box id -> modifier rows (pieces/links/lean) expanded?

// ── LABELS & VALIDATION — logic lives in ../core.js, rules in ../schema.json ──
// SCHEMA (ISA/HASA/CONDITIONS/COUNTED_SLOT/…) and the pure algorithms are shared
// with the headless tools (tools/inspect.js) via core.js — single source of truth,
// no drift. Below are thin wrappers that bind the current global ROOT so the rest
// of the UI keeps calling find(id)/boxIssues(box)/labelTag(box)/… unchanged.
const CORE = makeCore(SCHEMA);
const { ISA, HASA, ROOT_SLOTS, LABEL_SHORT, DERIVED_SYM, CONDITIONS, COUNTED_SLOT, ISA_PARENT,
        pieces, regionLen, isAbstract, isComposite, isLeafLabel, labelConcrete, canonPath,
        labelSubtypes, childCountsAs, pathsUnder, hasaSlotsOf, lblShort,
        mergeIntervals, coverageOf, boxIssues } = CORE;
// root-bound wrappers (core takes root explicitly; UI uses the global ROOT)
function walk(n,fn,d=0){ return CORE.walk(n,fn,d); }
function find(id){ return CORE.find(ROOT,id); }
function parentOf(id){ return CORE.parentOf(ROOT,id); }
function derivedSymbol(box){ return CORE.derivedSymbol(ROOT,box); }
function labelTag(box){ return CORE.labelTag(ROOT,box); }
function allowedLabelPaths(parentBox){ return CORE.allowedLabelPaths(ROOT,parentBox); }
function allIssues(){ return CORE.allIssues(ROOT); }
// whole-subtree: does this box or any descendant have an issue?
function subtreeHasIssue(box){ if(box!==ROOT && boxIssues(box,ROOT).length) return true;
  return (box.children||[]).some(subtreeHasIssue); }
// normalize an issue string to a GROUP key (so "needs 2 formula (has 1)" and
// "needs 2 formula (has 0)" group together). 'unlabelled' is forced to sort last.
function issueGroupKey(msg){
  if(msg==='unlabelled') return 'unlabelled';
  if(msg==='incomplete label (ends abstract)') return 'incomplete label';
  let m=msg.match(/^needs .*? (\S+) \(has/); if(m) return 'missing '+m[1];
  m=msg.match(/^too many (\S+)/); if(m) return 'too many '+m[1];
  m=msg.match(/^child .* not allowed/); if(m) return 'misplaced child';
  return msg; }
const ERR_GROUP_COLLAPSED={};
// render the Errors tab: issues grouped by type, each group a collapsible
// dropdown; 'unlabelled' group forced to the bottom (usually large / in-progress).
function renderErrors(){ const list=$('errList'); if(!list) return;
  const items=allIssues();                       // [{id,box,issues:[…]}]
  // expand into (box, single-issue) rows, bucket by group key
  const groups={};
  items.forEach(({id,box,issues})=>{ issues.forEach((msg)=>{ const k=issueGroupKey(msg);
    (groups[k]||(groups[k]=[])).push({id,box,msg}); }); });
  const keys=Object.keys(groups).sort((a,b)=>{
    if(a==='unlabelled') return 1; if(b==='unlabelled') return -1;   // unlabelled last
    return a.localeCompare(b); });
  list.innerHTML='';
  const tab=$('tabErrors'); if(tab) tab.textContent=items.length?('Errors ('+items.length+')'):'Errors';
  if(!keys.length){ const e=document.createElement('div'); e.className='errempty'; e.textContent='✓ no structural errors'; list.appendChild(e); return; }
  keys.forEach((k)=>{ const rows=groups[k]; const collapsed=!!ERR_GROUP_COLLAPSED[k];
    const gh=document.createElement('div'); gh.className='errgrouphead';
    gh.innerHTML=`<span class="tw">${collapsed?'▸':'▾'}</span><span class="gk">${k}</span><span class="gc">${rows.length}</span>`;
    gh.onclick=()=>{ ERR_GROUP_COLLAPSED[k]=!collapsed; renderErrors(); };
    list.appendChild(gh);
    if(collapsed) return;
    rows.forEach(({id,box,msg})=>{ const row=document.createElement('div'); row.className='errrow';
      const nm=document.createElement('span'); nm.className='errname'; nm.textContent=(box.label?labelTag(box):'(unlabelled)')+': '+label(box); row.appendChild(nm);
      const ms=document.createElement('span'); ms.className='errmsg'; ms.textContent=msg; row.appendChild(ms);
      row.onclick=()=>{ selectBox(id); const b=find(id); if(b&&pieces(b).length) scrollToChar(pieces(b)[0].start); };
      list.appendChild(row); }); });
}

const $ = (x) => document.getElementById(x);
// pretty subscript: 'v3' -> 'v₃' (digits only; for display, stored value stays 'v3')
const SUBS={'0':'₀','1':'₁','2':'₂','3':'₃','4':'₄','5':'₅','6':'₆','7':'₇','8':'₈','9':'₉'};
const sub=(s)=>String(s).replace(/\d/g,(d)=>SUBS[d]);
function boxHue(id){const n=parseInt(String(id).replace(/\D/g,''),10)||0;return Math.round((n*137.508)%360);}
function boxColor(id){return `hsl(${boxHue(id)} 72% 50%)`;}
function hueRGB(id){const h=boxHue(id)/360,s=.72,l=.5;const f=(n)=>{const k=(n+h*12)%12;return l-s*Math.min(l,1-l)*Math.max(-1,Math.min(k-3,9-k,1));};return [f(0),f(8),f(4)];}
function rgbToHex(c){return '#'+c.map((v)=>Math.round(255*Math.max(0,Math.min(1,v))).toString(16).padStart(2,'0')).join('');}
function boxHex(id){return rgbToHex(hueRGB(id));}
function blendHex(ids){const a=[0,0,0];ids.forEach((id)=>{const c=hueRGB(id);a[0]+=c[0];a[1]+=c[1];a[2]+=c[2];});return rgbToHex(a.map((v)=>v/ids.length));}

/* ───────────────── tree helpers ─────────────────
   walk/find/parentOf/pieces/regionLen now come from core.js (see wrappers above). */

/* ───────────────── link helpers ───────────────── */
function links(){ if(!ROOT.links) ROOT.links=[]; return ROOT.links; }
function addLink(from,to){ if(!from||!to||from===to) return false;
  if(links().some((l)=>l.from===from&&l.to===to)) return false;   // no dupes
  links().push({from,to}); markDirty(); return true; }
function removeLink(from,to){ ROOT.links=links().filter((l)=>!(l.from===from&&l.to===to)); markDirty(); }
function linksFrom(id){ return links().filter((l)=>l.from===id); }
function linksTo(id){ return links().filter((l)=>l.to===id); }
// enter/leave link mode (source already selected). target is STAGED then confirmed.
function startLink(){ const b=selId&&find(selId); if(!b){flash('select a source node first');return;} linkFrom=selId; linkTo=null; refreshAll(); flash('linking from “'+label(b)+'” → click a target, then confirm (Esc cancels)'); }
function cancelLink(){ if(linkFrom||linkTo){linkFrom=null;linkTo=null;refreshAll();} }
// clicking a node while armed STAGES it as the pending target (does not commit),
// so you can keep scrolling/searching and re-click a different node to restage.
function stageLink(toId){ if(!linkFrom) return false; if(toId===linkFrom){ linkTo=null; refreshAll(); flash("can't link a node to itself — pick a different target"); return true; }
  linkTo=toId; refreshAll(); return true; }
// confirm button / Enter: actually create the staged link.
function confirmLink(){ if(!linkFrom||!linkTo){flash('pick a target node first');return;}
  const fb=find(linkFrom), tb=find(linkTo), from=linkFrom, to=linkTo;
  // the ONLY true link is a definition-application applying a definition: set the
  // applies-link and auto-generate one evidence child per def input/condition.
  if(isDefApp(fb)){
    if(!isDef(tb)){ flash('a definition-application must link to a definition'); return; }
    applyDefToDef(from,to); linkFrom=null; linkTo=null; selId=from;
    flash('applies “'+label(tb)+'” — span the name evidence on the word(s) that name it, give each input-evidence its variable + condition-evidence its span'); refreshAll(); return; }
  const ok=addLink(from,to); linkFrom=null; linkTo=null;
  selId=from; flash(ok?'linked → “'+label(find(to))+'”':'that link already exists'); refreshAll(); }
// ── definition-application (folded def use; the def-app CONTAINS the evidence as child
// boxes: input-evidence carries the arg's coref `var` (+ optional span); condition-
// evidence spans the discharging fact. Only the applies-link is a real link.) ──
function labelConc(b){ return b&&b.label&&b.label.length?labelConcrete(b.label):null; }
function isDefApp(b){ return labelConc(b)==='definition-application'; }
function isDef(b){ return labelConc(b)==='definition'; }
function isEvidence(b){ const c=labelConc(b); return c==='name-evidence'||c==='input-evidence'||c==='condition-evidence'; }
function defLinkOf(id){ return links().find((l)=>l.from===id&&l.kind==='def'); }
function defSlotKids(def,slot){ const s=(def.children||[]).find((c)=>c.label&&c.label[0]===slot); if(!s) return [];
  return (s.children||[]).filter((c)=> slot==='inputs'?CORE.isVariable(c):isFormulaish(c)); }
// apply def `to` from def-application `from`: set the applies-link (kind:'def') and
// (re)generate the evidence children — one input-evidence per def input, one condition-
// evidence per def condition — each pinned to its def slot (box.slot), initially empty
// (input-evidence has no var, condition-evidence no span) until the user fills them.
function applyDefToDef(from,to){ const app=find(from), def=find(to); if(!app||!def) return;
  const oldEv=new Set((app.children||[]).filter((c)=>isEvidence(c)).map((c)=>c.id));
  ROOT.links=links().filter((l)=>!(l.from===from&&l.kind==='def')&&!oldEv.has(l.from));   // drop old applies + slot-links
  app.children=(app.children||[]).filter((c)=>!isEvidence(c));
  // every evidence child carries a kind:'def' link to the def slot it fills (name,
  // input, or condition); the def-app box itself has NO link — the def is identified
  // by the NAME evidence (you can't apply a def unless the NL calls it by name).
  const mk=(kind,slotId)=>{ const id=freshId(); app.children.push({id,label:[kind],pieces:[],children:[]}); links().push({from:id,to:slotId,kind:'def'}); };
  const nameBox=(def.children||[]).find((c)=>c.label&&c.label[0]==='name');
  if(nameBox) mk('name-evidence',nameBox.id);
  defSlotKids(def,'inputs').forEach((di)=>mk('input-evidence',di.id));
  defSlotKids(def,'conditions').forEach((dc)=>mk('condition-evidence',dc.id));
  markDirty(); }
// the def-slot (or def) a box's single kind:'def' link points at — the arrow target.
function defRefTarget(id){ const l=links().find((x)=>x.from===id&&x.kind==='def'); return l?l.to:null; }

/* ───────────────── Lean mapping ───────────────── */
// load the list of available .lean files, build a nested folder tree, render it
// in the "Lean files" tab, and show the main declaration file first.
async function initLean(){
  try{ LEAN_FILES=await fetch('/lean-files').then((r)=>r.ok?r.json():[]); }catch(_){ LEAN_FILES=[]; }
  renderLeanTree();
  // prefer the item's main declaration file for the first view, else first file
  const main=LEAN_FILES.find((f)=>/MaxSupportKernel\.lean$/.test(f))||LEAN_FILES[0];
  if(main) await showLeanFile(main);
}
// build a nested {name, path, children:[], isFile} tree from the flat path list.
// Robust to arbitrary folder depth; files with no folders just sit at the root.
function leanFileTree(){ const root={name:'',path:'',children:[],isFile:false};
  for(const full of LEAN_FILES){ const parts=full.split('/'); let node=root, acc='';
    parts.forEach((part,i)=>{ acc=acc?acc+'/'+part:part; const isFile=(i===parts.length-1);
      let child=node.children.find((c)=>c.name===part&&c.isFile===isFile);
      if(!child){ child={name:part,path:acc,children:[],isFile}; node.children.push(child); }
      node=child; }); }
  // sort each level: folders first, then files, alphabetically
  const sortRec=(n)=>{ n.children.sort((a,b)=> (a.isFile-b.isFile) || a.name.localeCompare(b.name)); n.children.forEach(sortRec); };
  sortRec(root); return root; }
const LEAN_FOLD={};   // folder path -> collapsed?
function renderLeanTree(){ const host=$('leanTree'); if(!host) return; host.innerHTML='';
  const root=leanFileTree();
  const addNodes=(parent,el,depth)=>{ parent.children.forEach((n)=>{
    const row=document.createElement('div'); row.className='row leanfrow'+(n.isFile&&n.path===LEAN_FILE?' picked':'');
    row.style.paddingLeft=(6+depth*13)+'px';
    if(n.isFile){
      const ic=document.createElement('span'); ic.className='twist leaf'; ic.textContent='·'; row.appendChild(ic);
      const nm=document.createElement('span'); nm.className='rname'; nm.textContent=n.name; row.appendChild(nm);
      row.onclick=()=>showLeanFile(n.path);
    } else {
      const collapsed=!!LEAN_FOLD[n.path];
      const tw=document.createElement('span'); tw.className='twist'; tw.textContent=collapsed?'▸':'▾'; row.appendChild(tw);
      const nm=document.createElement('span'); nm.className='rname folder'; nm.textContent=n.name+'/'; row.appendChild(nm);
      row.onclick=()=>{ LEAN_FOLD[n.path]=!collapsed; renderLeanTree(); };
    }
    el.appendChild(row);
    if(!n.isFile && !LEAN_FOLD[n.path]) addNodes(n,el,depth+1);
  }); };
  addNodes(root,host,0);
}
async function leanTextOf(path){ if(LEAN_CACHE[path]!=null) return LEAN_CACHE[path];
  const t=await fetch('../'+path).then((r)=>r.ok?r.text():''); LEAN_CACHE[path]=t; return t; }
// render one Lean file as selectable text; one span per line carrying its base
// char offset, so a DOM selection maps back to [start,end) into LEAN_TEXT.
async function showLeanFile(path){ if(!path) return; LEAN_FILE=path; LEAN_TEXT=await leanTextOf(path);
  const lbl=$('leanFileLabel'); if(lbl) lbl.textContent=path.replace(/^lean\//,'');
  renderLeanTree();   // refresh active-file highlight in the file tree
  const host=$('leanCode'); host.innerHTML=''; let off=0; const lines=LEAN_TEXT.split('\n');
  lines.forEach((ln,i)=>{ const row=document.createElement('div'); row.className='lean-line';
    const gut=document.createElement('span'); gut.className='lean-gut'; gut.textContent=i+1; row.appendChild(gut);
    const code=document.createElement('span'); code.className='lean-src'; code.dataset.start=off; code.textContent=ln.length?ln:'​';
    // click a Lean char → select the box whose Lean span covers that char (like
    // clicking NL text selects its box). Only on a plain click (no drag-select).
    code.onclick=(e)=>{ const sel=window.getSelection(); if(sel&&!sel.isCollapsed) return;
      const base=+code.dataset.start;
      // char offset within this line from the click point. caretRangeFromPoint
      // (Chromium) or caretPositionFromPoint (Firefox); fall back to line start.
      let within=0;
      if(document.caretRangeFromPoint){ const cr=document.caretRangeFromPoint(e.clientX,e.clientY); if(cr&&cr.startContainer===code.firstChild) within=cr.startOffset; }
      else if(document.caretPositionFromPoint){ const cp=document.caretPositionFromPoint(e.clientX,e.clientY); if(cp&&cp.offsetNode===code.firstChild) within=cp.offset; }
      leanSelectAt(LEAN_FILE, base+within); };
    row.appendChild(code); host.appendChild(row); off+=ln.length+1; });  // +1 for the '\n'
  paintLeanHighlights();
  if(typeof scheduleViewSave==='function') scheduleViewSave();
}
// DOM selection in the Lean pane -> {file,start,end} into LEAN_TEXT.
function readLeanSelection(){ const s=window.getSelection(); if(!s||s.rangeCount===0||s.isCollapsed) return null;
  const r=s.getRangeAt(0); const aEl=leanSpanOf(r.startContainer), zEl=leanSpanOf(r.endContainer);
  if(!aEl||!zEl) return null;
  const a=+aEl.dataset.start+leanOff(r.startContainer,r.startOffset,aEl);
  const b=+zEl.dataset.start+leanOff(r.endContainer,r.endOffset,zEl);
  let lo=Math.min(a,b), hi=Math.max(a,b); if(lo>=hi) return null;
  return {file:LEAN_FILE,start:lo,end:hi}; }
function leanSpanOf(node){ let x=node.nodeType===3?node.parentElement:node; while(x&&!(x.dataset&&x.dataset.start!==undefined&&x.classList&&x.classList.contains('lean-src'))) x=x.parentElement; return x||null; }
function leanOff(node,off,span){ if(node.nodeType===3) return Math.min(off, span.textContent.replace('​','').length); return off===0?0:span.textContent.replace('​','').length; }

// set / clear / judge the selected box's Lean mapping
// A box's Lean mapping is a LIST of spans (possibly across several files), so
// one NL box can cite multiple Lean locations. Helpers read it uniformly.
function leanSpans(b){ return (b&&b.lean&&b.lean.spans)||[]; }
function leanIsNone(b){ return !!(b&&b.lean&&b.lean.none); }
// normalize legacy data: single-span mapping ({file,start,end}) -> list form,
// and the old boolean lean.ok -> the new box.verdict ('ok'|'notok') on leaves.
function normalizeLean(){ walk(ROOT,(n)=>{
  if(n.lean&&!n.lean.none&&!n.lean.spans&&n.lean.file!=null){ const {file,start,end}=n.lean; n.lean={spans:[{file,start,end}]}; }
  if(n.lean&&n.lean.ok!==undefined){ delete n.lean.ok; }   // legacy boolean dropped (verdict now label-gated)
  if(typeof n.label==='string'){ delete n.label; delete n.verdict; }  // legacy flat label dropped (now path-based)
  // migrate old flat SYMBOL labels to the canonical symbol ancestry, e.g.
  // ['quantifier'] → ['symbol','logical','quantifier']. Only symbol leaves, and
  // only when not already rooted at 'symbol' (don't touch formula/term paths).
  if(Array.isArray(n.label)&&n.label.length){ const leaf=n.label[n.label.length-1];
    const canon=canonPath(leaf); if(canon[0]==='symbol' && n.label[0]!=='symbol') n.label=canon; }
  // old is-a definition labels (['definition','formula',…]) are invalid now that
  // definition is has-a — reset to 'definition' so the body/parts can be re-added.
  if(Array.isArray(n.label)&&n.label[0]==='definition'&&n.label.length>1){ n.label=['definition']; delete n.verdict; }
}); }

/* ───────── faithfulness verdict (ok / notok / undecidable) ───────── */
// A box is JUDGED manually iff its concrete label is a HAS-A BASE (leaf label);
// everything else DERIVES from its children. A composite-labelled or unlabelled
// box with no children = loose end ⇒ undecidable.
function isJudgeable(n){ const c=labelConcrete(n.label); return c!=null && isLeafLabel(c); }
// a node's verdict: 'ok' | 'notok' | 'undecidable' | 'unset'.
//  judgeable (leaf label) → its stored n.verdict (unset if none)
//  else                   → rollup over children: any notok ⇒ notok;
//                           else all ok ⇒ ok; else undecidable (incl. no children)
// BASELINE: the LLM stores its verdict on ANY box it judged (not only leaf labels), and
// an expanded box keeps its own verdict. So: own ✗ always wins; otherwise roll up over
// the non-commentary children (commentary is never judged, so it must not make a parent
// 'undecidable'); a childless box falls back to its own verdict.
function verdictOf(n){ const own=n.verdict==='unknown'?'undecidable':n.verdict;
  const kids=(n.children||[]).filter((c)=>labelConcrete(c.label)!=='commentary');
  if(!kids.length) return own||(isJudgeable(n)?'unset':'undecidable');
  if(own==='notok') return 'notok';
  let anyNotok=false, allOk=true;
  for(const c of kids){ const v=verdictOf(c); if(v==='notok')anyNotok=true; if(v!=='ok')allOk=false; }
  if(anyNotok) return 'notok'; if(allOk) return 'ok'; return 'undecidable'; }
// BASELINE: every STRICT descendant of n whose OWN verdict is ✗ (in tree order). This
// drives the rolled-up ✗N badge on parents and the list popup it opens.
function unfaithfulBelow(n,out){ out=out||[];
  (n.children||[]).forEach((c)=>{ if(c.verdict==='notok') out.push(c); unfaithfulBelow(c,out); }); return out; }
// set/toggle a box's verdict. Clicking the active verdict again clears it.
function setVerdict(v){ const b=selId&&find(selId); if(!b){flash('select a box first');return;}
  if(!isJudgeable(b)){flash('only leaf-label (has-a base) boxes are judged — others derive');return;}
  if(b.verdict===v) delete b.verdict; else b.verdict=v; markDirty(); refreshAll(); }
// sort + merge overlapping/adjacent spans WITHIN the same file.
function mergeLeanSpans(b){ const sp=b.lean.spans; sp.sort((x,y)=> x.file<y.file?-1:x.file>y.file?1:x.start-y.start);
  const out=[]; for(const p of sp){ const last=out[out.length-1];
    if(last&&last.file===p.file&&p.start<=last.end){ last.end=Math.max(last.end,p.end); } else out.push({...p}); }
  b.lean.spans=out; }

// m: ADD the current Lean selection as another span of the selected box.
function mapLean(){ const b=selId&&find(selId); if(!b){flash('select an NL box first');return;}
  if(!leanCurSel){flash('select text in the Lean pane first');return;}
  if(!b.lean||b.lean.none) b.lean={spans:[]}; if(!b.lean.spans) b.lean.spans=[];
  b.lean.spans.push({file:leanCurSel.file,start:leanCurSel.start,end:leanCurSel.end}); mergeLeanSpans(b);
  markDirty(); window.getSelection().removeAllRanges(); leanCurSel=null;
  flash('added Lean span → “'+label(b)+'” ('+b.lean.spans.length+' total)'); refreshAll(); }
// r (in the Lean pane): SUBTRACT the current Lean selection from the box's spans
// — same splitting behavior as removeSel does for NL pieces.
function removeLeanSel(){ const b=selId&&find(selId); if(!b){flash('select an NL box first');return;}
  if(!leanCurSel){flash('select Lean text to remove first');return;}
  const spans=leanSpans(b); if(!spans.length){flash('this box has no Lean spans');return;}
  const {file,start:s,end:e}=leanCurSel; const next=[]; let changed=false;
  for(const p of spans){ if(p.file!==file||e<=p.start||s>=p.end){ next.push(p); continue; }
    changed=true; if(s>p.start) next.push({file:p.file,start:p.start,end:Math.min(s,p.end)});
    if(e<p.end) next.push({file:p.file,start:Math.max(e,p.start),end:p.end}); }
  if(!changed){flash('selection does not overlap a mapped Lean span');return;}
  if(next.length){ b.lean.spans=next; } else { delete b.lean; }
  markDirty(); window.getSelection().removeAllRanges(); leanCurSel=null; flash('removed Lean span from “'+label(b)+'”'); refreshAll(); }
// remove one span by index (tree ✕).
function removeLeanSpan(id,idx){ const b=find(id); if(!b||!b.lean||!b.lean.spans)return;
  b.lean.spans.splice(idx,1); if(!b.lean.spans.length) delete b.lean; markDirty(); refreshAll(); }
function mapLeanNone(){ const b=selId&&find(selId); if(!b){flash('select an NL box first');return;}
  b.lean={none:true}; markDirty(); flash('“'+label(b)+'” → mapped to nothing'); refreshAll(); }
function clearLean(){ const b=selId&&find(selId); if(!b)return; delete b.lean; markDirty(); refreshAll(); }

// jump the Lean pane to a box's mapped span(s) and paint the SELECTION (blue) on
// them — this is the "click Lean → select (blue)" indicator. Only this box's spans
// are painted; no persistent level-view.
async function jumpToLean(b){ const spans=leanSpans(b); if(!spans.length) return; const first=spans[0];
  if(first.file!==LEAN_FILE) await showLeanFile(first.file);
  paintLeanHighlights();   // clear (keeps any live flash)
  spans.forEach((p)=>{ if(p.file===LEAN_FILE) paintLeanRange(p.start,p.end,SEL_OUTLINE,{sel:true}); });
  const el=[...$('leanCode').querySelectorAll('.lean-src')].reverse().find((s)=>+s.dataset.start<=first.start);
  if(el) el.scrollIntoView({block:'center',behavior:'smooth'}); }
// jump to / highlight ONE span {file,start,end} — used by per-reason rows so each
// faithfulness error scrolls to its own Lean location.
async function jumpToSpan(p){ if(!p||p.file==null) return; if(p.file!==LEAN_FILE) await showLeanFile(p.file);
  paintLeanHighlights();
  paintLeanRange(p.start,p.end,SEL_OUTLINE,{sel:true});
  const el=[...$('leanCode').querySelectorAll('.lean-src')].reverse().find((s)=>+s.dataset.start<=p.start);
  if(el) el.scrollIntoView({block:'center',behavior:'smooth'}); }

// click in the Lean pane → select the box whose Lean span covers char `ch`. When
// EXACT MIRROR of the PDF's boxAtChar: among the CURRENT LEVEL's direct children,
// pick the one whose Lean span covers char `ch` (smallest if several), and select
// it. Lean side ↔ PDF side, same scoping, same rule.
function leanSelectAt(file, ch){
  const kids=(find(levelId)||ROOT).children;
  let best=null, bw=Infinity;
  kids.forEach((n)=>{ leanSpans(n).forEach((p)=>{ if(p.file===file&&p.start<=ch&&ch<p.end){ const w=p.end-p.start; if(w<bw){ bw=w; best=n; } } }); });
  if(best) selectBox(best.id);
  else if(selId){ selId=null; render(); }   // clicked Lean but over no box → DESELECT (like the PDF)
  return !!best; }
// FLASH a FOL box's Lean counterpart.
//  - box has its OWN spans → PURPLE flash on them.
//  - box has no own span (maps to ∅, i.e. an ERROR, OR not yet judged) → climb to the
//    nearest ANCESTOR with spans and flash those. Color: RED (error style) if this
//    box is a notok/∅ error, else purple. So an error box lights up its enclosing
//    piece in red — you see WHERE it belongs and that it's unfaithful.
let _leanFlashT=null;
async function flashLean(box){ if(!box) return false;
  // ERROR status comes from the nearest ancestor (incl. self) that carries a VERDICT
  // — so clicking a token inside a ∅/notok box (e.g. the `a_matrix` symbol inside the
  // maps-to-nothing condition) is recognized as an error, not sailed past to a
  // mapped grandparent.
  let v=box; while(v && !(v.lean && (v.lean.v || v.lean.none))) v=parentOf(v.id);
  const isErr = !!(v && v.lean && (v.lean.v==='notok' || v.lean.none));
  let b=box;
  while(b && !leanSpans(b).length) b=parentOf(b.id);   // climb to nearest box with spans
  if(!b) return false;
  const spans=leanSpans(b); const first=spans[0];
  if(first.file!==LEAN_FILE) await showLeanFile(first.file);
  paintLeanHighlights();
  // EXACT PDF flash colors: purple (.varflash) normally, red (.gapflash) if error.
  const color = isErr ? '#e04620' : '#7a4fd0';
  spans.forEach((p)=>{ if(p.file===LEAN_FILE) paintLeanRange(p.start,p.end,color,{flash:true}); });
  const el=[...$('leanCode').querySelectorAll('.lean-src')].reverse().find((s)=>+s.dataset.start<=first.start);
  if(el) el.scrollIntoView({block:'center',behavior:'smooth'});
  clearTimeout(_leanFlashT); _leanFlashT=setTimeout(()=>{ $('leanCode')&&$('leanCode').querySelectorAll('.lean-hl.flash').forEach((e)=>e.remove()); }, 2200);
  return true; }
// paint the Lean pane — STRUCTURAL MIRROR of paintHighlights (the PDF). Same
// focusView; the current LEVEL node is drawn as an OUTLINE and its DIRECT CHILDREN
// in their own colors, segmented+blended on overlap, selected child gets the blue
// ring. Only difference from the PDF: box.lean spans instead of pieces(). Persistent
// (not flash-only). Preserves any live flash on top.
function paintLeanHighlights(){ const host=$('leanCode'); if(!host) return;
  host.querySelectorAll('.lean-hl:not(.flash)').forEach((e)=>e.remove());
  const {level}=focusView();
  const spansIn=(n)=>leanSpans(n).filter((p)=>p.file===LEAN_FILE);
  // 1) the level box itself: outline only (skip for root)
  if(level!==ROOT){ spansIn(level).forEach((p)=>paintLeanRange(p.start,p.end,boxHex(level.id),{outline:true})); }
  // 2) its direct children, painted like the PDF: a real NL-content box gets its own
  // distinct color (segmented/blended on overlap); a ⊥ (Lean-only) box is a REAL box too
  // but carries no NL color — it's painted NEUTRAL GREY (its faithful/not verdict lives on
  // the ✓/✗ tree badge, not in the Lean pane). So entering a ⊥ box as the level highlights
  // its children grey, exactly like any other level.
  const ranges=[];
  level.children.forEach((n)=>{
    if(n.bot){ spansIn(n).forEach((p)=>paintLeanRange(p.start,p.end,boxHex(n.id),{outline:true, sel: selId===n.id})); return; }
    spansIn(n).forEach((p)=>ranges.push({start:p.start,end:p.end,id:n.id}));
  });
  if(ranges.length){
    const pts=new Set(); ranges.forEach((r)=>{pts.add(r.start);pts.add(r.end);});
    const sorted=[...pts].sort((a,b)=>a-b);
    for(let k=0;k<sorted.length-1;k++){ const s=sorted[k],e=sorted[k+1];
      const cover=ranges.filter((r)=>r.start<=s&&e<=r.end); if(!cover.length) continue;
      paintLeanRange(s,e,blendHex(cover.map((r)=>r.id)),{sel: selId&&cover.some((r)=>r.id===selId)}); }
  }
  // the SELECTED box always shows its own span (covers a ⊥ box selected from a level that
  // is not its direct parent — e.g. selecting the s:I box while at the theorem level).
  const sel=selId&&find(selId);
  if(sel&&sel.bot){ spansIn(sel).forEach((p)=>paintLeanRange(p.start,p.end,SEL_OUTLINE,{sel:true})); }
}
// draw highlight boxes over the Lean char range [s,e) by wrapping affected line
// spans with absolutely-positioned overlays measured from Range rects.
// opts.level => grey see-through (the current level node); opts.sel => stronger
// fill + ring (the blue/own-color selected child); else normal child fill.
function paintLeanRange(s,e,color,opts){ opts=opts||{}; const host=$('leanCode');
  const srcs=[...host.querySelectorAll('.lean-src')];
  for(const code of srcs){ const base=+code.dataset.start; const tlen=code.textContent.replace('​','').length; const lineEnd=base+tlen;
    if(e<=base||s>=lineEnd+1) continue;                 // no overlap with this line (+1 for newline)
    const ls=Math.max(s,base)-base, le=Math.min(e,lineEnd)-base; if(le<ls) continue;
    const tn=code.firstChild; if(!tn||tn.nodeType!==3){ continue; }
    const rng=document.createRange();
    try{ rng.setStart(tn,Math.max(0,Math.min(ls,tn.length))); rng.setEnd(tn,Math.max(0,Math.min(le,tn.length))); }catch(_){ continue; }
    const rects=rng.getClientRects(); const hostBox=host.getBoundingClientRect();
    for(const rc of rects){ const d=document.createElement('div'); d.className='lean-hl'+(opts.flash?' flash':'');
      d.style.left=(rc.left-hostBox.left+host.scrollLeft)+'px'; d.style.top=(rc.top-hostBox.top+host.scrollTop)+'px';
      d.style.width=rc.width+'px'; d.style.height=rc.height+'px';
      // opts-handling IDENTICAL to the PDF's drawRange (outline/dep/sel/WIREFRAME):
      const rings=[];
      if(opts.outline){ d.style.background='rgba(110,110,110,0.28)'; }  // current level: darker grey fill
      else if(opts.dep){
        d.style.backgroundImage=`repeating-linear-gradient(45deg, ${color}66 0 5px, ${color}1a 5px 10px)`;
        rings.push('inset 0 0 0 1px '+color+'88'); }
      else if(opts.flash){ d.style.background='transparent'; rings.push('inset 0 0 0 2px '+color); }  // flash: UNFILLED ring only
      else { d.style.background=color+'55'; }
      if(WIREFRAME){ rings.push(opts.outline ? 'inset 0 0 0 1px rgba(90,90,90,0.7)' : 'inset 0 0 0 1px '+color+'cc'); }
      if(opts.sel) rings.push('inset 0 0 0 2px '+SEL_OUTLINE+'cc');
      if(rings.length) d.style.boxShadow=rings.join(', ');
      host.appendChild(d); } }
}

/* ───────────────── render PDF + build char sequence ───────────────── */
async function renderPdf(){
  const lib=window['pdfjs-dist/build/pdf']||window.pdfjsLib;
  lib.GlobalWorkerOptions.workerSrc='/vendor/pdf.worker.min.js';
  const pdf=await lib.getDocument('../paper.pdf').promise;
  const host=$('pages'); host.innerHTML=''; pageEls={}; CHARS=''; CHARMETA=[];
  // one SVG overlay spanning the whole pages stack, for drawing link arrows
  const svg=document.createElementNS('http://www.w3.org/2000/svg','svg');
  svg.id='arrowLayer'; svg.setAttribute('class','arrow-layer'); host.appendChild(svg);
  const dpr=window.devicePixelRatio||1;
  for(let p=1;p<=pdf.numPages;p++){
    const page=await pdf.getPage(p);
    const vp=page.getViewport({scale:PDF_SCALE});
    const wrap=document.createElement('div'); wrap.className='page-wrap';
    wrap.style.width=vp.width+'px'; wrap.style.height=vp.height+'px';
    const canvas=document.createElement('canvas');
    canvas.width=Math.floor(vp.width*dpr); canvas.height=Math.floor(vp.height*dpr);
    canvas.style.width=vp.width+'px'; canvas.style.height=vp.height+'px';
    const ctx=canvas.getContext('2d'); ctx.scale(dpr,dpr); wrap.appendChild(canvas);
    const hl=document.createElement('div'); hl.className='hl-layer'; wrap.appendChild(hl);
    const tl=document.createElement('div'); tl.className='textLayer'; wrap.appendChild(tl);
    host.appendChild(wrap); pageEls[p]={page:p,wrap,hl,tl,spans:[]};
    await page.render({canvasContext:ctx,viewport:vp}).promise;
    await buildTextLayer(page,vp,tl,p);
  }
  // after the per-span scaleX transforms settle (they run in rAF), measure the
  // EXACT glyph rects once and bake them into CHARMETA, then draw.
  await new Promise((r)=>requestAnimationFrame(()=>requestAnimationFrame(r)));
  bakeCharMeta();
  render();
}

// Measure exact per-character rects once (via Range.getClientRects on the real
// glyphs) and overwrite CHARMETA[i] with page-relative pixel coords. One reflow
// total, not one per highlight — so drawRange stays fast but pixel-accurate.
function bakeCharMeta(){
  for(const pg of Object.values(pageEls)){
    const base=pg.wrap.getBoundingClientRect();
    for(const span of pg.spans){
      const ss=+span.dataset.start, se=+span.dataset.end; const tn=span.firstChild;
      if(!tn||tn.nodeType!==3){ continue; }
      const n=se-ss;
      for(let k=0;k<n;k++){ const rng=document.createRange();
        try{ rng.setStart(tn,k); rng.setEnd(tn,Math.min(k+1,tn.length)); }catch(_){ continue; }
        const rc=rng.getBoundingClientRect(); if(rc.width<=0&&rc.height<=0) continue;
        CHARMETA[ss+k]={page:pg.page, x:rc.left-base.left, y:rc.top-base.top, w:rc.width, h:rc.height};
      }
    }
  }
}

// Build the selectable text layer for one page AND append its glyphs to the
// global CHARS sequence with per-character rects.
async function buildTextLayer(page,vp,tl,pno){
  const tc=await page.getTextContent();
  for(const item of tc.items){
    const str=item.str;
    if(!str) { continue; }
    // transform of this text item -> position/size in viewport px
    const tr=window.pdfjsLib ? window.pdfjsLib.Util.transform(vp.transform,item.transform)
                             : (window['pdfjs-dist/build/pdf']).Util.transform(vp.transform,item.transform);
    const x=tr[4], y=tr[5];
    const fontH=Math.hypot(tr[2],tr[3]);        // glyph height in px
    const w=item.width*vp.scale;                 // total item width in px
    const h=fontH;
    // one span per item for selection; positioned like PDF.js does
    const span=document.createElement('span');
    span.textContent=str;
    span.style.left=x+'px';
    span.style.top=(y-fontH)+'px';
    span.style.fontSize=fontH+'px';
    span.style.fontFamily='sans-serif';
    // scale the span horizontally so its rendered width matches the PDF item
    span.dataset.start=CHARS.length;
    tl.appendChild(span);
    pageEls[pno].spans.push(span);   // register for exact glyph-rect highlighting
    // after layout, scaleX to fit w (so transparent text aligns with glyphs)
    requestAnimationFrame(()=>{ const natural=span.getBoundingClientRect().width/ (span._sx||1);
      if(natural>0){ const sx=w/natural; span._sx=sx; span.style.transform=`scaleX(${sx})`; } });
    // per-character rects: distribute the item width evenly across its chars
    const n=str.length, cw=w/n;
    for(let k=0;k<n;k++){
      CHARMETA.push({page:pno, x:x+k*cw, y:y-fontH, w:cw, h:h});
    }
    CHARS+=str;
    span.dataset.end=CHARS.length;
    // add a single space between items on the same line? PDF.js hasEOL handles
    // line breaks; we add a newline char at item end if the item ends a line.
    if(item.hasEOL){ CHARMETA.push({page:pno,x:x+w,y:y-fontH,w:0,h:h}); CHARS+='\n'; }
  }
}

/* ───────────────── selection → char indices ───────────────── */
function readSelection(){
  const s=window.getSelection(); if(!s||s.rangeCount===0||s.isCollapsed) return null;
  const r=s.getRangeAt(0);
  const aSpan=spanOf(r.startContainer), zSpan=spanOf(r.endContainer);
  if(!aSpan||!zSpan) return null;
  const a=+aSpan.dataset.start + clampOff(r.startContainer,r.startOffset,aSpan);
  const b=+zSpan.dataset.start + clampOff(r.endContainer,r.endOffset,zSpan);
  let lo=Math.min(a,b), hi=Math.max(a,b);
  if(lo>=hi) return null;
  return {start:lo,end:hi};
}
// a PDF text-layer span only (NOT a Lean code span, which also carries
// dataset.start) — so PDF and Lean selections never cross-contaminate.
function spanOf(node){ let x=node.nodeType===3?node.parentElement:node; while(x&&!(x.dataset&&x.dataset.start!==undefined&&x.parentElement&&x.parentElement.classList.contains('textLayer'))) x=x.parentElement; return x||null; }

// a box AT the current level (i.e. a direct child of levelId) whose region
// covers character index `i`. Click-select is scoped to the level you're in:
// at top level you pick top-level boxes, inside a level you pick its children —
// never a deeper leaf. Innermost among the eligible children wins.
function boxAtChar(i){
  const kids=(find(levelId)||ROOT).children;
  let best=null,bw=Infinity;
  kids.forEach((n)=>{ if(pieces(n).some((p)=>p.start<=i&&i<p.end)){ const w=regionLen(n); if(w<bw){bw=w;best=n;} } });
  return best;
}
// innermost node ANYWHERE in the tree whose region covers char i (for link
// targeting, which is not scoped to the current level).
function boxAtCharGlobal(i){ let best=null,bw=Infinity; walk(ROOT,(n)=>{ if(n===ROOT)return;
  if(pieces(n).some((p)=>p.start<=i&&i<p.end)){ const w=regionLen(n); if(w<bw){bw=w;best=n;} } }); return best; }
// select a box (blue) + reveal it in the tree (expand ancestors, scroll to row)
// central "go to this box": records nav history, selects, expands ancestors, and moves
// BOTH panes (tree row + PDF span) to it — so every jump (link rows, back, …) just
// calls selectBox and the panes follow as a consequence.
function selectBox(id){ recordHist();
  selId=id; let p=parentOf(id); while(p){COLLAPSED[p.id]=false;p=parentOf(p.id);} render();
  const r=[...$('tree').querySelectorAll('.row')].find((x)=>x._id===id); if(r) r.scrollIntoView({block:'center',behavior:'smooth'});
  const b=find(id); if(b){ if(pieces(b).length) scrollToChar(pieces(b)[0].start); if(b.lean&&!b.lean.none) jumpToLean(b); } scheduleViewSave(); }
// ── navigation history (VS Code-style back/forward): each entry is {sel, level} so
// a jump and its reversal restore BOTH the selection and the focused level. ──
let BACK=[], FWD=[];
function histEntry(){ return {sel:selId, level:levelId}; }
function recordHist(){ const e=histEntry(); const top=BACK[BACK.length-1];
  if(top && top.sel===e.sel && top.level===e.level) return;   // dedup consecutive
  BACK.push(e); FWD.length=0; }
function restoreHist(e){ selId=(e.sel&&find(e.sel))?e.sel:null; levelId=(e.level&&e.level!=='root'&&find(e.level))?e.level:'root'; focusLevel();
  if(selId){ let p=parentOf(selId); while(p){COLLAPSED[p.id]=false;p=parentOf(p.id);} }   // keep the restored selection visible
  refreshAll();
  const r=selId&&[...$('tree').querySelectorAll('.row')].find((x)=>x._id===selId); if(r) r.scrollIntoView({block:'center',behavior:'smooth'});
  const b=selId&&find(selId); if(b&&pieces(b).length) scrollToChar(pieces(b)[0].start); scheduleViewSave(); }
function navBack(){ if(!BACK.length){ flash('nothing to go back to'); return; } FWD.push(histEntry()); restoreHist(BACK.pop()); }
function navForward(){ if(!FWD.length){ flash('nothing to go forward to'); return; } BACK.push(histEntry()); restoreHist(FWD.pop()); }
// follow a link to `id`: SELECT it and focus the level at its PARENT (so it shows as a
// direct child), recording history so Alt+←/→ restore both selection and level.
function navToLinkTarget(id){ if(!find(id)) return; recordHist();
  const par=parentOf(id); selId=id; levelId=par?par.id:'root'; focusLevel(); refreshAll();
  const r=[...$('tree').querySelectorAll('.row')].find((x)=>x._id===id); if(r) r.scrollIntoView({block:'center',behavior:'smooth'});
  const b=find(id); if(b&&pieces(b).length) scrollToChar(pieces(b)[0].start); if(b&&b.lean&&!b.lean.none) jumpToLean(b); scheduleViewSave(); }
// plain left-click on the PDF (no text selected) over a box -> select that box;
// clicking empty space (not over any box) DESELECTS.
function onPdfClick(e){
  if(window.getSelection && !window.getSelection().isCollapsed) return;   // a drag-select -> leave it
  const sp=spanOf(e.target);
  if(!sp){ if(!linkFrom && selId){ selId=null; render(); } return; }      // clicked away → deselect
  // char index at the click: start of the span + offset into its text by x
  let i=+sp.dataset.start;
  // refine within the span using caretRangeFromPoint if available
  const cr=document.caretRangeFromPoint?document.caretRangeFromPoint(e.clientX,e.clientY):null;
  if(cr && cr.startContainer && spanOf(cr.startContainer)===sp) i=+sp.dataset.start+clampOff(cr.startContainer,cr.startOffset,sp);
  if(linkFrom){ const tgt=boxAtCharGlobal(i); if(tgt) stageLink(tgt.id); return; }  // link: stage target (any node)
  const box=boxAtChar(i); if(box) selectBox(box.id); else if(selId){ selId=null; render(); }  // over text but no box here → deselect
}
// char index under a PDF pointer event (shared by click + dblclick).
function charAtPdfEvent(e){ const sp=spanOf(e.target); if(!sp) return null; let i=+sp.dataset.start;
  const cr=document.caretRangeFromPoint?document.caretRangeFromPoint(e.clientX,e.clientY):null;
  if(cr && cr.startContainer && spanOf(cr.startContainer)===sp) i=+sp.dataset.start+clampOff(cr.startContainer,cr.startOffset,sp);
  return i; }
// double-click on the PDF over a box -> enter it as the current level (mirrors
// double-click on a tree row).
function onPdfDblClick(e){ const i=charAtPdfEvent(e); if(i==null) return;
  const box=boxAtChar(i); if(box) enterLevel(box.id); }
function clampOff(node,off,span){ if(node.nodeType===3) return Math.min(off, span.textContent.length); return off===0?0:span.textContent.length; }

/* ───────────────── box ops ───────────────── */
// is [s,e) fully inside the current level's region? (root = whole paper → always)
function withinLevel(s,e){ const level=find(levelId); if(!level||level===ROOT) return true;
  const reg=mergeIntervals(pieces(level)); return reg.some((p)=>p.start<=s&&e<=p.end); }
async function makeBox(){
  // JUNK mode: new box = ALL uncovered text under this level (the greyed-out leftover).
  let newPieces;
  if(JUNK_MODE){ const jp=junkPieces(); if(!jp.length){flash('nothing uncovered here');return;} newPieces=jp; }
  else { if(!curSel) return;
    if(!withinLevel(curSel.start,curSel.end)){ flash('selection extends outside the current level — denied'); return; }
    newPieces=[{start:curSel.start,end:curSel.end}]; }
  // The new node is added as a CHILD OF THE CURRENT NODE (levelId) — explicit
  // tree authoring. Three boxes over the same text are unambiguous: each lands
  // wherever you currently are in the tree, not inferred from overlap.
  const parent=find(levelId)||ROOT;
  const box={id:freshId(),pieces:newPieces,children:[]};
  parent.children.push(box); sortKids(parent);
  selId=box.id; markDirty(); if(!JUNK_MODE) clearSel(); refreshAll();
  if(JUNK_MODE) flash('boxed '+newPieces.length+' uncovered fragment'+(newPieces.length>1?'s':'')+' — label it commentary');
}
// make an IMPLICIT box (no text span) under the current level — for symbols with
// no glyph, like the ∧ hidden in "sets I, J". It has pieces:[] + implicit:true,
// draws no PDF highlight, and is excluded from coverage.
function makeImplicitBox(){ const parent=find(levelId)||ROOT;
  const box={id:freshId(),pieces:[],implicit:true,children:[]};
  parent.children.push(box); sortKids(parent);
  selId=box.id; markDirty(); refreshAll(); flash('added implicit (no-span) box — label it (e.g. the missing ∧)'); }
// ALL characters in the current level's region NOT already inside a direct child
// (the greyed-out leftover text — whitespace, punctuation, or words alike), grouped
// into contiguous pieces. [] if none. Used by n/e when JUNK mode is on.
function junkPieces(){ const level=find(levelId)||ROOT;
  const region = level===ROOT ? [{start:0,end:CHARS.length}] : mergeIntervals(pieces(level));
  const covered = mergeIntervals(level.children.flatMap((c)=>pieces(c)));
  const isCovered=(i)=>covered.some((k)=>k.start<=i&&i<k.end);
  const out=[]; let run=null;
  for(const seg of region){ for(let i=seg.start;i<seg.end;i++){
    if(!isCovered(i)){ if(run&&run.end===i) run.end=i+1; else { run&&out.push(run); run={start:i,end:i+1}; } }
    else if(run){ out.push(run); run=null; } }
    run&&out.push(run); run=null; }
  return out; }
// enter a node: it becomes the current level (new boxes nest under it).
// set the current level — ALWAYS focuses the tree to it (even re-selecting the
// same level). focusLevel() collapses everything except the path + direct kids.
function enterLevel(id){ levelId=id; focusLevel(); refreshAll(); scheduleViewSave(); }
// go up to the current node's parent.
function upLevel(){ if(levelId==='root')return; const p=parentOf(levelId); levelId=p?p.id:'root'; focusLevel(); refreshAll(); scheduleViewSave(); }
// scroll BOTH panes to the current level: its row in the Boxes tree, and its
// first piece in the PDF. (No state change — just navigation.)
function jumpToLevel(){ const pane=document.querySelector('.tree-pane');
  if(levelId==='root'){ $('pdfScroll').scrollTo({top:0,behavior:'smooth'}); if(pane) pane.scrollTo({top:0,behavior:'smooth'}); return; }
  const lvl=find(levelId); if(!lvl) return;
  const r=[...$('tree').querySelectorAll('.row')].find((x)=>x._id===levelId); if(r) r.scrollIntoView({block:'center',behavior:'smooth'});
  if(pieces(lvl).length) scrollToChar(pieces(lvl)[0].start); }
// FOCUS: collapse everything except the path to the current level + its direct
// children. Shows ancestors (expanded, to reach it), the level (expanded, so its
// kids show), the kids (collapsed, so their subtrees hide), and collapses all
// other branches. Keeps the tree to just what matters at this level.
function focusLevel(){
  const path=new Set();                       // level + all ancestors (must stay expanded)
  let x=find(levelId); while(x && x!==ROOT){ path.add(x.id); x=parentOf(x.id); }
  walk(ROOT,(n)=>{ if(n===ROOT) return;
    if(path.has(n.id)) COLLAPSED[n.id]=false;  // ancestors + the level: expanded
    else COLLAPSED[n.id]=true;                 // everything else: collapsed
  });
  // (level's direct children are "everything else" → collapsed, so you see them
  //  as leaves but not their subtrees. Exactly the requested view.)
  // callers (enterLevel/upLevel) re-render; this only mutates COLLAPSED.
}
function extendBox(){
  const box=selId&&find(selId); if(!box){flash('select a box first');return;}
  if(JUNK_MODE){ const jp=junkPieces(); if(!jp.length){flash('nothing uncovered here');return;}
    jp.forEach((p)=>box.pieces.push(p)); mergePieces(box); markDirty(); refreshAll();
    flash('added '+jp.length+' uncovered fragment'+(jp.length>1?'s':'')+' to “'+label(box)+'”'); return; }
  if(!curSel) return;
  if(!withinLevel(curSel.start,curSel.end)){ flash('selection extends outside the current level — denied'); return; }
  box.pieces.push({start:curSel.start,end:curSel.end}); mergePieces(box);
  markDirty(); clearSel(); refreshAll();
}
function removeSel(){
  if(!curSel) return; const box=selId&&find(selId); if(!box){flash('select a box first');return;}
  const {start:s,end:e}=curSel; const next=[]; let changed=false;
  for(const p of pieces(box)){
    if(e<=p.start||s>=p.end){ next.push(p); continue; }
    changed=true;
    if(s>p.start) next.push({start:p.start,end:Math.min(s,p.end)});
    if(e<p.end) next.push({start:Math.max(e,p.start),end:p.end});
  }
  if(!changed){flash('selection does not overlap the selected box');return;}
  box.pieces=next; clearSel();
  if(!box.pieces.length){ deleteBox(box.id); return; }
  markDirty(); refreshAll();
}
function pieceContains(b,s,e){ return pieces(b).some((p)=>p.start<=s&&e<=p.end); }
function mergePieces(b){ b.pieces.sort((x,y)=>x.start-y.start); const out=[]; for(const p of b.pieces){ const last=out[out.length-1]; if(last&&p.start<=last.end) last.end=Math.max(last.end,p.end); else out.push({...p}); } b.pieces=out; }
// merge contiguous/overlapping pieces on EVERY box (cheap: O(total pieces)). Any
// path that leaves adjacent pieces (remove, junk, undo, load) is normalized.
function simplifyAllPieces(){ walk(ROOT,(n)=>{ if(n.pieces&&n.pieces.length>1) mergePieces(n); }); }
// intersect a list of pieces with a clamp region (list of intervals).
function clampPieces(ps,region){ const out=[];
  for(const p of ps) for(const r of region){ const a=Math.max(p.start,r.start), b=Math.min(p.end,r.end); if(b>a) out.push({start:a,end:b}); }
  return out; }
// CLEAN: restore structural invariants after messy edits. Top-down, each box's
// pieces are clamped to its parent's region (so nothing sits outside its parent),
// pieces merged, and any box emptied by clamping is deleted (subtree too). Returns
// a short summary. One undoable step.
function cleanTree(){ let clamped=0, removed=0;
  const visit=(node, region)=>{
    // region = parent's covering intervals (null at root = whole paper)
    for(const c of [...node.children]){
      if(c.implicit||c.bot){ visit(c, region); continue; }   // implicit / ⊥ (Lean-only): no NL span to clamp/remove
      let ps=pieces(c);
      if(region){ const cl=clampPieces(ps,region); if(cl.length!==ps.length || cl.some((q,k)=>!ps[k]||q.start!==ps[k].start||q.end!==ps[k].end)){ clamped++; } ps=cl; c.pieces=ps; }
      if(!c.pieces.length){ // nothing left → remove subtree
        const i=node.children.indexOf(c); const gone=new Set(); walk(c,(x)=>gone.add(x.id));
        node.children.splice(i,1); ROOT.links=links().filter((l)=>!gone.has(l.from)&&!gone.has(l.to));
        if(gone.has(selId))selId=null; if(gone.has(levelId))levelId='root'; removed++; continue; }
      mergePieces(c);
      visit(c, mergeIntervals(pieces(c)));   // children clamp to THIS box's region
    }
    sortKids(node);
  };
  visit(ROOT, null);
  markDirty(); refreshAll();
  flash(`cleaned · ${clamped} clamped, ${removed} removed`); }
function regionStart(b){ const ps=pieces(b); return ps.length?Math.min(...ps.map((p)=>p.start)):0; }
function sortKids(n){ n.children.sort((a,b)=>regionStart(a)-regionStart(b)); }
function deleteBox(id){ const p=parentOf(id); if(!p) return; const i=p.children.findIndex((c)=>c.id===id); const rm=p.children[i];
  // delete the box AND its whole subtree (not re-parenting its children)
  const gone=new Set(); walk(rm,(n)=>gone.add(n.id));
  p.children.splice(i,1); sortKids(p);
  ROOT.links=links().filter((l)=>!gone.has(l.from)&&!gone.has(l.to));   // drop links touching anything removed
  if(gone.has(selId))selId=null; if(gone.has(levelId))levelId=p.id; if(gone.has(linkFrom))linkFrom=null; if(gone.has(linkTo))linkTo=null;
  markDirty(); refreshAll(); }
function removePiece(id,idx){ const n=find(id); if(!n)return; n.pieces.splice(idx,1); if(!n.pieces.length){deleteBox(id);return;} markDirty(); refreshAll(); }

/* ───────────────── move (drag-reparent) ───────────────── */
// is `maybeAnc` an ancestor-or-self of `id`?
function isAncestorOf(maybeAnc, id){ let x=find(id); while(x){ if(x.id===maybeAnc) return true; x=parentOf(x.id); } return false; }
// can box `id` be reparented under `targetId` (targetId==='root' = top level)?
// returns {ok:true} or {ok:false, why}. Validates: not into own subtree, span
// within target region, label allowed as a child of target.
function canMove(id, targetId){ const box=find(id); if(!box) return {ok:false,why:'no such box'};
  const target = targetId==='root' ? ROOT : find(targetId); if(!target) return {ok:false,why:'no such target'};
  if(targetId===id) return {ok:false,why:'cannot drop a box onto itself'};
  if(parentOf(id)===target) return {ok:false,why:'already a child of that box'};
  if(isAncestorOf(id, targetId)) return {ok:false,why:'cannot move a box into its own subtree'};
  // span containment: every piece of box must lie within target's region.
  // (implicit boxes have no pieces → [].every is true → naturally passes.
  //  target=root is the whole paper → everything is inside.)
  if(target!==ROOT){ const reg=mergeIntervals(pieces(target));
    const inside=pieces(box).every((p)=>reg.some((r)=>r.start<=p.start&&p.end<=r.end));
    if(!inside) return {ok:false,why:`“${label(box)}” span lies outside “${label(target)}”`}; }
  // label allowed as a child of target (only if box is labelled)
  if(box.label&&box.label.length){ const head=box.label[0];
    const slots = target===ROOT ? ROOT_SLOTS : hasaSlotsOf(target);
    if(!slots.some((s)=>labelSubtypes(head,s))) return {ok:false,why:`“${head}” is not allowed inside “${target===ROOT?'paper':labelConcrete(target.label)||label(target)}”`}; }
  return {ok:true}; }
function moveBox(id, targetId){ const chk=canMove(id,targetId); if(!chk.ok){ flash('move denied: '+chk.why); return false; }
  const box=find(id), op=parentOf(id); const target=targetId==='root'?ROOT:find(targetId);
  op.children.splice(op.children.indexOf(box),1);
  target.children.push(box); sortKids(target);
  markDirty(); refreshAll(); flash('moved “'+label(box)+'”'); return true; }

/* ───────────────── link arrows on the PDF ───────────────── */
// anchor box of a node in PAGES coordinates (px within the #pages stack):
// the bounding box of its FIRST piece's rects. Returns null if offscreen/unbuilt.
function anchorRect(id){ const b=find(id); if(!b) return null; const ps=pieces(b);
  // an implicit box has no span → anchor loosely to its nearest spanned ancestor's
  // region (so its arrow emanates "from the body", not a specific glyph).
  if(!ps.length){ let a=parentOf(id); while(a&&a!==ROOT&&!pieces(a).length) a=parentOf(a.id);
    return a&&a!==ROOT ? {...rectOfFirstPiece(a), loose:true} : null; }
  return rectOfFirstPiece(b); }
function rectOfFirstPiece(b){ const p=pieces(b)[0]; if(!p) return null; let r=null;
  for(let i=p.start;i<p.end;i++){ const m=CHARMETA[i]; if(!m) continue; const pg=pageEls[m.page]; if(!pg) continue;
    const ox=pg.wrap.offsetLeft, oy=pg.wrap.offsetTop; const x0=ox+m.x,y0=oy+m.y,x1=x0+m.w,y1=y0+m.h;
    if(!r) r={x0,y0,x1,y1}; else { r.x0=Math.min(r.x0,x0); r.y0=Math.min(r.y0,y0); r.x1=Math.max(r.x1,x1); r.y1=Math.max(r.y1,y1); } }
  return r; }
function drawArrows(){ const svg=$('arrowLayer'); if(!svg) return; const host=$('pages');
  svg.setAttribute('width',host.scrollWidth); svg.setAttribute('height',host.scrollHeight);
  svg.innerHTML='';
  const NS='http://www.w3.org/2000/svg';
  // arrowhead marker (one per color would be heavy; use a single neutral head
  // we recolor via context-stroke fallback → just draw a small triangle path).
  const hi=selId;   // when a node is selected, its own arrows are emphasized
  // draw only links whose tail is a painted block at this level (shownLinks);
  // their dependents are faint-highlighted by paintHighlights, so both ends have
  // something on screen for the arrow to connect.
  shownLinks().forEach((l,idx)=>{
    const a=anchorRect(l.from), b=anchorRect(l.to); if(!a||!b) return;
    // connect from the right/left edge midpoints, whichever gives a cleaner curve
    const ay=(a.y0+a.y1)/2, by=(b.y0+b.y1)/2;
    // choose source/target x by relative position so the arrow reads naturally
    let sx,sy,tx,ty;
    if(b.x0 > a.x1){ sx=a.x1; tx=b.x0; } else if(b.x1 < a.x0){ sx=a.x0; tx=b.x1; } else { sx=(a.x0+a.x1)/2; tx=(b.x0+b.x1)/2; }
    sy=ay; ty=by;
    // implicit tail (loose anchor): start further out so it reads "from the body
    // anywhere", not pinned to a glyph.
    if(a.loose){ sx += (tx>=sx?1:-1)*22; sy = ay; }
    const col=boxHex(l.from); const emph=(hi===l.from||hi===l.to);
    // control points: bow the curve outward horizontally
    const dx=Math.max(40,Math.abs(tx-sx)*0.5), dir=tx>=sx?1:-1;
    const c1x=sx+dir*dx, c1y=sy, c2x=tx-dir*dx, c2y=ty;
    const dstr=`M ${sx} ${sy} C ${c1x} ${c1y} ${c2x} ${c2y} ${tx} ${ty}`;
    // fat transparent hit path so the thin curve is easy to click → scroll back to source
    const hit=document.createElementNS(NS,'path'); hit.setAttribute('d',dstr);
    hit.setAttribute('fill','none'); hit.setAttribute('stroke','transparent'); hit.setAttribute('stroke-width','14');
    hit.style.cursor='pointer'; hit.style.pointerEvents='stroke';
    hit.onclick=()=>{ const tb=find(l.to); if(tb&&pieces(tb).length) scrollToChar(pieces(tb)[0].start); };   // follow arrow → scroll to target
    svg.appendChild(hit);
    const path=document.createElementNS(NS,'path');
    path.setAttribute('d',dstr);
    path.setAttribute('fill','none'); path.setAttribute('stroke',col);
    path.setAttribute('stroke-width',emph?2.5:1.5); path.setAttribute('opacity',emph?0.95:0.5);
    path.style.pointerEvents='none';
    svg.appendChild(path);
    // arrowhead at target, oriented along the incoming tangent (c2 → t)
    const ang=Math.atan2(ty-c2y,tx-c2x), hlen=9, spread=0.42;
    const h1x=tx-hlen*Math.cos(ang-spread), h1y=ty-hlen*Math.sin(ang-spread);
    const h2x=tx-hlen*Math.cos(ang+spread), h2y=ty-hlen*Math.sin(ang+spread);
    const head=document.createElementNS(NS,'path');
    head.setAttribute('d',`M ${tx} ${ty} L ${h1x} ${h1y} L ${h2x} ${h2y} Z`);
    head.setAttribute('fill',col); head.setAttribute('opacity',emph?0.95:0.5);
    svg.appendChild(head);
  });
  // link mode preview: dashed ring on the source, and — once a target is staged
  // — a dashed preview arrow source → staged target (not yet committed).
  if(linkFrom){ const a=anchorRect(linkFrom); const col=boxHex(linkFrom);
    if(a){ const ring=document.createElementNS(NS,'rect');
      ring.setAttribute('x',a.x0-3); ring.setAttribute('y',a.y0-3); ring.setAttribute('width',a.x1-a.x0+6); ring.setAttribute('height',a.y1-a.y0+6);
      ring.setAttribute('fill','none'); ring.setAttribute('stroke',col); ring.setAttribute('stroke-width',2); ring.setAttribute('stroke-dasharray','5 4'); ring.setAttribute('rx',3);
      svg.appendChild(ring); }
    const t=linkTo&&anchorRect(linkTo);
    if(a&&t){ // ring the staged target too
      const tr=document.createElementNS(NS,'rect');
      tr.setAttribute('x',t.x0-3); tr.setAttribute('y',t.y0-3); tr.setAttribute('width',t.x1-t.x0+6); tr.setAttribute('height',t.y1-t.y0+6);
      tr.setAttribute('fill','none'); tr.setAttribute('stroke',col); tr.setAttribute('stroke-width',2); tr.setAttribute('stroke-dasharray','5 4'); tr.setAttribute('rx',3);
      svg.appendChild(tr);
      // dashed preview curve a → staged target, with arrowhead
      let sx,sy,tx,ty; const ay=(a.y0+a.y1)/2, by=(t.y0+t.y1)/2;
      if(t.x0>a.x1){ sx=a.x1; tx=t.x0; } else if(t.x1<a.x0){ sx=a.x0; tx=t.x1; } else { sx=(a.x0+a.x1)/2; tx=(t.x0+t.x1)/2; }
      sy=ay; ty=by; const dx=Math.max(40,Math.abs(tx-sx)*0.5), dir=tx>=sx?1:-1;
      const c1x=sx+dir*dx, c2x=tx-dir*dx;
      const path=document.createElementNS(NS,'path');
      path.setAttribute('d',`M ${sx} ${sy} C ${c1x} ${sy} ${c2x} ${ty} ${tx} ${ty}`);
      path.setAttribute('fill','none'); path.setAttribute('stroke',col); path.setAttribute('stroke-width',2.5); path.setAttribute('stroke-dasharray','6 4'); path.setAttribute('opacity',0.9);
      svg.appendChild(path);
      const aa=Math.atan2(ty-ty, tx-c2x), hlen=9, spread=0.42;   // tangent c2→end (horizontal)
      const h1x=tx-hlen*Math.cos(aa-spread), h1y=ty-hlen*Math.sin(aa-spread);
      const h2x=tx-hlen*Math.cos(aa+spread), h2y=ty-hlen*Math.sin(aa+spread);
      const head=document.createElementNS(NS,'path');
      head.setAttribute('d',`M ${tx} ${ty} L ${h1x} ${h1y} L ${h2x} ${h2y} Z`); head.setAttribute('fill',col); head.setAttribute('opacity',0.9);
      svg.appendChild(head);
    }
  }
}

/* ───────────────── paint highlights on the PDF ───────────────── */
function render(){ paintHighlights(); drawArrows(); renderTree(); updateSelUI(); paintLeanHighlights(); renderErrors(); renderLevelStats(); renderRight(); }
// status-bar stats for the CURRENT LEVEL box: coverage of its region by children
// + its own structural warnings. (Root = whole paper → children-vs-paper coverage.)
function renderLevelStats(){ const el=$('levelStats'); if(!el) return; el.innerHTML='';
  const lvl=find(levelId)||ROOT; let gaps=[], txt='', warn=false;
  if(lvl===ROOT){
    const cov=coverageOf({pieces:[{start:0,end:CHARS.length}],children:lvl.children});
    const pct=cov.total?Math.round(100*cov.covered/cov.total):0; gaps=cov.gaps;
    txt=`paper · ${lvl.children.length} blocks · ${pct}% covered`;
  } else {
    const concrete=labelConcrete(lvl.label);
    if(lvl.children.length && concrete && !isLeafLabel(concrete)){
      const cov=coverageOf(lvl); const pct=cov.total?Math.round(100*cov.covered/cov.total):100; gaps=cov.gaps;
      txt=`${lvl.children.length} children · ${pct}% covered`;
    } else if(concrete && isLeafLabel(concrete)){ txt='leaf label — no children needed'; }
    else { txt=`${lvl.children.length} children`; }
    // show the level's own issues here ONLY if it isn't the selected box
    // (else labelStatus already shows them → avoid the duplicate).
    if(lvl.id!==selId){ const iss=boxIssues(lvl,ROOT); if(iss.length){ warn=true; txt+='  ·  ⚠ '+iss.join('; '); } }
  }
  el.appendChild(document.createTextNode(txt));
  if(gaps.length){ const g=document.createElement('span'); g.className='gaplink';
    g.textContent=`  ·  ${gaps.length} gap${gaps.length>1?'s':''} (show)`; g.title='click to flash the uncovered regions';
    g.onclick=()=>flashGaps(gaps); el.appendChild(g); }
  el.classList.toggle('warn', warn); }

function toggleWireframe(){ WIREFRAME=!WIREFRAME; const b=$('wireBtn'); if(b) b.classList.toggle('on',WIREFRAME); refreshAll(); }
function toggleJunk(){ JUNK_MODE=!JUNK_MODE; const b=$('junkbox'); if(b) b.classList.toggle('armed',JUNK_MODE); updateSelUI();
  flash(JUNK_MODE?'junk mode ON — n = box all uncovered text, e = add it to selected':'junk mode off'); }
// right-click popover: SHOW the id/text (and path) in auto-selected inputs so you
// can just press Ctrl/Cmd+C — no clipboard API needed (works over SSH http).
function showIdPopover(x,y,idText,pathText,txPath,segTx){ closeCtxMenu();
  const m=document.createElement('div'); m.id='ctxmenu'; m.className='ctxmenu';
  m.style.left=x+'px'; m.style.top=y+'px';
  const mk=(lab,val,sel)=>{ const wrap=document.createElement('div'); wrap.className='ctxrow';
    const l=document.createElement('div'); l.className='ctxlab'; l.textContent=lab; wrap.appendChild(l);
    const inp=document.createElement('input'); inp.className='ctxinp'; inp.readOnly=true; inp.value=val;
    inp.onclick=()=>inp.select(); wrap.appendChild(inp); if(sel) wrap._sel=inp; return wrap; };
  const first=mk('id : text', idText, true); m.appendChild(first);
  m.appendChild(mk('path', pathText));
  // BASELINE: this box's LLM transcript (exact prompt + reply). Shows the path and a
  // ready-to-copy command to open it in the transcript viewer.
  if(txPath) m.appendChild(mk('judge transcript · view cmd', viewCmd(txPath)));
  // the segment call(s) that split THIS box into its children (only if it is split here)
  (segTx||[]).forEach((s)=>m.appendChild(mk('split transcript'+(s.variant?` [${s.variant}]`:'')+' · view cmd', viewCmd(s.path))));
  document.body.appendChild(m);
  const r=m.getBoundingClientRect(); if(r.right>innerWidth) m.style.left=(x-r.width)+'px'; if(r.bottom>innerHeight) m.style.top=(y-r.height)+'px';
  if(first._sel){ first._sel.focus(); first._sel.select(); }   // ready for Ctrl/Cmd+C
  setTimeout(()=>document.addEventListener('mousedown',(e)=>{ if(!m.contains(e.target)) closeCtxMenu(); },{once:true}),0); }
function closeCtxMenu(){ const m=$('ctxmenu'); if(m) m.remove(); }
// draw temporary flash rects of class `cls` over char ranges, auto-removed.
function flashRuns(ranges,cls,ms){ document.querySelectorAll('.'+cls).forEach((e)=>e.remove());
  const MINW=6;   // whitespace/newline gaps are ~0px wide → floor so they're visible
  ranges.forEach((gp)=>{ for(const run of charRuns(gp.start,gp.end)){ const pg=pageEls[run.page]; if(!pg) continue;
    let w=run.x1-run.x0, left=run.x0; if(w<MINW){ left=run.x0-(MINW-w)/2; w=MINW; }   // widen + center thin gaps
    const d=document.createElement('div'); d.className='hl '+cls;
    d.style.left=left+'px'; d.style.top=run.y0+'px'; d.style.width=w+'px'; d.style.height=(run.y1-run.y0)+'px';
    pg.hl.appendChild(d); } });
  return setTimeout(()=>document.querySelectorAll('.'+cls).forEach((e)=>e.remove()), ms); }
// flash ONE piece's region on the PDF (distinct from the blue selection), fade.
let _pieceT=null;
function flashPiece(p){ clearTimeout(_pieceT); _pieceT=flashRuns([p],'pieceflash',2000); }
// flash a SET of boxes — on the PDF (var color) and the tree rows — so you can
// eyeball all co-referents at once. Shared by the variable chip and the FOL
// view's clickable tokens (variables AND symbols).
// NOTE: flashRuns cleanup does .remove() on all '.'+cls, so the PDF class
// (varflash) MUST differ from the tree-row class (varrow) — else it would delete
// the tree row DOM elements.
let _varT=null;
function flashBoxes(boxes, msg){ clearTimeout(_varT);
  document.querySelectorAll('.tree .row.varrow').forEach((r)=>r.classList.remove('varrow'));
  // PDF highlighting distinguishes the TWO cases so you can always tell which box is
  // the actual variable: a box with its OWN span gets a solid fill (varflash); a
  // span-less box (implicit, or a no-span input-evidence) gets only a thin DASHED
  // OUTLINE of its nearest containing span (varflashbox) — "the var lives in here",
  // never a solid fill that competes with the real occurrences.
  const rowIds=new Set(); const ranges=[]; const boxRanges=[];
  boxes.forEach((b)=>{ rowIds.add(b.id); const ps=pieces(b);
    if(ps.length){ ranges.push(...ps); return; }
    let f=parentOf(b.id); while(f && !pieces(f).length){ f=parentOf(f.id); }
    if(f) boxRanges.push(...pieces(f)); });
  _varT=flashRuns(ranges,'varflash',2600);
  const _varT2=flashRuns(boxRanges,'varflashbox',2600);
  rowIds.forEach((id)=>{ const r=[...$('tree').querySelectorAll('.row')].find((x)=>x._id===id); if(r) r.classList.add('varrow'); });
  setTimeout(()=>document.querySelectorAll('.tree .row.varrow').forEach((r)=>r.classList.remove('varrow')), 2600);
  const n=boxes.length, noSpan=boxes.filter((b)=>!pieces(b).length).length;
  if(msg!=null) flash(`${msg}: ${n} occurrence${n===1?'':'s'}${noSpan?` (${noSpan} without a span — shown as a dashed outline of their container)`:''}`); }
// flash ALL occurrences of variable `name` within `scopeBox` (the var chip).
function flashVar(name, scopeBox){ const boxes=[]; walk(scopeBox,(n)=>{ if(CORE.isVariable(n)&&n.var===name) boxes.push(n); }); flashBoxes(boxes, name); }
// flash everything that co-refers with `box` — same variable (in scope) or same
// symbol name (document-wide). Used by the FOL view's clickable tokens.
function flashCoref(box){ if(!box) return; const boxes=CORE.coreferentsOf(ROOT,box,folSymText);
  const nm = CORE.isVariable(box) ? (box.var||'?') : CORE.symNameOf(box,folSymText);
  flashBoxes(boxes, nm); }
// temporarily draw + scroll to the uncovered gap regions on the PDF, then fade.
let _gapT=null;
function flashGaps(gaps){ clearTimeout(_gapT); _gapT=flashRuns(gaps,'gapflash',2500); if(gaps.length) scrollToChar(gaps[0].start); }

// SINGLE SOURCE OF TRUTH for the focus view at the current level.
//  - `level`    : the current level node (outline; ROOT = whole paper)
//  - `children` : its direct children (the blocks painted filled)
//  - `painted`  : the set of blocks shown on screen = the level node (outline) +
//    its direct children (filled). Link visibility keys off this set.
function focusView(){ const level=find(levelId)||ROOT;
  const self = level!==ROOT ? level.id : null;
  const children = level.children.map((c)=>c.id);
  const painted = new Set(children); if(self) painted.add(self);
  return {level, self, children, painted}; }

// A link's arrow is drawn when its TAIL (from) is a painted block at this level
// and we are not at the top level. Showing a link reveals its DEPENDENT (to),
// which gets faint-highlighted (see paintHighlights) so the arrow has a visible
// destination even when the target isn't itself a block at this level.
// arrows are shown ONLY for the SELECTED box: selecting a box with a link draws the
// arrow(s) touching it (outgoing + incoming). No reveal button — the ➜ link badge is
// the "has a link" icon; selecting is what shows the arrow. Click the arrow on the PDF
// to scroll to its target.
function shownLinks(){ if(!selId) return []; return links().filter((l)=>l.from===selId||l.to===selId); }

function paintHighlights(){
  for(const p of Object.values(pageEls)) p.hl.innerHTML='';
  const {level}=focusView();
  // 0) dependents of shown links: the TARGET block of each visible link, painted
  // first (underneath) in a faint tint so it reads as "revealed by a link", not a
  // normal block and not the blue selection. Colored by the link's tail.
  shownLinks().forEach((l)=>{ const t=find(l.to); if(!t) return;
    pieces(t).forEach((p)=>drawRange(p.start,p.end,boxHex(l.from),{dep:true})); });
  // 1) the level box itself: outline only (skip for root = whole paper)
  if(level!==ROOT){ pieces(level).forEach((p)=>drawRange(p.start,p.end,boxHex(level.id),{outline:true})); }
  // 2) its direct children: filled (blended where children overlap)
  const kids=level.children;
  const ranges=[]; kids.forEach((n)=>pieces(n).forEach((p)=>ranges.push({start:p.start,end:p.end,id:n.id})));
  if(ranges.length){
    const pts=new Set(); ranges.forEach((r)=>{pts.add(r.start);pts.add(r.end);});
    const sorted=[...pts].sort((a,b)=>a-b);
    for(let k=0;k<sorted.length-1;k++){
      const s=sorted[k],e=sorted[k+1];
      const cover=ranges.filter((r)=>r.start<=s&&e<=r.end);
      if(!cover.length) continue;
      drawRange(s,e,blendHex(cover.map((r)=>r.id)),{sel: selId&&cover.some((r)=>r.id===selId)});
    }
  }
}
// draw highlight rects for char range [s,e). Fills are kept LIGHT so glyphs
// (esp. math) stay readable under overlaps; selection is shown with a soft
// dashed outline (drawn at edges only, never a solid border over the text).
// opts.outline => current level (grey, see-through); opts.sel => selected child;
// opts.dep => link-dependent reveal.
// Exact per-character rects are BAKED into CHARMETA once after render (see
// bakeCharMeta), so drawing is the fast run-merge: consecutive chars on the same
// line/page coalesce into one rectangle. No per-call layout measurement → fast.
const SEL_OUTLINE='#2563eb';   // same blue as the tree selection (var --accent)
// coalesce chars [s,e) into line-runs: {page,x0,y0,x1,y1}. Chars join the current
// run when they're on the same page AND vertically OVERLAP it (same text line) —
// NOT by "top within 3px", which wrongly split caps/subscripts into many boxes.
function charRuns(s,e){ const runs=[]; let run=null;
  const push=()=>{ if(run){runs.push(run);run=null;} };
  for(let i=s;i<e;i++){ const m=CHARMETA[i]; if(!m){ push(); continue; }
    const top=m.y, bot=m.y+m.h;
    // "same line" is tested against the run's FIRST-char band (bandTop/bandBot),
    // NOT the cumulatively grown y0/y1. Growing y0/y1 lets a tall inline glyph
    // (sub/superscript, big operator) stretch the band downward until the NEXT
    // line's chars overlap it — the run then merges both lines into one
    // full-column bounding box, so a 2-line box bled across the whole paragraph
    // (e.g. b18 appeared to cover "Proof. Suppose…"). The drawn rect still grows
    // y0/y1 so it covers sub/superscripts on the line.
    const overlaps = run && m.page===run.page && top<run.bandBot && bot>run.bandTop;
    if(overlaps){ run.x0=Math.min(run.x0,m.x); run.x1=Math.max(run.x1,m.x+m.w); run.y0=Math.min(run.y0,top); run.y1=Math.max(run.y1,bot); }
    else { push(); run={page:m.page,x0:m.x,y0:top,x1:m.x+m.w,y1:bot,bandTop:top,bandBot:bot}; } }
  push(); return runs; }
function drawRange(s,e,color,opts){ opts=opts||{};
  for(const run of charRuns(s,e)){ const pg=pageEls[run.page]; if(!pg) continue;
    const d=document.createElement('div'); d.className='hl';
    d.style.left=run.x0+'px'; d.style.top=run.y0+'px';
    d.style.width=(run.x1-run.x0)+'px'; d.style.height=(run.y1-run.y0)+'px';
    const rings=[];
    if(opts.outline){ d.style.background='rgba(110,110,110,0.28)'; }  // current level: darker grey fill
    else if(opts.dep){ // link dependent (the arrow TIP target): dashed/striped fill
      // so it reads as "revealed here, not really part of this box".
      d.style.backgroundImage=`repeating-linear-gradient(45deg, ${color}66 0 5px, ${color}1a 5px 10px)`;
      rings.push('inset 0 0 0 1px '+color+'88'); }
    else { d.style.background=color+'55'; }
    if(WIREFRAME){ rings.push(opts.outline ? 'inset 0 0 0 1px rgba(90,90,90,0.7)' : 'inset 0 0 0 1px '+color+'cc'); }
    if(opts.sel) rings.push('inset 0 0 0 2px '+SEL_OUTLINE+'cc');
    if(rings.length) d.style.boxShadow=rings.join(', ');
    pg.hl.appendChild(d); }
}

/* ───────────────── tree panel ───────────────── */
function renderTree(){
  const host=$('tree'); host.innerHTML=''; host.appendChild(treeRow(ROOT,true));
  // up buttons (labelbar + PDF header); shown only when not at top level
  const atRoot=levelId==='root';
  const up=$('upLevel'); if(up) up.style.display = atRoot?'none':'';
  const upP=$('upLevelPdf'); if(upP) upP.style.display = atRoot?'none':'';
}
function label(b){ if(!b) return '(none)'; const ps=pieces(b); if(!ps.length) return '(span)'; const t=CHARS.slice(ps[0].start,ps[0].end).replace(/\s+/g,' ').trim(); return (t.slice(0,30)||'(span)')+(ps.length>1?` …+${ps.length-1}`:''); }
function treeRow(node,isRoot){
  const wrap=document.createElement('div'); const row=document.createElement('div'); row._id=node.id;
  // anything to expand: child boxes OR multiple pieces -> this node folds
  const expandable = node.children.length>0 || pieces(node).length>1;
  const kids=node.children.length>0, collapsed=!!COLLAPSED[node.id];
  row.className='row'+(node.id===selId?' picked':'')+(node.id===levelId?' level':'');
  const tw=document.createElement('span'); tw.className='twist'+(expandable?'':' leaf'); tw.textContent=expandable?(collapsed?'▸':'▾'):'·';
  if(expandable) tw.onclick=(e)=>{e.stopPropagation();COLLAPSED[node.id]=!collapsed;renderTree();};
  if(node.implicit) row.classList.add('implicit');
  if(node.bot) row.classList.add('implicit');   // ⊥ box: render like implicit (no NL span)
  row.appendChild(tw);
  if(!isRoot){const sw=document.createElement('span');sw.className='rswatch';sw.style.background=boxColor(node.id);row.appendChild(sw);}
  const nm=document.createElement('span'); nm.className='rname';
  // a span-less evidence box is shown EXPLICITLY as having no span: ∅ (plus its coref
  // variable, e.g. "∅ v₈"), so it's clearly not a text box like its I/J/T siblings.
  const spanlessEv = isEvidence(node) && !pieces(node).length;
  nm.textContent=isRoot?'paper':(node.bot?('⊥ Lean-only'+(node.botkind?' · '+node.botkind:'')):(node.implicit?'∅ implicit':(spanlessEv?('∅'+(node.var!=null?' '+sub(node.var):'')):label(node)))); row.appendChild(nm);
  // label tag: ONE chip, first.last of the is-a path (symbol token inline if auto-derived).
  if(!isRoot && node.label&&node.label.length){ const lt=document.createElement('span'); lt.className='labeltag';
    lt.textContent=labelTag(node); const ds=derivedSymbol(node);
    lt.title=node.label.join(' → ')+(ds?`  (${ds.reason} — auto)`:''); row.appendChild(lt); }
  // variable name chip (coreference marker) — e.g. v0
  if(!isRoot && CORE.isVariable(node) && node.var!=null){ const vt=document.createElement('span'); vt.className='vartag'; vt.textContent=sub(node.var); vt.title='variable '+node.var+' — click to flash all occurrences';
    vt.onclick=(e)=>{ e.stopPropagation(); flashVar(node.var, CORE.scopeOf(ROOT,node)); }; row.appendChild(vt); }
  // non-logical symbol chip (relation/function/constant) — its resolved name;
  // click flashes all co-referents document-wide (same behavior as the var chip).
  if(!isRoot && CORE.symKind(node)){ const kind=CORE.symKind(node); const nm=CORE.symNameOf(node,folSymText);
    const st=document.createElement('span'); st.className='symtag '+kind; st.textContent=nm;
    st.title=({rel:'relation',fn:'function',con:'constant'}[kind])+' “'+nm+'” — click to flash all occurrences';
    st.onclick=(e)=>{ e.stopPropagation(); flashCoref(node); }; row.appendChild(st); }
  // loose-end marker: ⚠ if this box violates a structural condition (soft flag)
  if(!isRoot){ const iss=boxIssues(node,ROOT); if(iss.length){ const w=document.createElement('span'); w.className='issuemark'; w.textContent='⚠'; w.title=iss.join('; '); row.appendChild(w); } }
  // (The per-node align-status badge was redundant with the faithfulness badge below:
  // for a MAPPED box the only outcomes are faithful / unfaithful, which the ⊢→✓/✗ badge
  // already states. So there is ONE Lean marker — the faithfulness verdict.)
  // BASELINE faithfulness badge: the LLM's per-box verdict. Green ✓ = faithful,
  // red ✗ = not faithful. CLICKING shows the LLM's VERBATIM reason (for both). Boxes
  // with no verdict (commentary / not judged) get no badge — so the tree scans at a
  // glance for what worked vs what didn't.
  if(!isRoot && (node.verdict==='ok'||node.verdict==='notok'||node.verdict==='unknown')){ const v=node.verdict;
    const w=document.createElement('span'); w.className='structbadge sv-'+v;
    w.textContent=(v==='notok'?'✗':v==='ok'?'✓':'?');
    w.style.cursor='pointer'; w.title=(v==='ok'?'faithful':v==='notok'?'NOT faithful':'no verdict (judge output unparseable)')+' — click for the LLM’s reason';
    w.onclick=(e)=>{ e.stopPropagation(); openReasonPopup(node.id); };
    row.appendChild(w); }
  // ROLLED-UP badge: ✗N = N unfaithful boxes somewhere beneath this one (shown even when
  // the parent is collapsed, so the tree scans at a glance). Click → list of them.
  if(!isRoot && node.children && node.children.length){ const bad=unfaithfulBelow(node);
    if(bad.length){ const w=document.createElement('span'); w.className='structbadge sv-rollup';
      w.textContent='✗'+bad.length+' below';
      w.title=`${bad.length} unfaithful box${bad.length>1?'es':''} beneath this one — click to list them`;
      w.onclick=(e)=>{ e.stopPropagation(); openUnfaithfulList(node.id); };
      row.appendChild(w); } }
  // STRUCTURAL-FAITHFULNESS badge: computed by the align run, persisted. Green =
  // structurally ok (necessary conditions hold, ASSUMING atoms faithful); red = a
  // necessary condition is violated (shape / order / var inconsistency) + reason.
  // Distinct from the atom-level human verdict badge below.
  if(!isRoot){ const sv=structuralOf(node); if(sv!=='unset'){
    const w=document.createElement('span'); w.className='structbadge sv-'+sv; w.textContent=(sv==='notok'?'✗':'✓');
    // tooltip: own link → its own reason; a parent → count of problems below it.
    const ownNotok=node.lean&&node.lean.v==='notok';
    const nbad=sv==='notok'&&!ownNotok?notokLinks(node).length:0;
    const why=ownNotok?(node.lean.why||'a necessary condition is violated'):(nbad?`${nbad} structural problem${nbad>1?'s':''} below — click for details`:'a necessary condition is violated');
    // an OK box with its OWN reason (e.g. a ⊥ Lean-only piece = "formal scaffolding")
    // shows that reason, so "ok" is never unexplained — same as the definition's.
    const ownOkWhy=(node.lean&&node.lean.v==='ok'&&node.lean.why)?node.lean.why:'';
    w.title='structural faithfulness: '+(sv==='ok'?('ok — '+(ownOkWhy||'necessary conditions hold, assuming atomic predicates faithful')):'NOT ok — '+why+(ownNotok?' · click for details':''));
    // a notok badge is CLICKABLE → opens the full faithfulness-error popup for the
    // offending link (this box, or the first notok link beneath a rolled-up parent).
    if(sv==='notok'){ w.style.cursor='pointer'; w.onclick=(e)=>{ e.stopPropagation();
      // own notok link → its full error; a parent (notok only via children) → a LIST
      // of its notok descendants, each a one-line summary opening that child's full error.
      if(node.lean&&node.lean.v==='notok') openFaithPopup(node.id); else openFaithList(node.id); }; }
    row.appendChild(w); } }
  // link badge: ➜n outgoing / ⬅n incoming (shown compact on the row itself). Clicking
  // it JUMPS to the linked box (same as a link-row in the ➜ dropdown): a single
  // outgoing link goes straight there; otherwise it opens the dropdown to pick.
  if(!isRoot){ const outs=linksFrom(node.id), ins=linksTo(node.id); const out=outs.length, inc=ins.length;
    if(out||inc){ const lb=document.createElement('span'); lb.className='linkbadge'; lb.style.cursor='pointer';
      lb.textContent=(out?'➜'+out:'')+(out&&inc?' ':'')+(inc?'⬅'+inc:'');
      lb.title=out===1&&!inc?'go to linked box':'links — click to expand';
      lb.onclick=(e)=>{ e.stopPropagation(); if(out===1&&!inc) navToLinkTarget(outs[0].to); else { MOD_OPEN[node.id]=true; renderTree(); } };
      row.appendChild(lb); } }
  // Lean badge: λ (mapped, with count) or ∅ (none). Its COLOR carries the
  // verdict — green=ok, red=not ok, grey=undecidable/unjudged. Leaves are solid,
  // derived parents are outlined. Nothing shows on unmapped boxes.
  if(!isRoot && node.lean){ const lb=document.createElement('span');
    const v=verdictOf(node); const judged=node.verdict!=null&&!(node.children&&node.children.length);
    lb.className='leanbadge '+v+(judged?' leafv':' derived');
    const nsp=leanSpans(node).length;
    lb.textContent=node.lean.none?'∅':('λ'+(nsp>1?nsp:''));
    const vtxt=v==='ok'?'faithful':v==='notok'?'not faithful':'undecidable';
    lb.title=(node.lean.none?'mapped to nothing':(nsp+' Lean span'+(nsp>1?'s':'')+': '+[...new Set(leanSpans(node).map((p)=>p.file.replace(/^lean\//,'')))].join(', ')))+' · '+(judged?'':'derived — ')+vtxt;
    row.appendChild(lb); }
  // (to make this node the current level for nesting, double-click the row)
  if(!isRoot){const del=document.createElement('span');del.className='rdel';del.textContent='✕';del.onclick=(e)=>{e.stopPropagation();deleteBox(node.id);};row.appendChild(del);}
  // single click: select (blue). double click: enter level.
  // while in LINK MODE, a click picks this node as the arrow target instead.
  row.onclick=()=>{ if(isRoot) return;
    if(linkFrom){ stageLink(node.id); return; }
    if(selId!==node.id) recordHist();   // record for back/forward navigation
    selId=node.id; render(); if(pieces(node).length) scrollToChar(pieces(node)[0].start);
    if(node.lean&&!node.lean.none) jumpToLean(node); };
  row.ondblclick=()=>{ enterLevel(node.id); };
  // right-click → context menu: copy id / id+text / path (to point at a box in chat)
  if(!isRoot) row.oncontextmenu=(e)=>{ e.preventDefault(); e.stopPropagation();
    const txt=pieces(node).length?CHARS.slice(pieces(node)[0].start,pieces(node)[0].end).replace(/\s+/g,' ').trim():(node.implicit?'(implicit)':'(no span)');
    const pathIds=[]; let x=node; while(x && x!==ROOT){ pathIds.unshift(x.id); x=parentOf(x.id); }
    showIdPopover(e.clientX,e.clientY,`${node.id}: "${txt}"`, pathIds.join(' › '), node.transcript, node.seg_transcripts); };
  // drag-to-reparent (like a file tree): drag a row onto another → becomes its child
  if(!isRoot) row.draggable=true;
  row.addEventListener('dragstart',(e)=>{ e.stopPropagation(); DRAG_ID=node.id; e.dataTransfer.effectAllowed='move'; try{e.dataTransfer.setData('text/plain',node.id);}catch(_){} });
  row.addEventListener('dragend',()=>{ DRAG_ID=null; [...$('tree').querySelectorAll('.droptgt,.dropbad')].forEach((x)=>x.classList.remove('droptgt','dropbad')); });
  row.addEventListener('dragover',(e)=>{ if(!DRAG_ID||DRAG_ID===node.id) return; e.preventDefault();
    const ok=canMove(DRAG_ID,node.id).ok; e.dataTransfer.dropEffect=ok?'move':'none';
    row.classList.toggle('droptgt',ok); row.classList.toggle('dropbad',!ok); });
  row.addEventListener('dragleave',()=>{ row.classList.remove('droptgt','dropbad'); });
  row.addEventListener('drop',(e)=>{ e.preventDefault(); e.stopPropagation(); row.classList.remove('droptgt','dropbad');
    if(DRAG_ID&&DRAG_ID!==node.id) moveBox(DRAG_ID,node.id); DRAG_ID=null; });
  wrap.appendChild(row);
  // MODIFIER ROWS (pieces / links / lean spans) — collapsed by default behind a
  // one-line summary chip "◇p ➜o ⬅i λs"; click the chip to expand the details.
  // modrows (pieces / links / lean summary) are the box's OWN info — show them whenever
  // the row is rendered, regardless of the box's collapse state (collapse hides the
  // box's CHILDREN, below, not its own link-navigation). Gating these by `collapsed`
  // was the bug: a box that wasn't the current level hid its own ➜ link dropdown.
  if(!isRoot){
    const multiPieces = pieces(node).length>1;
    const ls=[...linksFrom(node.id).map((l)=>({l,dir:'out',other:l.to})),
              ...linksTo(node.id).map((l)=>({l,dir:'in',other:l.from}))];
    const outN=linksFrom(node.id).length, inN=linksTo(node.id).length;
    const sp=leanSpans(node);
    const parts=[];
    if(multiPieces) parts.push(['◇',pieces(node).length]);
    if(outN) parts.push(['➜',outN]); if(inN) parts.push(['⬅',inN]);
    if(sp.length) parts.push(['λ',sp.length]);
    if(parts.length){
      const open=!!MOD_OPEN[node.id];
      const sum=document.createElement('div'); sum.className='modrows modsum';
      const tw=document.createElement('span'); tw.className='twist'; tw.textContent=open?'▾':'▸'; sum.appendChild(tw);
      const lab=document.createElement('span'); lab.className='modsumlab'; lab.textContent=parts.map(([g,n])=>g+n).join('  '); sum.appendChild(lab);
      sum.onclick=(e)=>{ e.stopPropagation(); MOD_OPEN[node.id]=!open; renderTree(); };
      wrap.appendChild(sum);
      if(open){
        // pieces
        if(multiPieces){ const pb=document.createElement('div'); pb.className='modrows modsub';
          pieces(node).forEach((p,pi)=>{ const pr=document.createElement('div'); pr.className='row piecerow';
            const pad=document.createElement('span');pad.className='twist leaf';pad.textContent='◦';pr.appendChild(pad);
            const dot=document.createElement('span');dot.className='pcmark';dot.style.color=boxColor(node.id);dot.textContent='◇';pr.appendChild(dot);
            const t=document.createElement('span');t.className='rname';t.textContent=`piece ${pi+1}: ${CHARS.slice(p.start,p.end).replace(/\s+/g,' ').trim().slice(0,20)||'(span)'}`;pr.appendChild(t);
            const del=document.createElement('span');del.className='rdel';del.textContent='✕';del.title='remove this piece';del.onclick=(e)=>{e.stopPropagation();removePiece(node.id,pi);};pr.appendChild(del);
            pr.onclick=()=>{selId=node.id;render();scrollToChar(p.start);flashPiece(p);}; pb.appendChild(pr); });
          wrap.appendChild(pb); }
        // links
        if(ls.length){ const lbx=document.createElement('div'); lbx.className='modrows modsub';
          ls.forEach(({l,dir,other})=>{ const lr=document.createElement('div'); lr.className='row linkrow'+(dir==='in'?' incoming':'');
            const pad=document.createElement('span');pad.className='twist leaf';pad.textContent='·';lr.appendChild(pad);
            const dot=document.createElement('span');dot.className='pcmark';dot.style.color=boxColor(l.from);dot.textContent=dir==='out'?'➜':'⬅';lr.appendChild(dot);
            const t=document.createElement('span');t.className='rname';t.textContent=(dir==='out'?'to ':'from ')+label(find(other));lr.appendChild(t);
            const del=document.createElement('span');del.className='rdel';del.textContent='✕';del.title='delete link';del.onclick=(e)=>{e.stopPropagation();removeLink(l.from,l.to);refreshAll();};lr.appendChild(del);
            lr.onclick=()=>navToLinkTarget(other); lbx.appendChild(lr); });
          wrap.appendChild(lbx); }
        // lean spans
        if(sp.length){ const lbx=document.createElement('div'); lbx.className='modrows modsub';
          sp.forEach((p,si)=>{ const lr=document.createElement('div'); lr.className='row leanrow';
            const pad=document.createElement('span');pad.className='twist leaf';pad.textContent='·';lr.appendChild(pad);
            const dot=document.createElement('span');dot.className='pcmark';dot.style.color='#2c7a4b';dot.textContent='λ';lr.appendChild(dot);
            const t=document.createElement('span');t.className='rname';t.textContent=p.file.replace(/^lean\//,'')+` [${p.start}–${p.end}]`;lr.appendChild(t);
            const del=document.createElement('span');del.className='rdel';del.textContent='✕';del.title='remove this Lean span';del.onclick=(e)=>{e.stopPropagation();removeLeanSpan(node.id,si);};lr.appendChild(del);
            lr.onclick=async()=>{ selId=node.id; render(); await showLeanFile(p.file); paintLeanHighlights();
              const el=[...$('leanCode').querySelectorAll('.lean-src')].reverse().find((s)=>+s.dataset.start<=p.start); if(el) el.scrollIntoView({block:'center',behavior:'smooth'}); };
            lbx.appendChild(lr); });
          wrap.appendChild(lbx); }
      }
    }
  }
  if(kids && !collapsed){const box=document.createElement('div');box.className='children';node.children.forEach((c)=>box.appendChild(treeRow(c,false)));wrap.appendChild(box);}
  return wrap;
}
function scrollToChar(i){ const m=CHARMETA[i]; if(!m)return; const pg=pageEls[m.page]; if(!pg)return; $('pdfScroll').scrollTo({top:Math.max(0,pg.wrap.offsetTop+m.y-80),behavior:'smooth'}); }

/* ───────────────── ui glue ───────────────── */
function updateSelUI(){
  const mk=$('mkbox'),ex=$('extendbox'),rm=$('removebox'),lk=$('linkbox'),ck=$('confirmlink'),info=$('selinfo');
  const box=selId&&find(selId);
  // link button: idle → "link"; armed → "cancel". A separate confirm button
  // appears while armed and is only enabled once a target is staged.
  if(lk){ lk.disabled=!selId&&!linkFrom; lk.classList.toggle('armed',!!linkFrom);
    lk.innerHTML=linkFrom?'✕ cancel <kbd>Esc</kbd>':'&#10137; link <kbd>l</kbd>'; }
  if(ck){ ck.style.display=linkFrom?'':'none'; ck.disabled=!linkTo;
    ck.innerHTML=linkTo?('✓ confirm → “'+label(find(linkTo))+'” <kbd>↵</kbd>'):'✓ confirm (pick a target)'; }
  if(linkFrom){ info.textContent=linkTo
      ? `link “${label(find(linkFrom))}” → “${label(find(linkTo))}” · ↵ confirm · click another to change · Esc cancel`
      : `linking from “${label(find(linkFrom))}” · click/scroll to a target node · Esc cancel`;
    mk.disabled=true; ex.disabled=true; rm.disabled=true; return; }
  if(curSel){ const inLvl=withinLevel(curSel.start,curSel.end);     // selection must stay inside the level
    mk.disabled=!inLvl; ex.disabled=!box||!inLvl;
    const overlaps=box&&pieces(box).some((p)=>curSel.start<p.end&&curSel.end>p.start); rm.disabled=!overlaps;
    info.textContent=inLvl?'':'selection is outside the current level';
  } else if(JUNK_MODE){ mk.disabled=false; ex.disabled=!box; rm.disabled=true;  // junk mode: n/e act without a text selection
  } else { mk.disabled=true; ex.disabled=true; rm.disabled=true; info.textContent=''; }
  updateLeanUI(); updateLabelUI();
}
// Label picker. The labelbar holds a FIXED-SIZE chip (never changes row height);
// clicking it opens an OVERLAY popover with the cascade of dropdowns. The chip
// shows the top-level label (or "label…"); issues go to the bottom status bar.
function topSlots(parentBox){ const paths=allowedLabelPaths(parentBox); if(!paths) return null;
  return [...new Set(paths.map((p)=>p[0]))]; }   // distinct first-level choices
function updateLabelUI(){ const chip=$('labelChip'); if(!chip) return;
  const box=selId&&find(selId);
  const slots=box?topSlots(parentOf(box.id)):null;
  chip.disabled=!box||!slots;
  if(!box){ chip.textContent='label…'; chip.classList.remove('set'); }
  else if(!slots){ chip.textContent='label parent first'; chip.classList.remove('set'); }
  else if(box.label&&box.label.length){ chip.textContent=labelTag(box); chip.classList.add('set'); chip.title=box.label.join(' → '); }
  else { chip.textContent='label…'; chip.classList.remove('set'); chip.title=''; }
  // count field: shown only for labels that require a declared arity (inputs,
  // conditions, relation, function-application).
  const cw=$('countWrap'), ci=$('countInput');
  if(cw){ const cslot=box&&box.label&&COUNTED_SLOT[labelConcrete(box.label)];
    if(cslot){ cw.style.display=''; cw.title='declared number of '+cslot+'s';
      const cur=box.count!=null?String(box.count):'';
      ci.innerHTML='<option value="">#…</option>'+Array.from({length:11},(_,i)=>`<option value="${i}"${String(i)===cur?' selected':''}>${i}</option>`).join('');
      ci.value=cur; }
    else cw.style.display='none'; }
  // variable dropdown (coreference by same var within scope) — only for variables.
  // offers v0..v9 formatted as v₀..v₉, plus any var already used in this scope.
  const vw=$('varWrap'), vi=$('varInput');
  if(vw){ if(box&&CORE.isVariable(box)){ vw.style.display='';
      const used=Object.keys(CORE.varsInScope(ROOT, CORE.scopeOf(ROOT,box)));
      const opts=[...new Set(['v0','v1','v2','v3','v4','v5','v6','v7','v8','v9',...used,...(box.var?[box.var]:[])])];
      const cur=box.var!=null?box.var:'';
      vi.innerHTML='<option value="">var…</option>'+opts.map((o)=>`<option value="${o}"${o===cur?' selected':''}>${sub(o)}</option>`).join('');
      vi.value=cur; }
    else vw.style.display='none'; }
  // symbol identity picker (relation/function/constant/name) — a plain dropdown
  // of existing symbols OF THE SAME KIND (document-wide). Pick one → coreference;
  // choose "+ new name…" → prompt for a custom name. The default (span slug) is
  // shown as a disabled hint; current authored name is pre-selected.
  const sw=$('symWrap'), si=$('symInput'), se=$('symEdit');
  // don't rebuild the picker while the inline name editor is open (mid-edit)
  if(sw && !(se && se.style.display!=='none')){ const kind=box&&CORE.symKind(box);
    if(kind){ sw.style.display=''; sw.title='symbol identity ('+({rel:'relation',fn:'function',con:'constant'}[kind])+') — same name = same symbol document-wide';
      // a symbol ALWAYS has a resolved name (authored box.sym, else span slug),
      // and symNamesOfKind includes it — so it's just one of the options and is
      // pre-selected. No "default" entry, no duplicate.
      const names=CORE.symNamesOfKind(ROOT,kind,folSymText);
      const cur=CORE.symNameOf(box,folSymText);   // always non-empty
      const ncor=CORE.coreferentsOf(ROOT,box,folSymText).length;
      // existing names (pick = coreference this box), then two explicit actions:
      // NEW (name this box only) and RENAME (rename the whole symbol group).
      const opts=names.map((n)=>`<option value="${n.replace(/"/g,'&quot;')}"${n===cur?' selected':''}>${n}</option>`);
      opts.push('<option value="__new__">＋ new name (this one only)…</option>');
      opts.push(`<option value="__rename__">✎ rename “${cur.replace(/"/g,'&quot;')}” everywhere (${ncor})…</option>`);
      si.innerHTML=opts.join('');
      si.value=cur; si.style.display=''; if(se) se.style.display='none';
    } else sw.style.display='none'; }
  // FOL button: shown for a labelled formula / term / definition / theorem box
  const fb=$('folBtn');
  if(fb){ const c=box&&labelConcrete(box.label);
    const folable = c && (c==='definition'||c==='theorem'||c==='statement'||isFormulaish(box)||canonPath(c).includes('term'));
    fb.style.display = folable ? '' : 'none'; }
  // status-bar issue note for the selected box
  const ls=$('labelStatus'); if(ls){ const iss=box?boxIssues(box,ROOT):[]; ls.textContent=iss.length?('⚠ '+iss.join('; ')):''; ls.classList.toggle('warn',!!iss.length); }
  if(labelPopOpen) buildLabelPop();            // keep an open popover in sync
}
// is a box renderable to a formula (used for the FOL button). mirrors core.
function isFormulaish(box){ const c=labelConcrete(box&&box.label); return c && (c==='formula'||c==='body'||canonPath(c).includes('formula')); }

/* ───────────────── FOL view (right pane, shares Lean's slot) ───────────────── */
// a symbol box's printed name: its highlighted span text, slugified (spaces →
// underscores). Implicit boxes have no span → core substitutes ∅.
function folSymText(x){ const ps=pieces(x); if(!ps.length) return '∅'; return CHARS.slice(ps[0].start,ps[0].end).replace(/\s+/g,' ').trim().replace(/ /g,'_'); }
// render a token list (from core.toFOL) to a DOM fragment: one <span.ftok.KIND>
// per token, variables carry a real <sub> subscript. `impl` tokens get a dotted
// underline (implicit ∅ symbol).
function folTokensEl(tokens){ const frag=document.createDocumentFragment();
  // match '(' to its ')' within THIS token list (a balanced-paren stack), so
  // hovering a bracket can highlight its partner. els[i] fills in below.
  const els=new Array(tokens.length); const pair={}; const stack=[];
  tokens.forEach((t,i)=>{ if(t.t==='punct'&&t.s==='('){ stack.push(i); }
    else if(t.t==='punct'&&t.s===')'&&stack.length){ const o=stack.pop(); pair[o]=i; pair[i]=o; } });
  tokens.forEach((t,i)=>{ const sp=document.createElement('span'); sp.className='ftok '+t.t+(t.impl?' impl':'');
    if(t.t==='var'){ const m=/^([A-Za-z]+)(\d+)$/.exec(t.s);
      if(m){ sp.appendChild(document.createTextNode(m[1])); const su=document.createElement('sub'); su.textContent=m[2]; sp.appendChild(su); }
      else sp.textContent=t.s; }
    else sp.textContent=t.s;
    els[i]=sp;
    // bracket: on hover, highlight both this and its matching partner
    if(pair[i]!=null){ sp.classList.add('paren');
      sp.onmouseenter=()=>{ sp.classList.add('parenhi'); const o=els[pair[i]]; if(o) o.classList.add('parenhi'); };
      sp.onmouseleave=()=>{ sp.classList.remove('parenhi'); const o=els[pair[i]]; if(o) o.classList.remove('parenhi'); }; }
    // identity tokens (var/rel/fn/con that came from a real box) are clickable:
    // hover shows what will flash, click flashes all co-referents (PDF + tree) —
    // exactly like the variable chip in the tree — AND lights up every matching
    // token in the FOL view itself (so purely-implicit vars like a ∀-bound entry
    // var, which have no PDF span, are still visibly highlighted where they live:
    // in the formula). The key groups co-referents: vars by name, syms by kind+name.
    if(t.box && (t.t==='var'||t.t==='rel'||t.t==='fn'||t.t==='con')){ sp.classList.add('clk');
      const kindName={var:'variable',rel:'relation',fn:'function',con:'constant'}[t.t];
      const key=(t.t==='var'?'v':t.t)+':'+t.s; sp.dataset.folkey=key;
      sp.title='select & jump to this '+kindName+' box “'+t.s+'” (and flash all its occurrences)';
      // SELECT the exact box this token came from (selectBox expands its ancestors
      // and scrolls the tree to it), scroll the PDF to its span, then flash all
      // co-referents (PDF + tree + Lean) and light up matching FOL tokens.
      sp.onclick=(e)=>{ e.stopPropagation(); const b=find(t.box);
        if(b){ selectBox(t.box); if(pieces(b).length) scrollToChar(pieces(b)[0].start); flashCoref(b); flashLean(b); }
        flashFolKey(key); }; }
    frag.appendChild(sp); });
  return frag; }
// light up every identity token in the FOL view that shares `key` (same var
// name / same symbol), pulsing briefly. Complements flashCoref (PDF + tree) so
// implicit-only variables are still visible where they appear — in the formula.
let _folKeyT=null;
function flashFolKey(key){ clearTimeout(_folKeyT); const host=$('folView'); if(!host) return;
  host.querySelectorAll('.ftok.folkeyhi').forEach((e)=>e.classList.remove('folkeyhi'));
  host.querySelectorAll('.ftok[data-folkey="'+(window.CSS&&CSS.escape?CSS.escape(key):key)+'"]').forEach((e)=>e.classList.add('folkeyhi'));
  _folKeyT=setTimeout(()=>host.querySelectorAll('.ftok.folkeyhi').forEach((e)=>e.classList.remove('folkeyhi')), 2600); }
// a colored formula block from tokens
function folFormulaBlock(tokens){ const d=document.createElement('div'); d.className='folformula'; d.appendChild(folTokensEl(tokens)); return d; }
// signature block: a legend + one row per kind (relations/functions/constants/
// variables), each entry a colored chip "name/arity".
function folSigBlock(sig){ const wrap=document.createElement('div');
  const legend=document.createElement('div'); legend.className='follegend';
  [['rel','relation'],['fn','function'],['con','constant'],['var','variable'],['logic','logical']].forEach(([k,lab])=>{
    const s=document.createElement('span'); const i=document.createElement('i'); i.className='ftok '+k;
    i.style.background={rel:'#2563eb',fn:'#0e8a5f',con:'#c2740a',var:'#7a4fd0',logic:'#111'}[k];
    s.appendChild(i); s.appendChild(document.createTextNode(lab)); legend.appendChild(s); });
  wrap.appendChild(legend);
  const rows=[['relations',sig.rel,'rel'],['functions',sig.fn,'fn'],['constants',sig.con,'con']];
  rows.forEach(([lab,obj,kind])=>{ const row=document.createElement('div'); row.className='folsigrow';
    const k=document.createElement('span'); k.className='k'; k.textContent=lab; row.appendChild(k);
    const v=document.createElement('span'); v.className='v';
    const ents=Object.entries(obj);
    if(!ents.length){ const e=document.createElement('span'); e.className='folsigchip'; e.style.opacity='.5'; e.textContent='—'; v.appendChild(e); }
    else ents.forEach(([nm,ar])=>{ const c=document.createElement('span'); c.className='folsigchip clk';
      const nmel=document.createElement('span'); nmel.className='ftok '+kind; nmel.textContent=nm; c.appendChild(nmel);
      const a=document.createElement('span'); a.className='ar'; a.textContent='/'+ar; c.appendChild(a);
      c.title='flash all occurrences of this '+({rel:'relation',fn:'function',con:'constant'}[kind]);
      c.onclick=()=>flashSym(kind,nm); v.appendChild(c); });
    row.appendChild(v); wrap.appendChild(row); });
  // variables row (no arity)
  const vr=document.createElement('div'); vr.className='folsigrow';
  const vk=document.createElement('span'); vk.className='k'; vk.textContent='variables'; vr.appendChild(vk);
  const vv=document.createElement('span'); vv.className='v'; const vars=[...sig.vars];
  if(!vars.length){ const e=document.createElement('span'); e.className='folsigchip'; e.style.opacity='.5'; e.textContent='—'; vv.appendChild(e); }
  else vars.forEach((nm)=>{ const c=document.createElement('span'); c.className='folsigchip clk';
    c.appendChild(folTokensEl([{t:'var',s:nm}])); c.title='flash all occurrences of variable '+nm;
    c.onclick=()=>flashSymVar(nm); vv.appendChild(c); });
  vr.appendChild(vv); wrap.appendChild(vr);
  // DEFINED abbreviations row: condition-guarded definienda — NOT primitives of
  // the language (eliminable, like δ-reduction). Shown separately so the rows
  // above stay the irreducible dictionary. Dashed chips to read as "derived".
  const def=Object.entries(sig.defined||{});
  if(def.length){ const dr=document.createElement('div'); dr.className='folsigrow';
    const dk=document.createElement('span'); dk.className='k'; dk.textContent='defined'; dk.title='condition-guarded abbreviations (not primitive symbols — they unfold to their body)'; dr.appendChild(dk);
    const dv=document.createElement('span'); dv.className='v';
    def.forEach(([nm,ar])=>{ const c=document.createElement('span'); c.className='folsigchip clk defined';
      const nmel=document.createElement('span'); nmel.className='ftok rel'; nmel.textContent=nm; c.appendChild(nmel);
      const a=document.createElement('span'); a.className='ar'; a.textContent='/'+ar; c.appendChild(a);
      c.title='defined abbreviation (guarded by its conditions; unfolds to its body) — click to flash occurrences';
      c.onclick=()=>flashSym('rel',nm); dv.appendChild(c); });
    dr.appendChild(dv); wrap.appendChild(dr); }
  return wrap; }
// flash all boxes of a given symbol kind+name (sig chip click). Document-wide.
function flashSym(kind,name){ const boxes=[]; walk(ROOT,(n)=>{ if(CORE.symKind(n)===kind && CORE.symNameOf(n,folSymText)===name) boxes.push(n); }); flashBoxes(boxes,name); flashFolKey(kind+':'+name); }
// flash all boxes of a variable name — within the FOL target's scope (sig chip).
function flashSymVar(name){ const box=folTargetId()&&find(folTargetId()); if(!box) return;
  const sc=CORE.scopeOf(ROOT,box); const boxes=[]; walk(sc,(n)=>{ if(CORE.isVariable(n)&&n.var===name) boxes.push(n); }); flashBoxes(boxes,name); flashFolKey('v:'+name); }
// which box the FOL tab is showing: the pinned box if pinned, else the selection.
function folTargetId(){ return FOL_PIN || levelId; }
// one rendered-formula item: colored tokens. Individual identity tokens are
// clickable (flash co-referents); the block itself is not a select target.
function folItemBlock(item){ const d=document.createElement('div'); d.className='folformula';
  d.appendChild(folTokensEl(item.tokens)); return d; }
// a list of items under a part label. Normally each item is its own block
// (conditions, body). INLINE parts (inputs — just variables) flow on one line,
// comma-separated, like the signature's variables row, to avoid wasted space.
function folPartBlock(label,items,inline){ const blk=document.createElement('div'); blk.className='folpart';
  const pl=document.createElement('div'); pl.className='pl'; pl.textContent=label+(items.length>1?' ('+items.length+')':''); blk.appendChild(pl);
  if(inline){ const row=document.createElement('div'); row.className='folformula folinline';
    items.forEach((it,i)=>{ if(i){ const c=document.createElement('span'); c.className='ftok punct'; c.textContent=', '; row.appendChild(c); }
      row.appendChild(folTokensEl(it.tokens)); }); blk.appendChild(row); }
  else items.forEach((it)=>blk.appendChild(folItemBlock(it)));
  return blk; }
// ───────── right-bottom panel: 3 tabs (Selection / Level / All levels) ─────────
let RTAB='sel';
function setRTab(t){ RTAB=t;
  $('rtabSel').classList.toggle('active',t==='sel');
  $('rtabLevel').classList.toggle('active',t==='level');
  $('rtabAll').classList.toggle('active',t==='all');
  for(const id of ['folPin','folAlign']){ const b=$(id); if(b) b.style.display=(t==='sel'?'':'none'); }
  renderRight(); }
function renderRight(){ if(RTAB==='level') return renderLevelTab(); if(RTAB==='all') return renderAllTab(); return renderFol(); }
// count leaf verdicts in a tree (derived parents don't carry a verdict).
function countLeaves(tree){ const c={ok:0,notok:0,unknown:0,comm:0,judged:0,leaves:0};
  (function w(n){ const leaf=!(n.children&&n.children.length);
    if(leaf){ c.leaves++; if(labelConcrete(n.label)==='commentary') c.comm++;
      const v=n.verdict; if(v==='ok'){c.ok++;c.judged++;} else if(v==='notok'){c.notok++;c.judged++;} else if(v==='unknown'){c.unknown++;c.judged++;} }
    (n.children||[]).forEach(w); })(tree);
  return c; }
function statRow(host,label,val,color){ const d=document.createElement('div'); d.className='ffield';
  const k=document.createElement('span'); k.className='fk'; k.textContent=label; d.appendChild(k);
  const v=document.createElement('span'); v.className='fv'; v.textContent=val; if(color)v.style.color=color; d.appendChild(v); host.appendChild(d); }
function renderLevelTab(){ const host=$('folView'); if(!host) return; host.innerHTML='';
  const title=$('rightFolTitle'); if(title) title.textContent='level '+CUR_LEVEL+' · stats';
  const c=countLeaves(ROOT);
  const h=document.createElement('div'); h.className='fverdict fv-notok'; h.style.background='#2a2118'; h.style.color='#ffcf99'; h.style.borderLeftColor='#ff9f43';
  h.textContent=`level ${CUR_LEVEL}: ${c.notok} unfaithful / ${c.judged} judged`; host.appendChild(h);
  statRow(host,'✓ faithful', c.ok, '#4ade80');
  statRow(host,'✗ unfaithful', c.notok, '#fca5a5');
  statRow(host,'? unknown', c.unknown, '#fcd34d');
  statRow(host,'· commentary', c.comm, '#b6bcc6');
  statRow(host,'judged leaves', c.judged);
  statRow(host,'total leaves', c.leaves);
  // every ✗ box at this level (leaves + expanded boxes that kept their own ✗), clickable.
  const bad=unfaithfulBelow(ROOT);
  if(bad.length){ const bl=document.createElement('div'); bl.className='freasonlabel'; bl.textContent=`unfaithful boxes (${bad.length})`; host.appendChild(bl);
    bad.forEach((n)=>{ const row=document.createElement('div'); row.className='faithrow';
      const p=document.createElement('div'); p.className='frpath'; p.textContent=locPath(ROOT,n)||n.id; row.appendChild(p);
      const t=document.createElement('div'); t.className='frname'; t.textContent=n.id+' · '+label(n)+((n.children&&n.children.length)?'  (expanded)':''); row.appendChild(t);
      row.onclick=()=>{ selectBox(n.id); openReasonPopup(n.id); };
      host.appendChild(row); }); }
  // the SEGMENTATION calls that built this level (server sends only depth < level), grouped
  // by depth: "depth d" splits depth-d boxes into the boxes of level d+1. One row per
  // split box; the row for the selected box (or its nearest split ancestor) is highlighted.
  const segs=(ROOT && ROOT._segment_transcripts) || [];
  const lab=document.createElement('div'); lab.className='freasonlabel'; lab.textContent=`segmentation calls that built level ${CUR_LEVEL} (${segs.length})`; host.appendChild(lab);
  if(!segs.length){ const n=document.createElement('div'); n.className='folnone';
    n.textContent=CUR_LEVEL===0?'none — level 0 is the root box judged as-is (no split). Its judge transcript: right-click the box.':'(none found for this level)';
    host.appendChild(n); }
  let hi=null; for(let x=selId&&find(selId); x; x=parentOf(x.id)){ if(x.seg_transcripts){ hi=x.id; break; } }
  let lastD=-1, hiEl=null;
  segs.forEach((s)=>{
    if(s.depth!==lastD){ lastD=s.depth; const g=document.createElement('div'); g.className='seggroup';
      g.textContent=`depth ${s.depth} → level ${s.depth+1}`; host.appendChild(g); }
    const b=find(s.box); const row=document.createElement('div'); row.className='segrow'+(s.box===hi?' hi':'');
    const t=document.createElement('div'); t.className='segname';
    t.textContent=s.box+(b?' · '+labelTag(b)+' · '+label(b):'')+(s.variant?`  [${s.variant}]`:'');
    t.title='select this box'; t.onclick=()=>{ if(b) selectBox(s.box); }; row.appendChild(t);
    const i=document.createElement('input'); i.className='ctxinp'; i.readOnly=true; i.value=viewCmd(s.path); i.title=s.path; i.onclick=()=>i.select(); row.appendChild(i);
    host.appendChild(row); if(s.box===hi&&!hiEl) hiEl=row; });
  if(hiEl) hiEl.scrollIntoView({block:'nearest'});
}
function viewCmd(p){ return 'python3 '+(BASEDIR?BASEDIR.replace(/\/$/,'')+'/':'')+'view_transcript.py '+p; }
async function renderAllTab(){ const host=$('folView'); if(!host) return; host.innerHTML='';
  const title=$('rightFolTitle'); if(title) title.textContent='all levels · stats';
  const note=document.createElement('div'); note.className='folnone'; note.textContent='summarizing all levels…'; host.appendChild(note);
  let levels=currentLevels();   // this run's levels (or the global fallback below)
  if(!levels){ try{ levels=await fetch('/levels').then((r)=>r.ok?r.json():[]); }catch(_){ levels=[]; } }
  const rows=[];
  for(const L of levels){ const t=await fetchTreeForLevel(L); if(t) rows.push({L, ...countLeaves(t)}); }
  if(RTAB!=='all') return;   // tab changed while loading
  host.innerHTML='';
  const lab=document.createElement('div'); lab.className='freasonlabel'; lab.textContent='unfaithful / judged, per level'; host.appendChild(lab);
  rows.forEach((r)=>{ statRow(host,'level '+r.L, `${r.notok} ✗  /  ${r.judged} judged   ( ${r.ok} ✓, ${r.unknown} ?, ${r.comm} comm )`, r.notok?'#fca5a5':'#4ade80'); });
  const hint=document.createElement('div'); hint.className='folnone'; hint.style.marginTop='8px'; hint.textContent='pick a level in the header dropdown to inspect its boxes.'; host.appendChild(hint);
}

// render the FOL-tab target box into #folView (only when the FOL tab is active).
function renderFol(){ const host=$('folView'); if(!host) return;
  host.innerHTML=''; const tid=folTargetId(); const box=tid&&tid!=='root'?find(tid):null;
  const title=$('rightFolTitle');
  const pinBtn=$('folPin'); if(pinBtn){ pinBtn.classList.toggle('on',!!FOL_PIN); pinBtn.disabled=!FOL_PIN&&(levelId==='root');
    pinBtn.textContent=FOL_PIN?'📌 pinned':'📍 pin'; pinBtn.title=FOL_PIN?'unpin — follow the current level again':'pin this box (level changes won’t change the FOL)'; }
  if(!box){ if(title) title.textContent='(enter a level)';
    const n=document.createElement('div'); n.className='folnone'; n.textContent='Enter a level (double-click a box) to see its FOL.'; host.appendChild(n); return; }
  if(title) title.textContent=(FOL_PIN?'📌 ':'')+(box.label?labelTag(box):box.id)+' · '+label(box);
  const v=CORE.folView(ROOT,box,folSymText);
  const H=(t)=>{ const d=document.createElement('div'); d.className='follabel'; d.textContent=t; host.appendChild(d); };
  if(v.kind==='none'){ const n=document.createElement('div'); n.className='folnone'; n.textContent=v.reason; host.appendChild(n); return; }
  if(v.kind==='error'){ const e=document.createElement('div'); e.className='folerr';
    const h=document.createElement('div'); h.className='eh'; h.textContent='⚠ No formula — fix '+v.issues.length+' issue'+(v.issues.length>1?'s':'')+' first:'; e.appendChild(h);
    v.issues.forEach((it)=>{ const r=document.createElement('div'); r.className='er';
      const et=document.createElement('span'); et.className='et'; et.textContent=it.id+' ['+it.tag+']: '; r.appendChild(et);
      r.appendChild(document.createTextNode(it.msgs.join('; ')));
      r.onclick=()=>{ selectBox(it.id); const b=find(it.id); if(b&&pieces(b).length) scrollToChar(pieces(b)[0].start); };
      e.appendChild(r); }); host.appendChild(e); return; }
  if(v.kind==='group'){ if(!v.parts.length){ const n=document.createElement('div'); n.className='folnone'; n.textContent='(empty organizer)'; host.appendChild(n); return; }
    v.parts.forEach((p)=>{ const m=document.createElement('div'); m.className='folmember';
      const mh=document.createElement('div'); mh.className='mh'; mh.textContent=p.label+' · '+p.id; mh.onclick=()=>selectBox(p.id); m.appendChild(mh);
      const sv=p.view;
      if(sv.kind==='formula') m.appendChild(folItemBlock({tokens:sv.tokens}));
      else if(sv.kind==='parts'||sv.kind==='list'){ const w=document.createElement('div'); w.className='folnone'; w.textContent=(sv.title||'')+' — select to expand'; m.appendChild(w); }
      else if(sv.kind==='group'){ const w=document.createElement('div'); w.className='folnone'; w.textContent=sv.title+' — select to expand'; m.appendChild(w); }
      else if(sv.kind==='error'){ const w=document.createElement('div'); w.className='folnone'; w.style.color='#c0392b'; w.textContent='⚠ has issues (select to see)'; m.appendChild(w); }
      else { const w=document.createElement('div'); w.className='folnone'; w.textContent=sv.reason; m.appendChild(w); }
      host.appendChild(m); });
    return; }
  if(v.kind==='parts'){ v.parts.forEach((p)=>host.appendChild(folPartBlock(p.label,p.items,p.inline)));
    H('signature'); host.appendChild(folSigBlock(v.sig)); return; }
  if(v.kind==='list'){ host.appendChild(folPartBlock(v.title,v.items,v.inline));
    H('signature'); host.appendChild(folSigBlock(v.sig)); return; }
  // single formula
  H('formula'); host.appendChild(folItemBlock({tokens:v.tokens}));
  H('signature'); host.appendChild(folSigBlock(v.sig)); }

/* ───────── Lean alignment (⟳ align Lean) ───────── */
// fetch the alignment of the current FOL-tab box against its Lean decl and render
// it into #folView. The first call may take a while (Lean elaboration); cached after.
const ALIGN_MK={match:'✓',leaf:'●',mismatch:'✗',unmapped:'⦸',typed:'⊤',skipped:'·'};
// box id → {status, lean, note} from the last alignment run; drives tree badges.
let ALIGN_STATUS={};
function stampAlign(n){ if(n&&n.fol) ALIGN_STATUS[n.fol]={status:n.status,lean:n.lean,note:n.note};
  (n&&n.children||[]).forEach(stampAlign); }
function clearAlignStatus(){ ALIGN_STATUS={}; renderTree(); }
// STRUCTURAL FAITHFULNESS: given an align result, write a per-box structural verdict
// onto the boxes it judged — `box.structural = {v:'ok'|'notok', why}`. This is
// faithfulness ASSUMING the atomic predicates (constants/relations/functions) are
// faithful: align checks the NECESSARY conditions (same logical shape, inputs/
// conditions line up positionally, variables used consistently). It is EXACT, not a
// guess — a violation (∀ vs ∧, wrong input order, …) is `notok` with the reason; all
// checks passing is `ok` (necessary, not sufficient — atoms stay the human verdict).
// Only leaf-ish aligner nodes carry a verdict; slot wrappers/groups just roll up.
// a box's structural verdict, read FROM ITS LINK and rolled up. The verdict is a
// property of the NL↔Lean LINK (box.lean.v), written by applyAlignSpans — a box with
// no link has no verdict. A parent (which itself has no link) derives: notok if ANY
// descendant link is notok; else ok if ANY descendant link is ok; else unset.
function structuralOf(n){
  if(n.lean&&n.lean.v) return n.lean.v;          // the verdict on THIS box's link
  if(!n.children||!n.children.length) return 'unset';
  let anyNotok=false, anyOk=false;
  for(const c of n.children){ const v=structuralOf(c); if(v==='notok')anyNotok=true; else if(v==='ok')anyOk=true; }
  if(anyNotok) return 'notok'; if(anyOk) return 'ok'; return 'unset';
}
// the short reason on a notok link (for the badge tooltip / popup).
// the first box at/under n whose LINK is notok (so a click on a rolled-up parent can
// jump to the actual offending link and open its popup).
// every box at/under n whose OWN link is notok (the actual offending leaves).
function notokLinks(n,out){ out=out||[]; if(n.lean&&n.lean.v==='notok') out.push(n);
  (n.children||[]).forEach((c)=>notokLinks(c,out)); return out; }
// FULL FAITHFULNESS-ERROR POPUP for a notok link: a modal showing the NL text, the
// FOL formula (colored), the Lean it was compared against (+ file location), and the
// error. Same content as the align report card, as a focused overlay.
function openFaithPopup(id){ const b=find(id); if(!b||!b.lean||b.lean.v!=='notok') return;
  closeFaithPopup();
  const ov=document.createElement('div'); ov.className='faithov'; ov.id='faithOv';
  ov.onclick=(e)=>{ if(e.target===ov) closeFaithPopup(); };
  const card=document.createElement('div'); card.className='faithcard'; ov.appendChild(card);
  const hd=document.createElement('div'); hd.className='faithhd'; hd.textContent='✗ structurally not faithful'; card.appendChild(hd);
  // object: full label path
  if(b.lean.path){ const pl=document.createElement('div'); pl.className='follabel'; pl.textContent='object'; card.appendChild(pl);
    const pv=document.createElement('div'); pv.style.cssText='font-family:monospace;font-size:12px;color:#475569;'; pv.textContent=b.lean.path; card.appendChild(pv); }
  // NL
  const nlL=document.createElement('div'); nlL.className='follabel'; nlL.textContent='NL'; card.appendChild(nlL);
  const nlv=document.createElement('div'); nlv.className='folcard-nl'; nlv.textContent=(pieces(b).length?CHARS.slice(pieces(b)[0].start,pieces(b)[0].end).replace(/\s+/g,' ').trim():'(implicit)'); card.appendChild(nlv);
  // FOL
  { const v=CORE.folView(ROOT,b,folSymText);
    if(v.kind==='formula'){ const fl=document.createElement('div'); fl.className='follabel'; fl.textContent='FOL'; card.appendChild(fl); card.appendChild(folFormulaBlock(v.tokens)); } }
  // Lean compared-against + location
  const sp=leanSpans(b)[0];
  const loc=sp?sp.file+':'+sp.start+'-'+sp.end:'';
  const lL=document.createElement('div'); lL.className='follabel'; lL.textContent='Lean'+(loc?' ('+loc+')':''); card.appendChild(lL);
  const lv=document.createElement('div'); lv.style.cssText='font-family:monospace;font-size:12px;color:#475569;white-space:pre-wrap;'; lv.textContent=b.lean.cmp||'(no Lean counterpart)'; card.appendChild(lv);
  // error
  const er=document.createElement('div'); er.className='folcard-err'; er.textContent='✗ '+(b.lean.why||'structures differ'); card.appendChild(er);
  // actions
  const act=document.createElement('div'); act.style.cssText='margin-top:10px;display:flex;gap:12px;';
  const go=document.createElement('span'); go.className='er'; go.style.cssText='cursor:pointer;color:#2563eb;'; go.textContent='select box ⇢'; go.onclick=()=>{ selectBox(id); if(pieces(b).length) scrollToChar(pieces(b)[0].start); if(b.lean&&!b.lean.none) jumpToLean(b); closeFaithPopup(); };
  const cl=document.createElement('span'); cl.className='er'; cl.style.cssText='cursor:pointer;color:#888;'; cl.textContent='✕ close'; cl.onclick=closeFaithPopup;
  act.appendChild(go); act.appendChild(cl); card.appendChild(act);
  document.body.appendChild(ov);
}
// BASELINE: LIST popup for a parent's ✗N badge — HOW MANY and WHICH boxes beneath it are
// unfaithful. One row each: location path, box name, the LLM's first reason (one line).
// Clicking a row selects that box in the tree (expanding to it) and opens its full reason.
function openUnfaithfulList(id){ const b=find(id); if(!b) return;
  const bad=unfaithfulBelow(b); if(!bad.length) return;
  closeFaithPopup();
  const ov=document.createElement('div'); ov.className='faithov'; ov.id='faithOv';
  ov.onclick=(e)=>{ if(e.target===ov) closeFaithPopup(); };
  const card=document.createElement('div'); card.className='faithcard'; ov.appendChild(card);
  const hd=document.createElement('div'); hd.className='faithhd';
  hd.textContent=`✗ ${bad.length} unfaithful box${bad.length>1?'es':''} beneath this one`; card.appendChild(hd);
  const nm=document.createElement('div'); nm.style.cssText='font:12px var(--mono);color:#555;margin:-6px 0 8px';
  nm.textContent=labelTag(b)+' · '+label(b)+(b.verdict==='notok'?'  (this box is itself ✗ too)':''); card.appendChild(nm);
  bad.forEach((n)=>{ const row=document.createElement('div'); row.className='faithrow';
    const p=document.createElement('div'); p.className='frpath'; p.textContent=locPath(b,n)||n.id; row.appendChild(p);
    const t=document.createElement('div'); t.className='frname'; t.textContent=n.id+' · '+label(n); row.appendChild(t);
    const r0=Array.isArray(n.reason)?n.reason[0]:n.reason; const why=r0&&(typeof r0==='string'?r0:r0.text);
    const w=document.createElement('div'); w.className='frwhy'; w.textContent='✗ '+(why||'(no reason recorded)'); row.appendChild(w);
    row.onclick=()=>{ closeFaithPopup(); selectBox(n.id); openReasonPopup(n.id); };
    card.appendChild(row); });
  const cl=document.createElement('div'); cl.style.cssText='cursor:pointer;color:#888;margin-top:12px'; cl.textContent='✕ close'; cl.onclick=closeFaithPopup; card.appendChild(cl);
  document.body.appendChild(ov);
}
function closeFaithPopup(){ const ov=$('faithOv'); if(ov) ov.remove(); }
// BASELINE: popup showing the LLM's VERBATIM reason for a box's faithfulness
// verdict (faithful or unfaithful). Opened by clicking the ✓/✗ tree badge.
function openReasonPopup(id){ const b=find(id); if(!b||!(b.verdict==='ok'||b.verdict==='notok'||b.verdict==='unknown')) return;
  closeFaithPopup();
  const ov=document.createElement('div'); ov.className='faithov'; ov.id='faithOv';
  ov.onclick=(e)=>{ if(e.target===ov) closeFaithPopup(); };
  const card=document.createElement('div'); card.className='faithcard'; ov.appendChild(card);
  const hd=document.createElement('div'); hd.className='faithhd';
  hd.textContent=(b.verdict==='ok'?'✓ faithful':b.verdict==='notok'?'✗ not faithful':'? no verdict');
  hd.style.color=b.verdict==='ok'?'#15803d':b.verdict==='notok'?'#b91c1c':'#6b7280'; card.appendChild(hd);
  const nm=document.createElement('div'); nm.style.cssText='font:12px var(--mono);color:#555;margin:2px 0 2px';
  nm.textContent=labelTag(b)+' · '+label(b); card.appendChild(nm);
  // Lean mapping = CHARACTER SPANS (box.lean.spans) or box.lean.none. Show a count +
  // the files; clicking a span row jumps to / highlights that Lean text.
  if(b.lean!==undefined){ const sp=leanSpans(b); const mapped=sp.length>0;
    const mp=document.createElement('div'); mp.style.cssText='font:12px var(--mono);margin:2px 0 2px;color:'+(mapped?'#0366d6':'#b91c1c');
    mp.textContent='Lean map: '+(mapped?`${sp.length} span${sp.length>1?'s':''} (${[...new Set(sp.map((p)=>p.file.replace(/^lean\//,'')))].join(', ')})`:'(none — not formalized)');
    if(mapped){ mp.style.cursor='pointer'; mp.title='jump to the Lean spans'; mp.onclick=()=>{ jumpToLean(b); }; }
    card.appendChild(mp); }
  const sub=document.createElement('div'); sub.style.cssText='font:11px var(--mono);color:#999;margin:6px 0 4px;text-transform:uppercase;letter-spacing:.05em';
  // reason is a LIST of distinct faithfulness errors. Each entry is an object
  // {text, file?, start?, end?} — text is one sentence, and the span (if any) points to
  // the offending Lean fragment. Legacy trees may carry bare strings. Each error row with
  // a span is clickable → jumps to it.
  const reasons=(Array.isArray(b.reason)?b.reason:(b.reason?[b.reason]:[])).map((r)=>(typeof r==='string'?{text:r}:r)).filter((r)=>r&&r.text);
  const withSpan=reasons.filter((r)=>r.file!=null).length;
  sub.textContent="LLM's reason"+(reasons.length>1?`s (${reasons.length})`:'')+(withSpan?' — click a row to jump to its Lean span':''); card.appendChild(sub);
  const body=document.createElement('div'); body.style.cssText='line-height:1.5;user-select:text';
  if(!reasons.length){ body.style.whiteSpace='pre-wrap'; body.textContent='(no reason recorded)'; }
  else { const ol=document.createElement(reasons.length>1?'ol':'div'); if(reasons.length>1) ol.style.cssText='margin:0;padding-left:20px';
    reasons.forEach((r)=>{ const li=document.createElement(reasons.length>1?'li':'div'); li.style.marginBottom='6px';
      const span=r.file!=null;
      const txt=document.createElement('span'); txt.textContent=r.text; li.appendChild(txt);
      if(span){ const chip=document.createElement('span');
        chip.style.cssText='margin-left:6px;font:11px var(--mono);color:#0366d6;cursor:pointer;border:1px solid #0366d6;border-radius:3px;padding:0 4px;';
        chip.textContent='→ '+r.file.replace(/^lean\//,'');
        chip.title='jump to the offending Lean span';
        chip.onclick=(e)=>{ e.stopPropagation(); jumpToSpan(r); };
        li.appendChild(chip); }
      ol.appendChild(li); });
    body.appendChild(ol); }
  card.appendChild(body);
  const cl=document.createElement('div'); cl.style.cssText='cursor:pointer;color:#888;margin-top:12px'; cl.textContent='✕ close'; cl.onclick=closeFaithPopup; card.appendChild(cl);
  document.body.appendChild(ov);
}
// LOCATION PATH from an ancestor box down to a descendant node, in DISPLAY labels —
// the labelTag of every box along the way (e.g. conds, form.rel), joined by '/'. A
// segment gets a #n suffix when it has same-labelTag siblings, so it reads as a
// position: from a def box, condition #3 shows as "conds/form.rel#3".
function locPath(fromBox,node){
  const chain=[]; let x=node;
  while(x && x!==fromBox && (!fromBox||x.id!==fromBox.id)){ chain.unshift(x); x=parentOf(x.id); }
  return chain.map((b)=>{
    const tag=labelTag(b)||b.id; const par=parentOf(b.id);
    const sibs=par?(par.children||[]).filter((c)=>(labelTag(c)||c.id)===tag):[b];
    return sibs.length>1?tag+'#'+(sibs.indexOf(b)+1):tag;
  }).join('/');
}
// LIST popup for a PARENT that is notok only via its children: one row per notok
// descendant with a ONE-LINE summary; clicking a row opens that child's FULL popup.
function openFaithList(id){ const b=find(id); if(!b) return;
  const bad=notokLinks(b); if(!bad.length) return;
  if(bad.length===1){ openFaithPopup(bad[0].id); return; }   // only one → straight to its full error
  closeFaithPopup();
  const ov=document.createElement('div'); ov.className='faithov'; ov.id='faithOv';
  ov.onclick=(e)=>{ if(e.target===ov) closeFaithPopup(); };
  const card=document.createElement('div'); card.className='faithcard'; ov.appendChild(card);
  const hd=document.createElement('div'); hd.className='faithhd'; hd.textContent=`✗ ${bad.length} structural problems below this box`; card.appendChild(hd);
  bad.forEach((n)=>{ const row=document.createElement('div'); row.className='faithrow'; row.style.cssText='cursor:pointer;padding:6px 0;border-top:1px solid #eee;';
    const p=document.createElement('div'); p.style.cssText='font-family:monospace;font-size:11px;color:#475569;'; p.textContent=locPath(b,n)||((n.lean&&n.lean.path)||n.id); row.appendChild(p);
    const w=document.createElement('div'); w.style.cssText='font-size:12px;color:#c0392b;'; w.textContent='✗ '+((n.lean&&n.lean.why)||'structures differ'); row.appendChild(w);
    row.onclick=()=>openFaithPopup(n.id);   // → that child's FULL popup
    card.appendChild(row); });
  const cl=document.createElement('div'); cl.className='er'; cl.style.cssText='cursor:pointer;margin-top:10px;color:#888;'; cl.textContent='✕ close'; cl.onclick=closeFaithPopup; card.appendChild(cl);
  document.body.appendChild(ov);
}
async function showAlign(){ const tid=folTargetId(); const box=tid&&tid!=='root'?find(tid):null;
  const host=$('folView'); if(!host||!box) { flash('enter a definition/theorem level first'); return; }
  host.innerHTML=''; const wait=document.createElement('div'); wait.className='folnone';
  wait.textContent='⟳ aligning '+box.id+' to Lean… (first run elaborates Lean, can take ~1 min)'; host.appendChild(wait);
  let res; try{ res=await fetch('/align?id='+encodeURIComponent(box.id)).then((r)=>r.json()); }
  catch(e){ res={ok:false,reason:'request failed: '+e.message}; }
  if(folTargetId()!==tid) return;   // selection moved on while waiting → drop
  host.innerHTML='';
  const H=(t)=>{ const d=document.createElement('div'); d.className='follabel'; d.textContent=t; host.appendChild(d); };
  if(!res||!res.ok){ const e=document.createElement('div'); e.className='folerr';
    e.textContent='⚠ align: '+(res&&res.reason||'failed'); host.appendChild(e);
    const back=document.createElement('div'); back.className='er'; back.textContent='← back to FOL'; back.style.cursor='pointer'; back.onclick=renderFol; host.appendChild(back); return; }
  // stamp tree badges
  stampAlign(res.alignment);
  // (⊥,F) BOXES: each compiled Lean piece NL never covers becomes a real ⊥ box — an
  // auto-generated child of the aligned top-level box, with EMPTY NL span and a
  // formal link (box.lean) to the extra Lean piece, verdict notok. Like an implicit
  // box but on the formal side. Auto-regenerated each align (tagged box.auto) so
  // stale ones can't survive.
  // attach ⊥ boxes under the DECL (nearest def/theorem), not the current level — so
  // aligning from inputs vs statement vs theorem all land in ONE consistent place.
  applyBotBoxes(CORE.scopeOf(ROOT, box) || box, res.leanRegions||[]);
  // CREATE THE MAP + VERDICTS: write the Lean spans (LINKS) onto the boxes. The
  // structural faithfulness verdict rides ON each link (box.lean.v), so a verdict
  // only exists where a link exists.
  const applied=applyAlignSpans(res.spans||{}, true, box);
  renderTree();

  const okCount=res.findings.length===0;
  // headline: did it map cleanly, or are there problems?
  const head=document.createElement('div'); head.className=okCount?'folnone':'folerr';
  head.style.cssText='font-weight:600;padding:8px;margin-bottom:6px;'+(okCount?'color:#1f9d55':'');
  head.textContent=okCount
    ? `✓ mapped to Lean ‘${res.leanDecl.split('.').pop()}’ — ${applied} pieces linked, no problems`
    : `⚠ mapped ${applied} pieces to Lean ‘${res.leanDecl.split('.').pop()}’, but ${res.findings.length} problem${res.findings.length>1?'s':''} found:`;
  host.appendChild(head);

  // THE LEAN BEING COMPARED AGAINST: file+line, the verbatim source decl, and the
  // elaborated/compiled term the aligner actually walks (what it sees, not the
  // surface text). So a finding can be understood against what it was checked on.
  { const d=document.createElement('div'); d.className='folcard'; d.style.cssText='border-left:3px solid #94a3b8;';
    const loc=document.createElement('div'); loc.className='follabel'; loc.textContent='Lean '+(res.leanFile||'')+(res.leanLine?':'+res.leanLine:''); d.appendChild(loc);
    if(res.leanSource){ const s=document.createElement('pre'); s.className='leansrc'; s.style.cssText='margin:4px 0;white-space:pre-wrap;font-size:12px;color:#334155;'; s.textContent=res.leanSource; d.appendChild(s); }
    if(res.leanElaborated){ const el=document.createElement('div'); el.className='follabel'; el.textContent='elaborated (what the aligner compares against)'; d.appendChild(el);
      const e=document.createElement('pre'); e.style.cssText='margin:4px 0;white-space:pre-wrap;font-size:12px;color:#64748b;'; e.textContent=res.leanElaborated; d.appendChild(e); }
    host.appendChild(d); }

  // PROBLEMS as formatted cards: NL sentence, the FOL formula (colored, like the
  // FOL tab), and the structured error. Click a card to select the box.
  res.findings.forEach((f)=>{ const b=f.fol&&find(f.fol);
    const card=document.createElement('div'); card.className='folcard err'; card.style.cursor='pointer'; card.title='click to select this piece';
    // object: the FULL label path of the FOL box this finding concerns
    if(f.path){ const pl=document.createElement('div'); pl.className='follabel'; pl.textContent='object'; card.appendChild(pl);
      const pv=document.createElement('div'); pv.style.cssText='font-family:monospace;font-size:12px;color:#475569;'; pv.textContent=f.path; card.appendChild(pv); }
    // NL
    const nlLab=document.createElement('div'); nlLab.className='follabel'; nlLab.textContent='NL'; card.appendChild(nlLab);
    const nlv=document.createElement('div'); nlv.className='folcard-nl'; nlv.textContent=f.nl||'(implicit)'; card.appendChild(nlv);
    // FOL (reuse the FOL-tab renderer for this box)
    if(b){ const v=CORE.folView(ROOT,b,folSymText);
      if(v.kind==='formula'){ const fl=document.createElement('div'); fl.className='follabel'; fl.textContent='FOL'; card.appendChild(fl);
        card.appendChild(folFormulaBlock(v.tokens)); } }
    // the Lean it was compared against (text + file location)
    if(f.lean){ const ll=document.createElement('div'); ll.className='follabel'; ll.textContent='Lean'+(f.leanLoc?' ('+f.leanLoc+')':''); card.appendChild(ll);
      const lv=document.createElement('div'); lv.style.cssText='font-family:monospace;font-size:12px;color:#475569;'; lv.textContent=f.lean; card.appendChild(lv); }
    // error
    const er=document.createElement('div'); er.className='folcard-err'; er.textContent='✗ '+f.message; card.appendChild(er);
    card.onclick=()=>{ if(f.fol){ selectBox(f.fol); if(b&&pieces(b).length) scrollToChar(pieces(b)[0].start); } };
    host.appendChild(card); });

  // the pieces that DID map, shown as "NL text ↔ Lean text" (human-readable).
  H('mapped pieces (NL ↔ Lean)');
  const list=document.createElement('div'); list.className='mappedlist';
  (function collect(n){
    if(n.fol && n.leanText && n.status!=='mismatch' && n.status!=='unmapped'){
      const b=find(n.fol); const nl=(n.nl||'').trim();
      if(nl){ const r=document.createElement('div'); r.className='mappedrow'; r.title='click to highlight in Lean';
        const a=document.createElement('span'); a.className='mnl'; a.textContent=nl.slice(0,34);
        const arr=document.createElement('span'); arr.className='marr'; arr.textContent=' ↔ ';
        const l=document.createElement('span'); l.className='mlean'; l.textContent=n.leanText;
        r.appendChild(a); r.appendChild(arr); r.appendChild(l);
        r.onclick=()=>{ if(b){ selectBox(n.fol); if(b.lean&&!b.lean.none) jumpToLean(b); } };
        list.appendChild(r); }
    }
    (n.children||[]).forEach(collect);
  })(res.alignment);
  host.appendChild(list);

  const back=document.createElement('div'); back.className='er'; back.style.cssText='cursor:pointer;margin-top:10px;color:#2563eb'; back.textContent='← back to FOL view'; back.onclick=renderFol; host.appendChild(back);
  const clr=document.createElement('div'); clr.className='er'; clr.style.cssText='cursor:pointer;margin-top:4px;color:#888'; clr.textContent='✕ undo this mapping / clear badges'; clr.onclick=()=>{ undo(); clearAlignStatus(); renderFol(); }; host.appendChild(clr);
}
// write the allocated Lean spans onto each box's lean mapping (box.lean.spans),
// so the Lean pane highlights FOL↔Lean. Skips 'approx' (whole-body fallback)
// spans by default — only the boxes whose Lean text was located exactly get a
// span, which is the honest, useful mapping. Undoable (markDirty).
// (⊥,F) boxes: for each Lean-only piece (regions, from align), create an auto ⊥
// child of the aligned top-level box `top` — empty NL span, box.lean link to the
// Lean piece, with the region's verdict: bot_OK for scaffolding (def/:/:=/Prop and
// other formal glue with no NL counterpart — fine) or bot_NOTOK for an extra binder
// NL omits. Together with the mapped pieces this TILES the whole Lean decl: every
// char is in exactly one span, each explicitly ok/notok. box.bot = formal-side ⊥
// (empty NL); box.auto = align-generated. Old auto ⊥ children are dropped first so
// each align rebuilds them fresh (never stale).
function applyBotBoxes(declBox, regions){
  // purge EVERY stale auto ⊥ box anywhere UNDER this decl — aligning at different
  // sub-levels (inputs / statement / theorem) used to leave duplicate sets scattered
  // under different parents. One tree-walk under the decl clears them all.
  (function purge(n){ if(n.children){ n.children=n.children.filter((c)=>!c.auto); n.children.forEach(purge); } })(declBox);
  if(!regions.length){ markDirty(); return; }
  // DISTRIBUTE each Lean-only extra to its MATCHING NL slot, so every kind sits next to
  // the NL boxes of the same kind (you see ALL inputs — NL + Lean-only — under `inputs`,
  // ALL conditions under `conditions`). Scaffolding / anything unslotted stays at the decl
  // top level. For a theorem the inputs/conditions slots live inside its `statement`.
  let host=declBox;
  if(labelConc(declBox)==='theorem'){ const st=(declBox.children||[]).find((c)=>labelConc(c)==='statement'); if(st) host=st; }
  const slotOf=(k)=>(host.children||[]).find((c)=>labelConc(c)===k);
  const inputsSlot=slotOf('inputs'), condsSlot=slotOf('conditions');
  const mk=(r)=>({ id:freshId(), pieces:[], bot:true, auto:true, children:[],
    lean:{ spans:[{file:r.file,start:r.start,end:r.end}], v:(r.v||'notok'),
           why:r.why||'Lean content with no NL counterpart', cmp:r.lean||'' } });
  // one "⊥ Lean-only" container holding the given regions as leaf boxes; its union span
  // highlights all its regions grey when entered.
  const container=(rs)=>({ id:freshId(), pieces:[], bot:true, auto:true, children:rs.map(mk),
    lean:{ spans:rs.map((r)=>({file:r.file,start:r.start,end:r.end})) } });
  const byKind={}; for(const r of regions){ const k=r.kind||'other'; (byKind[k]=byKind[k]||[]).push(r); }
  if((byKind.input||[]).length && inputsSlot) (inputsSlot.children=inputsSlot.children||[]).push(container(byKind.input));
  if((byKind.condition||[]).length && condsSlot) (condsSlot.children=condsSlot.children||[]).push(container(byKind.condition));
  // everything with no matching slot (scaffolding, other, or input/condition when the slot
  // is missing) stays directly under the decl, grouped as one scaffolding container.
  const top=[ ...(byKind.scaffolding||[]), ...(byKind.other||[]),
    ...(inputsSlot?[]:(byKind.input||[])), ...(condsSlot?[]:(byKind.condition||[])) ];
  if(top.length){ const c=container(top); c.botkind='scaffolding'; (declBox.children=declBox.children||[]).push(c); }
  markDirty();
}
function applyAlignSpans(spans, silent, scopeBox){ let n=0;
  const direct=new Set();   // ids that got a DIRECT link this run (real leaves)
  for(const [id,sp] of Object.entries(spans)){ const b=find(id); if(!b) continue;
    // a link to NOTHING (maps-to-∅, carries a notok verdict) vs a link to a span.
    if(sp.none) b.lean={none:true}; else b.lean={spans:[{file:sp.file,start:sp.start,end:sp.end}]};
    // THE VERDICT LIVES ON THE LINK: ok/notok + (for notok) the reason, the Lean text
    // it was compared against, and the FOL label path — everything the popup needs.
    if(sp.v){ b.lean.v=sp.v; if(sp.why) b.lean.why=sp.why; if(sp.cmp) b.lean.cmp=sp.cmp; if(sp.path) b.lean.path=sp.path; }
    direct.add(id); n++; }
  // PARENTS MAP TO THE CONCATENATION OF THEIR CHILDREN. Any box that did NOT get a
  // direct link this run is a wrapper/composite: (RE)COMPUTE its link as the union of
  // its descendants' spans — overwriting any STALE value from a previous run (that
  // staleness was the bug where a parent kept old positions after children moved).
  // Only directly-linked leaves are left untouched. Bottom-up so it composes.
  // SCOPED to the aligned box's subtree: aligning ONE decl must NOT touch (and never
  // DELETE) the persisted mapping of ANOTHER decl elsewhere in the tree — that wiped
  // the def's spans when the lemma was aligned. Default ROOT only if no scope given.
  (function rollup(b){
    (b.children||[]).forEach(rollup);
    if(direct.has(b.id)) return;                              // a real leaf link — keep
    if(b.bot) return;                                         // ⊥ box carries its OWN link (not a rollup target)
    let kid=(b.children||[]).filter((c)=>!c.bot).flatMap((c)=>leanSpans(c));
    { const seen=new Set(); kid=kid.filter((p)=>{ const k=p.file+':'+p.start+':'+p.end; if(seen.has(k)) return false; seen.add(k); return true; }); }   // dedup: stacked duplicates over-saturate the paint
    if(kid.length) b.lean={spans:kid.map((p)=>({file:p.file,start:p.start,end:p.end}))};
    else if(b.lean&&b.lean.spans) delete b.lean;             // had stale rollup, now no kids → clear
  })(scopeBox||ROOT);
  if(n) markDirty();
  if(!silent){ refreshAll(); flash(`mapped ${n} box${n===1?'':'es'} to Lean spans`); }
  return n; }
// set/clear the selected box's declared count.
function setCount(v){ const b=selId&&find(selId); if(!b) return;
  if(v===''||v==null||isNaN(+v)) delete b.count; else b.count=Math.max(0,Math.floor(+v));
  markDirty(); refreshAll(); }
// ── label popover (overlay cascade) ──
let labelPopOpen=false;
function openLabelPop(){ const box=selId&&find(selId); if(!box) return; if(!topSlots(parentOf(box.id))) return;
  labelPopOpen=true; buildLabelPop(); }
function closeLabelPop(){ labelPopOpen=false; const pop=$('labelPop'); if(pop) pop.style.display='none'; }
function buildLabelPop(){ const pop=$('labelPop'); const chip=$('labelChip'); const box=selId&&find(selId);
  if(!pop||!chip||!box){ closeLabelPop(); return; }
  const slots=topSlots(parentOf(box.id)); if(!slots){ closeLabelPop(); return; }
  pop.innerHTML=''; pop.style.display='';
  // position under the chip, right-aligned
  const r=chip.getBoundingClientRect();
  pop.style.top=(r.bottom+4)+'px'; pop.style.left='auto'; pop.style.right=(window.innerWidth-r.right)+'px';
  // cascade is driven by the parent's ALLOWED PATHS (not free ISA), so a shared
  // subtree like `symbol` only offers the symbols valid in this slot.
  const allowed=allowedLabelPaths(parentOf(box.id))||[];
  const path=box.label?[...box.label]:[];
  for(let lvl=0;;lvl++){
    // paths still consistent with what's chosen so far
    const consistent=allowed.filter((p)=>path.slice(0,lvl).every((x,k)=>p[k]===x));
    const choices=[...new Set(consistent.map((p)=>p[lvl]).filter(Boolean))];
    if(!choices.length) break;
    const chosen=path[lvl]||'';
    const forced = choices.length===1 && chosen;   // only one option & already set → auto (grey, locked)
    const sel=document.createElement('select'); sel.className='labelsel'+(forced?' autolvl':''); sel.disabled=!!forced;
    sel.title=forced?'auto (only possible choice)':'';
    sel.innerHTML=(forced?'':'<option value="">'+(lvl===0?'label…':'…')+'</option>')
      +choices.map((c)=>`<option value="${c}"${c===chosen?' selected':''}>${c}${isAbstract(c)?' ▸':''}</option>`).join('');
    if(!forced) sel.onchange=((L)=>(e)=>{ const v=e.target.value; const np=path.slice(0,L); if(v) np.push(v); setLabelPath(np); })(lvl);
    pop.appendChild(sel);
    if(!chosen) break; if(!isAbstract(chosen)) break; }
  // auto-derived symbol identity: a LOCKED row (looks like a select but disabled)
  const ds=derivedSymbol(box);
  if(ds){ const lock=document.createElement('div'); lock.className='labellock';
    lock.innerHTML=`<span class="lk">${ds.sym}</span><span class="lkq" title="${ds.reason} — auto-derived, locked">?</span>`;
    pop.appendChild(lock); }
}
// commit a (possibly partial) path. Any FORCED suffix auto-completes: if from the
// chosen point only one path continues (e.g. symbol → logical → quantifier is the
// sole descent), extend straight to the concrete leaf — no redundant clicks.
function setLabelPath(path){ const b=selId&&find(selId); if(!b) return;
  if(!path.length){ delete b.label; delete b.verdict; markDirty(); refreshAll(); return; }
  const allowed=allowedLabelPaths(parentOf(b.id))||[];
  let cands=allowed.filter((p)=>path.every((x,k)=>p[k]===x));
  if(cands.length===1){ path=cands[0]; }                 // unique descent → auto-complete
  else { // extend through any levels where all candidates agree (forced prefix)
    while(true){ const nx=path.length; const set=[...new Set(cands.map((p)=>p[nx]).filter(Boolean))];
      if(set.length===1){ path=[...path,set[0]]; cands=cands.filter((p)=>p[nx]===set[0]); } else break; } }
  b.label=path; if(!isJudgeable(b)) delete b.verdict;
  // variable → auto-assign a fresh name within its scope (if it doesn't have one);
  // non-variable → drop any stale name.
  if(CORE.isVariable(b)){ if(b.var==null) b.var=CORE.freshVarName(ROOT, CORE.scopeOf(ROOT,b)); }
  else { delete b.var; }
  markDirty(); refreshAll(); }
// set/clear the selected variable box's name (coreference = same name in scope).
function setVarName(v){ const b=selId&&find(selId); if(!b||!CORE.isVariable(b)) return;
  v=(v||'').trim(); if(!v) delete b.var; else b.var=v; markDirty(); refreshAll(); }
// dropdown change: picking an existing name → coreference THIS box with it; the
// two action sentinels open the inline editor in the right mode.
//   __new__    → NEW: name THIS box only (diverges into its own symbol)
//   __rename__ → RENAME: change this symbol's name across ALL its co-referents
function setSymName(v){ const b=selId&&find(selId); if(!b||!CORE.symKind(b)) return;
  if(v==='__new__'){ showSymEdit('new'); return; }
  if(v==='__rename__'){ showSymEdit('rename'); return; }
  v=(v||'').trim(); if(!v) delete b.sym; else b.sym=v; markDirty(); refreshAll(); }
// swap the sym dropdown for an inline text input. `mode`:
//   'new'    → sets box.sym on THIS box only (empty = clear → slug default).
//   'rename' → rewrites box.sym on EVERY co-referent of this symbol to the new
//              name (so the whole group stays one symbol, just renamed).
// Pre-filled with the current resolved name, selected; Enter/blur commits, Esc cancels.
function showSymEdit(mode){ const b=selId&&find(selId); if(!b||!CORE.symKind(b)) return;
  const sel=$('symInput'), inp=$('symEdit'); if(!sel||!inp) return;
  inp.value=CORE.symNameOf(b,folSymText); inp.title=mode==='rename'?'rename this symbol everywhere it occurs':'name this occurrence only (diverges into a new symbol)';
  sel.style.display='none'; inp.style.display='';
  inp.focus(); inp.select();
  const commit=(save)=>{ inp.style.display='none'; sel.style.display='';
    if(save){ const v=inp.value.trim(); const b2=selId&&find(selId);
      if(b2&&CORE.symKind(b2)){
        if(mode==='rename'){ if(!v){ flash('rename needs a name — use + new name to diverge, or clear on a single box'); }
          else { const cor=CORE.coreferentsOf(ROOT,b2,folSymText);
            cor.forEach((x)=>{ x.sym=v; }); markDirty(); flash(`renamed ${cor.length} occurrence${cor.length===1?'':'s'} → “${v}”`); } }
        else { if(!v) delete b2.sym; else b2.sym=v; markDirty(); } } }
    refreshAll(); };
  inp.onkeydown=(e)=>{ if(e.key==='Enter'){ e.preventDefault(); commit(true); } else if(e.key==='Escape'){ e.preventDefault(); commit(false); } };
  inp.onblur=()=>commit(true); }
// Lean toolbar: add (m), remove (r), none, clear + the verdict buttons.
function updateLeanUI(){ const box=selId&&find(selId);
  const map=$('leanMap'),unmap=$('leanUnmap'),none=$('leanNone'),clr=$('leanClear'),info=$('leanInfo');
  const ok=$('vOk'),notok=$('vNotok'),undec=$('vUndec');
  if(!map) return;
  const spans=leanSpans(box);
  // does the current Lean selection overlap an existing span of this box?
  const overlaps=box&&leanCurSel&&spans.some((p)=>p.file===leanCurSel.file&&leanCurSel.start<p.end&&leanCurSel.end>p.start);
  map.disabled=!box||!leanCurSel; if(unmap) unmap.disabled=!overlaps;
  none.disabled=!box; clr.disabled=!box||!box.lean;
  // verdict buttons: only leaf-label (has-a base) boxes judged; others derive.
  const leaf=box&&isJudgeable(box); const cur=box?verdictOf(box):'unset';
  [ok,notok,undec].forEach((btn)=>{ if(btn) btn.disabled=!leaf; });
  if(ok){ ok.classList.toggle('on',leaf&&cur==='ok'); }
  if(notok){ notok.classList.toggle('on',leaf&&cur==='notok'); }
  if(undec){ undec.classList.toggle('on',leaf&&cur==='undecidable'); }
  if(info) info.textContent='';   // mapping state is shown in the tree (λ sub-rows + badge), no bloat here
}
function clearSel(){ window.getSelection().removeAllRanges(); curSel=null; }
function flash(m){ $('status').textContent=m; setTimeout(()=>{if($('status').textContent===m)$('status').textContent='';},3000); }
function refreshAll(){ paintHighlights(); drawArrows(); renderTree(); updateSelUI(); paintLeanHighlights(); renderErrors(); renderLevelStats(); renderRight(); }

/* ───────────────── undo / redo ───────────────── */
// snapshot stack of ROOT JSON. HIST[HISTi] is the CURRENT state; undo moves the
// pointer back, redo forward. Every committed mutation (markDirty) pushes a new
// snapshot, truncating any redo tail.
let HIST=[], HISTi=-1, HIST_RESTORING=false;
function histSnapshot(){ return JSON.stringify(ROOT); }
function histInit(){ HIST=[histSnapshot()]; HISTi=0; updateUndoUI(); }
function histPush(){ if(HIST_RESTORING) return; const s=histSnapshot();
  if(HIST[HISTi]===s) return;                 // no actual change
  HIST=HIST.slice(0,HISTi+1); HIST.push(s); HISTi=HIST.length-1;
  if(HIST.length>200){ HIST.shift(); HISTi--; }   // cap history
  updateUndoUI(); }
function histRestore(){ HIST_RESTORING=true; ROOT=JSON.parse(HIST[HISTi]);
  // selection/level may point at deleted ids → clamp to valid
  if(selId&&!find(selId)) selId=null; if(levelId!=='root'&&!find(levelId)) levelId='root';
  linkFrom=null; linkTo=null; HIST_RESTORING=false; dirty=true; clearTimeout(_t); _t=setTimeout(save,600); refreshAll(); updateUndoUI(); }
function undo(){ if(HISTi<=0) return; HISTi--; histRestore(); }
function redo(){ if(HISTi>=HIST.length-1) return; HISTi++; histRestore(); }
function updateUndoUI(){ const u=$('undoBtn'), r=$('redoBtn'); if(u) u.disabled=HISTi<=0; if(r) r.disabled=HISTi>=HIST.length-1; }

/* ───────────────── save ───────────────── */
let _t=null; function markDirty(){dirty=true;simplifyAllPieces();histPush();clearTimeout(_t);_t=setTimeout(save,600);}
async function save(manual){ try{ const r=await fetch('/save?'+treeQS(CUR_LEVEL),{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(ROOT)});
  if(!r.ok)throw new Error('HTTP '+r.status); dirty=false; $('status').textContent=manual===true?'saved ✓':'autosaved'; setTimeout(()=>{if(!dirty)$('status').textContent='';},900);
}catch(e){flash('save failed: '+e.message);} }

/* ───────────────── splitter ───────────────── */
function setupSplitters(){ document.querySelectorAll('.splitter').forEach((sp)=>{ const left=$(sp.dataset.left);
  sp.addEventListener('pointerdown',(e)=>{e.preventDefault();sp.setPointerCapture(e.pointerId);sp.classList.add('drag');document.body.classList.add('resizing');
    const sx=e.clientX,sw=left.getBoundingClientRect().width;
    const mv=(ev)=>{left.style.flex='0 0 '+Math.max(160,sw+(ev.clientX-sx))+'px';};
    const up=(ev)=>{sp.releasePointerCapture(ev.pointerId);sp.classList.remove('drag');document.body.classList.remove('resizing');sp.removeEventListener('pointermove',mv);sp.removeEventListener('pointerup',up);};
    sp.addEventListener('pointermove',mv);sp.addEventListener('pointerup',up);}); }); }

// apply the right-column vertical split: FOL sub-pane gets fraction `f` of the
// height, Lean gets the rest. Both are flex items; we set flex-grow so they
// share remaining space in ratio (keeps working when the window resizes).
function applyRSplit(f){ RSPLIT=Math.max(0.12,Math.min(0.88,f));
  const a=$('pane3a'), b=$('pane3b'); if(!a||!b) return;
  a.style.flex=(1-RSPLIT)+' 1 0'; b.style.flex=RSPLIT+' 1 0'; }
// horizontal splitter between the two right sub-panes (Lean over FOL).
function setupHSplitter(){ const sp=document.querySelector('.hsplitter'); if(!sp) return;
  const col=$('pane3');
  sp.addEventListener('pointerdown',(e)=>{ e.preventDefault(); sp.setPointerCapture(e.pointerId); sp.classList.add('drag'); document.body.classList.add('resizingv');
    const mv=(ev)=>{ const r=col.getBoundingClientRect(); const y=ev.clientY-r.top;
      // FOL (bottom) fraction = how far the pointer is from the bottom
      applyRSplit((r.height-y)/r.height); };
    const up=(ev)=>{ sp.releasePointerCapture(ev.pointerId); sp.classList.remove('drag'); document.body.classList.remove('resizingv');
      sp.removeEventListener('pointermove',mv); sp.removeEventListener('pointerup',up); scheduleViewSave(); };
    sp.addEventListener('pointermove',mv); sp.addEventListener('pointerup',up); }); }

// switch the left panel between the Boxes tree, Lean file tree, and Errors list.
function switchTab(which){
  $('viewBoxes').style.display =which==='boxes' ?'':'none';
  $('viewLean').style.display  =which==='lean'  ?'':'none';
  $('viewErrors').style.display=which==='errors'?'':'none';
  $('tabBoxes').classList.toggle('active',which==='boxes');
  $('tabLean').classList.toggle('active',which==='lean');
  $('tabErrors').classList.toggle('active',which==='errors');
  if(which==='lean') renderLeanTree(); if(which==='errors') renderErrors(); scheduleViewSave(); }

// pin/unpin the FOL view to the current level: pinned → the level no longer
// changes what the FOL view shows (until unpinned).
function toggleFolPin(){ if(FOL_PIN) FOL_PIN=null; else { if(levelId==='root'){ flash('enter a level to pin'); return; } FOL_PIN=levelId; }
  renderFol(); scheduleViewSave(); }

/* ───────────────── reload from disk ───────────────── */
// Re-read ../tree.json (bypassing cache) and rebuild the in-memory tree, so edits
// made outside the UI (e.g. tools/edit.js) show up without a full page refresh.
// Keeps the current level/selection if those boxes still exist. Discards unsaved
// UI edits (confirm first if dirty), and cancels any pending autosave so the fresh
// data is not clobbered.
async function reloadTree(){
  if(dirty && !confirm('Discard unsaved UI changes and reload tree.json from disk?')) return;
  clearTimeout(_t);   // cancel a pending autosave
  let t; try{ t=await fetch('../tree.json?'+treeQS(CUR_LEVEL),{cache:'no-store'}).then((r)=>r.ok?r.json():null); }
  catch(e){ flash('reload failed: '+e.message); return; }
  if(!(t&&t.children)){ flash('reload failed: could not read tree.json'); return; }
  ROOT=t; idCounter=1; walk(ROOT,(n)=>{const m=/^b(\d+)$/.exec(n.id||'');if(m)idCounter=Math.max(idCounter,+m[1]+1);});
  normalizeLean(); simplifyAllPieces();
  if(levelId!=='root' && !find(levelId)) levelId='root';   // level gone → up to root
  if(selId && !find(selId)) selId=null;
  if(FOL_PIN && !find(FOL_PIN)) FOL_PIN=null;
  histInit(); dirty=false; $('status').textContent='';
  refreshAll();
  flash('reloaded tree.json from disk');
}

/* ───────────────── init ───────────────── */
// BASELINE: each run lives in findings/runs/<id>/ (level{N}.json + its own transcripts
// + state.json with model/mode). The header RUN dropdown picks the folder — that choice
// determines mode (agentic/headless) + model — and the LEVEL dropdown picks a deepening
// level within it. The server serves /tree.json?run=<id>&level=N. With no run folders it
// falls back to the top-level findings/tree.level{N}.json (run omitted).
let CUR_LEVEL=0;
let CUR_RUN='';   // selected run id; '' = top-level findings/ fallback (no runs/ yet)
let RUNS=[];      // cached /runs metadata (newest first)
let BASEDIR='';   // absolute llm_baseline dir (from the served tree) → cwd-independent view cmd
function treeQS(n){ return 'level='+n+(CUR_RUN?'&run='+encodeURIComponent(CUR_RUN):''); }
function currentLevels(){ const r=RUNS.find((x)=>x.id===CUR_RUN); return (r&&r.levels&&r.levels.length)?r.levels:null; }
async function fetchTreeForLevel(n){ try{ return await fetch('../tree.json?'+treeQS(n),{cache:'no-store'}).then((r)=>r.ok?r.json():null); }catch(_){ return null; } }
function runLabel(r){ const when=r.when?String(r.when).replace('T',' ').slice(0,16):''; const focus=r.seed?`focus ${r.seed.box}`:''; return [focus, r.mode||'?', r.model||'?', when].filter(Boolean).join(' · '); }
function updateRunInfo(meta){ const el=$('runInfo'); if(!el) return; const r=meta||RUNS.find((x)=>x.id===CUR_RUN);
  if(!r||!r.mode){ el.textContent=''; el.className='runinfo'; return; }
  // seed meta (from /runs) isn't on the per-tree _run payload; fall back to the RUNS row.
  const seed=r.seed||(RUNS.find((x)=>x.id===(r.id||CUR_RUN))||{}).seed;
  const focus=seed?`  ·  focus ${seed.box}${seed.asLabel?` as ${seed.asLabel}`:''} ← ${String(seed.fromRun).slice(0,19)}`:'';
  el.textContent=(r.mode||'?').toUpperCase()+' · '+(r.model||'?')+(r.leanBuild?' · lean-build':'')+focus;
  el.className='runinfo '+(r.mode==='agentic'?'agentic':'headless'); }
function adoptTree(t){ BASEDIR=(t&&t._basedir)||BASEDIR; ROOT=(t&&t.children)?t:{id:'root',pieces:[],children:[]};
  if(t&&t._run) updateRunInfo(t._run);   // server-attached run meta is authoritative
  idCounter=1; levelId='root'; selId=null; FOL_PIN=null;
  walk(ROOT,(n)=>{const m=/^b(\d+)$/.exec(n.id||'');if(m)idCounter=Math.max(idCounter,+m[1]+1);}); }
async function switchLevel(n){ CUR_LEVEL=n; adoptTree(await fetchTreeForLevel(n)); histInit(); dirty=false; refreshAll(); flash('level '+n); }
function populateLevels(levels){ if(!levels||!levels.length) levels=[CUR_LEVEL]; const sel=$('levelSel'); if(!sel) return;
  if(!levels.includes(CUR_LEVEL)) CUR_LEVEL=levels[0];
  sel.innerHTML=levels.map((n)=>`<option value="${n}"${n===CUR_LEVEL?' selected':''}>${n}</option>`).join('');
  sel.onchange=()=>switchLevel(+sel.value); }
async function switchRun(id){ CUR_RUN=id; const r=RUNS.find((x)=>x.id===id);
  updateRunInfo(r); populateLevels(r&&r.levels); await switchLevel(CUR_LEVEL); flash('run '+id); }
// Fill the run picker from /runs, default to the newest. Returns the chosen run's level
// list (null → use the global /levels fallback). Hides the picker when there are no runs.
async function populateRuns(){ try{ RUNS=await fetch('/runs').then((r)=>r.ok?r.json():[]); }catch(_){ RUNS=[]; }
  const sel=$('runSel'); if(!sel) return null;
  if(!RUNS.length){ const lab=sel.closest('.levelpick'); if(lab) lab.style.display='none'; CUR_RUN=''; updateRunInfo(null); return null; }
  sel.innerHTML=RUNS.map((r)=>`<option value="${r.id}">${runLabel(r)}</option>`).join('');
  CUR_RUN=RUNS[0].id; sel.value=CUR_RUN; sel.onchange=()=>switchRun(sel.value); updateRunInfo(RUNS[0]);
  return RUNS[0].levels&&RUNS[0].levels.length?RUNS[0].levels:null; }

async function init(){
  const runLevels=await populateRuns();   // sets CUR_RUN (newest) + run banner
  let levels=runLevels;
  if(!levels){ try{ levels=await fetch('/levels').then((r)=>r.ok?r.json():[]); }catch(_){ levels=[]; } }
  populateLevels(levels);                  // may adjust CUR_LEVEL to a valid one
  adoptTree(await fetchTreeForLevel(CUR_LEVEL));
  normalizeLean();   // migrate any old single-span lean mappings to the list form
  simplifyAllPieces(); // normalize any contiguous pieces left by older edits
  histInit();        // baseline snapshot for undo/redo
  setupSplitters();
  renderTree();      // paint the segment tree immediately (the PDF render below is slow)
  // Wire the right-panel tabs NOW (before the slow PDF render) so they work at once.
  $('rtabSel').onclick=()=>setRTab('sel'); $('rtabLevel').onclick=()=>setRTab('level'); $('rtabAll').onclick=()=>setRTab('all');
  await renderPdf();
  await initLean();
  // a selection lives in exactly one pane: PDF text layer OR Lean code. Read
  // both; whichever matches wins, the other is cleared — never stale.
  document.addEventListener('selectionchange',()=>{ curSel=readSelection(); leanCurSel=readLeanSelection();
    if(curSel) leanCurSel=null; updateSelUI(); });
  $('pages').addEventListener('click', onPdfClick);
  $('pages').addEventListener('dblclick', onPdfDblClick);
  // click the Lean pane's EMPTY space (not on code text) → deselect, like the PDF.
  $('leanCode').addEventListener('click',(e)=>{ if(e.target.closest('.lean-src')) return;   // text clicks handled per-line
    const sel=window.getSelection(); if(sel&&!sel.isCollapsed) return; if(selId){ selId=null; render(); } });
  $('leanMap').onclick=mapLean; $('leanUnmap').onclick=removeLeanSel; $('leanNone').onclick=mapLeanNone; $('leanClear').onclick=clearLean;
  $('vOk').onclick=()=>setVerdict('ok'); $('vNotok').onclick=()=>setVerdict('notok'); $('vUndec').onclick=()=>setVerdict('undecidable');
  $('tabBoxes').onclick=()=>switchTab('boxes'); $('tabLean').onclick=()=>switchTab('lean'); $('tabErrors').onclick=()=>switchTab('errors');
  $('labelChip').onclick=(e)=>{ e.stopPropagation(); if(labelPopOpen) closeLabelPop(); else openLabelPop(); };
  $('countInput').onchange=(e)=>setCount(e.target.value);
  $('varInput').onchange=(e)=>setVarName(e.target.value);
  $('symInput').onchange=(e)=>setSymName(e.target.value);
  // close the label popover on any outside click (but not clicks within it)
  document.addEventListener('mousedown',(e)=>{ if(!labelPopOpen) return; const pop=$('labelPop'); if(pop&&!pop.contains(e.target)&&e.target!==$('labelChip')) closeLabelPop(); });
  $('upLevel').onclick=upLevel; $('upLevelPdf').onclick=upLevel;
  $('jumpLevel').onclick=jumpToLevel; $('jumpLevelPdf').onclick=jumpToLevel;
  // the labelbar "∀ FOL" button just scrolls the always-visible FOL sub-pane into
  // view (both Lean + FOL are shown at once now; no tabs to switch).
  $('folBtn').onclick=(e)=>{ e.stopPropagation(); const p=$('pane3b'); if(p) p.scrollIntoView({block:'nearest',behavior:'smooth'}); $('folScroll').scrollTop=0; };
  $('folPin').onclick=toggleFolPin;
  $('folAlign').onclick=showAlign;
  setupHSplitter();
  $('wireBtn').onclick=toggleWireframe;
  $('mkbox').onclick=makeBox; $('extendbox').onclick=extendBox; $('removebox').onclick=removeSel;
  $('mkimplicit').onclick=makeImplicitBox;
  // link button toggles link mode: arm when idle, cancel when already armed
  $('linkbox').onclick=()=>{ if(linkFrom) cancelLink(); else startLink(); };
  $('confirmlink').onclick=()=>confirmLink();
  $('junkbox').onclick=toggleJunk;
  $('save').onclick=()=>save(true);
  $('reloadBtn').onclick=reloadTree;
  $('undoBtn').onclick=undo; $('redoBtn').onclick=redo; $('cleanBtn').onclick=cleanTree;
  document.addEventListener('keydown',(e)=>{ const t=document.activeElement; if(t&&(t.tagName==='INPUT'||t.tagName==='TEXTAREA'||t.tagName==='SELECT'))return;
    // back/forward navigation: Alt+← / Alt+→ (also [ and ] as fallbacks) → restore
    // both the selection and the focused level.
    if((e.altKey&&e.key==='ArrowLeft')||e.key==='['){e.preventDefault();navBack();return;}
    if((e.altKey&&e.key==='ArrowRight')||e.key===']'){e.preventDefault();navForward();return;}
    // undo/redo (Ctrl/Cmd+Z, Shift for redo; also Ctrl+Y)
    if((e.metaKey||e.ctrlKey)&&e.key.toLowerCase()==='z'){e.preventDefault(); if(e.shiftKey) redo(); else undo(); return;}
    if((e.metaKey||e.ctrlKey)&&e.key.toLowerCase()==='y'){e.preventDefault(); redo(); return;}
    if(e.key==='Escape'&&$('faithOv')){e.preventDefault();closeFaithPopup();return;}
    if(e.key==='Escape'&&linkFrom){e.preventDefault();cancelLink();return;}
    if(e.key==='Enter'&&linkFrom&&linkTo){e.preventDefault();confirmLink();return;}
    if(e.key==='l'){e.preventDefault(); if(linkFrom) cancelLink(); else startLink(); return;}
    if(e.key==='n'&&(curSel||JUNK_MODE)){e.preventDefault();makeBox();}
    if(e.key==='e'&&(curSel||JUNK_MODE)){e.preventDefault();extendBox();}
    // r removes from whichever pane has the active selection: NL piece or Lean span
    if(e.key==='r'&&curSel){e.preventDefault();removeSel();}
    if(e.key==='r'&&leanCurSel&&selId){e.preventDefault();removeLeanSel();}
    if(e.key==='m'&&leanCurSel&&selId){e.preventDefault();mapLean();}
    if(e.key==='w'){e.preventDefault();toggleWireframe();}
    if((e.metaKey||e.ctrlKey)&&e.key.toLowerCase()==='s'){e.preventDefault();save(true);}
  });
  window.addEventListener('beforeunload',(e)=>{ saveViewState(); if(dirty){e.preventDefault();e.returnValue='';}});
  // persist scroll positions as they change (throttled)
  $('pdfScroll').addEventListener('scroll', scheduleViewSave, {passive:true});
  $('leanScroll').addEventListener('scroll', scheduleViewSave, {passive:true});
  restoreViewState();
}

/* ───────────────── view state (per-item, localStorage) ───────────────── */
// Remember where you were — current level, selection, tab, wireframe, and both
// scroll positions — so a refresh drops you back in place. Client-only.
const VIEW_KEY='pdfseg:view:'+location.pathname;
let _vt=null; function scheduleViewSave(){ clearTimeout(_vt); _vt=setTimeout(saveViewState,300); }
function currentTab(){ return $('viewLean').style.display!=='none'?'lean':$('viewErrors').style.display!=='none'?'errors':'boxes'; }
function saveViewState(){ try{ localStorage.setItem(VIEW_KEY, JSON.stringify({
  levelId, selId, tab:currentTab(), fpin:FOL_PIN, wire:WIREFRAME, rsplit:RSPLIT,
  pdf:$('pdfScroll').scrollTop, lean:$('leanScroll').scrollTop, leanFile:LEAN_FILE,
})); }catch(_){} }
async function restoreViewState(){ let v; try{ v=JSON.parse(localStorage.getItem(VIEW_KEY)||'null'); }catch(_){ v=null; }
  if(!v) return;
  if(v.wire&&!WIREFRAME) toggleWireframe();
  if(v.levelId&&v.levelId!=='root'&&find(v.levelId)) levelId=v.levelId;
  if(v.selId&&find(v.selId)) selId=v.selId;
  if(v.leanFile&&v.leanFile!==LEAN_FILE&&LEAN_FILES.includes(v.leanFile)) await showLeanFile(v.leanFile);
  if(v.tab&&v.tab!=='boxes') switchTab(v.tab);
  if(v.fpin&&find(v.fpin)) FOL_PIN=v.fpin;   // restore pinned FOL box (if still exists)
  if(v.rsplit!=null) applyRSplit(v.rsplit);
  refreshAll();
  // scroll after layout settles
  requestAnimationFrame(()=>{ if(v.pdf!=null)$('pdfScroll').scrollTop=v.pdf; if(v.lean!=null)$('leanScroll').scrollTop=v.lean; });
}
init();
