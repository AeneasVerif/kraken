/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.WfBase
import Init.Omega
import LeanQbe.T.Logic.PeelTactics
meta import LeanQbe.T.Logic.PeelTactics

/-!
# `CPC1` DAG Well-Formedness (`Prob.Wf`, `DagWf`) & Problem Semantics (`Cpc.Wire.Wf`)

Continuation of `Cpc.Wire.WfBase` (re-exported via `public import`): append-only `ProbBuilder`
emission primitives and specifications (`pushPoolWords`, `pushLitLimbs`, `pushNodeRec`,
`internDeclaredFuns`, `emit*`, `dtDeclsWf_inhabited`) plus shared table, literal, cast, and
operator typing soundness helpers (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

open LeanQbe.T.Examples.Cpc.SmtLib2

public section

/-- Push a list of `UInt32` words into `b.pool`, returning `(b', startOffset)`. -/
def pushPoolWords (b : ProbBuilder) (ws : List UInt32) : Except String (ProbBuilder × UInt32) :=
  let off := b.pool.size
  if off + ws.length ≥ u32Limit then .error "CPC1 PROB pool exceeds u32 capacity"
  else .ok ({ b with pool := ws.foldl Array.push b.pool }, UInt32.ofNat off)

/-- Push a list of `UInt64` limbs into `b.lits`, returning `(b', startOffset)`. -/
def pushLitLimbs (b : ProbBuilder) (ls : List UInt64) : Except String (ProbBuilder × UInt32) :=
  let off := b.lits.size
  if off + ls.length ≥ u32Limit then .error "CPC1 PROB literal table exceeds u32 capacity"
  else .ok ({ b with lits := ls.foldl Array.push b.lits }, UInt32.ofNat off)

/-- Append one `NodeRec` at `tid = b.nodes.size` and cache `key ↦ tid`. -/
def pushNodeRec (b : ProbBuilder) (key : NodeCacheKey) (nr : NodeRec) :
    Except String (ProbBuilder × TermId) :=
  if b.nodes.size ≥ u32Limit then .error "CPC1 PROB node table exceeds u32 capacity"
  else
    let tid := UInt32.ofNat b.nodes.size
    .ok ({ b with nodes := b.nodes.push nr, nodeMap := b.nodeMap.insert key tid }, tid)

/-- Validate a cached inline/symRef `NodeRec` against `want` and topological child bounds. -/
def checkCachedInlineB (want : NodeRec) (tid : TermId) (r : NodeRec) : Bool :=
  decide (r = want) &&
  match want.ar with
  | .inline1 => want.a0.toNat < tid.toNat
  | .inline2 => want.a0.toNat < tid.toNat && want.a1.toNat < tid.toNat
  | _ => true

/-- Probe `b.nodeMap[key]?` and validate the cached record via `checkCachedInlineB`. -/
def tryCachedInline? (b : ProbBuilder) (key : NodeCacheKey) (want : NodeRec) : Option TermId :=
  match b.nodeMap[key]? with
  | some tid =>
    if h : tid.toNat < b.nodes.size then
      if checkCachedInlineB want tid b.nodes[tid.toNat] then some tid else none
    else none
  | none => none

/-- Emit or reuse a verified cached inline/symRef `NodeRec`. -/
def emitInlineCached (b : ProbBuilder) (key : NodeCacheKey) (want : NodeRec) :
    Except String (ProbBuilder × TermId) :=
  match tryCachedInline? b key want with
  | some tid => .ok (b, tid)
  | none => pushNodeRec b key want

/-- Append all declared `FUN` symbols in `funs` at `SymId` `0 ..< funs.length`. -/
def internDeclaredFuns (b : ProbBuilder) : List FunSig → Except String ProbBuilder
  | [] => .ok b
  | f :: fs => do
    if b.syms.size ≥ u32Limit || f.args.length ≥ 0x01000000 then
      .error "CPC1 PROB symbol table or arity exceeds limit"
    else
      let (b1, argSids) ← internSortList b f.args
      let (b2, retSid)  ← internSort f.ret b1
      let (b3, poolOff) ←
        if argSids.isEmpty then .ok (b2, (0 : UInt32))
        else pushPoolWords b2 argSids
      let symId := UInt32.ofNat b3.syms.size
      let sr : SymRec :=
        { self := symId, kind := .funSym, arity := UInt32.ofNat f.args.length,
          retSort := retSid, argPoolOff := poolOff }
      internDeclaredFuns { b3 with syms := b3.syms.push sr } fs

/-- Emit a literal node (`ar = .literal`). -/
def emitLitNode (b : ProbBuilder) (op : NodeOp) (limbs : List UInt64) (sortId : SortId) :
    Except String (ProbBuilder × TermId) :=
  if limbs.length ≥ u32Limit then
    .error "literal limb count exceeds u32"
  else do
    let (b1, off) ← pushLitLimbs b limbs
    let nr : NodeRec :=
      { a0 := off, a1 := UInt32.ofNat limbs.length, op := op.toUInt16, ar := .literal, sortId }
    pushNodeRec b1 (.raw op.toUInt16 off sortId) nr

/-- Emit (or reuse a verified cached) 0-arity `.funSym` reference node (`ar = .symRef`). -/
def emitFunRefNode (b : ProbBuilder) (symId : SymId) (sortId : SortId) :
    Except String (ProbBuilder × TermId) :=
  if symId.toNat ≥ b.syms.size then
    .error "symbol id out of bounds"
  else
    emitInlineCached b (.symRef symId sortId)
      { a0 := symId, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId }

/-- Emit a `k`-ary (`k ≥ 1`) `.funSym` application (`ar = .symApp`). -/
def emitFunAppNode (b : ProbBuilder) (symId : SymId) (args : List TermId) (sortId : SortId) :
    Except String (ProbBuilder × TermId) :=
  if symId.toNat ≥ b.syms.size || args.isEmpty ||
      !(args.all (fun c => c.toNat < b.nodes.size)) || (symId :: args).length ≥ u32Limit then
    .error "invalid or non-topological symApp node"
  else do
    let (b1, off) ← pushPoolWords b (symId :: args)
    let nr : NodeRec :=
      { a0 := off, a1 := UInt32.ofNat (symId :: args).length,
        op := NodeOp.symApp.toUInt16, ar := .symApp, sortId }
    pushNodeRec b1 (.raw NodeOp.symApp.toUInt16 off sortId) nr

/-- Emit (or reuse a verified cached inline) non-binder operator node (`ar ∈ {0..3}`). -/
def emitOpNode (b : ProbBuilder) (op : NodeOp) (children : List TermId) (sortId : SortId) :
    Except String (ProbBuilder × TermId) :=
  let key := NodeCacheKey.opNode op.toUInt16 children sortId
  match children with
  | [] =>
    emitInlineCached b key { a0 := 0, a1 := 0, op := op.toUInt16, ar := .inline0, sortId }
  | [c0] =>
    if c0.toNat ≥ b.nodes.size then .error "non-topological inline1 child"
    else emitInlineCached b key { a0 := c0, a1 := 0, op := op.toUInt16, ar := .inline1, sortId }
  | [c0, c1] =>
    if c0.toNat ≥ b.nodes.size || c1.toNat ≥ b.nodes.size then
      .error "non-topological inline2 child"
    else emitInlineCached b key { a0 := c0, a1 := c1, op := op.toUInt16, ar := .inline2, sortId }
  | _ :: _ :: _ :: _ =>
    if !(children.all (fun c => c.toNat < b.nodes.size)) || children.length ≥ u32Limit then
      .error "non-topological pooled child or arity overflow"
    else do
      let (b1, off) ← pushPoolWords b children
      let nr : NodeRec :=
        { a0 := off, a1 := UInt32.ofNat children.length,
          op := op.toUInt16, ar := .pooled, sortId }
      pushNodeRec b1 key nr

/-- Emit an `Int` literal node (`intPos` for `z ≥ 0`, `intNeg` for `z < 0`). -/
def emitIntConstant (b : ProbBuilder) (z : Int) : Except String (ProbBuilder × TermId) := do
  let (b1, intSid) ← internSort .int b
  match z with
  | .ofNat n => emitLitNode b1 .intPos (natToLimbsLE n) intSid
  | .negSucc k => emitLitNode b1 .intNeg (natToLimbsLE (k + 1)) intSid

private theorem pushArr_spec {α : Type} {arr : Array α} {xs : List α}
    (hcap : arr.size + xs.length < u32Limit) :
    let off := UInt32.ofNat arr.size
    ArrayPrefix arr (xs.foldl Array.push arr) ∧ off.toNat = arr.size ∧
    off.toNat + xs.length ≤ (xs.foldl Array.push arr).size ∧
    ∀ j < xs.length, (xs.foldl Array.push arr)[off.toNat + j]? = xs[j]? := by
  have hoff : (UInt32.ofNat arr.size).toNat = arr.size :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hcap)
  rcases arrayPrefix_foldl_push arr xs with ⟨hpfx, _, hget⟩
  exact ⟨hpfx, hoff, by simp [hoff], fun j hj => by rw [hoff]; exact hget j hj⟩

theorem pushLitLimbs_spec {b b' : ProbBuilder} {ls : List UInt64} {off : UInt32}
    (h : pushLitLimbs b ls = .ok (b', off)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧
    off.toNat = b.lits.size ∧ off.toNat + ls.length ≤ b'.lits.size ∧
    ∀ j < ls.length, b'.lits[off.toNat + j]? = ls[j]? := by
  unfold pushLitLimbs at h; peel_det h
  simp only [Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
  rcases pushArr_spec (Nat.lt_of_not_le (by assumption)) with ⟨hpfx, h1, h2, h3⟩
  exact ⟨⟨arrayPrefix_refl _, arrayPrefix_refl _, arrayPrefix_refl _, arrayPrefix_refl _, hpfx⟩,
    rfl, rfl, h1, h2, h3⟩

theorem pushPoolWords_spec {b b' : ProbBuilder} {ws : List UInt32} {off : UInt32}
    (h : pushPoolWords b ws = .ok (b', off)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧
    off.toNat = b.pool.size ∧ off.toNat + ws.length ≤ b'.pool.size ∧
    ∀ j < ws.length, b'.pool[off.toNat + j]? = ws[j]? := by
  unfold pushPoolWords at h; peel_det h
  simp only [Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
  rcases pushArr_spec (Nat.lt_of_not_le (by assumption)) with ⟨hpfx, h1, h2, h3⟩
  exact ⟨⟨arrayPrefix_refl _, arrayPrefix_refl _, arrayPrefix_refl _, hpfx, arrayPrefix_refl _⟩,
    rfl, rfl, h1, h2, h3⟩

theorem internDeclaredFuns_nodes_eq (fs : List FunSig) :
    ∀ {b b' : ProbBuilder}, internDeclaredFuns b fs = .ok b' → b'.nodes = b.nodes := by
  induction fs with
  | nil => intro b b' h; dsimp only [internDeclaredFuns] at h; cases h; rfl
  | cons f _ ih =>
    intro b b' h; dsimp only [internDeclaredFuns, bind, Except.bind] at h; peel_det h
    · rw [ih h]; dsimp only
      rw [(internSort_spec f.ret _ (by assumption)).2.2.1,
        internSortList_nodes_eq f.args (by assumption)]
    · rw [ih h]; dsimp only
      rw [(pushPoolWords_spec (by assumption)).2.2.1,
        (internSort_spec f.ret _ (by assumption)).2.2.1,
        internSortList_nodes_eq f.args (by assumption)]

theorem pushNodeRec_spec {b b' : ProbBuilder} {key : NodeCacheKey} {nr : NodeRec}
    {tid : TermId} (hsb : BuilderSymBound b)
    (hrecSym : nr.ar = .symRef → nr.a0.toNat < b.syms.size)
    (h : pushNodeRec b key nr = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ b'.syms = b.syms ∧
    tid.toNat = b.nodes.size ∧ tid.toNat < b'.nodes.size ∧ b'.nodes[tid.toNat]? = some nr := by
  unfold pushNodeRec at h; peel_det h
  simp only [Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
  have htid : (UInt32.ofNat b.nodes.size).toNat = b.nodes.size :=
    Nat.mod_eq_of_lt (Nat.lt_of_not_le (by assumption))
  refine ⟨⟨arrayPrefix_refl _, arrayPrefix_refl _, arrayPrefix_push _ _,
    arrayPrefix_refl _, arrayPrefix_refl _⟩, fun j hj r hr => ?_, rfl, htid, by simp [htid],
    by simp [htid]⟩
  dsimp only at hj hr ⊢; rw [Array.size_push] at hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
  · simp only [Array.getElem?_push, Nat.ne_of_lt hlt, ↓reduceIte] at hr; exact hsb j hlt r hr
  · simp only [Array.getElem?_push, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact hrecSym

private theorem emitInlineCached_spec {b b' : ProbBuilder} {key : NodeCacheKey} {want : NodeRec}
    {tid : TermId} (hsb : BuilderSymBound b)
    (hrecSym : want.ar = .symRef → want.a0.toNat < b.syms.size)
    (hc0 : want.ar = .inline1 → want.a0.toNat < b.nodes.size)
    (hc12 : want.ar = .inline2 → want.a0.toNat < b.nodes.size ∧ want.a1.toNat < b.nodes.size)
    (h : emitInlineCached b key want = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    (want.ar = .inline1 → want.a0.toNat < tid.toNat) ∧
    (want.ar = .inline2 → want.a0.toNat < tid.toNat ∧ want.a1.toNat < tid.toNat) ∧
    ∀ p : Prob, MatchesFinal b' p → p.nodes[tid.toNat]? = some want := by
  unfold emitInlineCached at h
  rcases hhit : tryCachedInline? b key want with _ | cTid
  · simp only [hhit] at h
    rcases pushNodeRec_spec hsb hrecSym h with ⟨hext, hsb', _, htidEq, hlt, hrec⟩
    refine ⟨hext, hsb', hlt, fun har => htidEq ▸ hc0 har, fun har => htidEq ▸ hc12 har,
      fun p hmf => ?_⟩
    have hp := hmf.2.2.1.2 tid.toNat hlt
    rwa [Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hrec)] at hp
  · simp only [hhit, Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
    dsimp only [tryCachedInline?] at hhit
    rcases hmap : b.nodeMap[key]? with _ | cTid'
    · rw [hmap] at hhit; cases hhit
    · rw [hmap] at hhit; dsimp only at hhit
      by_cases hlt : cTid'.toNat < b.nodes.size
      · simp only [hlt, ↓reduceDIte] at hhit
        peel1 hhit => _ hchk
        cases hhit
        dsimp only [checkCachedInlineB] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        refine ⟨builderExtends_refl b, hsb, hlt,
          fun har => by rw [har] at hchk; simpa [decide_eq_true_eq] using hchk.2,
          fun har => by
            rw [har] at hchk; simpa [Bool.and_eq_true, decide_eq_true_eq] using hchk.2,
          fun p hmf => by rw [hmf.2.2.1.2 cTid.toNat hlt, hchk.1]⟩
      · simp only [hlt, ↓reduceDIte] at hhit; cases hhit

theorem emitLitNode_spec {b b' : ProbBuilder} {op : NodeOp} {limbs : List UInt64}
    {sortId : SortId} {tid : TermId} (hsb : BuilderSymBound b)
    (h : emitLitNode b op limbs sortId = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    ∀ p : Prob, MatchesFinal b' p → ∃ r : NodeRec, p.nodes[tid.toNat]? = some r ∧ r.ar = .literal ∧
      r.op = op.toUInt16 ∧ r.sortId = sortId ∧ r.a0.toNat + r.a1.toNat ≤ p.lits.size ∧
      extractLitLimbs? p.lits r.a0.toNat r.a1.toNat = some limbs := by
  unfold emitLitNode at h
  peel1 h => _ hlen
  peel1 h => ⟨b1, off⟩ hpush
  rcases pushLitLimbs_spec hpush with ⟨hext1, hsym1, hnod1, _, hoffLim, hget1⟩
  rcases pushNodeRec_spec (symBound_of_eq_nodes_syms hsb hsym1 hnod1)
    (fun har => by simp at har) h with ⟨hext2, hsb2, _, _, htidLt, hrecOpt⟩
  have ha1Nat : (UInt32.ofNat limbs.length).toNat = limbs.length :=
    Nat.mod_eq_of_lt (Nat.lt_of_not_le hlen)
  refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, fun p hmf => ?_⟩
  have hmf1 := matchesFinal_of_extends hext2 hmf
  have hpNode := hmf.2.2.1.2 tid.toNat htidLt
  rw [Option.some.inj ((Array.getElem?_eq_getElem htidLt).symm.trans hrecOpt)] at hpNode
  have hextr : extractLitLimbs? p.lits off.toNat limbs.length = some limbs :=
    extractLitLimbs?_of_getElem fun j hj => by
      have hjB1 : off.toNat + j < b1.lits.size := by omega
      have h1 := hget1 j hj; rw [Array.getElem?_eq_getElem hjB1] at h1
      rw [hmf1.2.2.2.2.2 _ hjB1, h1]
  exact ⟨{ a0 := off, a1 := UInt32.ofNat limbs.length, op := op.toUInt16, ar := .literal, sortId },
    hpNode, rfl, rfl, rfl, by dsimp only; rw [ha1Nat]; exact Nat.le_trans hoffLim hmf1.2.2.2.2.1,
    by dsimp only; rwa [ha1Nat]⟩

private theorem pool_get_of_extends {b1 : ProbBuilder} {p : Prob} (hmf1 : MatchesFinal b1 p)
    {off : Nat} {cs : List UInt32} (hlim : off + cs.length ≤ b1.pool.size)
    (hget1 : ∀ j < cs.length, b1.pool[off + j]? = cs[j]?) :
    ∀ j < cs.length, p.pool[off + j]? = cs[j]? := fun j hj => by
  have hjB1 : off + j < b1.pool.size := by omega
  have h1 := hget1 j hj; rw [Array.getElem?_eq_getElem hjB1] at h1; rw [hmf1.2.2.2.1.2 _ hjB1, h1]

theorem emitIntConstant_spec {b b' : ProbBuilder} {z : Int} {tid : TermId}
    (hsb : BuilderSymBound b) (h : emitIntConstant b z = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    ∀ {spSig : Sig} (p : Prob) (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
      (M : Model spSig) (env : VarEnv M.R M.U M.D), MatchesFinal b' p →
      p.evalNode (liftModel hPfx M) tid.toNat env = ⟨.int, z⟩ ∧
      (∀ n : Nat, z = Int.ofNat n → p.natLitAt? tid.toNat = some n) := by
  unfold emitIntConstant at h; simp only [bind, Except.bind] at h
  peel1 h => ⟨b1, intSid⟩ hs
  rcases internSort_spec .int b hs with ⟨hext1, hsym1, hnod1, hsidLt1, hsidVal1⟩
  have hsb1 := symBound_of_eq_nodes_syms hsb hsym1 hnod1
  cases z with
  | ofNat n =>
    rcases emitLitNode_spec hsb1 h with ⟨hext2, hsb2, htidLt, hnode⟩
    refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, fun p hPfx M env hmf => ?_⟩
    rcases hnode p hmf with ⟨r, hr, har, hop, hsid, hlim, hextr⟩
    have hpSort : p.sortOf intSid.toNat = .int := by
      rw [sortOf_eq_of_matchesFinal (matchesFinal_of_extends hext2 hmf) hsidLt1, hsidVal1]
    refine ⟨?_, fun n' hn' => ?_⟩
    · rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat env]
      dsimp only [evalNodeStep]
      rw [hr]; dsimp only [bind, Option.bind]
      rw [hop, NodeOp.ofUInt16?_toUInt16]; dsimp only
      rw [har]; dsimp only [bind, Option.bind]
      rw [hextr]; dsimp only [evalLitOp?, NodeOp.casesLit]
      rw [limbsToNat_natToLimbsLE]; rfl
    · obtain rfl : n' = n := Int.ofNat.inj hn'.symm
      unfold Prob.natLitAt?; rw [hr]
      simp [bind, Option.bind, har, hop, hsid, hpSort, Nat.not_lt.mpr hlim, hextr,
        nonZeroTopLimbB_natToLimbsLE, limbsToNat_natToLimbsLE]; rfl
  | negSucc k =>
    rcases emitLitNode_spec hsb1 h with ⟨hext2, hsb2, htidLt, hnode⟩
    refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, fun p hPfx M env hmf => ?_⟩
    rcases hnode p hmf with ⟨r, hr, har, hop, _, _, hextr⟩
    refine ⟨?_, fun _ hn' => by cases hn'⟩
    rw [Prob.evalNode_eq p (liftModel hPfx M) tid.toNat env]
    dsimp only [evalNodeStep]
    rw [hr]; dsimp only [bind, Option.bind]
    rw [hop, NodeOp.ofUInt16?_toUInt16]; dsimp only
    rw [har]; dsimp only [bind, Option.bind]
    rw [hextr]; dsimp only [evalLitOp?, NodeOp.casesLit]
    rw [limbsToNat_natToLimbsLE]; dsimp only [Option.getD_some]
    exact congrArg (fun x => (⟨.int, x⟩ : DynVal M.R M.U M.D))
      (rfl : -((k + 1 : Nat) : Int) = Int.negSucc k)

theorem emitFunRefNode_spec {b b' : ProbBuilder} {symId : SymId} {sortId : SortId}
    {tid : TermId} (hsb : BuilderSymBound b) (h : emitFunRefNode b symId sortId = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ symId.toNat < b.syms.size ∧
    tid.toNat < b'.nodes.size ∧ ∀ p : Prob, MatchesFinal b' p → p.nodes[tid.toNat]? =
      some { a0 := symId, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId } := by
  unfold emitFunRefNode at h; peel1 h => _ hbad
  have hsymLt : symId.toNat < b.syms.size := Nat.lt_of_not_le hbad
  rcases emitInlineCached_spec hsb (fun _ => hsymLt) (fun har => by simp at har)
    (fun har => by simp at har) h with ⟨hext, hsb', hlt, _, _, hrP⟩
  exact ⟨hext, hsb', hsymLt, hlt, hrP⟩

theorem emitFunAppNode_spec {b b' : ProbBuilder} {symId : SymId} {args : List TermId}
    {sortId : SortId} {tid : TermId} (hsb : BuilderSymBound b)
    (h : emitFunAppNode b symId args sortId = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    ∀ p : Prob, MatchesFinal b' p →
      ∃ r : NodeRec,
        p.nodes[tid.toNat]? = some r ∧
        r.ar = .symApp ∧ r.op = NodeOp.symApp.toUInt16 ∧ r.sortId = sortId ∧
        r.a1.toNat = 1 + args.length ∧ r.a0.toNat + r.a1.toNat ≤ p.pool.size ∧
        r.a0.toNat < p.pool.size ∧ p.pool[r.a0.toNat]? = some symId ∧
        (∀ c ∈ args, c.toNat < tid.toNat) ∧
        (∀ j < args.length, p.pool[(r.a0.toNat + 1) + j]? = args[j]?) := by
  unfold emitFunAppNode at h
  peel1 h => _ hbad
  peel1 h => ⟨b1, off⟩ hpush
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
    Bool.not_eq_false] at hbad
  have hallLt : ∀ c ∈ args, c.toNat < b.nodes.size := by simpa [List.all_eq_true] using hbad.1.2
  rcases pushPoolWords_spec hpush with ⟨hext1, hsym1, hnod1, _, hoffLim, hget1⟩
  rcases pushNodeRec_spec (symBound_of_eq_nodes_syms hsb hsym1 hnod1)
    (fun har => by simp at har) h with ⟨hext2, hsb2, _, htidEq, htidLt, hrecOpt⟩
  have ha1Nat : (UInt32.ofNat (symId :: args).length).toNat = 1 + args.length := by
    change (symId :: args).length % 4294967296 = 1 + args.length
    rw [Nat.mod_eq_of_lt (Nat.lt_of_not_le hbad.2)]; simp [Nat.add_comm]
  refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, fun p hmf => ?_⟩
  have hmf1 := matchesFinal_of_extends hext2 hmf
  have hpNode := hmf.2.2.1.2 tid.toNat htidLt
  rw [Option.some.inj ((Array.getElem?_eq_getElem htidLt).symm.trans hrecOpt)] at hpNode
  have hpoolP := pool_get_of_extends hmf1 (by simp at hoffLim ⊢; omega) hget1
  have h0 := hpoolP 0 (by simp); rw [Nat.add_zero] at h0
  have hpoolLim : off.toNat + (UInt32.ofNat (symId :: args).length).toNat ≤ p.pool.size := by
    rw [ha1Nat]; exact Nat.le_trans (by simpa [Nat.add_comm] using hoffLim) hmf1.2.2.2.1.1
  have hoffP : off.toNat < p.pool.size := by
    simp at hoffLim; exact Nat.lt_of_lt_of_le (by omega) hmf1.2.2.2.1.1
  refine ⟨{ a0 := off, a1 := UInt32.ofNat (symId :: args).length,
            op := NodeOp.symApp.toUInt16, ar := .symApp, sortId },
    hpNode, rfl, rfl, rfl, ha1Nat, hpoolLim, hoffP, h0,
    fun c hc => by rw [htidEq, hnod1]; exact hallLt c hc,
    fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hpoolP (j + 1) (by simp; omega)⟩

private theorem emitOpNode_inline_eval {p : Prob} {spSig : Sig}
    (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs) (M : Model spSig)
    (env : VarEnv M.R M.U M.D) {op : NodeOp} {children : List TermId}
    {sortId tid : TermId} {r : NodeRec} (hr : p.nodes[tid.toNat]? = some r) (hs : r.sortId = sortId)
    (hstep : p.nodes[tid.toNat]? = some r → p.nodeSort tid.toNat = p.sortOf sortId.toNat →
      evalNodeStep p (liftModel hPfx M) tid.toNat
          (fun y _ env' => p.evalNode (liftModel hPfx M) y env') env =
        (evalPureOp? p (liftModel hPfx M) op (p.sortOf sortId.toNat) (children.map UInt32.toNat)
          (children.map fun c => p.evalNode (liftModel hPfx M) c.toNat env)).getD
          ⟨p.sortOf sortId.toNat, (liftModel hPfx M).defaultVal (p.sortOf sortId.toNat)⟩) :
    p.nodeSort tid.toNat = p.sortOf sortId.toNat ∧
    p.evalNode (liftModel hPfx M) tid.toNat env =
      (evalPureOp? p (liftModel hPfx M) op (p.sortOf sortId.toNat) (children.map UInt32.toNat)
        (children.map fun c => p.evalNode (liftModel hPfx M) c.toNat env)).getD
        ⟨p.sortOf sortId.toNat, (liftModel hPfx M).defaultVal (p.sortOf sortId.toNat)⟩ := by
  have hns : p.nodeSort tid.toNat = p.sortOf sortId.toNat := by
    dsimp only [Prob.nodeSort]; rw [hr]; dsimp only; rw [hs]
  exact ⟨hns, by rw [Prob.evalNode_eq]; exact hstep hr hns⟩

theorem emitOpNode_spec {b b' : ProbBuilder} {op : NodeOp} {children : List TermId}
    {sortId : SortId} {tid : TermId} (hsb : BuilderSymBound b)
    (hnobind : isBinderNodeOp op = false)
    (h : emitOpNode b op children sortId = .ok (b', tid)) :
    BuilderExtends b b' ∧ BuilderSymBound b' ∧ tid.toNat < b'.nodes.size ∧
    ∀ {spSig : Sig} (p : Prob) (hPfx : p.sig.funs.take spSig.funs.length = spSig.funs)
      (M : Model spSig) (env : VarEnv M.R M.U M.D), MatchesFinal b' p →
      p.nodeSort tid.toNat = p.sortOf sortId.toNat ∧
      p.evalNode (liftModel hPfx M) tid.toNat env =
        (evalPureOp? p (liftModel hPfx M) op (p.sortOf sortId.toNat) (children.map UInt32.toNat)
          (children.map fun c => p.evalNode (liftModel hPfx M) c.toNat env)).getD
          ⟨p.sortOf sortId.toNat, M.defaultVal (p.sortOf sortId.toNat)⟩ := by
  have hnotFa := nodeOp_not_forall_of_nobind hnobind
  have hnotEx := nodeOp_not_exists_of_nobind hnobind
  unfold emitOpNode at h
  match children with
  | [] =>
    rcases emitInlineCached_spec hsb (fun har => by simp at har) (fun har => by simp at har)
      (fun har => by simp at har) h with ⟨hext, hsb', hlt, _, _, hrP⟩
    exact ⟨hext, hsb', hlt, fun p hPfx M env hmf => emitOpNode_inline_eval hPfx M env
      (hrP p hmf) rfl fun hr hns => by
        dsimp only [evalNodeStep]; rw [hns, hr]; dsimp only [bind, Option.bind]
        rw [NodeOp.ofUInt16?_toUInt16]; rfl⟩
  | [c0] =>
    peel1 h => _ hc0
    rcases emitInlineCached_spec hsb (fun har => by simp at har)
      (fun _ => Nat.lt_of_not_le hc0) (fun har => by simp at har) h with
      ⟨hext, hsb', hlt, hc0F, _, hrP⟩
    exact ⟨hext, hsb', hlt, fun p hPfx M env hmf => emitOpNode_inline_eval hPfx M env
      (hrP p hmf) rfl fun hr hns => by
        dsimp only [evalNodeStep]; rw [hns, hr]; dsimp only [bind, Option.bind]
        rw [NodeOp.ofUInt16?_toUInt16]; dsimp only; simp only [hc0F rfl, ↓reduceDIte]; rfl⟩
  | [c0, c1] =>
    peel1 h => _ hge
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hge
    rcases emitInlineCached_spec hsb (fun har => by simp at har) (fun har => by simp at har)
      (fun _ => ⟨Nat.lt_of_not_le hge.1, Nat.lt_of_not_le hge.2⟩) h with
      ⟨hext, hsb', hlt, _, hc12F, hrP⟩
    rcases hc12F rfl with ⟨hc0, hc1⟩
    exact ⟨hext, hsb', hlt, fun p hPfx M env hmf => emitOpNode_inline_eval hPfx M env
      (hrP p hmf) rfl fun hr hns => by
        dsimp only [evalNodeStep]; rw [hns, hr]; dsimp only [bind, Option.bind]
        rw [NodeOp.ofUInt16?_toUInt16]; dsimp only; simp only [hc0, hc1, ↓reduceDIte]; rfl⟩
  | c0 :: c1 :: c2 :: csRest =>
    dsimp only at h
    peel1 h => _ hchk
    peel1 h => ⟨b1, off⟩ hpush
    let cs := c0 :: c1 :: c2 :: csRest
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
      Bool.not_eq_false] at hchk
    have hallB : ∀ c ∈ cs, c.toNat < b.nodes.size := by simpa [cs, List.all_eq_true] using hchk.1
    rcases pushPoolWords_spec hpush with ⟨hext1, hsym1, hnod1, _, hoffLim, hget1⟩
    rcases pushNodeRec_spec (symBound_of_eq_nodes_syms hsb hsym1 hnod1)
      (fun har => by simp at har) h with ⟨hext2, hsb2, _, htidEq, htidLt, hrecOpt⟩
    have ha1Nat : (UInt32.ofNat (c0 :: c1 :: c2 :: csRest).length).toNat =
        (c0 :: c1 :: c2 :: csRest).length := Nat.mod_eq_of_lt (Nat.lt_of_not_le hchk.2)
    refine ⟨builderExtends_trans hext1 hext2, hsb2, htidLt, fun p hPfx M env hmf => ?_⟩
    have hpNode := hmf.2.2.1.2 tid.toNat htidLt
    rw [Option.some.inj ((Array.getElem?_eq_getElem htidLt).symm.trans hrecOpt)] at hpNode
    have hpool := pool_get_of_extends (matchesFinal_of_extends hext2 hmf)
      (by simp at hoffLim ⊢; exact hoffLim) hget1
    rcases extractBoundedPoolChildren?_of_getElem (bound := tid.toNat) hpool
      (fun c hc => by rw [htidEq, hnod1]; exact hallB c hc) with ⟨bcs, hbcs, hmapVal⟩
    refine emitOpNode_inline_eval hPfx M env hpNode rfl fun hr hns => ?_
    dsimp only [evalNodeStep]; rw [hns, hr]; dsimp only [bind, Option.bind]
    rw [NodeOp.ofUInt16?_toUInt16]; dsimp only
    rw [ha1Nat, hbcs]; dsimp only [bind, Option.bind]
    rw [hnotFa, hnotEx]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hvalsEq : (bcs.map fun ⟨c, _⟩ => p.evalNode (liftModel hPfx M) c env) =
        ((c0 :: c1 :: c2 :: csRest).map fun c => p.evalNode (liftModel hPfx M) c.toNat env) := by
      simpa [List.map_map, Function.comp_def] using
        congrArg (List.map fun n => p.evalNode (liftModel hPfx M) n env) hmapVal
    rw [hmapVal, hvalsEq]

private theorem extractValidatedDtWires?_len_and_mem {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} :
    ∀ {dts : List DtDeclWire} {specs : List (Nat × List (List SmtSort))},
      extractValidatedDtWires? sorts syms dts = some specs →
      let proj : List DtDecl := dts.filterMap fun dw =>
        match (sorts[dw.sortId.toNat]? : Option SmtSort) with
        | some (SmtSort.dt dtId) =>
          some ({ dtId := dtId, ctors := dw.ctors.toList.map fun cw =>
            { ctorSym := cw.ctorSym.toNat
              selSyms := cw.selSyms.toList.map UInt32.toNat } } : DtDecl)
        | _ => none
      specs.length = proj.length ∧ ∀ d ∈ proj, d.dtId ∈ specs.map Prod.fst
  | [], specs, h => by
    dsimp only [extractValidatedDtWires?] at h
    cases h
    simp
  | dw :: rest, specs, h => by
    dsimp only [extractValidatedDtWires?] at h
    by_cases hemp : dw.ctors.isEmpty
    · simp only [hemp, ↓reduceIte] at h; cases h
    · simp only [hemp] at h
      cases hsort : (sorts[dw.sortId.toNat]? : Option SmtSort) with
      | none => rw [hsort] at h; cases h
      | some s =>
        rw [hsort] at h
        cases s with
        | dt dtId =>
          dsimp only [bind, Option.bind] at h
          cases hct : dw.ctors.toList.mapM (validateDtCtorWire? sorts syms dw.sortId dtId) with
          | none => rw [hct] at h; cases h
          | some ctorArgLists =>
            rw [hct] at h; dsimp only at h
            cases htl : extractValidatedDtWires? sorts syms rest with
            | none => rw [htl] at h; cases h
            | some tail =>
              rw [htl] at h; dsimp only at h
              cases h
              have ih := extractValidatedDtWires?_len_and_mem htl
              refine ⟨by simp [List.filterMap, hsort, ih.1], ?_⟩
              intro d hd
              simp only [List.filterMap, hsort, List.mem_cons] at hd
              rcases hd with rfl | hd'
              · simp
              · exact List.mem_cons_of_mem _ (ih.2 d hd')
        | bool | int | real | bv _ | array _ _ | usort _ | seq _ | char | regLan =>
          cases h

/-- Constructive inhabitation guarantee of `DtDeclsWf` (`S4-04`, `<= std3`):
every datatype declared in `p` is inhabited in `≤ (probToDtDecls p).length` bottom-up rounds. -/
theorem dtDeclsWf_inhabited {p : Prob} (h : Wire.DtDeclsWf p) :
    ∀ d ∈ Wire.probToDtDecls p, ∃ round ≤ (Wire.probToDtDecls p).length,
      Wire.DtInhabitedAt p round d.dtId := by
  rcases h with ⟨sorts, syms, hSorts, hSyms, hWfB⟩
  unfold dtDeclsWfWithTablesB at hWfB
  cases hdt : decodeDtTable? p.dt with
  | none => rw [hdt] at hWfB; cases hWfB
  | some dts =>
    rw [hdt] at hWfB; dsimp only at hWfB
    cases hsp : extractValidatedDtWires? sorts syms dts.toList with
    | none => rw [hsp] at hWfB; cases hWfB
    | some specs =>
      rw [hsp] at hWfB; dsimp only at hWfB
      simp only [Bool.and_eq_true, List.all_eq_true] at hWfB
      have hlenMem := extractValidatedDtWires?_len_and_mem hsp
      have hProjEq : Wire.probToDtDecls p = dts.toList.filterMap (fun dw =>
          match (sorts[dw.sortId.toNat]? : Option SmtSort) with
          | some (SmtSort.dt dtId) =>
            some ({ dtId := dtId, ctors := dw.ctors.toList.map fun cw =>
              { ctorSym := cw.ctorSym.toNat
                selSyms := cw.selSyms.toList.map UInt32.toNat } } : DtDecl)
          | _ => none) := by
        unfold Wire.probToDtDecls
        rw [hSorts, hdt]
        rfl
      intro d hd
      rw [hProjEq] at hd ⊢
      refine ⟨specs.length, Nat.le_of_eq hlenMem.1, sorts, syms, dts, specs,
        hSorts, hSyms, hdt, hsp, ?_⟩
      exact hWfB.2 d.dtId (hlenMem.2 d hd)

/-! ## 6. Shared Table, Literal, Cast, and Operator Typing Soundness Helpers (`<= std3`) -/

theorem NodeOp.eq_of_bne_false {a b : NodeOp} (h : (a != b) = false) : a = b :=
  (NodeOp.beq_iff a b).mp (by cases hb : a == b <;> simp [bne, hb] at h; rfl)

theorem NodeOp.lit_cases (op : NodeOp) :
    op = .intPos ∨ op = .intNeg ∨ op = .bvLit ∨ op = .strLit ∨ op = .realLit ∨
    ∀ {α : Sort _} (iP iN bL sL rL dflt : α), op.casesLit iP iN bL sL rL dflt = dflt := by
  let D (o : NodeOp) : Prop :=
    ∀ {α : Sort _} (iP iN bL sL rL dflt : α), o.casesLit iP iN bL sL rL dflt = dflt
  change op = .intPos ∨ op = .intNeg ∨ op = .bvLit ∨ op = .strLit ∨ op = .realLit ∨ D op
  cases op with
  | intPos  => exact .inl rfl
  | intNeg  => exact .inr (.inl rfl)
  | bvLit   => exact .inr (.inr (.inl rfl))
  | strLit  => exact .inr (.inr (.inr (.inl rfl)))
  | realLit => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | _       => exact .inr (.inr (.inr (.inr (.inr fun _ _ _ _ _ _ => rfl))))

theorem StepOp.casesCtrl_elim (opc : StepOp) :
    opc = .assume ∨ opc = .lemma ∨ opc = .push ∨ opc = .pop ∨
    ∀ {α : Sort _} (a l pu po dflt : α), opc.casesCtrl a l pu po dflt = dflt := by
  let D (o : StepOp) : Prop :=
    ∀ {α : Sort _} (a l pu po dflt : α), o.casesCtrl a l pu po dflt = dflt
  change opc = .assume ∨ opc = .lemma ∨ opc = .push ∨ opc = .pop ∨ D opc
  cases opc with
  | assume => exact .inl rfl
  | lemma  => exact .inr (.inl rfl)
  | push   => exact .inr (.inr (.inl rfl))
  | pop    => exact .inr (.inr (.inr (.inl rfl)))
  | _      => exact .inr (.inr (.inr (.inr fun _ _ _ _ _ => rfl)))

protected theorem ite_false_elim {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then false else b) = true) : ¬ P ∧ b = true := by
  by_cases hp : P <;> simp [hp] at h; exact ⟨hp, h⟩

protected theorem ite_none_elim {P : Prop} [Decidable P] {α : Type} {x : Option α} {y : α}
    (h : (if P then none else x) = some y) : ¬ P ∧ x = some y := by
  by_cases hp : P <;> simp [hp] at h; exact ⟨hp, h⟩

protected theorem ite_some_elim {P : Prop} [Decidable P] {α : Type} {a y : α}
    (h : (if P then some a else none) = some y) : P ∧ a = y := by
  by_cases hp : P <;> simp [hp] at h; exact ⟨hp, h⟩

protected theorem dite_none_elim {P : Prop} [Decidable P] {α : Type} {f : P → Option α} {y : α}
    (h : (if hp : P then f hp else none) = some y) : ∃ hp : P, f hp = some y := by
  by_cases hp : P <;> simp [hp] at h; exact ⟨hp, h⟩

protected theorem dite_false_elim {P : Prop} [Decidable P] {f : P → Bool}
    (h : (if hp : P then f hp else false) = true) : ∃ hp : P, f hp = true := by
  by_cases hp : P <;> simp [hp] at h; exact ⟨hp, h⟩

protected theorem isBinderNodeOp_eq_true_iff (op : NodeOp) :
    isBinderNodeOp op = true ↔ op = .forallOp ∨ op = .existsOp ∨ op = .lambdaOp := by
  refine ⟨?_, fun h => by rcases h with rfl | rfl | rfl <;> rfl⟩
  cases op with
  | forallOp => exact fun _ => .inl rfl | existsOp => exact fun _ => .inr (.inl rfl)
  | lambdaOp => exact fun _ => .inr (.inr rfl)
  | _ => exact fun h => False.elim (Bool.false_ne_true h)

protected theorem tableFold_inv {R E : Type} (step : Array E → R → Option E)
    (tbl : List R → Array E → Option (Array E))
    (hnil : ∀ acc, tbl [] acc = some acc)
    (hcons : ∀ r rs acc, tbl (r :: rs) acc =
      match step acc r with | none => none | some e => tbl rs (acc.push e))
    (rs : List R) :
    ∀ (acc out : Array E),
      tbl rs acc = some out →
      ArrayPrefix acc out ∧
      out.size = acc.size + rs.length ∧
      (∀ k (hk : k < rs.length),
        ∃ (pref : Array E) (e : E),
          pref.size = acc.size + k ∧
          ArrayPrefix pref out ∧
          out[acc.size + k]? = some e ∧
          step pref rs[k] = some e) := by
  induction rs with
  | nil =>
    intro acc out h; rw [hnil] at h; rcases Option.some.inj h with rfl
    exact ⟨arrayPrefix_refl acc, by simp, fun _ hk => by simp at hk⟩
  | cons r rs ih =>
    intro acc out h; rw [hcons] at h
    cases hrec : step acc r with
    | none => rw [hrec] at h; cases h
    | some e =>
      rw [hrec] at h; dsimp only at h
      rcases ih (acc.push e) out h with ⟨hpfx, hsz, hstep⟩
      refine ⟨arrayPrefix_trans (arrayPrefix_push acc e) hpfx,
        by simpa [Array.size_push, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm] using hsz, fun k hk => ?_⟩
      cases k with
      | zero =>
        exact ⟨acc, e, by omega, arrayPrefix_trans (arrayPrefix_push acc e) hpfx,
          by simpa [Array.getElem_push_eq] using hpfx.2 acc.size (by simp), hrec⟩
      | succ k' =>
        rcases hstep k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, e', _, hppfx, hget', hprec⟩
        have hidx : (acc.push e).size + k' = acc.size + (k' + 1) := by
          simp [Array.size_push]; omega
        exact ⟨pref, e', by omega, hppfx, by rwa [← hidx], hprec⟩

/-- Unified literal-node validation inversion, avoiding 146-way `NodeOp` splits in callers. -/
protected theorem validateNodeRec?_lit_inv {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo}
    (hrec : validateNodeRec? localPool localLits sorts syms acc r = some info)
    (har : r.ar = .literal) :
    ∃ (hs : r.sortId.toNat < sorts.size) (op : NodeOp) (limbs : List UInt64),
      NodeOp.ofUInt16? r.op = some op ∧
      r.a0.toNat + r.a1.toNat ≤ localLits.size ∧
      extractLitLimbs? localLits r.a0.toNat r.a1.toNat = some limbs ∧
      info.sort = sorts[r.sortId.toNat] ∧
      info.varSymId? = none ∧
      ((op = .intPos ∧ sorts[r.sortId.toNat] = .int ∧ nonZeroTopLimbB limbs = true ∧
          info.natLit? = some (limbsToNat limbs)) ∨
       (op = .intNeg ∧ sorts[r.sortId.toNat] = .int ∧ !limbs.isEmpty = true ∧
          nonZeroTopLimbB limbs = true ∧ info.natLit? = none) ∨
       (op = .realLit ∧ sorts[r.sortId.toNat] = .real ∧ (limbsToRat? limbs).isSome = true ∧
          info.natLit? = none) ∨
       (∃ w, op = .bvLit ∧ sorts[r.sortId.toNat] = .bv w ∧ bvLitCanonicalB w limbs = true ∧
          info.natLit? = none) ∨
       (op = .strLit ∧ sorts[r.sortId.toNat] = .seq .char ∧
          (limbsToSmtString? limbs).isSome = true ∧ info.natLit? = none)) := by
  unfold validateNodeRec? at hrec
  rcases Wire.dite_none_elim hrec with ⟨hs, hrec⟩
  dsimp only [bind, Option.bind] at hrec
  cases hop : NodeOp.ofUInt16? r.op with
  | none => rw [hop] at hrec; cases hrec
  | some op =>
    rw [hop, har] at hrec; dsimp only at hrec
    rcases Wire.ite_none_elim hrec with ⟨hlim, hrec⟩
    cases hl : extractLitLimbs? localLits r.a0.toNat r.a1.toNat with
    | none => rw [hl] at hrec; cases hrec
    | some limbs =>
      rw [hl] at hrec; dsimp only at hrec
      refine ⟨hs, op, limbs, rfl, Nat.le_of_not_lt hlim, rfl, ?_⟩
      rcases NodeOp.lit_cases op with rfl | rfl | rfl | rfl | rfl | hother
      · rcases Wire.ite_some_elim hrec with ⟨hok, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨hok.1.symm, rfl, Or.inl ⟨rfl, hok.1, hok.2, rfl⟩⟩
      · rcases Wire.ite_some_elim hrec with ⟨hok, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨hok.1.1.symm, rfl, Or.inr (Or.inl ⟨rfl, hok.1.1, hok.1.2, hok.2, rfl⟩)⟩
      · dsimp only [NodeOp.casesOn] at hrec
        cases hsB : sorts[r.sortId.toNat] with
        | bv w =>
          rw [hsB] at hrec; dsimp only at hrec
          rcases Wire.ite_some_elim hrec with ⟨hok, rfl⟩
          exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨w, rfl, rfl, hok, rfl⟩)))⟩
        | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
          rw [hsB] at hrec; cases hrec
      · rcases Wire.ite_some_elim hrec with ⟨hok, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨hok.1.symm, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hok.1, hok.2, rfl⟩)))⟩
      · rcases Wire.ite_some_elim hrec with ⟨hok, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨hok.1.symm, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hok.1, hok.2, rfl⟩))⟩
      · change (op.casesLit _ _ _ _ _ (fun _ : Unit => none)) () = some info at hrec
        rw [hother] at hrec; cases hrec

private theorem evalPureOpWith?_cases (op : NodeOp) :
    op = .bvextract ∨
    (op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
      op = .bvRotateLeft ∨ op = .bvRotateRight ∨ op = .intToBv) ∨
    ∀ (tm : TheoryModel) (n1 n2 : Nat → Option Nat) (ds : SmtSort)
      (cs : List Nat) (vs : List (DynVal tm.R tm.U tm.D)),
      evalPureOpWith? tm n1 op ds cs vs = evalPureOpWith? tm n2 op ds cs vs := by
  let D (o : NodeOp) : Prop := ∀ (tm : TheoryModel) (n1 n2 : Nat → Option Nat) (ds : SmtSort)
    (cs : List Nat) (vs : List (DynVal tm.R tm.U tm.D)),
    evalPureOpWith? tm n1 o ds cs vs = evalPureOpWith? tm n2 o ds cs vs
  change op = .bvextract ∨ (op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
    op = .bvRotateLeft ∨ op = .bvRotateRight ∨ op = .intToBv) ∨ D op
  cases op with
  | bvextract     => exact .inl rfl
  | bvZeroExtend  => exact .inr (.inl (.inl rfl))
  | bvSignExtend  => exact .inr (.inl (.inr (.inl rfl)))
  | bvRepeat      => exact .inr (.inl (.inr (.inr (.inl rfl))))
  | bvRotateLeft  => exact .inr (.inl (.inr (.inr (.inr (.inl rfl)))))
  | bvRotateRight => exact .inr (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
  | intToBv       => exact .inr (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))
  | _             => exact .inr (.inr fun _ _ _ _ _ _ => rfl)

/-- Congruence of `evalPureOpWith?` when `natLitAt?` agrees on `children`. -/
protected theorem evalPureOpWith?_congr (tm : TheoryModel) (n1 n2 : Nat → Option Nat)
    (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (vals : List (DynVal tm.R tm.U tm.D))
    (hnat : ∀ c ∈ children, n1 c = n2 c) :
    evalPureOpWith? tm n1 op declSort children vals =
      evalPureOpWith? tm n2 op declSort children vals := by
  rcases evalPureOpWith?_cases op with rfl | hidx1 | hother
  · rcases children with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨_, _ | _⟩⟩⟩ <;>
      rcases vals with _ | ⟨_, _ | ⟨_, _ | ⟨⟨σ, x⟩, _ | _⟩⟩⟩ <;>
      try (first | rfl | (cases σ <;> rfl); done)
    cases σ with
    | bv w =>
      change Option.bind (n1 cHi) (fun hi => Option.bind (n1 cLo) _) =
             Option.bind (n2 cHi) (fun hi => Option.bind (n2 cLo) _)
      rw [hnat cHi (List.mem_cons_self ..),
        hnat cLo (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
    | _ => rfl
  · rcases children with _ | ⟨cK, _ | ⟨_, _ | _⟩⟩ <;>
      rcases vals with _ | ⟨_, _ | ⟨⟨σ, x⟩, _ | _⟩⟩ <;>
      try (rcases hidx1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (cases σ <;> rfl); done)
    have hK := hnat cK (List.mem_cons_self ..)
    rcases hidx1 with rfl | rfl | rfl | rfl | rfl | rfl <;> cases σ <;>
      first | rfl | (change Option.bind (n1 cK) _ = Option.bind (n2 cK) _; rw [hK])
  · exact hother tm n1 n2 declSort children vals

protected theorem castDynVal?_self {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (v : Value R U D σ) : castDynVal? σ (⟨σ, v⟩ : DynVal R U D) = some v :=
  dite_eq_left rfl

protected theorem castDynVal?_of_fst {R : Type} {U D : Nat → Type}
    {dv : DynVal R U D} {σ : SmtSort} (h : dv.1 = σ) :
    ∃ v : Value R U D σ, castDynVal? σ dv = some v ∧ dv = ⟨σ, v⟩ := by
  cases dv with | mk σ' v => dsimp only at h; subst h; exact ⟨v, Wire.castDynVal?_self σ' v, rfl⟩

protected theorem castDynList?_of_allEqSort {R : Type} {U D : Nat → Type} (σ : SmtSort) :
    ∀ {dvs : List (DynVal R U D)},
      allEqSort σ (dvs.map Sigma.fst) = true →
      ∃ xs : List (Value R U D σ), castDynList? σ dvs = some xs ∧ xs.length = dvs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | dv :: dvs, h => by
    change ((dv.1 == σ) && allEqSort σ (dvs.map Sigma.fst)) = true at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    rcases Wire.castDynVal?_of_fst h.1 with ⟨x, hcx, _⟩
    rcases Wire.castDynList?_of_allEqSort σ h.2 with ⟨xs, hcxs, hlen⟩
    refine ⟨x :: xs, ?_, congrArg Nat.succ hlen⟩
    change (do let y ← castDynVal? σ dv; let ys ← castDynList? σ dvs; some (y :: ys)) =
      some (x :: xs)
    rw [hcx]; dsimp only [bind, Option.bind]; rw [hcxs]

protected theorem castDynList?_singleton_of_fst {R : Type} {U D : Nat → Type}
    {σ : SmtSort} {dv : DynVal R U D} (h : dv.1 = σ) :
    ∃ x : Value R U D σ, castDynList? σ [dv] = some [x] ∧ dv = ⟨σ, x⟩ := by
  rcases Wire.castDynVal?_of_fst h with ⟨x, hcx, hdv⟩
  refine ⟨x, ?_, hdv⟩
  change (do let y ← castDynVal? σ dv; let ys ← castDynList? σ []; some (y :: ys)) = some [x]
  rw [hcx]; rfl

protected theorem castDynList?_pair_of_fst {R : Type} {U D : Nat → Type}
    {σ : SmtSort} {dv1 dv2 : DynVal R U D} (h1 : dv1.1 = σ) (h2 : dv2.1 = σ) :
    ∃ (x y : Value R U D σ),
      castDynList? σ [dv1, dv2] = some [x, y] ∧ dv1 = ⟨σ, x⟩ ∧ dv2 = ⟨σ, y⟩ := by
  rcases Wire.castDynVal?_of_fst h1 with ⟨x, hcx, hdv1⟩
  rcases Wire.castDynList?_singleton_of_fst h2 with ⟨y, hcy, hdv2⟩
  refine ⟨x, y, ?_, hdv1, hdv2⟩
  change (do let z ← castDynVal? σ dv1; let zs ← castDynList? σ [dv2]; some (z :: zs)) =
    some [x, y]
  rw [hcx]; dsimp only [bind, Option.bind]; rw [hcy]

protected theorem castDynArgs?_of_sorts {R : Type} {U D : Nat → Type} :
    ∀ {dom : List SmtSort} {dvs : List (DynVal R U D)},
      dvs.map Sigma.fst = dom →
      ∃ a : ArgsVal R U D dom, castDynArgs? dom dvs = some a
  | [], [], _ => ⟨.nil, rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | σ :: σs, dv :: dvs, h => by
    rcases List.cons.inj h with ⟨h1, h2⟩
    rcases Wire.castDynVal?_of_fst h1 with ⟨x, hcx, _⟩
    rcases Wire.castDynArgs?_of_sorts h2 with ⟨xs, hcxs⟩
    refine ⟨ArgsVal.cons x xs, ?_⟩
    change (do let y ← castDynVal? σ dv; let ys ← castDynArgs? σs dvs; some (ArgsVal.cons y ys)) =
      some (ArgsVal.cons x xs)
    rw [hcx]; dsimp only [bind, Option.bind]; rw [hcxs]

private theorem evalBvConcatLoop_of_sumBvWidths? {R : Type} {U D : Nat → Type} :
    ∀ (wAcc : Nat) (acc : BitVec wAcc) (rest : List (DynVal R U D)) (tw : Nat),
      sumBvWidths?.loop wAcc (rest.map Sigma.fst) = some tw →
      ∃ x : BitVec tw, evalBvConcatLoop wAcc acc rest = some ⟨tw, x⟩
  | _, acc, [], _, h => by cases h; exact ⟨acc, rfl⟩
  | wAcc, acc, ⟨.bv w, x⟩ :: rest, tw, h =>
    evalBvConcatLoop_of_sumBvWidths? (wAcc + w) (Ops.Bv.bvconcat acc x) rest tw h
  | _, _, ⟨.bool, _⟩ :: _, _, h | _, _, ⟨.int, _⟩ :: _, _, h | _, _, ⟨.real, _⟩ :: _, _, h
  | _, _, ⟨.array _ _, _⟩ :: _, _, h | _, _, ⟨.usort _, _⟩ :: _, _, h
  | _, _, ⟨.seq _, _⟩ :: _, _, h | _, _, ⟨.char, _⟩ :: _, _, h | _, _, ⟨.regLan, _⟩ :: _, _, h
  | _, _, ⟨.dt _, _⟩ :: _, _, h => by cases h

protected theorem evalBvConcat?_of_sumBvWidths? {R : Type} {U D : Nat → Type}
    {dvs : List (DynVal R U D)} {tw : Nat} (h : sumBvWidths? (dvs.map Sigma.fst) = some tw) :
    ∃ x : BitVec tw, evalBvConcat? dvs = some ⟨tw, x⟩ := by
  rcases dvs with _ | ⟨⟨σ, x0⟩, rest⟩; · cases h
  cases σ with
  | bv w0 => exact evalBvConcatLoop_of_sumBvWidths? w0 x0 rest tw h
  | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ => cases h

private theorem sound_unary_fixed {tm : TheoryModel} {natAt? : Nat → Option Nat}
    {acc : Array ValidNodeInfo} {op : NodeOp} {sA sR declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal tm.R tm.U tm.D)}
    {f : Value tm.R tm.U tm.D sA → Value tm.R tm.U tm.D sR}
    (hchk : checkOpTypingB acc op children declSort =
      (((children.map fun c => if h : c < acc.size then acc[c].sort else .bool) == [sA]) &&
        (declSort == sR)))
    (hev : evalPureOpWith? tm natAt? op sR children vals = evalUnaryOp? sA sR f vals)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (htype : checkOpTypingB acc op children declSort = true) :
    ∃ v : Value tm.R tm.U tm.D declSort,
      evalPureOpWith? tm natAt? op declSort children vals = some ⟨declSort, v⟩ := by
  rw [hchk, ← hsort, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at htype
  rcases htype with ⟨hvs, rfl⟩
  rcases vals with _ | ⟨dv0, _ | _⟩
  · cases hvs
  · rcases List.cons.inj hvs with ⟨h0, _⟩
    rcases Wire.castDynList?_singleton_of_fst h0 with ⟨a, ha, _⟩
    rw [hev]; unfold evalUnaryOp?; rw [ha]; exact ⟨f a, rfl⟩
  · rcases List.cons.inj hvs with ⟨_, h1⟩; cases h1

private theorem sound_binary_fixed {tm : TheoryModel} {natAt? : Nat → Option Nat}
    {acc : Array ValidNodeInfo} {op : NodeOp} {sA sR declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal tm.R tm.U tm.D)}
    {f : Value tm.R tm.U tm.D sA → Value tm.R tm.U tm.D sA → Value tm.R tm.U tm.D sR}
    (hchk : checkOpTypingB acc op children declSort =
      (((children.map fun c => if h : c < acc.size then acc[c].sort else .bool) == [sA, sA]) &&
        (declSort == sR)))
    (hev : evalPureOpWith? tm natAt? op sR children vals = evalBinaryOp? sA sR f vals)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (htype : checkOpTypingB acc op children declSort = true) :
    ∃ v : Value tm.R tm.U tm.D declSort,
      evalPureOpWith? tm natAt? op declSort children vals = some ⟨declSort, v⟩ := by
  rw [hchk, ← hsort, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at htype
  rcases htype with ⟨hvs, rfl⟩
  rcases vals with _ | ⟨dv0, _ | ⟨dv1, _ | _⟩⟩
  · cases hvs
  · rcases List.cons.inj hvs with ⟨_, h1⟩; cases h1
  · rcases List.cons.inj hvs with ⟨h0, h1⟩
    rcases List.cons.inj h1 with ⟨h1, _⟩
    rcases Wire.castDynList?_pair_of_fst h0 h1 with ⟨a, b, hab, _, _⟩
    rw [hev]; unfold evalBinaryOp?; rw [hab]; exact ⟨f a b, rfl⟩
  · rcases List.cons.inj hvs with ⟨_, h1⟩
    rcases List.cons.inj h1 with ⟨_, h2⟩; cases h2

private theorem sound_nary_fixed {tm : TheoryModel} {natAt? : Nat → Option Nat}
    {acc : Array ValidNodeInfo} {op : NodeOp} {σ declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal tm.R tm.U tm.D)}
    {f : List (Value tm.R tm.U tm.D σ) → Value tm.R tm.U tm.D σ}
    (hchk : checkOpTypingB acc op children declSort =
      ((decide (children.length ≥ 2) &&
        allEqSort σ (children.map fun c => if h : c < acc.size then acc[c].sort else .bool)) &&
        (declSort == σ)))
    (hev : evalPureOpWith? tm natAt? op σ children vals =
      do let xs ← castDynList? σ vals; some ⟨σ, f xs⟩)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (htype : checkOpTypingB acc op children declSort = true) :
    ∃ v : Value tm.R tm.U tm.D declSort,
      evalPureOpWith? tm natAt? op declSort children vals = some ⟨declSort, v⟩ := by
  rw [hchk, ← hsort, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at htype
  rcases htype with ⟨⟨_, hall⟩, rfl⟩
  rcases Wire.castDynList?_of_allEqSort _ hall with ⟨xs, hxs, _⟩
  rw [hev]; dsimp only [bind, Option.bind]; rw [hxs]; exact ⟨f xs, rfl⟩

private theorem sound_bv_unary {tm : TheoryModel} {natAt? : Nat → Option Nat}
    {acc : Array ValidNodeInfo} {op : NodeOp} {retFn : Nat → SmtSort} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal tm.R tm.U tm.D)}
    {f : ∀ w, BitVec w → Value tm.R tm.U tm.D (retFn w)}
    (hchk : checkOpTypingB acc op children declSort =
      match children.map fun c => if h : c < acc.size then acc[c].sort else .bool with
      | [.bv w] => declSort == retFn w | _ => false)
    (hev : ∀ w (x : BitVec w),
      evalPureOpWith? tm natAt? op (retFn w) children [⟨.bv w, x⟩] = some ⟨retFn w, f w x⟩)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (htype : checkOpTypingB acc op children declSort = true) :
    ∃ v : Value tm.R tm.U tm.D declSort,
      evalPureOpWith? tm natAt? op declSort children vals = some ⟨declSort, v⟩ := by
  rw [hchk, ← hsort] at htype
  rcases vals with _ | ⟨⟨s0, x⟩, t1⟩; · cases htype
  cases s0 with
  | bv w =>
    cases t1; rotate_left; · cases htype
    dsimp only [List.map] at htype; rcases beq_iff_eq.mp htype with rfl
    exact ⟨f w x, hev w x⟩
  | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ => cases htype

private theorem sound_bv_nary {tm : TheoryModel} {natAt? : Nat → Option Nat}
    {acc : Array ValidNodeInfo} {op : NodeOp} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal tm.R tm.U tm.D)}
    {f : ∀ w, List (BitVec w) → BitVec w}
    (hchk : checkOpTypingB acc op children declSort =
      match children.map fun c => if h : c < acc.size then acc[c].sort else .bool with
      | .bv w :: s1 :: rest => allEqSort (.bv w) (s1 :: rest) && (declSort == .bv w)
      | _ => false)
    (hev : ∀ w (x0 : BitVec w) rest,
      evalPureOpWith? tm natAt? op (.bv w) children (⟨.bv w, x0⟩ :: rest) =
        do let xs ← castDynList? (.bv w) (⟨.bv w, x0⟩ :: rest); some ⟨.bv w, f w xs⟩)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (htype : checkOpTypingB acc op children declSort = true) :
    ∃ v : Value tm.R tm.U tm.D declSort,
      evalPureOpWith? tm natAt? op declSort children vals = some ⟨declSort, v⟩ := by
  rw [hchk, ← hsort] at htype
  rcases vals with _ | ⟨⟨s0, x0⟩, t1⟩; · cases htype
  cases s0 with
  | bv w =>
    rcases t1 with _ | ⟨dv1, r2⟩; · cases htype
    dsimp only [List.map] at htype; rw [Bool.and_eq_true, beq_iff_eq] at htype
    rcases htype with ⟨ht1, rfl⟩
    have hall : allEqSort (.bv w) ((⟨.bv w, x0⟩ :: dv1 :: r2).map Sigma.fst) = true := by
      change ((SmtSort.bv w == .bv w) && allEqSort (.bv w) ((dv1 :: r2).map Sigma.fst)) = true
      rw [Bool.and_eq_true]; exact ⟨beq_self_eq_true _, ht1⟩
    rcases Wire.castDynList?_of_allEqSort (.bv w) hall with ⟨xs, hxs, _⟩
    rw [hev w x0 (dv1 :: r2)]; dsimp only [bind, Option.bind]; rw [hxs]; exact ⟨f w xs, rfl⟩
  | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ => cases htype

private theorem sound_bv_binary {tm : TheoryModel} {natAt? : Nat → Option Nat}
    {acc : Array ValidNodeInfo} {op : NodeOp} {retFn : Nat → SmtSort} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal tm.R tm.U tm.D)}
    {f : ∀ w, BitVec w → BitVec w → Value tm.R tm.U tm.D (retFn w)}
    (hchk : checkOpTypingB acc op children declSort =
      match children.map fun c => if h : c < acc.size then acc[c].sort else .bool with
      | [.bv w1, .bv w2] => (w1 == w2) && (declSort == retFn w1) | _ => false)
    (hev : ∀ w (x : BitVec w) (dv2 : DynVal tm.R tm.U tm.D),
      evalPureOpWith? tm natAt? op (retFn w) children [⟨.bv w, x⟩, dv2] =
        do let y ← castDynVal? (.bv w) dv2; some ⟨retFn w, f w x y⟩)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (htype : checkOpTypingB acc op children declSort = true) :
    ∃ v : Value tm.R tm.U tm.D declSort,
      evalPureOpWith? tm natAt? op declSort children vals = some ⟨declSort, v⟩ := by
  rw [hchk, ← hsort] at htype
  rcases vals with _ | ⟨⟨s0, x⟩, t1⟩; · cases htype
  cases s0 with
  | bv w1 =>
    rcases t1 with _ | ⟨⟨s1, y⟩, t2⟩; · cases htype
    cases s1 with
    | bv w2 =>
      cases t2; rotate_left; · cases htype
      dsimp only [List.map] at htype; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at htype
      rcases htype with ⟨rfl, rfl⟩
      rw [hev w1 x ⟨.bv w1, y⟩]; dsimp only [bind, Option.bind]
      rw [Wire.castDynVal?_self]; exact ⟨f w1 x y, rfl⟩
    | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ => cases htype
  | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ => cases htype

private theorem sound_bv_idx1 {tm : TheoryModel} {natAt? : Nat → Option Nat}
    {acc : Array ValidNodeInfo} {op : NodeOp} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal tm.R tm.U tm.D)}
    {outW : Nat → Nat → Nat} {chkBody : Nat → Option Nat → SmtSort → Bool}
    {f : ∀ k w, BitVec w → BitVec (outW w k)}
    (hlen : vals.length = children.length)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (hnat : ∀ c ∈ children,
      (if h : c < acc.size then acc[c].natLit? else none) = natAt? c)
    (hchk : checkOpTypingB acc op children declSort =
      match children, children.map fun c => if h : c < acc.size then acc[c].sort else .bool with
      | [cK, _], [.int, .bv w] =>
        chkBody w (if h : cK < acc.size then acc[cK].natLit? else none) declSort
      | _, _ => false)
    (hbody : ∀ w kOpt ds, chkBody w kOpt ds = true → ∃ k, kOpt = some k ∧ ds = .bv (outW w k))
    (hev : ∀ cK cX v0 w (x : BitVec w),
      evalPureOpWith? tm natAt? op (.bv (outW w 0)) [cK, cX] [v0, ⟨.bv w, x⟩] =
        do let k ← natAt? cK; some ⟨.bv (outW w k), f k w x⟩)
    (htype : checkOpTypingB acc op children declSort = true) :
    ∃ v : Value tm.R tm.U tm.D declSort,
      evalPureOpWith? tm natAt? op declSort children vals = some ⟨declSort, v⟩ := by
  rw [hchk, ← hsort] at htype
  rcases children with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;> try (cases htype; done)
  rcases vals with _ | ⟨⟨s0, v0⟩, _ | ⟨⟨s1, x⟩, _ | _⟩⟩ <;>
    try (first | (cases hlen; done) | (cases htype; done))
  cases s0 <;> try (cases htype; done)
  cases s1 with
  | bv w =>
    dsimp only [List.map] at htype; rw [hnat cK (List.mem_cons_self ..)] at htype
    rcases hbody w (natAt? cK) declSort htype with ⟨k, hK, rfl⟩
    have hev' := hev cK cX ⟨.int, v0⟩ w x
    have hign : evalPureOpWith? tm natAt? op (.bv (outW w k)) [cK, cX] [⟨.int, v0⟩, ⟨.bv w, x⟩] =
        evalPureOpWith? tm natAt? op (.bv (outW w 0)) [cK, cX] [⟨.int, v0⟩, ⟨.bv w, x⟩] := by
      cases op <;> rfl
    rw [hign, hev']; dsimp only [bind, Option.bind]; rw [hK]; exact ⟨f k w x, rfl⟩
  | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ => cases htype

private theorem sound_poly_chain {tm : TheoryModel} {declSort : SmtSort}
    {vals : List (DynVal tm.R tm.U tm.D)}
    (htype : (match vals.map Sigma.fst with
      | s0 :: s1 :: rs => allEqSort s0 (s1 :: rs) && (declSort == .bool)
      | _ => false) = true) :
    ∃ (σ : SmtSort) (x0 : Value tm.R tm.U tm.D σ) (rest : List (DynVal tm.R tm.U tm.D))
      (xs : List (Value tm.R tm.U tm.D σ)),
      vals = ⟨σ, x0⟩ :: rest ∧ castDynList? σ (⟨σ, x0⟩ :: rest) = some xs ∧ declSort = .bool := by
  rcases vals with _ | ⟨⟨σ, x0⟩, _ | ⟨dv1, r2⟩⟩ <;> try (cases htype; done)
  dsimp only [List.map] at htype; rw [Bool.and_eq_true, beq_iff_eq] at htype
  have hall : allEqSort σ ((⟨σ, x0⟩ :: dv1 :: r2).map Sigma.fst) = true := by
    change ((σ == σ) && allEqSort σ ((dv1 :: r2).map Sigma.fst)) = true
    rw [Bool.and_eq_true]; exact ⟨beq_self_eq_true σ, htype.1⟩
  rcases Wire.castDynList?_of_allEqSort σ hall with ⟨xs, hxs, _⟩
  exact ⟨σ, x0, dv1 :: r2, xs, rfl, hxs, htype.2⟩

/-- Unified non-binder operator typing soundness over `evalPureOpWith?`, shared by both
`Dag.evalDagPureOp?_sound` (`PROB ‖ CERT`) and `Wire.AssertsK` (`PROB`). -/
protected theorem evalPureOpWith?_sound (tm : TheoryModel) (natAt? : Nat → Option Nat)
    {acc : Array ValidNodeInfo} {op : NodeOp} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal tm.R tm.U tm.D)}
    (hnb : isBinderNodeOp op = false)
    (htype : checkOpTypingB acc op children declSort = true)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (hnat : ∀ c ∈ children,
      (if h : c < acc.size then acc[c].natLit? else none) = natAt? c) :
    ∃ v : Value tm.R tm.U tm.D declSort,
      evalPureOpWith? tm natAt? op declSort children vals = some ⟨declSort, v⟩ := by
  have hlen : vals.length = children.length := by
    simpa only [List.length_map] using congrArg List.length hsort
  cases op with
  | boolTrue =>
    change (children.isEmpty && (declSort == .bool)) = true at htype
    rw [Bool.and_eq_true, beq_iff_eq] at htype; rcases htype with ⟨_, rfl⟩; exact ⟨True, rfl⟩
  | boolFalse =>
    change (children.isEmpty && (declSort == .bool)) = true at htype
    rw [Bool.and_eq_true, beq_iff_eq] at htype; rcases htype with ⟨_, rfl⟩; exact ⟨False, rfl⟩
  | not | intNegOp | intAbs | intPow2 | intLog2 | intDivByZero | modByZero | intIsPow2
  | toReal | toInt | isInt | realNegOp | realAbs | realDivByZero =>
    exact sound_unary_fixed rfl rfl hsort htype
  | implies | intSub | intDiv | intMod | intDivTotal | intModTotal
  | intLe | intLt | intGe | intGt
  | realSub | realDiv | realDivTotal | realLe | realLt | realGe | realGt =>
    exact sound_binary_fixed rfl rfl hsort htype
  | and | or | xor | intAdd | intMul | realAdd | realMul =>
    exact sound_nary_fixed rfl rfl hsort htype
  | eq | distinct =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases sound_poly_chain htype with ⟨σ, x0, rest, xs, rfl, hxs, rfl⟩
    dsimp only [evalPureOpWith?, evalTheoryOp?, NodeOp.casesOn, bind, Option.bind]; rw [hxs]
    first | exact ⟨_, rfl⟩ | (rcases xs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> exact ⟨_, rfl⟩)
  | ite =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases vals with _ | ⟨⟨s0, c⟩, t1⟩; · cases htype
    cases s0 <;> try (cases htype; done)
    rcases t1 with _ | ⟨⟨s1, t⟩, _ | ⟨⟨s2, e⟩, _ | _⟩⟩ <;> try (cases htype; done)
    dsimp only [List.map] at htype; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at htype
    rcases htype with ⟨rfl, rfl⟩
    dsimp only [evalPureOpWith?, evalTheoryOp?, NodeOp.casesOn, bind, Option.bind]
    rw [Wire.castDynVal?_self, Wire.castDynVal?_self]; exact ⟨_, rfl⟩
  | bvnot | bvneg =>
    exact sound_bv_unary (retFn := SmtSort.bv) rfl (fun _ _ => rfl) hsort htype
  | bvnego =>
    exact sound_bv_unary (retFn := fun _ => .bool) rfl (fun _ _ => rfl) hsort htype
  | ubvToInt | sbvToInt | bvSize =>
    exact sound_bv_unary (retFn := fun _ => .int) rfl (fun _ _ => rfl) hsort htype
  | bvand | bvor | bvxor | bvadd | bvmul =>
    exact sound_bv_nary rfl (fun _ _ _ => rfl) hsort htype
  | bvnand | bvnor | bvxnor | bvsub | bvudiv | bvurem | bvsdiv | bvsrem | bvsmod
  | bvshl | bvlshr | bvashr =>
    exact sound_bv_binary (retFn := SmtSort.bv) rfl (fun _ _ _ => rfl) hsort htype
  | bvcomp =>
    exact sound_bv_binary (retFn := fun _ => .bv 1) rfl (fun _ _ _ => rfl) hsort htype
  | bvult | bvule | bvugt | bvuge | bvslt | bvsle | bvsgt | bvsge
  | bvuaddo | bvsaddo | bvumulo | bvsmulo | bvusubo | bvssubo | bvsdivo =>
    exact sound_bv_binary (retFn := fun _ => .bool) rfl (fun _ _ _ => rfl) hsort htype
  | bvconcat =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases Wire.ite_false_elim htype with ⟨_, htype⟩
    cases hsum : sumBvWidths? (vals.map Sigma.fst) with
    | none => rw [hsum] at htype; cases htype
    | some tw =>
      rw [hsum] at htype; dsimp only at htype; rw [Bool.and_eq_true, beq_iff_eq] at htype
      rcases htype with ⟨_, rfl⟩
      rcases Wire.evalBvConcat?_of_sumBvWidths? hsum with ⟨x, hx⟩
      dsimp only [evalPureOpWith?, evalTheoryOp?, NodeOp.casesOn, bind, Option.bind]
      rw [hx]; exact ⟨x, rfl⟩
  | bvextract =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases children with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨_, _ | _⟩⟩⟩ <;> try (cases htype; done)
    rcases vals with _ | ⟨⟨s0, _⟩, _ | ⟨⟨s1, _⟩, _ | ⟨⟨s2, x⟩, _ | _⟩⟩⟩ <;>
      try (first | (cases hlen; done) | (cases htype; done))
    cases s0 <;> try (cases htype; done)
    cases s1 <;> try (cases htype; done)
    cases s2 with
    | bv w =>
      dsimp only [List.map] at htype
      rw [hnat cHi (List.mem_cons_self ..),
        hnat cLo (List.mem_cons_of_mem _ (List.mem_cons_self ..))] at htype
      cases h1 : natAt? cHi with
      | none => rw [h1] at htype; cases htype
      | some hi =>
        cases h2 : natAt? cLo with
        | none => rw [h1, h2] at htype; cases htype
        | some lo =>
          rw [h1, h2] at htype; dsimp only at htype; rw [Bool.and_eq_true, beq_iff_eq] at htype
          rcases htype with ⟨_, rfl⟩
          dsimp only [evalPureOpWith?, NodeOp.casesOn, bind, Option.bind]
          rw [h1, h2]; exact ⟨_, rfl⟩
    | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ => cases htype
  | bvZeroExtend | bvSignExtend =>
    exact sound_bv_idx1 (outW := (· + ·))
      (chkBody := fun w o ds => match o with
        | some k => decide (w + k < maxBvWidth) && (ds == .bv (w + k)) | none => false)
      hlen hsort hnat rfl
      (fun _ o _ h => by
        cases o with
        | none => cases h
        | some k => rw [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨k, rfl, h.2⟩)
      (fun _ _ _ _ _ => rfl) htype
  | bvRepeat =>
    exact sound_bv_idx1 (outW := (· * ·))
      (chkBody := fun w o ds => match o with
        | some k => (decide (1 ≤ k) && decide (w * k < maxBvWidth)) && (ds == .bv (w * k))
        | none => false)
      hlen hsort hnat rfl
      (fun _ o _ h => by
        cases o with
        | none => cases h
        | some k => rw [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨k, rfl, h.2⟩)
      (fun _ _ _ _ _ => rfl) htype
  | bvRotateLeft | bvRotateRight =>
    exact sound_bv_idx1 (outW := fun w _ => w)
      (chkBody := fun w o ds => o.isSome && (ds == .bv w))
      hlen hsort hnat rfl
      (fun _ o _ h => by
        cases o with
        | none => cases h
        | some k => rw [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨k, rfl, h.2⟩)
      (fun _ _ _ _ _ => rfl) htype
  | intToBv =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases children with _ | ⟨cW, _ | ⟨_, _ | _⟩⟩ <;> try (cases htype; done)
    rcases vals with _ | ⟨⟨s0, _⟩, _ | ⟨⟨s1, n⟩, _ | _⟩⟩ <;>
      try (first | (cases hlen; done) | (cases htype; done))
    cases s0 <;> try (cases htype; done)
    cases s1 <;> try (cases htype; done)
    dsimp only [List.map] at htype; rw [hnat cW (List.mem_cons_self ..)] at htype
    cases hW : natAt? cW with
    | none => rw [hW] at htype; cases htype
    | some w =>
      rw [hW] at htype; dsimp only at htype; rw [Bool.and_eq_true, beq_iff_eq] at htype
      rcases htype with ⟨_, rfl⟩
      dsimp only [evalPureOpWith?, NodeOp.casesOn, bind, Option.bind]; rw [hW]; exact ⟨_, rfl⟩
  | arraySelect =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases vals with _ | ⟨⟨s0, arr⟩, t1⟩; · cases htype
    cases s0 with
    | array idx elem =>
      rcases t1 with _ | ⟨⟨s1, i⟩, _ | _⟩ <;> try (cases htype; done)
      dsimp only [List.map] at htype; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at htype
      rcases htype with ⟨rfl, rfl⟩
      dsimp only [evalPureOpWith?, evalTheoryOp?, NodeOp.casesOn, bind, Option.bind]
      rw [Wire.castDynVal?_self]; exact ⟨_, rfl⟩
    | bool | int | real | bv _ | usort _ | seq _ | char | regLan | dt _ => cases htype
  | arrayStore =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases vals with _ | ⟨⟨s0, arr⟩, t1⟩; · cases htype
    cases s0 with
    | array idx elem =>
      rcases t1 with _ | ⟨⟨s1, i⟩, _ | ⟨⟨s2, e⟩, _ | _⟩⟩ <;> try (cases htype; done)
      dsimp only [List.map] at htype
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at htype
      rcases htype with ⟨⟨rfl, rfl⟩, rfl⟩
      dsimp only [evalPureOpWith?, evalTheoryOp?, NodeOp.casesOn, bind, Option.bind]
      rw [Wire.castDynVal?_self, Wire.castDynVal?_self]; exact ⟨_, rfl⟩
    | bool | int | real | bv _ | usort _ | seq _ | char | regLan | dt _ => cases htype
  | arrayConst =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases vals with _ | ⟨⟨s0, e⟩, _ | _⟩ <;> try (cases declSort <;> cases htype; done)
    cases declSort with
    | array idx elem =>
      dsimp only [List.map] at htype; rcases beq_iff_eq.mp htype with rfl
      dsimp only [evalPureOpWith?, evalTheoryOp?, NodeOp.casesOn, bind, Option.bind]
      rw [Wire.castDynVal?_self]; exact ⟨_, rfl⟩
    | bool | int | real | bv _ | usort _ | seq _ | char | regLan | dt _ => cases htype
  | purify | seqUnit =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases vals with _ | ⟨⟨s0, x⟩, _ | _⟩ <;> try (cases htype; done)
    dsimp only [List.map] at htype; rcases beq_iff_eq.mp htype with rfl; exact ⟨_, rfl⟩
  | arrayDeqDiff =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases vals with _ | ⟨⟨s0, a⟩, t1⟩; · cases htype
    cases s0 with
    | array i1 e1 =>
      rcases t1 with _ | ⟨⟨s1, b⟩, t2⟩; · cases htype
      cases s1 with
      | array i2 e2 =>
        cases t2; rotate_left; · cases htype
        dsimp only [List.map] at htype
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at htype
        rcases htype with ⟨⟨rfl, rfl⟩, rfl⟩
        dsimp only [evalPureOpWith?, evalTheoryOp?, NodeOp.casesOn, bind, Option.bind]
        rw [Wire.castDynVal?_self]; exact ⟨_, rfl⟩
      | bool | int | real | bv _ | usort _ | seq _ | char | regLan | dt _ => cases htype
    | bool | int | real | bv _ | usort _ | seq _ | char | regLan | dt _ => cases htype
  | seqEmpty =>
    change (children.isEmpty && declSort.isSeq) = true at htype; rw [Bool.and_eq_true] at htype
    cases declSort with
    | seq elem => exact ⟨([] : List (Value tm.R tm.U tm.D elem)), rfl⟩
    | bool | int | real | bv _ | array _ _ | usort _ | char | regLan | dt _ => cases htype.2
  | seqConcat =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases vals with _ | ⟨⟨s0, xs0⟩, _ | ⟨dv1, r2⟩⟩ <;>
      try (first | (cases htype; done) | (cases s0 <;> cases htype; done))
    cases s0 with
    | seq elem =>
      dsimp only [List.map] at htype; rw [Bool.and_eq_true, beq_iff_eq] at htype
      rcases htype with ⟨ht1, rfl⟩
      have hall : allEqSort (.seq elem)
          ((⟨.seq elem, xs0⟩ :: dv1 :: r2).map Sigma.fst) = true := by
        change ((SmtSort.seq elem == .seq elem) &&
          allEqSort (.seq elem) ((dv1 :: r2).map Sigma.fst)) = true
        rw [Bool.and_eq_true]; exact ⟨beq_self_eq_true _, ht1⟩
      rcases Wire.castDynList?_of_allEqSort (.seq elem) hall with ⟨xss, hcxss, _⟩
      dsimp only [evalPureOpWith?, evalTheoryOp?, NodeOp.casesOn, bind, Option.bind]
      rw [hcxss]; exact ⟨xss.flatten, rfl⟩
    | bool | int | real | bv _ | array _ _ | usort _ | char | regLan | dt _ => cases htype
  | seqLen =>
    dsimp only [checkOpTypingB, NodeOp.casesOn] at htype; rw [← hsort] at htype
    rcases vals with _ | ⟨⟨s0, xs⟩, _ | _⟩ <;>
      try (first | (cases htype; done) | (cases s0 <;> cases htype; done))
    cases s0 with
    | seq elem =>
      dsimp only [List.map] at htype; rcases beq_iff_eq.mp htype with rfl
      exact ⟨(xs.length : Int), rfl⟩
    | bool | int | real | bv _ | array _ _ | usort _ | char | regLan | dt _ => cases htype
  | forallOp | existsOp => exact False.elim (Bool.false_ne_true hnb.symm)
  | _ => exact False.elim (Bool.false_ne_true htype)

end

end LeanQbe.T.Examples.Cpc.Wire
