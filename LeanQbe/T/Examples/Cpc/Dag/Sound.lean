/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.Dag.Eval
import Init.Omega

/-!
# Typing Soundness & Semantic Equation Library (`Cpc.Dag.Sound`)

Proves the Phase 0 PR 0.4 typing soundness theorems over the combined `PROB ‖ CERT` `CPC1` DAG
(`DagView`), strictly within `<= std3`:

1. **Combined `PROB ‖ CERT` Typing Soundness (`dagWf_evalDagNode_sort`,
   `dagWf_evalDagNode_typed`)**:
   Under `DagWf d.prob d.cert` alone, every node `i < d.nNodes` across `PROB.NODE ‖ CERT.NODEX`
   evaluates under any `M : Model d.sig` and `env : VarEnv M.R M.U M.D` to a value at its exact
   declared sort `d.nodeSort i`, agreeing identically with `Wire.Prob.evalNode` on every `PROB`
   node.
2. **Zero-Fallback Soundness**:
   - `dagWf_evalDagStep?_some_nonBinder`: under `d.Wf` alone, every non-binder node `i < d.nNodes`
     evaluates with zero fallback in `evalDagStep?`.
   - `fullWf_evalDagNode?_sound`: under `d.FullWf` (`d.Wf ∧ d.StrictBinders`), the strict recursive
     evaluator `d.evalDagNode? M i env` returns `some ⟨d.nodeSort i, v⟩` for every node
     `i < d.nNodes` (including `forallOp` / `existsOp`).
   - `qf_dagWf_evalDagNode?_sound`: under `d.Wf ∧ d.QuantifierFree`, `d.evalDagNode? M i env`
     returns `some ⟨d.nodeSort i, v⟩` for every node `i < d.nNodes`.
3. **Reusable Per-Operator Semantic Equations**:
   Direct unfolding lemmas for `boolTrue`, `boolFalse`, `not`, `implies`, `isImpliesNodeB` (for
   `POP`), `and`, `or`, `eq`, `intPos`, `intNeg`, `bvLit`, and `symRef`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Dag

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

/-! ## 1. Dynamic Cast, Pool-Child, and Split-List Specification Lemmas -/

private abbrev ite_false_elim := @Wire.ite_false_elim
private abbrev ite_none_elim := @Wire.ite_none_elim
private abbrev ite_some_elim := @Wire.ite_some_elim
private abbrev dite_none_elim := @Wire.dite_none_elim
private abbrev dite_false_elim := @Wire.dite_false_elim

public theorem castDynVal?_self {R : Type} {U D : Nat → Type} (σ : SmtSort) (v : Value R U D σ) :
    castDynVal? σ (⟨σ, v⟩ : DynVal R U D) = some v :=
  Wire.castDynVal?_self σ v

public theorem castDynVal?_of_fst {R : Type} {U D : Nat → Type}
    {dv : DynVal R U D} {σ : SmtSort} (h : dv.1 = σ) :
    ∃ v : Value R U D σ, castDynVal? σ dv = some v ∧ dv = ⟨σ, v⟩ :=
  Wire.castDynVal?_of_fst h

public theorem castDynList?_of_allEqSort {R : Type} {U D : Nat → Type} (σ : SmtSort)
    {dvs : List (DynVal R U D)} (h : allEqSort σ (dvs.map Sigma.fst) = true) :
    ∃ xs : List (Value R U D σ), castDynList? σ dvs = some xs ∧ xs.length = dvs.length :=
  Wire.castDynList?_of_allEqSort σ h

public theorem castDynList?_singleton_of_fst {R : Type} {U D : Nat → Type}
    {σ : SmtSort} {dv : DynVal R U D} (h : dv.1 = σ) :
    ∃ x : Value R U D σ, castDynList? σ [dv] = some [x] ∧ dv = ⟨σ, x⟩ :=
  Wire.castDynList?_singleton_of_fst h

public theorem castDynList?_pair_of_fst {R : Type} {U D : Nat → Type}
    {σ : SmtSort} {dv1 dv2 : DynVal R U D} (h1 : dv1.1 = σ) (h2 : dv2.1 = σ) :
    ∃ (x y : Value R U D σ),
      castDynList? σ [dv1, dv2] = some [x, y] ∧ dv1 = ⟨σ, x⟩ ∧ dv2 = ⟨σ, y⟩ :=
  Wire.castDynList?_pair_of_fst h1 h2

public theorem castDynArgs?_of_sorts {R : Type} {U D : Nat → Type}
    {dom : List SmtSort} {dvs : List (DynVal R U D)} (h : dvs.map Sigma.fst = dom) :
    ∃ a : ArgsVal R U D dom, castDynArgs? dom dvs = some a :=
  Wire.castDynArgs?_of_sorts h

public theorem evalBvConcat?_of_sumBvWidths? {R : Type} {U D : Nat → Type}
    {dvs : List (DynVal R U D)} {tw : Nat}
    (h : sumBvWidths? (dvs.map Sigma.fst) = some tw) :
    ∃ x : BitVec tw, evalBvConcat? dvs = some ⟨tw, x⟩ :=
  Wire.evalBvConcat?_of_sumBvWidths? h

public theorem extractBoundedPoolChildren?_of_extractPoolChildren?
    (pool : Array UInt32) (bound : Nat) :
    ∀ (off cnt : Nat) (cs : List Nat),
      extractPoolChildren? pool bound off cnt = some cs →
      ∃ bcs : List { c : Nat // c < bound },
        extractBoundedPoolChildren? pool bound off cnt = some bcs ∧
        bcs.map Subtype.val = cs
  | _, 0, _, h => by
    rcases Option.some.inj h with rfl
    exact ⟨[], rfl, rfl⟩
  | off, cnt + 1, cs, h => by
    change (if hoff : off < pool.size then
      let c := pool[off].toNat
      if c < bound then
        match extractPoolChildren? pool bound (off + 1) cnt with
        | some rest => some (c :: rest)
        | none => none
      else none
    else none) = some cs at h
    rcases dite_none_elim h with ⟨hoff, h⟩
    dsimp only at h
    by_cases hlt : pool[off].toNat < bound
    · rw [ite_eq_left hlt] at h
      cases hrec : extractPoolChildren? pool bound (off + 1) cnt with
      | none => rw [hrec] at h; cases h
      | some rest =>
        rw [hrec] at h; dsimp only at h
        rcases Option.some.inj h with rfl
        rcases extractBoundedPoolChildren?_of_extractPoolChildren? pool bound (off + 1) cnt rest
          hrec with ⟨bRest, hbRest, hmap⟩
        refine ⟨⟨pool[off].toNat, hlt⟩ :: bRest, ?_, congrArg (List.cons _) hmap⟩
        change (if hOff : off < pool.size then
          let c := pool[off].toNat
          if hc : c < bound then
            match extractBoundedPoolChildren? pool bound (off + 1) cnt with
            | some rest => some (⟨c, hc⟩ :: rest)
            | none => none
          else none
        else none) = some (⟨pool[off].toNat, hlt⟩ :: bRest)
        rw [dite_eq_left hoff]; dsimp only
        rw [dite_eq_left hlt, hbRest]
    · rw [ite_eq_right hlt] at h; cases h

public theorem splitBoundedInitLast?_of_splitInitLast? {bound : Nat} :
    ∀ (bcs : List { c : Nat // c < bound }) (vs : List Nat) (body : Nat),
      splitInitLast? (bcs.map Subtype.val) = some (vs, body) →
      ∃ (bVars : List { c : Nat // c < bound }) (bBody : { c : Nat // c < bound }),
        splitBoundedInitLast? bcs = some (bVars, bBody) ∧
        bVars.map Subtype.val = vs ∧ bBody.1 = body
  | [], _, _, h => by cases h
  | [x], _, _, h => by
    cases h
    exact ⟨[], x, rfl, rfl, rfl⟩
  | x :: y :: zs, vs, body, h => by
    dsimp only [List.map, splitInitLast?] at h
    cases hrec : splitInitLast? (y.1 :: zs.map Subtype.val) with
    | none => rw [hrec] at h; cases h
    | some pair =>
      rcases pair with ⟨init, last⟩
      rw [hrec] at h; dsimp only at h
      cases h
      have hrec' : splitInitLast? ((y :: zs).map Subtype.val) = some (init, body) := hrec
      rcases splitBoundedInitLast?_of_splitInitLast? (y :: zs) init body hrec' with
        ⟨bVars, bBody, hbSp, hmap, hlast⟩
      refine ⟨x :: bVars, bBody, ?_, congrArg (List.cons x.1) hmap, hlast⟩
      dsimp only [splitBoundedInitLast?]
      rw [hbSp]

public theorem symAppArgsMatchB_spec {acc : Array ValidNodeInfo} :
    ∀ {cs : List Nat} {dom : List SmtSort},
      symAppArgsMatchB acc cs dom = true →
      (∀ c ∈ cs, c < acc.size) ∧
      (cs.map fun c => if h : c < acc.size then acc[c].sort else .bool) = dom
  | [], [], _ => ⟨(fun _ h => nomatch h), rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | c :: cs, s :: ss, h => by
    change (if hc : c < acc.size then acc[c].sort == s && symAppArgsMatchB acc cs ss
      else false) = true at h
    rcases dite_false_elim h with ⟨hc, h⟩
    rw [Bool.and_eq_true, beq_iff_eq] at h
    rcases symAppArgsMatchB_spec h.2 with ⟨hmem, hmap⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc
      · exact hmem x hx'
    · dsimp only [List.map]
      rw [dite_eq_left hc, h.1, hmap]

public theorem allVarSymNodesB_spec {acc : Array ValidNodeInfo} :
    ∀ {vs : List Nat},
      allVarSymNodesB acc vs = true →
      ∀ v ∈ vs, ∃ hv : v < acc.size, acc[v].varSymId?.isSome = true
  | [], _, _, hm => nomatch hm
  | v :: vs, h, x, hx => by
    change (if hv : v < acc.size then acc[v].varSymId?.isSome && allVarSymNodesB acc vs
      else false) = true at h
    rcases dite_false_elim h with ⟨hv, h⟩
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hv, h.1⟩
    · exact allVarSymNodesB_spec h.2 x hx'

public theorem evalBoundedList?_of_some {R : Type} {U D : Nat → Type} {i : Nat}
    {f : (y : Nat) → y < i → Option (DynVal R U D)}
    {g : (y : Nat) → y < i → DynVal R U D} :
    ∀ (bcs : List { c : Nat // c < i }),
      (∀ x ∈ bcs, f x.1 x.2 = some (g x.1 x.2)) →
      evalBoundedList? f bcs = some (bcs.map fun ⟨c, hc⟩ => g c hc)
  | [], _ => rfl
  | ⟨c, hc⟩ :: rest, h => by
    have hhead := h ⟨c, hc⟩ (List.mem_cons_self ..)
    have htail := evalBoundedList?_of_some rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change (do let v ← f c hc; let vs ← evalBoundedList? f rest; some (v :: vs)) = _
    rw [hhead]; dsimp only [bind, Option.bind]; rw [htail]; rfl

private theorem eq_some_of_isSome {α : Type} {o : Option α} (h : o.isSome = true) :
    ∃ a : α, o = some a := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl⟩

private theorem dynVal_eq_cast {R : Type} {U D : Nat → Type} {σ₁ σ₂ : SmtSort}
    (h : σ₁ = σ₂) (v : Value R U D σ₁) :
    (⟨σ₁, v⟩ : DynVal R U D) = ⟨σ₂, h ▸ v⟩ := by
  subst h; rfl

private theorem uint32_eq_zero_of_toNat {x : UInt32} (h : x.toNat = 0) : x = 0 :=
  UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by simpa using h))

private theorem arityCode_eq_of_beq {a b : ArityCode} (h : (a == b) = true) : a = b :=
  (ArityCode.beq_iff a b).mp h

private theorem nodeOp_eq_of_beq_binder {op b : NodeOp}
    (_hb : b = .forallOp ∨ b = .existsOp) (h : (op == b) = true) : op = b :=
  (NodeOp.beq_iff op b).mp h

private theorem validateTables?_sizes {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes)) :
    allSorts.size = d.nSorts ∧ allSyms.size = d.nSyms ∧ allNodes.size = d.nNodes := by
  rcases d.validateTables?_inv hvt with ⟨_, _, _, _, _, _, _, _, _, hS, hSy, hN, _, _, _⟩
  exact ⟨hS, hSy, hN⟩

/-! ## 2. Uniform Per-Node Validation & Strict-Binder Resolution Lemmas -/

/-- Structural inversion of `validateNodeRec?` across operator arity modes
(`inline0`, `inline1`, `inline2`, `pooled`), avoiding per-site `split` on `validateNodeRec?`. -/
private theorem validateNodeRec?_op_inv {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo}
    (hrec : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    ∃ (hs : r.sortId.toNat < sorts.size) (op : NodeOp),
      NodeOp.ofUInt16? r.op = some op ∧
      (r.ar = .inline0 →
        isBinderNodeOp op = false ∧ checkOpTypingB acc op [] sorts[r.sortId.toNat] = true) ∧
      (r.ar = .inline1 →
        isBinderNodeOp op = false ∧ r.a0.toNat < acc.size ∧
        checkOpTypingB acc op [r.a0.toNat] sorts[r.sortId.toNat] = true) ∧
      (r.ar = .inline2 →
        isBinderNodeOp op = false ∧ r.a0.toNat < acc.size ∧ r.a1.toNat < acc.size ∧
        checkOpTypingB acc op [r.a0.toNat, r.a1.toNat] sorts[r.sortId.toNat] = true) ∧
      (r.ar = .pooled →
        ∃ children,
          extractPoolChildren? localPool acc.size r.a0.toNat r.a1.toNat = some children ∧
          checkOpTypingB acc op children sorts[r.sortId.toNat] = true) := by
  unfold validateNodeRec? at hrec
  rcases dite_none_elim hrec with ⟨hs, hrec⟩
  dsimp only [bind, Option.bind] at hrec
  cases hop : NodeOp.ofUInt16? r.op with
  | none => rw [hop] at hrec; cases hrec
  | some op =>
    rw [hop] at hrec; dsimp only at hrec
    refine ⟨hs, op, rfl, ?_, ?_, ?_, ?_⟩
    · intro har; rw [har] at hrec; dsimp only at hrec
      rcases ite_none_elim hrec with ⟨hbad, hrec⟩
      rcases ite_some_elim hrec with ⟨hty, _⟩
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hbad
      exact ⟨hbad.1.1.2, hty⟩
    · intro har; rw [har] at hrec; dsimp only at hrec
      rcases ite_none_elim hrec with ⟨hbad, hrec⟩
      rcases ite_some_elim hrec with ⟨hty, _⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hbad
      exact ⟨hbad.1.1.2, Nat.lt_of_not_ge hbad.1.2, hty⟩
    · intro har; rw [har] at hrec; dsimp only at hrec
      rcases ite_none_elim hrec with ⟨hbad, hrec⟩
      rcases ite_some_elim hrec with ⟨hty, _⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hbad
      exact ⟨hbad.1.1.2, Nat.lt_of_not_ge hbad.1.2, Nat.lt_of_not_ge hbad.2, hty⟩
    · intro har; rw [har] at hrec; dsimp only at hrec
      rcases ite_none_elim hrec with ⟨_, hrec⟩
      cases hpc : extractPoolChildren? localPool acc.size r.a0.toNat r.a1.toNat with
      | none => rw [hpc] at hrec; cases hrec
      | some cs =>
        rw [hpc] at hrec; dsimp only at hrec
        exact ⟨cs, rfl, (ite_some_elim hrec).1⟩

/-- Unified per-node validation view over `PROB ‖ CERT`: exposes the exact `validateNodeRec?`
witness using `d.poolForNode nid` and `d.litsForNode nid`, avoiding `PROB`/`CERT` case splits. -/
public theorem DagView.allNodes_node_local_spec {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes))
    {nid : Nat} (hnid : nid < d.nNodes) :
    ∃ (r : NodeRec) (info : ValidNodeInfo)
      (locSorts : Array SmtSort) (locSyms : Array (SymKind × FunSig))
      (pref : Array ValidNodeInfo),
      d.nodeRec? nid = some r ∧
      allNodes[nid]? = some info ∧
      info.sort = d.nodeSort nid ∧
      info.natLit? = d.natLitAt? nid ∧
      pref.size = nid ∧
      ArrayPrefix pref allNodes ∧
      ArrayPrefix locSyms allSyms ∧
      (∀ (h : r.sortId.toNat < locSorts.size), locSorts[r.sortId.toNat] = d.nodeSort nid) ∧
      validateNodeRec? (d.poolForNode nid) (d.litsForNode nid) locSorts locSyms pref r =
        some info := by
  rcases d.allNodes_node_spec hvt hnid with
    ⟨r, info, hr, hgetAll, hsortEq, hnatEq, pref, hpsz, hppfx, hbranch⟩
  by_cases hp : nid < d.prob.nodes.size
  · rw [ite_eq_left hp] at hbranch
    rcases hbranch with ⟨pSorts, pSyms, _, hpfxSy, _, hrec⟩
    rw [← d.poolForNode_prob hp, ← d.litsForNode_prob hp] at hrec
    have hls : ∀ h : r.sortId.toNat < pSorts.size, pSorts[r.sortId.toNat] = d.nodeSort nid := by
      intro h
      rcases validateNodeRec?_inv hrec with ⟨_, _, hInfoS, _, _, _, _⟩
      rw [← hInfoS h, hsortEq]
    exact ⟨r, info, pSorts, pSyms, pref, hr, hgetAll, hsortEq, hnatEq, hpsz, hppfx, hpfxSy,
      hls, hrec⟩
  · rw [ite_eq_right hp] at hbranch
    have hge : d.prob.nodes.size ≤ nid := Nat.le_of_not_lt hp
    rw [← d.poolForNode_cert hge, ← d.litsForNode_cert hge] at hbranch
    have hls : ∀ h : r.sortId.toNat < allSorts.size, allSorts[r.sortId.toNat] = d.nodeSort nid := by
      intro h
      rcases validateNodeRec?_inv hbranch with ⟨_, _, hInfoS, _, _, _, _⟩
      rw [← hInfoS h, hsortEq]
    exact ⟨r, info, allSorts, allSyms, pref, hr, hgetAll, hsortEq, hnatEq, hpsz, hppfx,
      arrayPrefix_refl allSyms, hls, hbranch⟩

/-- Under `d.validateTables?` and `d.StrictBinders`, every node marked with `varSymId?.isSome`
resolves cleanly via `d.varBinderAt?`. -/
public theorem DagView.varBinderAt?_of_varSymInfo {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) {v : Nat} (hv : v < allNodes.size)
    (hvs : allNodes[v].varSymId?.isSome = true) :
    ∃ pair : Nat × SmtSort, d.varBinderAt? v = some pair := by
  rcases validateTables?_sizes hvt with ⟨_, hszSy, hszN⟩
  have hvN : v < d.nNodes := by omega
  rcases d.allNodes_node_local_spec hvt hvN with
    ⟨r, info, locSorts, locSyms, pref, hr, hgetAll, _, _, _, _, hpfxSy, _, hrec⟩
  have hinfoEq : info = allNodes[v] :=
    Option.some.inj (hgetAll.symm.trans (Array.getElem?_eq_getElem hv))
  subst hinfoEq
  rcases eq_some_of_isSome hvs with ⟨vid, hvid⟩
  rcases (validateNodeRec?_inv hrec).2.2.2.2.2.2 vid hvid with
    ⟨har, hrop, ha1, ha0, hvidLt, hsymProps⟩
  rcases hsymProps hvidLt with ⟨hvkLoc, hargsNil, _⟩
  have hvidN : vid < d.nSyms := by have := hpfxSy.1; omega
  rcases d.allSyms_spec hvt hvidN with ⟨sym, hsymRec, _, _, hallSy, harLen, _, _, _, _⟩
  have hlocEq : locSyms[vid] = (sym.kind, d.symFunSig vid) :=
    Option.some.inj ((hpfxSy.2 vid hvidLt).symm.trans hallSy)
  have hsymKind : sym.kind = .varSym := by
    have := congrArg Prod.fst hlocEq; simpa [hvkLoc] using this.symm
  have harZero : sym.arity = 0 := by
    have h2 : locSyms[vid].2 = d.symFunSig vid := congrArg Prod.snd hlocEq
    exact uint32_eq_zero_of_toNat (by rw [← harLen, ← h2, hargsNil]; rfl)
  have hsymRec' : d.symRec? r.a0.toNat = some sym := by rwa [ha0]
  have hretEq : sym.retSort = r.sortId := d.strictBinders_node hsb hr har hsymRec' hsymKind
  refine ⟨(r.a0.toNat, d.sortOf r.sortId.toNat), ?_⟩
  unfold varBinderAt?
  rw [hr]; dsimp only [bind, Option.bind]
  rw [har, hrop, ha1]
  have hguard : ¬ ((ArityCode.symRef != .symRef ||
      NodeOp.symRef.toUInt16 != NodeOp.symRef.toUInt16 || (0 : UInt32) != 0) = true) :=
    Bool.false_ne_true
  rw [ite_eq_right hguard, hsymRec']; dsimp only [bind, Option.bind]
  rw [hsymKind, harZero, hretEq]
  have hcond : (SymKind.varSym == .varSym && (0 : UInt32) == 0 && r.sortId == r.sortId) = true :=
    beq_self_eq_true r.sortId
  rw [ite_eq_left hcond]

/-- Under `d.validateTables?` and `d.StrictBinders`, every binder variable list validated by
`allVarSymNodesB` resolves cleanly via `d.resolveBinderVars?`. -/
public theorem DagView.resolveBinderVars?_of_strictBinders {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) {pref : Array ValidNodeInfo} (hpfx : ArrayPrefix pref allNodes) :
    ∀ {vs : List Nat}, allVarSymNodesB pref vs = true →
      ∃ vars : List (Nat × SmtSort), d.resolveBinderVars? vs = some vars
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    change (if hv : v < pref.size then pref[v].varSymId?.isSome && allVarSymNodesB pref vs
      else false) = true at h
    rcases dite_false_elim h with ⟨hv, h⟩
    rw [Bool.and_eq_true] at h
    have hvAll : v < allNodes.size := Nat.lt_of_lt_of_le hv hpfx.1
    have hprefEq : allNodes[v] = pref[v] :=
      Option.some.inj ((Array.getElem?_eq_getElem hvAll).symm.trans (hpfx.2 v hv))
    have hvsAll : allNodes[v].varSymId?.isSome = true := by rw [hprefEq]; exact h.1
    rcases d.varBinderAt?_of_varSymInfo hvt hsb hvAll hvsAll with ⟨pair, hpair⟩
    rcases d.resolveBinderVars?_of_strictBinders hvt hsb hpfx h.2 with ⟨rest, hrest⟩
    refine ⟨pair :: rest, ?_⟩
    change (do let x ← d.varBinderAt? v; let xs ← d.resolveBinderVars? vs; some (x :: xs)) = _
    rw [hpair]; dsimp only [bind, Option.bind]; rw [hrest]

/-! ## 3. Modular Operator Typing Soundness (`evalDagPureOp?_sound`) -/

/-- Non-binder operator typing soundness: whenever `checkOpTypingB acc op children declSort = true`
and `vals` match the declared child sorts and static `natLit?` annotations, `evalDagPureOp?`
returns `some ⟨declSort, v⟩` with zero fallback. -/
public theorem evalDagPureOp?_sound {d : DagView} (M : Model d.sig)
    {acc : Array ValidNodeInfo} {op : NodeOp} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal M.R M.U M.D)}
    (hnb : isBinderNodeOp op = false)
    (htype : checkOpTypingB acc op children declSort = true)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (hnat : ∀ c ∈ children,
      (if h : c < acc.size then acc[c].natLit? else none) = d.natLitAt? c) :
    ∃ v : M.Val declSort,
      evalDagPureOp? d M op declSort children vals = some ⟨declSort, v⟩ :=
  Wire.evalPureOpWith?_sound (toTheoryModel M) d.natLitAt? hnb htype hsort hnat

/-! ## 4. Main Combined `PROB ‖ CERT` Typing Soundness Theorems (`<= std3`) -/

private theorem evalDagStep?_sound_symRef {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes))
    (M : Model d.sig) {i : Nat} {r : NodeRec} {info : ValidNodeInfo}
    {locSorts : Array SmtSort} {locSyms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo}
    (hr : d.nodeRec? i = some r) (har : r.ar = .symRef)
    (hpfxSy : ArrayPrefix locSyms allSyms)
    (hlocS : ∀ h : r.sortId.toNat < locSorts.size, locSorts[r.sortId.toNat] = d.nodeSort i)
    (hrec : validateNodeRec? (d.poolForNode i) (d.litsForNode i) locSorts locSyms pref r =
      some info)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D)
    (env : VarEnv M.R M.U M.D) :
    ∃ v : M.Val (d.nodeSort i), evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
  rcases validateTables?_sizes hvt with ⟨_, hszSy, _⟩
  unfold validateNodeRec? at hrec
  rcases dite_none_elim hrec with ⟨hs, hrec⟩
  dsimp only [bind, Option.bind] at hrec
  have hds : locSorts[r.sortId.toNat] = d.nodeSort i := hlocS hs
  cases hop : NodeOp.ofUInt16? r.op with
  | none => rw [hop] at hrec; cases hrec
  | some op =>
    rw [hop, har] at hrec; dsimp only at hrec
    rcases ite_none_elim hrec with ⟨hbadN, hrec⟩
    rcases dite_none_elim hrec with ⟨hsymL, hrec⟩
    rcases ite_some_elim hrec with ⟨hok, _⟩
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hok
    have hsymN : r.a0.toNat < d.nSyms := by have := hpfxSy.1; omega
    rcases d.allSyms_spec hvt hsymN with
      ⟨sym, hsymRec, _, hkind, hallSy, harLen, _, _, _, _⟩
    have hlocEq : locSyms[r.a0.toNat] = (sym.kind, d.symFunSig r.a0.toNat) :=
      Option.some.inj ((hpfxSy.2 r.a0.toNat hsymL).symm.trans hallSy)
    have h2 : locSyms[r.a0.toNat].2 = d.symFunSig r.a0.toNat := congrArg Prod.snd hlocEq
    have hargsEmpty : (d.symFunSig r.a0.toNat).args = [] := by rw [← h2]; exact hok.1
    have hretEq : (d.symFunSig r.a0.toNat).ret = d.nodeSort i := by
      rw [← h2, hok.2, hds]
    have harZero : sym.arity = 0 :=
      uint32_eq_zero_of_toNat (by rw [← harLen, hargsEmpty]; rfl)
    rcases hkind with hfun | ⟨hvar, _⟩
    · have hnotVN : ¬ (sym.kind == .varSym) = true := by rw [hfun]; exact Bool.false_ne_true
      have hisF : (sym.kind == .funSym) = true := by rw [hfun]; rfl
      have hFin : r.a0.toNat < d.sig.funs.length := by rw [d.sig_funs_length]; exact hsymN
      have hfEq : d.sig.funs.get ⟨r.a0.toNat, hFin⟩ = d.symFunSig r.a0.toNat :=
        d.sig_funs_get_eq_symFunSig hsymN
      have hdom : (d.sig.funs.get ⟨r.a0.toNat, hFin⟩).args = [] := by
        rw [hfEq, hargsEmpty]
      have hret' : (d.sig.funs.get ⟨r.a0.toNat, hFin⟩).ret = d.nodeSort i := by
        rw [hfEq, hretEq]
      rcases castDynArgs?_of_sorts (R := M.R) (U := M.U) (D := M.D) (dvs := [])
        hdom.symm with ⟨argsVal, hca⟩
      refine ⟨hret' ▸ M.symApply ⟨r.a0.toNat, hFin⟩ argsVal, ?_⟩
      unfold evalDagStep?
      rw [hr]; dsimp only [bind, Option.bind]
      rw [hop]; dsimp only [bind, Option.bind]
      rw [har]; dsimp only
      rw [ite_eq_right hbadN, dite_eq_left hsymN, hsymRec]; dsimp only [bind, Option.bind]
      have harN : ¬ (sym.arity != 0) = true := by
        rw [harZero, bne_self_eq_false]; exact Bool.false_ne_true
      rw [ite_eq_right harN, ite_eq_right hnotVN, ite_eq_left hisF]
      rw [hca]; dsimp only [bind, Option.bind]
      exact congrArg some (dynVal_eq_cast hret' _)
    · have hisV : (sym.kind == .varSym) = true := by rw [hvar]; rfl
      refine ⟨(env r.a0.toNat (d.nodeSort i)).getD (M.defaultVal (d.nodeSort i)), ?_⟩
      unfold evalDagStep?
      rw [hr]; dsimp only [bind, Option.bind]
      rw [hop]; dsimp only [bind, Option.bind]
      rw [har]; dsimp only
      rw [ite_eq_right hbadN, dite_eq_left hsymN, hsymRec]; dsimp only [bind, Option.bind]
      have harN : ¬ (sym.arity != 0) = true := by
        rw [harZero, bne_self_eq_false]; exact Bool.false_ne_true
      rw [ite_eq_right harN, ite_eq_left hisV]

private theorem evalDagStep?_sound_symApp {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes))
    (M : Model d.sig) {i : Nat} {r : NodeRec} {info : ValidNodeInfo}
    {locSorts : Array SmtSort} {locSyms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo}
    (hr : d.nodeRec? i = some r) (har : r.ar = .symApp) (hpsz : pref.size = i)
    (hpfxSy : ArrayPrefix locSyms allSyms)
    (hlocS : ∀ h : r.sortId.toNat < locSorts.size, locSorts[r.sortId.toNat] = d.nodeSort i)
    (hprefSort : ∀ c (hc : c < pref.size), pref[c].sort = d.nodeSort c)
    (hrec : validateNodeRec? (d.poolForNode i) (d.litsForNode i) locSorts locSyms pref r =
      some info)
    {ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D}
    (hih : ∀ y (hy : y < i) env', (ih y hy env').1 = d.nodeSort y)
    (env : VarEnv M.R M.U M.D) :
    ∃ v : M.Val (d.nodeSort i), evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
  rcases validateTables?_sizes hvt with ⟨_, hszSy, _⟩
  unfold validateNodeRec? at hrec
  rcases dite_none_elim hrec with ⟨hs, hrec⟩
  dsimp only [bind, Option.bind] at hrec
  have hds : locSorts[r.sortId.toNat] = d.nodeSort i := hlocS hs
  cases hop : NodeOp.ofUInt16? r.op with
  | none => rw [hop] at hrec; cases hrec
  | some op =>
    rw [hop, har] at hrec; dsimp only at hrec
    rcases ite_none_elim hrec with ⟨hbadN, hrec⟩
    rcases dite_none_elim hrec with ⟨hOff, hrec⟩
    rcases dite_none_elim hrec with ⟨hsymL, hrec⟩
    rcases ite_none_elim hrec with ⟨hchk, hrec⟩
    have hretLoc : locSyms[(d.poolForNode i)[r.a0.toNat].toNat].2.ret =
        locSorts[r.sortId.toNat] := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hchk
      exact hchk.2
    cases hpc : extractPoolChildren? (d.poolForNode i) pref.size
        (r.a0.toNat + 1) (r.a1.toNat - 1) with
    | none => rw [hpc] at hrec; cases hrec
    | some argIds =>
      rw [hpc] at hrec; dsimp only at hrec
      rcases ite_some_elim hrec with ⟨hm, _⟩
      have hsymN : (d.poolForNode i)[r.a0.toNat].toNat < d.nSyms := by
        have := hpfxSy.1; omega
      rcases d.allSyms_spec hvt hsymN with ⟨sym, _, _, _, hallSy, _, _, _, _, _⟩
      have hlocEq : locSyms[(d.poolForNode i)[r.a0.toNat].toNat] =
          (sym.kind, d.symFunSig (d.poolForNode i)[r.a0.toNat].toNat) :=
        Option.some.inj ((hpfxSy.2 _ hsymL).symm.trans hallSy)
      have hFin : (d.poolForNode i)[r.a0.toNat].toNat < d.sig.funs.length := by
        rw [d.sig_funs_length]; exact hsymN
      have hfEq : d.sig.funs.get ⟨(d.poolForNode i)[r.a0.toNat].toNat, hFin⟩ =
          locSyms[(d.poolForNode i)[r.a0.toNat].toNat].2 := by
        rw [d.sig_funs_get_eq_symFunSig hsymN, hlocEq]
      have hpcI : extractPoolChildren? (d.poolForNode i) i
          (r.a0.toNat + 1) (r.a1.toNat - 1) = some argIds := by
        simpa [hpsz] using hpc
      rcases extractBoundedPoolChildren?_of_extractPoolChildren?
        (d.poolForNode i) i (r.a0.toNat + 1) (r.a1.toNat - 1) argIds hpcI with
        ⟨bArgs, hbArgs, hbMap⟩
      rcases symAppArgsMatchB_spec hm with ⟨_, hdomMap⟩
      have hvalsSort : (bArgs.map fun ⟨c, hc⟩ => ih c hc env).map Sigma.fst =
          (d.sig.funs.get ⟨(d.poolForNode i)[r.a0.toNat].toNat, hFin⟩).args := by
        rw [hfEq, ← hdomMap, ← hbMap, List.map_map, List.map_map]
        apply List.map_congr_left
        rintro ⟨c, hc⟩ _
        have hcp : c < pref.size := by omega
        dsimp only [Function.comp]
        rw [hih c hc env, dite_eq_left hcp]
        exact (hprefSort c hcp).symm
      rcases castDynArgs?_of_sorts hvalsSort with ⟨argsVal, hca⟩
      have hret' : (d.sig.funs.get ⟨(d.poolForNode i)[r.a0.toNat].toNat, hFin⟩).ret =
          d.nodeSort i := by
        rw [hfEq, hretLoc, hds]
      refine ⟨hret' ▸ M.symApply ⟨_, hFin⟩ argsVal, ?_⟩
      unfold evalDagStep?
      rw [hr]; dsimp only [bind, Option.bind]
      rw [hop]; dsimp only [bind, Option.bind]
      rw [har]; dsimp only
      rw [ite_eq_right hbadN, dite_eq_left hOff]
      rw [dite_eq_left hsymN, hbArgs]; dsimp only [bind, Option.bind]
      rw [hca]; dsimp only [bind, Option.bind]
      exact congrArg some (dynVal_eq_cast hret' _)

private theorem evalDagStep?_sound_literal {d : DagView} (M : Model d.sig)
    {i : Nat} {r : NodeRec} {info : ValidNodeInfo}
    {locSorts : Array SmtSort} {locSyms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo}
    (hr : d.nodeRec? i = some r) (har : r.ar = .literal)
    (hlocS : ∀ h : r.sortId.toNat < locSorts.size, locSorts[r.sortId.toNat] = d.nodeSort i)
    (hrec : validateNodeRec? (d.poolForNode i) (d.litsForNode i) locSorts locSyms pref r =
      some info)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D)
    (env : VarEnv M.R M.U M.D) :
    ∃ v : M.Val (d.nodeSort i), evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
  rcases Wire.validateNodeRec?_lit_inv hrec har with ⟨hs, op, limbs, hop, _, hl, _, _, hlit⟩
  have hds : locSorts[r.sortId.toNat] = d.nodeSort i := hlocS hs
  unfold evalDagStep?
  rw [hr]; dsimp only [bind, Option.bind]; rw [hop]; dsimp only [bind, Option.bind]
  rw [har]; dsimp only; rw [hl]; dsimp only [bind, Option.bind]
  rcases hlit with ⟨rfl, hok, _, _⟩ | ⟨rfl, hok, _, _, _⟩ | ⟨rfl, hok, hq, _⟩ |
      ⟨w, rfl, hbv, _, _⟩ | ⟨rfl, hok, hcs, _⟩
  · have hdsI : SmtSort.int = d.nodeSort i := by rw [← hds, hok]
    exact ⟨hdsI ▸ (limbsToNat limbs : Int), congrArg some (dynVal_eq_cast hdsI _)⟩
  · have hdsI : SmtSort.int = d.nodeSort i := by rw [← hds, hok]
    exact ⟨hdsI ▸ (-(limbsToNat limbs : Int)), congrArg some (dynVal_eq_cast hdsI _)⟩
  · have hdsR : SmtSort.real = d.nodeSort i := by rw [← hds, hok]
    rcases eq_some_of_isSome hq with ⟨q, hqEq⟩
    letI : RealField M.R := M.realField
    rw [hqEq]; exact ⟨hdsR ▸ RealField.ofRat (R := M.R) q, congrArg some (dynVal_eq_cast hdsR _)⟩
  · have hdsB : SmtSort.bv w = d.nodeSort i := by rw [← hds, hbv]
    refine ⟨hdsB ▸ BitVec.ofNat w (limbsToNat limbs), ?_⟩
    conv => lhs; rw [← hdsB]
    exact congrArg some (dynVal_eq_cast hdsB _)
  · have hdsS : SmtSort.seq .char = d.nodeSort i := by rw [← hds, hok]
    rcases eq_some_of_isSome hcs with ⟨cs, hcsEq⟩
    rw [hcsEq]; exact ⟨hdsS ▸ cs, congrArg some (dynVal_eq_cast hdsS _)⟩

private theorem inv_binder_typing {acc : Array ValidNodeInfo} {op : NodeOp}
    {children : List Nat} {declSort : SmtSort}
    (hb : op = .forallOp ∨ op = .existsOp)
    (hty : checkOpTypingB acc op children declSort = true) :
    ∃ varNodes bodyNode,
      splitInitLast? children = some (varNodes, bodyNode) ∧
      allVarSymNodesB acc varNodes = true ∧
      (if h : bodyNode < acc.size then acc[bodyNode].sort == .bool else false) = true ∧
      declSort = .bool := by
  unfold checkOpTypingB at hty
  rcases hb with rfl | rfl <;>
  · dsimp only at hty
    rcases ite_false_elim hty with ⟨_, hty⟩
    cases hsp : splitInitLast? children with
    | none => rw [hsp] at hty; cases hty
    | some pair =>
      rcases pair with ⟨varNodes, bodyNode⟩
      rw [hsp] at hty; dsimp only at hty
      simp only [Bool.and_eq_true, beq_iff_eq] at hty
      exact ⟨varNodes, bodyNode, rfl, hty.1.1.2, hty.1.2, hty.2⟩

private theorem evalDagStep?_sound_pooled {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes))
    (M : Model d.sig) {i : Nat} {r : NodeRec} {info : ValidNodeInfo}
    {locSorts : Array SmtSort} {locSyms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo}
    (hr : d.nodeRec? i = some r) (har : r.ar = .pooled) (hpsz : pref.size = i)
    (hppfx : ArrayPrefix pref allNodes)
    (hlocS : ∀ h : r.sortId.toNat < locSorts.size, locSorts[r.sortId.toNat] = d.nodeSort i)
    (hprefSort : ∀ c (hc : c < pref.size), pref[c].sort = d.nodeSort c)
    (hprefNat : ∀ c (hc : c < pref.size), pref[c].natLit? = d.natLitAt? c)
    (hrec : validateNodeRec? (d.poolForNode i) (d.litsForNode i) locSorts locSyms pref r =
      some info)
    {ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D}
    (hih : ∀ y (hy : y < i) env', (ih y hy env').1 = d.nodeSort y)
    (env : VarEnv M.R M.U M.D) :
    (∀ dv, evalDagStep? d M i ih env = some dv → dv.1 = d.nodeSort i) ∧
    (∀ op, d.nodeOp? i = some op → isBinderNodeOp op = false →
      ∃ v : M.Val (d.nodeSort i), evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩) ∧
    (d.StrictBinders →
      ∃ v : M.Val (d.nodeSort i), evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩) := by
  rcases validateNodeRec?_op_inv hrec with ⟨hs, op, hop, _, _, _, hpoolInv⟩
  rcases hpoolInv har with ⟨children, hpc, hty⟩
  rw [hlocS hs] at hty
  have hpcI : extractPoolChildren? (d.poolForNode i) i r.a0.toNat r.a1.toNat =
      some children := by simpa [hpsz] using hpc
  rcases extractBoundedPoolChildren?_of_extractPoolChildren?
    (d.poolForNode i) i r.a0.toNat r.a1.toNat children hpcI with
    ⟨bChildren, hbChildren, hbMap⟩
  by_cases hfa : op == .forallOp
  · have hopEq : op = .forallOp := nodeOp_eq_of_beq_binder (Or.inl rfl) hfa
    subst hopEq
    rcases inv_binder_typing (Or.inl rfl) hty with ⟨varNodes, bodyNode, hsp, hallV, _, hdsB⟩
    rw [← hbMap] at hsp
    rcases splitBoundedInitLast?_of_splitInitLast? bChildren varNodes bodyNode
      hsp with ⟨bVars, bBody, hbSp, hbVMap, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro dv hdv
      unfold evalDagStep? at hdv
      rw [hr] at hdv; dsimp only [bind, Option.bind] at hdv
      rw [hop] at hdv; dsimp only [bind, Option.bind] at hdv
      rw [har] at hdv; dsimp only [bind, Option.bind] at hdv
      rw [hbChildren] at hdv; dsimp only at hdv
      rw [hbSp] at hdv; dsimp only at hdv
      cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
      | none => rw [hrv] at hdv; cases hdv
      | some vars => rw [hrv] at hdv; cases hdv; exact hdsB.symm
    · intro op' hop' hnb'
      unfold DagView.nodeOp? at hop'
      rw [hr] at hop'; dsimp only [bind, Option.bind] at hop'
      rw [hop] at hop'
      rcases Option.some.inj hop' with rfl
      cases hnb'
    · intro hsb
      rcases d.resolveBinderVars?_of_strictBinders hvt hsb hppfx hallV with ⟨vars, hvars⟩
      have hvars' : d.resolveBinderVars? (bVars.map Subtype.val) = some vars := by
        rwa [hbVMap]
      refine ⟨hdsB.symm ▸ evalForallVars vars
        (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env, ?_⟩
      unfold evalDagStep?
      rw [hr]; dsimp only [bind, Option.bind]
      rw [hop]; dsimp only [bind, Option.bind]
      rw [har]; dsimp only [bind, Option.bind]
      rw [hbChildren]; dsimp only
      rw [hbSp]; dsimp only
      rw [hvars']; dsimp only
      exact congrArg some (dynVal_eq_cast hdsB.symm _)
  · by_cases hex : op == .existsOp
    · have hopEq : op = .existsOp := nodeOp_eq_of_beq_binder (Or.inr rfl) hex
      subst hopEq
      rcases inv_binder_typing (Or.inr rfl) hty with ⟨varNodes, bodyNode, hsp, hallV, _, hdsB⟩
      rw [← hbMap] at hsp
      rcases splitBoundedInitLast?_of_splitInitLast? bChildren varNodes bodyNode
        hsp with ⟨bVars, bBody, hbSp, hbVMap, _⟩
      refine ⟨?_, ?_, ?_⟩
      · intro dv hdv
        unfold evalDagStep? at hdv
        rw [hr] at hdv; dsimp only [bind, Option.bind] at hdv
        rw [hop] at hdv; dsimp only [bind, Option.bind] at hdv
        rw [har] at hdv; dsimp only [bind, Option.bind] at hdv
        rw [hbChildren] at hdv; dsimp only at hdv
        rw [hbSp] at hdv; dsimp only at hdv
        cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
        | none => rw [hrv] at hdv; cases hdv
        | some vars => rw [hrv] at hdv; cases hdv; exact hdsB.symm
      · intro op' hop' hnb'
        unfold DagView.nodeOp? at hop'
        rw [hr] at hop'; dsimp only [bind, Option.bind] at hop'
        rw [hop] at hop'
        rcases Option.some.inj hop' with rfl
        cases hnb'
      · intro hsb
        rcases d.resolveBinderVars?_of_strictBinders hvt hsb hppfx hallV with ⟨vars, hvars⟩
        have hvars' : d.resolveBinderVars? (bVars.map Subtype.val) = some vars := by
          rwa [hbVMap]
        refine ⟨hdsB.symm ▸ evalExistsVars vars
          (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env, ?_⟩
        unfold evalDagStep?
        rw [hr]; dsimp only [bind, Option.bind]
        rw [hop]; dsimp only [bind, Option.bind]
        rw [har]; dsimp only [bind, Option.bind]
        rw [hbChildren]; dsimp only
        rw [hbSp]; dsimp only
        rw [hvars']; dsimp only
        exact congrArg some (dynVal_eq_cast hdsB.symm _)
    · have hnb : isBinderNodeOp op = false := by
        apply Bool.eq_false_iff.mpr; intro hb
        rcases (Wire.isBinderNodeOp_eq_true_iff op).mp hb with rfl | rfl | rfl
        · exact hfa rfl
        · exact hex rfl
        · unfold checkOpTypingB at hty; cases hty
      have hms : (bChildren.map fun ⟨c, hc⟩ => ih c hc env).map Sigma.fst =
          (bChildren.map Subtype.val).map
            (fun c => if h : c < pref.size then pref[c].sort else .bool) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        rintro ⟨c, hc⟩ _
        have hcp : c < pref.size := by omega
        dsimp only [Function.comp]
        rw [hih c hc env, dite_eq_left hcp]
        exact (hprefSort c hcp).symm
      have hnat : ∀ c ∈ bChildren.map Subtype.val,
          (if h : c < pref.size then pref[c].natLit? else none) = d.natLitAt? c := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨⟨c', hc'⟩, _, rfl⟩
        have hcp : c' < pref.size := by omega
        rw [dite_eq_left hcp]
        exact hprefNat c' hcp
      rw [← hbMap] at hty
      rcases evalDagPureOp?_sound M hnb hty hms hnat with ⟨v, hv⟩
      have hstep : evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
        unfold evalDagStep?
        rw [hr]; dsimp only [bind, Option.bind]
        rw [hop]; dsimp only [bind, Option.bind]
        rw [har]; dsimp only [bind, Option.bind]
        rw [hbChildren]; dsimp only
        rw [ite_eq_right hfa, ite_eq_right hex]
        exact hv
      exact ⟨fun dv hdv => by
        have := Option.some.inj (hstep.symm.trans hdv); rw [← this],
        fun _ _ _ => ⟨v, hstep⟩, fun _ => ⟨v, hstep⟩⟩

/-- Single-step typing soundness for `evalDagStep?`. -/
private theorem evalDagStep?_sound_step {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes))
    (M : Model d.sig) {i : Nat} (hi : i < d.nNodes)
    {ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D}
    (hih : ∀ y (hy : y < i) env', (ih y hy env').1 = d.nodeSort y)
    (env : VarEnv M.R M.U M.D) :
    (∀ dv, evalDagStep? d M i ih env = some dv → dv.1 = d.nodeSort i) ∧
    (∀ op, d.nodeOp? i = some op → isBinderNodeOp op = false →
      ∃ v : M.Val (d.nodeSort i), evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩) ∧
    (d.StrictBinders →
      ∃ v : M.Val (d.nodeSort i), evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩) := by
  rcases d.allNodes_node_local_spec hvt hi with
    ⟨r, info, locSorts, locSyms, pref, hr, _, _, _, hpsz, hppfx, hpfxSy, hlocS, hrec⟩
  have hprefSort : ∀ c (hc : c < pref.size), pref[c].sort = d.nodeSort c := by
    intro c hc
    rcases d.allNodes_node_spec hvt (by omega : c < d.nNodes) with
      ⟨_, infoC, _, hgetC, hsortC, _, _⟩
    have hEq : pref[c] = infoC := Option.some.inj ((hppfx.2 c hc).symm.trans hgetC)
    rw [hEq, hsortC]
  have hprefNat : ∀ c (hc : c < pref.size), pref[c].natLit? = d.natLitAt? c := by
    intro c hc
    rcases d.allNodes_node_spec hvt (by omega : c < d.nNodes) with
      ⟨_, infoC, _, hgetC, _, hnatC, _⟩
    have hEq : pref[c] = infoC := Option.some.inj ((hppfx.2 c hc).symm.trans hgetC)
    rw [hEq, hnatC]
  have mkAll : ∀ {v : M.Val (d.nodeSort i)},
      evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ →
      (∀ dv, evalDagStep? d M i ih env = some dv → dv.1 = d.nodeSort i) ∧
      (∀ op', d.nodeOp? i = some op' → isBinderNodeOp op' = false →
        ∃ v : M.Val (d.nodeSort i), evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩) ∧
      (d.StrictBinders →
        ∃ v : M.Val (d.nodeSort i), evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩) :=
    fun h => ⟨fun dv hdv => by
      have := Option.some.inj (h.symm.trans hdv); rw [← this],
      fun _ _ _ => ⟨_, h⟩, fun _ => ⟨_, h⟩⟩
  cases har : r.ar with
  | symRef =>
    rcases evalDagStep?_sound_symRef hvt M hr har hpfxSy hlocS hrec ih env with ⟨v, hv⟩
    exact mkAll hv
  | symApp =>
    rcases evalDagStep?_sound_symApp hvt M hr har hpsz hpfxSy hlocS hprefSort hrec hih env with
      ⟨v, hv⟩
    exact mkAll hv
  | literal =>
    rcases evalDagStep?_sound_literal M hr har hlocS hrec ih env with ⟨v, hv⟩
    exact mkAll hv
  | pooled =>
    exact evalDagStep?_sound_pooled hvt M hr har hpsz hppfx hlocS hprefSort hprefNat hrec hih env
  | inline0 =>
    rcases validateNodeRec?_op_inv hrec with ⟨hs, op, hop, hin0, _, _, _⟩
    rcases hin0 har with ⟨hnb, hty⟩
    rw [hlocS hs] at hty
    rcases evalDagPureOp?_sound M (vals := []) hnb hty rfl (fun _ hc => nomatch hc) with ⟨v, hv⟩
    have hstep : evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
      unfold evalDagStep?
      rw [hr]; dsimp only [bind, Option.bind]
      rw [hop]; dsimp only [bind, Option.bind]
      rw [har]; exact hv
    exact mkAll hstep
  | inline1 =>
    rcases validateNodeRec?_op_inv hrec with ⟨hs, op, hop, _, hin1, _, _⟩
    rcases hin1 har with ⟨hnb, hc0P, hty⟩
    have hc0 : r.a0.toNat < i := by omega
    rw [hlocS hs] at hty
    have hms : [ih r.a0.toNat hc0 env].map Sigma.fst =
        [r.a0.toNat].map (fun c => if h : c < pref.size then pref[c].sort else .bool) := by
      dsimp only [List.map]
      rw [dite_eq_left hc0P, hih r.a0.toNat hc0 env, hprefSort r.a0.toNat hc0P]
    have hnat : ∀ c ∈ [r.a0.toNat],
        (if h : c < pref.size then pref[c].natLit? else none) = d.natLitAt? c := by
      intro c hc
      rcases List.mem_singleton.mp hc with rfl
      rw [dite_eq_left hc0P]
      exact hprefNat r.a0.toNat hc0P
    rcases evalDagPureOp?_sound M hnb hty hms hnat with ⟨v, hv⟩
    have hstep : evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
      unfold evalDagStep?
      rw [hr]; dsimp only [bind, Option.bind]
      rw [hop]; dsimp only [bind, Option.bind]
      rw [har]; dsimp only
      rw [dite_eq_left hc0]; exact hv
    exact mkAll hstep
  | inline2 =>
    rcases validateNodeRec?_op_inv hrec with ⟨hs, op, hop, _, _, hin2, _⟩
    rcases hin2 har with ⟨hnb, hc0P, hc1P, hty⟩
    have hc0 : r.a0.toNat < i := by omega
    have hc1 : r.a1.toNat < i := by omega
    rw [hlocS hs] at hty
    have hms : [ih r.a0.toNat hc0 env, ih r.a1.toNat hc1 env].map Sigma.fst =
        [r.a0.toNat, r.a1.toNat].map
          (fun c => if h : c < pref.size then pref[c].sort else .bool) := by
      dsimp only [List.map]
      rw [dite_eq_left hc0P, dite_eq_left hc1P, hih r.a0.toNat hc0 env, hih r.a1.toNat hc1 env,
        hprefSort r.a0.toNat hc0P, hprefSort r.a1.toNat hc1P]
    have hnat : ∀ c ∈ [r.a0.toNat, r.a1.toNat],
        (if h : c < pref.size then pref[c].natLit? else none) = d.natLitAt? c := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · rw [dite_eq_left hc0P]; exact hprefNat r.a0.toNat hc0P
      · rcases List.mem_singleton.mp hc' with rfl
        rw [dite_eq_left hc1P]; exact hprefNat r.a1.toNat hc1P
    rcases evalDagPureOp?_sound M hnb hty hms hnat with ⟨v, hv⟩
    have hstep : evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
      unfold evalDagStep?
      rw [hr]; dsimp only [bind, Option.bind]
      rw [hop]; dsimp only [bind, Option.bind]
      rw [har]; dsimp only
      rw [dite_eq_left hc0, dite_eq_left hc1]; exact hv
    exact mkAll hstep

/-- **Headline Typing Soundness Theorem (`PROB ‖ CERT`)**:
Under `DagWf d.prob d.cert` alone, every node `i < d.nNodes` across `PROB.NODE ‖ CERT.NODEX`
evaluates to a `DynVal` whose sort tag equals `d.nodeSort i`. -/
public theorem DagView.dagWf_evalDagNode_sort {d : DagView} (hwf : d.Wf) (M : Model d.sig) :
    ∀ {i : Nat}, i < d.nNodes → ∀ (env : VarEnv M.R M.U M.D),
      (d.evalDagNode M i env).1 = d.nodeSort i := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi env
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep
    have hstep := (evalDagStep?_sound_step hvt M hi
      (fun y hy env' => ih y hy (Nat.lt_trans hy hi) env') env).1
    cases hs : evalDagStep? d M i (fun y _ env' => d.evalDagNode M y env') env with
    | none => rfl
    | some dv => exact hstep dv hs

/-- Typed corollary of `dagWf_evalDagNode_sort`: under `d.Wf`, every node `i < d.nNodes` evaluates
to `⟨d.nodeSort i, d.evalDagVal M i env⟩`. -/
public theorem DagView.dagWf_evalDagNode_typed {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨d.nodeSort i, d.evalDagVal M i env⟩ :=
  d.evalDagNode_eq_sigma_evalDagVal M i env (d.dagWf_evalDagNode_sort hwf M hi env)

/-- One-step zero-fallback soundness for all non-binder nodes under `d.Wf` alone. -/
public theorem DagView.dagWf_evalDagStep?_some_nonBinder {d : DagView} (hwf : d.Wf)
    (M : Model d.sig) {i : Nat} (hi : i < d.nNodes) {op : NodeOp} (hop : d.nodeOp? i = some op)
    (hnb : isBinderNodeOp op = false) (env : VarEnv M.R M.U M.D) :
    ∃ v : M.Val (d.nodeSort i),
      evalDagStep? d M i (fun y _ env' => d.evalDagNode M y env') env = some ⟨d.nodeSort i, v⟩ ∧
      d.evalDagNode M i env = ⟨d.nodeSort i, v⟩ := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  rcases (evalDagStep?_sound_step hvt M hi
    (fun y hy env' => d.dagWf_evalDagNode_sort hwf M (Nat.lt_trans hy hi) env') env).2.1
    op hop hnb with ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  rw [d.evalDagNode_eq M i env, evalDagStep, hv]
  rfl

/-- One-step zero-fallback soundness for ALL nodes (including quantifiers) under `d.FullWf`. -/
public theorem DagView.fullWf_evalDagStep?_some {d : DagView} (hfwf : d.FullWf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) (env : VarEnv M.R M.U M.D) :
    ∃ v : M.Val (d.nodeSort i),
      evalDagStep? d M i (fun y _ env' => d.evalDagNode M y env') env = some ⟨d.nodeSort i, v⟩ ∧
      d.evalDagNode M i env = ⟨d.nodeSort i, v⟩ := by
  rcases d.wf_iff_validateTables.mp hfwf.1 with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  rcases (evalDagStep?_sound_step hvt M hi
    (fun y hy env' => d.dagWf_evalDagNode_sort hfwf.1 M (Nat.lt_trans hy hi) env') env).2.2
    hfwf.2 with ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  rw [d.evalDagNode_eq M i env, evalDagStep, hv]
  rfl

private theorem binder_body_sort_bool {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes))
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec} {info : ValidNodeInfo}
    {locSorts : Array SmtSort} {locSyms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo}
    {op : NodeOp} (hop : NodeOp.ofUInt16? r.op = some op)
    (hbind : op = .forallOp ∨ op = .existsOp) (har : r.ar = .pooled)
    (hpsz : pref.size = i) (hppfx : ArrayPrefix pref allNodes)
    (hrec : validateNodeRec? (d.poolForNode i) (d.litsForNode i) locSorts locSyms pref r =
      some info)
    {bChildren bVars : List { c : Nat // c < i }} {bBody : { c : Nat // c < i }}
    (hb : extractBoundedPoolChildren? (d.poolForNode i) i r.a0.toNat r.a1.toNat = some bChildren)
    (hsp : splitBoundedInitLast? bChildren = some (bVars, bBody)) :
    d.nodeSort bBody.1 = .bool := by
  rcases validateNodeRec?_op_inv hrec with ⟨_, op', hop', _, _, _, hpoolInv⟩
  have hopEq : op' = op := Option.some.inj (hop'.symm.trans hop)
  subst hopEq
  rcases hpoolInv har with ⟨cs, hpc, hty⟩
  have hpcI : extractPoolChildren? (d.poolForNode i) i r.a0.toNat r.a1.toNat =
      some cs := by simpa [hpsz] using hpc
  rcases extractBoundedPoolChildren?_of_extractPoolChildren?
    (d.poolForNode i) i r.a0.toNat r.a1.toNat cs hpcI with ⟨bcs', hbcs', hmap'⟩
  have hbEq : bChildren = bcs' := Option.some.inj (hb.symm.trans hbcs')
  rcases hbEq with rfl
  rcases inv_binder_typing hbind hty with ⟨vs', body', hsp', _, hbodyB, _⟩
  rw [← hmap'] at hsp'
  rcases splitBoundedInitLast?_of_splitInitLast? bChildren vs' body' hsp' with
    ⟨_, bBody', hbSp', _, hbodyEq⟩
  have hBB : bBody' = bBody :=
    congrArg Prod.snd (Option.some.inj (hbSp'.symm.trans hsp))
  subst hBB
  rcases dite_false_elim hbodyB with ⟨hbLt, hpb⟩
  have hpb' : pref[body'].sort = .bool := beq_iff_eq.mp hpb
  have hgetB := hppfx.2 body' hbLt
  rcases d.allNodes_node_spec hvt (by omega : body' < d.nNodes) with
    ⟨_, infoB, _, hgetAllB, hsortB, _, _⟩
  have hInfoEq : pref[body'] = infoB := Option.some.inj (hgetB.symm.trans hgetAllB)
  rw [hbodyEq, ← hsortB, ← hInfoEq, hpb']

/-- Internal bridge from one-step `evalDagStep? = some` + inductive `evalDagNode? = some` to
recursive strict `evalDagNode? = some`. -/
private theorem evalDagNode?_eq_of_step {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes))
    (M : Model d.sig) {i : Nat} (hi : i < d.nNodes) (env : VarEnv M.R M.U M.D)
    (hih : ∀ y < i, ∀ env', ∃ v : M.Val (d.nodeSort y),
      d.evalDagNode? M y env' = some ⟨d.nodeSort y, v⟩)
    {dv : DynVal M.R M.U M.D}
    (hstep : evalDagStep? d M i (fun y _ env' => d.evalDagNode M y env') env = some dv) :
    d.evalDagNode? M i env = some dv := by
  have hihEq : ∀ y < i, ∀ env', d.evalDagNode? M y env' = some (d.evalDagNode M y env') := by
    intro y hy env'
    rcases hih y hy env' with ⟨v, hv⟩
    rw [hv, d.evalDagNode_of_evalDagNode? M hv]
  rcases d.allNodes_node_local_spec hvt hi with
    ⟨r, info, locSorts, locSyms, pref, hr, _, _, _, hpsz, hppfx, _, _, hrec⟩
  rw [d.evalDagNode?_eq M i env]
  unfold evalDagStepStrict?
  unfold evalDagStep? at hstep
  rw [hr] at hstep ⊢
  dsimp only [bind, Option.bind] at hstep ⊢
  cases hop : NodeOp.ofUInt16? r.op with
  | none => rw [hop] at hstep; cases hstep
  | some op =>
    rw [hop] at hstep
    dsimp only at hstep ⊢
    cases har : r.ar with
    | symRef | literal | inline0 => rw [har] at hstep; exact hstep
    | symApp =>
      rw [har] at hstep; dsimp only at hstep ⊢
      rcases ite_none_elim hstep with ⟨hbad, hstep⟩
      rw [ite_eq_right hbad]
      rcases dite_none_elim hstep with ⟨hOff, hstep⟩
      rw [dite_eq_left hOff]
      rcases dite_none_elim hstep with ⟨hSym, hstep⟩
      rw [dite_eq_left hSym]
      cases hb : extractBoundedPoolChildren? (d.poolForNode i) i
          (r.a0.toNat + 1) (r.a1.toNat - 1) with
      | none => rw [hb] at hstep; cases hstep
      | some bArgs =>
        rw [hb] at hstep; dsimp only at hstep ⊢
        have hel : evalBoundedList? (fun y _ => d.evalDagNode? M y env) bArgs =
            some (bArgs.map fun ⟨c, _⟩ => d.evalDagNode M c env) :=
          evalBoundedList?_of_some (g := fun y _ => d.evalDagNode M y env)
            bArgs (fun x _ => hihEq x.1 x.2 env)
        rw [hel]; exact hstep
    | inline1 =>
      rw [har] at hstep; dsimp only at hstep ⊢
      rcases dite_none_elim hstep with ⟨hc0, hstep⟩
      rw [dite_eq_left hc0]
      rw [hihEq r.a0.toNat hc0 env]; exact hstep
    | inline2 =>
      rw [har] at hstep; dsimp only at hstep ⊢
      rcases dite_none_elim hstep with ⟨hc0, hstep⟩
      rcases dite_none_elim hstep with ⟨hc1, hstep⟩
      rw [dite_eq_left hc0, dite_eq_left hc1]
      rw [hihEq r.a0.toNat hc0 env]; dsimp only
      rw [hihEq r.a1.toNat hc1 env]; exact hstep
    | pooled =>
      rw [har] at hstep; dsimp only at hstep ⊢
      cases hb : extractBoundedPoolChildren? (d.poolForNode i) i r.a0.toNat r.a1.toNat with
      | none => rw [hb] at hstep; cases hstep
      | some bChildren =>
        rw [hb] at hstep; dsimp only at hstep ⊢
        by_cases hfa : op == .forallOp
        · rw [ite_eq_left hfa] at hstep ⊢
          cases hsp : splitBoundedInitLast? bChildren with
          | none => rw [hsp] at hstep; cases hstep
          | some pair =>
            rcases pair with ⟨bVars, bBody⟩
            rw [hsp] at hstep; dsimp only at hstep ⊢
            cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
            | none => rw [hrv] at hstep; cases hstep
            | some vars =>
              rw [hrv] at hstep; dsimp only at hstep ⊢
              have hopEq : op = .forallOp := nodeOp_eq_of_beq_binder (Or.inl rfl) hfa
              have hbodySort := binder_body_sort_bool hvt hi hop (Or.inl hopEq) har hpsz hppfx
                hrec hb hsp
              have hall : ∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩ := by
                intro env'; rcases hih bBody.1 bBody.2 env' with ⟨v, hv⟩
                exact ⟨(hbodySort ▸ v : Value M.R M.U M.D .bool),
                  by rw [hv, dynVal_eq_cast hbodySort v]⟩
              have hite : (@ite Bool
                  (∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩)
                  (Classical.propDecidable _) true false) = true := ite_eq_left hall
              rw [ite_eq_left hite]
              rw [← hstep]
              congr 1; congr 1
              apply congrArg (fun k => evalForallVars vars k env)
              funext env'; rw [hihEq bBody.1 bBody.2 env']
        · rw [ite_eq_right hfa] at hstep ⊢
          by_cases hex : op == .existsOp
          · rw [ite_eq_left hex] at hstep ⊢
            cases hsp : splitBoundedInitLast? bChildren with
            | none => rw [hsp] at hstep; cases hstep
            | some pair =>
              rcases pair with ⟨bVars, bBody⟩
              rw [hsp] at hstep; dsimp only at hstep ⊢
              cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
              | none => rw [hrv] at hstep; cases hstep
              | some vars =>
                rw [hrv] at hstep; dsimp only at hstep ⊢
                have hopEq : op = .existsOp := nodeOp_eq_of_beq_binder (Or.inr rfl) hex
                have hbodySort := binder_body_sort_bool hvt hi hop (Or.inr hopEq) har hpsz hppfx
                  hrec hb hsp
                have hall : ∀ env', ∃ P : Prop,
                    d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩ := by
                  intro env'; rcases hih bBody.1 bBody.2 env' with ⟨v, hv⟩
                  exact ⟨(hbodySort ▸ v : Value M.R M.U M.D .bool),
                    by rw [hv, dynVal_eq_cast hbodySort v]⟩
                have hite : (@ite Bool
                    (∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩)
                    (Classical.propDecidable _) true false) = true := ite_eq_left hall
                rw [ite_eq_left hite]
                rw [← hstep]
                congr 1; congr 1
                apply congrArg (fun k => evalExistsVars vars k env)
                funext env'; rw [hihEq bBody.1 bBody.2 env']
          · rw [ite_eq_right hex] at hstep ⊢
            have hel : evalBoundedList? (fun y _ => d.evalDagNode? M y env) bChildren =
                some (bChildren.map fun ⟨c, _⟩ => d.evalDagNode M c env) :=
              evalBoundedList?_of_some (g := fun y _ => d.evalDagNode M y env)
                bChildren (fun x _ => hihEq x.1 x.2 env)
            rw [hel]; exact hstep

/-- **Full Zero-Fallback Typing Soundness (`d.FullWf`)**:
Under `d.Wf ∧ d.StrictBinders`, every node `i < d.nNodes` (including `forallOp`/`existsOp`)
evaluates cleanly in `evalDagNode?` with zero fallbacks at its exact declared sort. -/
public theorem DagView.fullWf_evalDagNode?_sound {d : DagView} (hfwf : d.FullWf)
    (M : Model d.sig) :
    ∀ {i : Nat}, i < d.nNodes → ∀ (env : VarEnv M.R M.U M.D),
      ∃ v : M.Val (d.nodeSort i),
        d.evalDagNode? M i env = some ⟨d.nodeSort i, v⟩ ∧
        d.evalDagNode M i env = ⟨d.nodeSort i, v⟩ := by
  rcases d.wf_iff_validateTables.mp hfwf.1 with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi env
    rcases d.fullWf_evalDagStep?_some hfwf M hi env with ⟨v, hstep, hev⟩
    have hstrict := evalDagNode?_eq_of_step hvt M hi env
      (fun y hy env' => by
        rcases ih y hy (Nat.lt_trans hy hi) env' with ⟨vy, hvy, _⟩
        exact ⟨vy, hvy⟩) hstep
    exact ⟨v, hstrict, hev⟩

/-- **Quantifier-Free Zero-Fallback Typing Soundness (`d.Wf ∧ d.QuantifierFree`)**:
For any quantifier-free well-formed combined DAG, every node `i < d.nNodes` evaluates cleanly in
`evalDagNode?` with zero fallbacks (without requiring `StrictBinders`). -/
public theorem DagView.qf_dagWf_evalDagNode?_sound {d : DagView} (hwf : d.Wf)
    (hqf : d.QuantifierFree) (M : Model d.sig) :
    ∀ {i : Nat}, i < d.nNodes → ∀ (env : VarEnv M.R M.U M.D),
      ∃ v : M.Val (d.nodeSort i),
        d.evalDagNode? M i env = some ⟨d.nodeSort i, v⟩ ∧
        d.evalDagNode M i env = ⟨d.nodeSort i, v⟩ := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi env
    rcases d.allNodes_node_local_spec hvt hi with
      ⟨r, _, locSorts, _, _, hr, _, _, _, _, _, _, _, hrec⟩
    have hopSome : ∃ op, d.nodeOp? i = some op := by
      rcases (validateNodeRec?_inv hrec).2.1 with ⟨op, hop⟩
      refine ⟨op, ?_⟩
      unfold DagView.nodeOp?; rw [hr]; dsimp only [bind, Option.bind]; exact hop
    rcases hopSome with ⟨op, hop⟩
    have hnb : isBinderNodeOp op = false := d.quantifierFree_nodeOp hqf hop
    rcases d.dagWf_evalDagStep?_some_nonBinder hwf M hi hop hnb env with ⟨v, hstep, hev⟩
    have hstrict := evalDagNode?_eq_of_step hvt M hi env
      (fun y hy env' => by
        rcases ih y hy (Nat.lt_trans hy hi) env' with ⟨vy, hvy, _⟩
        exact ⟨vy, hvy⟩) hstep
    exact ⟨v, hstrict, hev⟩

/-- **Unified Phase 0 PR 0.4 Soundness Bundle**:
Collects signature well-formedness, sort well-formedness, full `PROB ‖ CERT` node typing soundness,
exact `Wire.Prob.evalNode` agreement on `PROB` nodes, and Bool-sorted `asserts`/`lemmas`/`steps`. -/
public theorem DagView.dagWf_sound_bundle {d : DagView} (hwf : d.Wf) :
    d.sig.wf ∧
    (∀ sid < d.nSorts, (d.sortOf sid).wf) ∧
    (∀ (M : Model d.sig) (i : Nat) (env : VarEnv M.R M.U M.D), i < d.nNodes →
      (d.evalDagNode M i env).1 = d.nodeSort i ∧
      d.evalDagNode M i env = ⟨d.nodeSort i, d.evalDagVal M i env⟩) ∧
    (∀ (M : Model d.sig) (i : Nat) (env : VarEnv M.R M.U M.D), i < d.prob.nodes.size →
      d.evalDagNode M i env = d.prob.evalNode (d.restrictModel M) i env) ∧
    (∀ (Mp : Model d.prob.sig) (i : Nat) (env : VarEnv Mp.R Mp.U Mp.D), i < d.prob.nodes.size →
      d.evalDagNode (d.liftModel Mp) i env = d.prob.evalNode Mp i env) ∧
    (∀ tid ∈ d.prob.asserts.toList, tid.toNat < d.nNodes ∧ d.nodeSort tid.toNat = .bool) ∧
    (∀ tid ∈ d.prob.lemmas.toList, tid.toNat < d.nNodes ∧ d.nodeSort tid.toNat = .bool) ∧
    (∀ s ∈ d.cert.steps.toList,
      s.header.concl.toNat < d.nNodes ∧ d.nodeSort s.header.concl.toNat = .bool) := by
  have hpwf : d.prob.Wf := (dagWf_imp_probWf hwf).1
  refine ⟨d.sig_wf_of_wf hwf, fun sid hsid => (d.sort_wf_of_wf hwf hsid).2.1,
    fun M i env hi => ⟨d.dagWf_evalDagNode_sort hwf M hi env,
      d.dagWf_evalDagNode_typed hwf M hi env⟩,
    fun M i env hi => d.evalDagNode_eq_prob_restrict hpwf M hi env,
    fun Mp i env hi => d.evalDagNode_lift_eq_prob hpwf Mp hi env,
    fun tid htid => ⟨(d.asserts_bool_of_wf hwf htid).2.1, (d.asserts_bool_of_wf hwf htid).2.2⟩,
    fun tid htid => ⟨(d.lemmas_bool_of_wf hwf htid).2.1, (d.lemmas_bool_of_wf hwf htid).2.2⟩,
    fun s hs => d.step_concl_bool_of_wf hwf hs⟩

/-! ## 5. Reusable Per-Operator Semantic Equations (Downstream Proof Checkers) -/

/-- Any `Bool`-sorted node `i < d.nNodes` evaluates identically to
`⟨.bool, d.holdsNode M i env⟩`. -/
public theorem DagView.evalDagNode_bool_eq_holds {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) (hb : d.nodeSort i = .bool) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.bool, d.holdsNode M i env⟩ := by
  have hs : (d.evalDagNode M i env).1 = .bool := by
    rw [d.dagWf_evalDagNode_sort hwf M hi env, hb]
  cases h : d.evalDagNode M i env with
  | mk σ v =>
    rw [h] at hs
    dsimp only at hs
    subst hs
    unfold holdsNode
    rw [h]; rfl

public theorem DagView.evalDagNode_boolTrue {d : DagView} (M : Model d.sig) {i : Nat} {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.boolTrue.toUInt16)
    (har : r.ar = .inline0) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.bool, True⟩ ∧ d.holdsNode M i env := by
  have hev : d.evalDagNode M i env = ⟨.bool, True⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    rw [hr]; dsimp only [bind, Option.bind]
    rw [hop, NodeOp.ofUInt16?_toUInt16, har]; rfl
  refine ⟨hev, ?_⟩
  unfold holdsNode; rw [hev]; trivial

public theorem DagView.evalDagNode_boolFalse {d : DagView} (M : Model d.sig) {i : Nat}
    {r : NodeRec} (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.boolFalse.toUInt16)
    (har : r.ar = .inline0) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.bool, False⟩ ∧ ¬ d.holdsNode M i env := by
  have hev : d.evalDagNode M i env = ⟨.bool, False⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    rw [hr]; dsimp only [bind, Option.bind]
    rw [hop, NodeOp.ofUInt16?_toUInt16, har]; rfl
  refine ⟨hev, ?_⟩
  unfold holdsNode; rw [hev]; exact id

/-- Semantic equation for unary `not` (`inline1`). -/
public theorem DagView.evalDagNode_not {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.not.toUInt16)
    (har : r.ar = .inline1) (hc0 : r.a0.toNat < i) (hb0 : d.nodeSort r.a0.toNat = .bool)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.bool, ¬ d.holdsNode M r.a0.toNat env⟩ ∧
    (d.holdsNode M i env ↔ ¬ d.holdsNode M r.a0.toNat env) := by
  have hv0 := d.evalDagNode_bool_eq_holds hwf M (Nat.lt_trans hc0 hi) hb0 env
  rcases castDynList?_singleton_of_fst (σ := .bool) (dv := ⟨.bool, d.holdsNode M r.a0.toNat env⟩)
    rfl with ⟨x0, hx0, hEq0⟩
  rcases Sigma.mk.inj hEq0 with ⟨_, hvx0⟩
  cases eq_of_heq hvx0
  have hev : d.evalDagNode M i env = ⟨.bool, ¬ d.holdsNode M r.a0.toNat env⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    rw [hr]; dsimp only [bind, Option.bind]
    rw [hop, NodeOp.ofUInt16?_toUInt16, har]; dsimp only
    rw [dite_eq_left hc0, hv0]
    unfold evalDagPureOp? evalPureOpWith? evalTheoryOp? evalUnaryOp? toTheoryModel; dsimp only
    rw [hx0]; rfl
  refine ⟨hev, ?_⟩
  unfold holdsNode; rw [hev]; exact Iff.rfl

private theorem evalDagNode_bool_inline2 {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec} (op : NodeOp)
    (f : Prop → Prop → Prop)
    (hr : d.nodeRec? i = some r) (hop : r.op = op.toUInt16)
    (har : r.ar = .inline2) (hc0 : r.a0.toNat < i) (hc1 : r.a1.toNat < i)
    (hb0 : d.nodeSort r.a0.toNat = .bool) (hb1 : d.nodeSort r.a1.toNat = .bool)
    (hevOp : ∀ (P Q : Prop)
        (_ : castDynList? (R := M.R) (U := M.U) (D := M.D) .bool [⟨.bool, P⟩, ⟨.bool, Q⟩] =
          some [P, Q]),
      evalDagPureOp? d M op (d.nodeSort i) [r.a0.toNat, r.a1.toNat]
        [⟨.bool, P⟩, ⟨.bool, Q⟩] = some ⟨.bool, f P Q⟩)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env =
      ⟨.bool, f (d.holdsNode M r.a0.toNat env) (d.holdsNode M r.a1.toNat env)⟩ ∧
    (d.holdsNode M i env ↔ f (d.holdsNode M r.a0.toNat env) (d.holdsNode M r.a1.toNat env)) := by
  have hv0 := d.evalDagNode_bool_eq_holds hwf M (Nat.lt_trans hc0 hi) hb0 env
  have hv1 := d.evalDagNode_bool_eq_holds hwf M (Nat.lt_trans hc1 hi) hb1 env
  rcases castDynList?_pair_of_fst (σ := .bool)
    (dv1 := ⟨.bool, d.holdsNode M r.a0.toNat env⟩)
    (dv2 := ⟨.bool, d.holdsNode M r.a1.toNat env⟩) rfl rfl with ⟨x0, x1, hx01, hEq0, hEq1⟩
  cases eq_of_heq (Sigma.mk.inj hEq0).2
  cases eq_of_heq (Sigma.mk.inj hEq1).2
  have hev : d.evalDagNode M i env =
      ⟨.bool, f (d.holdsNode M r.a0.toNat env) (d.holdsNode M r.a1.toNat env)⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    rw [hr]; dsimp only [bind, Option.bind]
    rw [hop, NodeOp.ofUInt16?_toUInt16, har]; dsimp only
    rw [dite_eq_left hc0, dite_eq_left hc1, hv0, hv1, hevOp _ _ hx01]; rfl
  refine ⟨hev, ?_⟩
  unfold DagView.holdsNode; rw [hev]; exact Iff.rfl

/-- Semantic equation for binary `implies` (`inline2`). -/
public theorem DagView.evalDagNode_implies {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.implies.toUInt16)
    (har : r.ar = .inline2) (hc0 : r.a0.toNat < i) (hc1 : r.a1.toNat < i)
    (hb0 : d.nodeSort r.a0.toNat = .bool) (hb1 : d.nodeSort r.a1.toNat = .bool)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env =
      ⟨.bool, d.holdsNode M r.a0.toNat env → d.holdsNode M r.a1.toNat env⟩ ∧
    (d.holdsNode M i env ↔ (d.holdsNode M r.a0.toNat env → d.holdsNode M r.a1.toNat env)) :=
  evalDagNode_bool_inline2 hwf M hi .implies (fun P Q => P → Q) hr hop har hc0 hc1 hb0 hb1
    (fun _ _ hx => by
      dsimp only [evalDagPureOp?, evalPureOpWith?, evalTheoryOp?, evalBinaryOp?, toTheoryModel]
      rw [hx]; rfl) env

/-- Direct soundness helper for `Wire.isImpliesNodeB` (used by `POP` scope discharge in PR 0.7):
under `d.Wf`, `isImpliesNodeB d.prob d.cert concl lhs rhs = true` implies `concl` is in bounds and
holds iff `lhs → rhs`. -/
public theorem DagView.evalDagNode_isImpliesNodeB {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {concl lhs rhs : TermId} (himp : isImpliesNodeB d.prob d.cert concl lhs rhs = true)
    (env : VarEnv M.R M.U M.D) :
    concl.toNat < d.nNodes ∧
    lhs.toNat < concl.toNat ∧
    rhs.toNat < concl.toNat ∧
    (d.holdsNode M concl.toNat env ↔
      (d.holdsNode M lhs.toNat env → d.holdsNode M rhs.toNat env)) := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  have hrecInfo : ∃ r : NodeRec, concl.toNat < d.nNodes ∧ d.nodeRec? concl.toNat = some r ∧
      r.op = NodeOp.implies.toUInt16 ∧ r.ar = .inline2 ∧ r.a0 = lhs ∧ r.a1 = rhs := by
    unfold isImpliesNodeB at himp; dsimp only at himp
    by_cases hp : concl.toNat < d.prob.nodes.size
    · rw [dite_eq_left hp] at himp; dsimp only at himp
      simp only [Bool.and_eq_true, beq_iff_eq] at himp
      exact ⟨d.prob.nodes[concl.toNat], by unfold nNodes; omega, d.nodeRec?_prob hp,
        himp.1.1.1, arityCode_eq_of_beq himp.1.1.2, himp.1.2, himp.2⟩
    · rw [dite_eq_right hp] at himp
      have hge : d.prob.nodes.size ≤ concl.toNat := Nat.le_of_not_lt hp
      by_cases hc : concl.toNat - d.prob.nodes.size < d.cert.nodesX.size
      · rw [dite_eq_left hc] at himp; dsimp only at himp
        simp only [Bool.and_eq_true, beq_iff_eq] at himp
        have hlt : concl.toNat < d.nNodes := by unfold nNodes; omega
        exact ⟨d.cert.nodesX[concl.toNat - d.prob.nodes.size], hlt, d.nodeRec?_cert hge hlt,
          himp.1.1.1, arityCode_eq_of_beq himp.1.1.2, himp.1.2, himp.2⟩
      · rw [dite_eq_right hc] at himp; cases himp
  rcases hrecInfo with ⟨r, hconclLt, hr, hop, har, ha0, ha1⟩
  rcases d.allNodes_node_local_spec hvt hconclLt with
    ⟨r', _, locSorts, _, pref, hr', _, _, _, hpsz, hppfx, _, _, hrec⟩
  have hrEq : r' = r := Option.some.inj (hr'.symm.trans hr)
  rcases hrEq with rfl
  rcases validateNodeRec?_op_inv hrec with ⟨_, op, hop', _, _, hin2, _⟩
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hop'
  rcases Option.some.inj hop' with rfl
  rcases hin2 har with ⟨_, hc0P, hc1P, hty⟩
  have hc0 : r'.a0.toNat < concl.toNat := by omega
  have hc1 : r'.a1.toNat < concl.toNat := by omega
  unfold checkOpTypingB at hty
  dsimp only [List.map] at hty
  rw [dite_eq_left hc0P, dite_eq_left hc1P] at hty
  simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hty
  have hsortOf : ∀ c (hc : c < pref.size), pref[c].sort = d.nodeSort c := by
    intro c hc
    rcases d.allNodes_node_spec hvt (by omega : c < d.nNodes) with
      ⟨_, infoC, _, hgetC, hsortC, _, _⟩
    have hEq := Option.some.inj ((hppfx.2 c hc).symm.trans hgetC)
    rw [hEq, hsortC]
  have hb0 : d.nodeSort r'.a0.toNat = .bool := by rw [← hsortOf _ hc0P]; exact hty.1.1
  have hb1 : d.nodeSort r'.a1.toNat = .bool := by rw [← hsortOf _ hc1P]; exact hty.1.2
  have hiff := (d.evalDagNode_implies hwf M hconclLt hr hop har hc0 hc1 hb0 hb1 env).2
  subst ha0; subst ha1
  exact ⟨hconclLt, hc0, hc1, hiff⟩

/-- Semantic equation for binary `and` (`inline2`). -/
public theorem DagView.evalDagNode_and_inline2 {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.and.toUInt16)
    (har : r.ar = .inline2) (hc0 : r.a0.toNat < i) (hc1 : r.a1.toNat < i)
    (hb0 : d.nodeSort r.a0.toNat = .bool) (hb1 : d.nodeSort r.a1.toNat = .bool)
    (env : VarEnv M.R M.U M.D) :
    d.holdsNode M i env ↔ (d.holdsNode M r.a0.toNat env ∧ d.holdsNode M r.a1.toNat env) :=
  (evalDagNode_bool_inline2 hwf M hi .and And hr hop har hc0 hc1 hb0 hb1
    (fun _ _ hx => by
      dsimp only [evalDagPureOp?, evalPureOpWith?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
      rw [hx]; simp [foldLeft1, Ops.Core.smtAnd]) env).2

/-- Semantic equation for binary `or` (`inline2`). -/
public theorem DagView.evalDagNode_or_inline2 {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.or.toUInt16)
    (har : r.ar = .inline2) (hc0 : r.a0.toNat < i) (hc1 : r.a1.toNat < i)
    (hb0 : d.nodeSort r.a0.toNat = .bool) (hb1 : d.nodeSort r.a1.toNat = .bool)
    (env : VarEnv M.R M.U M.D) :
    d.holdsNode M i env ↔ (d.holdsNode M r.a0.toNat env ∨ d.holdsNode M r.a1.toNat env) :=
  (evalDagNode_bool_inline2 hwf M hi .or Or hr hop har hc0 hc1 hb0 hb1
    (fun _ _ hx => by
      dsimp only [evalDagPureOp?, evalPureOpWith?, evalTheoryOp?, toTheoryModel, bind, Option.bind]
      rw [hx]; simp [foldLeft1, Ops.Core.smtOr]) env).2

/-- Semantic equation for binary `eq` (`inline2`) at any common sort `σ`. -/
public theorem DagView.evalDagNode_eq_inline2 {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.eq.toUInt16)
    (har : r.ar = .inline2) (hc0 : r.a0.toNat < i) (hc1 : r.a1.toNat < i)
    {σ : SmtSort} (hs0 : d.nodeSort r.a0.toNat = σ) (hs1 : d.nodeSort r.a1.toNat = σ)
    (env : VarEnv M.R M.U M.D) :
    d.holdsNode M i env ↔ (d.evalDagNode M r.a0.toNat env = d.evalDagNode M r.a1.toNat env) := by
  have h0 : d.evalDagNode M r.a0.toNat env = ⟨σ, hs0 ▸ d.evalDagVal M r.a0.toNat env⟩ := by
    rw [d.dagWf_evalDagNode_typed hwf M (Nat.lt_trans hc0 hi) env, dynVal_eq_cast hs0]
  have h1 : d.evalDagNode M r.a1.toNat env = ⟨σ, hs1 ▸ d.evalDagVal M r.a1.toNat env⟩ := by
    rw [d.dagWf_evalDagNode_typed hwf M (Nat.lt_trans hc1 hi) env, dynVal_eq_cast hs1]
  rcases castDynList?_pair_of_fst (σ := σ)
    (dv1 := ⟨σ, hs0 ▸ d.evalDagVal M r.a0.toNat env⟩)
    (dv2 := ⟨σ, hs1 ▸ d.evalDagVal M r.a1.toNat env⟩) rfl rfl with ⟨x0, x1, hx01, hEq0, hEq1⟩
  cases eq_of_heq (Sigma.mk.inj hEq0).2
  cases eq_of_heq (Sigma.mk.inj hEq1).2
  have hev : d.evalDagNode M i env =
      ⟨.bool, (hs0 ▸ d.evalDagVal M r.a0.toNat env) = (hs1 ▸ d.evalDagVal M r.a1.toNat env)⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    rw [hr]; dsimp only [bind, Option.bind]
    rw [hop, NodeOp.ofUInt16?_toUInt16, har]; dsimp only
    rw [dite_eq_left hc0, dite_eq_left hc1, h0, h1]
    unfold evalDagPureOp? evalPureOpWith? evalTheoryOp? toTheoryModel
    dsimp only [bind, Option.bind]
    rw [hx01]; rfl
  unfold holdsNode
  rw [hev, h0, h1]
  exact ⟨fun h => congrArg (Sigma.mk σ) h, fun h => eq_of_heq (Sigma.mk.inj h).2⟩

/-- Semantic equation for `.intPos` literal nodes. -/
public theorem DagView.evalDagNode_intPos {d : DagView} (M : Model d.sig) {i : Nat} {r : NodeRec}
    {limbs : List UInt64} (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.intPos.toUInt16)
    (har : r.ar = .literal)
    (hl : extractLitLimbs? (d.litsForNode i) r.a0.toNat r.a1.toNat = some limbs)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.int, (limbsToNat limbs : Int)⟩ := by
  rw [d.evalDagNode_eq M i env]
  unfold evalDagStep evalDagStep?
  rw [hr]; dsimp only [bind, Option.bind]
  rw [hop, NodeOp.ofUInt16?_toUInt16, har]; dsimp only [bind, Option.bind]
  rw [hl]; rfl

/-- Semantic equation for `.intNeg` literal nodes. -/
public theorem DagView.evalDagNode_intNeg {d : DagView} (M : Model d.sig) {i : Nat} {r : NodeRec}
    {limbs : List UInt64} (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.intNeg.toUInt16)
    (har : r.ar = .literal)
    (hl : extractLitLimbs? (d.litsForNode i) r.a0.toNat r.a1.toNat = some limbs)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.int, -(limbsToNat limbs : Int)⟩ := by
  rw [d.evalDagNode_eq M i env]
  unfold evalDagStep evalDagStep?
  rw [hr]; dsimp only [bind, Option.bind]
  rw [hop, NodeOp.ofUInt16?_toUInt16, har]; dsimp only [bind, Option.bind]
  rw [hl]; rfl

/-- Semantic equation for `.bvLit` literal nodes at width `w`. -/
public theorem DagView.evalDagNode_bvLit {d : DagView} (M : Model d.sig) {i w : Nat} {r : NodeRec}
    {limbs : List UInt64} (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.bvLit.toUInt16)
    (har : r.ar = .literal) (hsort : d.nodeSort i = .bv w)
    (hl : extractLitLimbs? (d.litsForNode i) r.a0.toNat r.a1.toNat = some limbs)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.bv w, BitVec.ofNat w (limbsToNat limbs)⟩ := by
  rw [d.evalDagNode_eq M i env]
  unfold evalDagStep evalDagStep?
  rw [hr]; dsimp only [bind, Option.bind]
  rw [hop, NodeOp.ofUInt16?_toUInt16, har]; dsimp only [bind, Option.bind]
  rw [hl]; dsimp only
  rw [hsort]; rfl

/-- Semantic equation for `.varSym` `symRef` nodes. -/
public theorem DagView.evalDagNode_symRef_var {d : DagView} (M : Model d.sig) {i : Nat}
    {r : NodeRec} {sym : SymRec} (hr : d.nodeRec? i = some r)
    (hop : r.op = NodeOp.symRef.toUInt16) (har : r.ar = .symRef) (ha1 : r.a1 = 0)
    (hsymLt : r.a0.toNat < d.nSyms) (hsym : d.symRec? r.a0.toNat = some sym)
    (har0 : sym.arity = 0) (hvk : sym.kind = .varSym)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env =
      ⟨d.nodeSort i, (env r.a0.toNat (d.nodeSort i)).getD (M.defaultVal (d.nodeSort i))⟩ := by
  rw [d.evalDagNode_eq M i env]
  unfold evalDagStep evalDagStep?
  rw [hr]; dsimp only [bind, Option.bind]
  rw [hop, NodeOp.ofUInt16?_toUInt16, har, ha1]; dsimp only
  have h1 : ¬ ((NodeOp.symRef != .symRef || (0 : UInt32) != 0) = true) := Bool.false_ne_true
  rw [ite_eq_right h1, dite_eq_left hsymLt, hsym]; dsimp only [bind, Option.bind]
  have harN : ¬ (sym.arity != 0) = true := by
    rw [har0, bne_self_eq_false]; exact Bool.false_ne_true
  have h2 : (SymKind.varSym == .varSym) = true := rfl
  rw [ite_eq_right harN, hvk, ite_eq_left h2]; rfl

end LeanQbe.T.Examples.Cpc.Dag
