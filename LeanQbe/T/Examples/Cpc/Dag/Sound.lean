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

public section

/-! ## 1. Dynamic Cast, Pool-Child, and Split-List Specification Lemmas -/

theorem castDynVal?_self {R : Type} {U D : Nat → Type} (σ : SmtSort) (v : Value R U D σ) :
    castDynVal? σ (⟨σ, v⟩ : DynVal R U D) = some v := by
  dsimp only [castDynVal?]
  simp only [↓reduceDIte]

theorem castDynVal?_of_fst {R : Type} {U D : Nat → Type}
    {dv : DynVal R U D} {σ : SmtSort} (h : dv.1 = σ) :
    ∃ v : Value R U D σ, castDynVal? σ dv = some v ∧ dv = ⟨σ, v⟩ := by
  cases dv with
  | mk σ' v =>
    dsimp only at h
    subst h
    exact ⟨v, castDynVal?_self σ' v, rfl⟩

theorem castDynList?_of_allEqSort {R : Type} {U D : Nat → Type} (σ : SmtSort) :
    ∀ {dvs : List (DynVal R U D)},
      allEqSort σ (dvs.map Sigma.fst) = true →
      ∃ xs : List (Value R U D σ), castDynList? σ dvs = some xs ∧ xs.length = dvs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | dv :: dvs, h => by
    simp only [List.map_cons, allEqSort, Bool.and_eq_true, beq_iff_eq] at h
    rcases castDynVal?_of_fst h.1 with ⟨x, hcx, _⟩
    rcases castDynList?_of_allEqSort σ h.2 with ⟨xs, hcxs, hlen⟩
    refine ⟨x :: xs, ?_, by simp [hlen]⟩
    dsimp only [castDynList?]
    rw [hcx, hcxs]
    rfl

theorem castDynList?_singleton_of_fst {R : Type} {U D : Nat → Type}
    {σ : SmtSort} {dv : DynVal R U D} (h : dv.1 = σ) :
    ∃ x : Value R U D σ, castDynList? σ [dv] = some [x] ∧ dv = ⟨σ, x⟩ := by
  rcases castDynVal?_of_fst h with ⟨x, hcx, hdv⟩
  exact ⟨x, by dsimp only [castDynList?]; rw [hcx]; rfl, hdv⟩

theorem castDynList?_pair_of_fst {R : Type} {U D : Nat → Type}
    {σ : SmtSort} {dv1 dv2 : DynVal R U D} (h1 : dv1.1 = σ) (h2 : dv2.1 = σ) :
    ∃ (x y : Value R U D σ),
      castDynList? σ [dv1, dv2] = some [x, y] ∧ dv1 = ⟨σ, x⟩ ∧ dv2 = ⟨σ, y⟩ := by
  rcases castDynVal?_of_fst h1 with ⟨x, hcx, hdv1⟩
  rcases castDynVal?_of_fst h2 with ⟨y, hcy, hdv2⟩
  exact ⟨x, y, by dsimp only [castDynList?]; rw [hcx, hcy]; rfl, hdv1, hdv2⟩

theorem castDynArgs?_of_sorts {R : Type} {U D : Nat → Type} :
    ∀ {dom : List SmtSort} {dvs : List (DynVal R U D)},
      dvs.map Sigma.fst = dom →
      ∃ a : ArgsVal R U D dom, castDynArgs? dom dvs = some a
  | [], [], _ => ⟨.nil, rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | σ :: σs, dv :: dvs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases castDynVal?_of_fst h.1 with ⟨x, hcx, _⟩
    rcases castDynArgs?_of_sorts h.2 with ⟨xs, hcxs⟩
    exact ⟨.cons x xs, by dsimp only [castDynArgs?]; rw [hcx, hcxs]; rfl⟩

private theorem evalBvConcatLoop_of_sumBvWidths? {R : Type} {U D : Nat → Type} :
    ∀ (wAcc : Nat) (acc : BitVec wAcc) (rest : List (DynVal R U D)) (tw : Nat),
      sumBvWidths?.loop wAcc (rest.map Sigma.fst) = some tw →
      ∃ x : BitVec tw, evalBvConcatLoop wAcc acc rest = some ⟨tw, x⟩
  | wAcc, acc, [], tw, h => by
    dsimp only [List.map, sumBvWidths?.loop] at h
    cases h
    exact ⟨acc, rfl⟩
  | wAcc, acc, dv :: rest, tw, h => by
    cases dv with
    | mk σ x =>
      cases σ with
      | bv w =>
        dsimp only [List.map, sumBvWidths?.loop] at h
        exact evalBvConcatLoop_of_sumBvWidths? (wAcc + w) (Ops.Bv.bvconcat acc x) rest tw h
      | _ =>
        dsimp only [List.map, sumBvWidths?.loop] at h
        cases h

theorem evalBvConcat?_of_sumBvWidths? {R : Type} {U D : Nat → Type}
    {dvs : List (DynVal R U D)} {tw : Nat}
    (h : sumBvWidths? (dvs.map Sigma.fst) = some tw) :
    ∃ x : BitVec tw, evalBvConcat? dvs = some ⟨tw, x⟩ := by
  cases dvs with
  | nil => dsimp only [List.map, sumBvWidths?] at h; cases h
  | cons dv rest =>
    cases dv with
    | mk σ x0 =>
      cases σ with
      | bv w0 =>
        dsimp only [List.map, sumBvWidths?] at h
        exact evalBvConcatLoop_of_sumBvWidths? w0 x0 rest tw h
      | _ =>
        dsimp only [List.map, sumBvWidths?] at h
        cases h

theorem extractBoundedPoolChildren?_of_extractPoolChildren?
    (pool : Array UInt32) (bound : Nat) :
    ∀ (off cnt : Nat) (cs : List Nat),
      extractPoolChildren? pool bound off cnt = some cs →
      ∃ bcs : List { c : Nat // c < bound },
        extractBoundedPoolChildren? pool bound off cnt = some bcs ∧
        bcs.map Subtype.val = cs
  | _, 0, cs, h => by
    simp only [extractPoolChildren?, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | off, cnt + 1, cs, h => by
    unfold extractPoolChildren? at h
    by_cases hoff : off < pool.size
    · simp only [hoff, ↓reduceDIte] at h
      by_cases hlt : pool[off].toNat < bound
      · simp only [hlt, ↓reduceIte] at h
        cases hrec : extractPoolChildren? pool bound (off + 1) cnt with
        | none => rw [hrec] at h; simp at h
        | some rest =>
          rw [hrec] at h
          simp only [Option.some.injEq] at h
          subst h
          rcases extractBoundedPoolChildren?_of_extractPoolChildren? pool bound (off + 1) cnt rest
            hrec with ⟨bRest, hbRest, hmap⟩
          refine ⟨⟨pool[off].toNat, hlt⟩ :: bRest, ?_, by simp [hmap]⟩
          unfold extractBoundedPoolChildren?
          simp [hoff, hlt, hbRest]
      · simp [hlt] at h
    · simp [hoff] at h

theorem splitBoundedInitLast?_of_splitInitLast? {bound : Nat} :
    ∀ (bcs : List { c : Nat // c < bound }) (vs : List Nat) (body : Nat),
      splitInitLast? (bcs.map Subtype.val) = some (vs, body) →
      ∃ (bVars : List { c : Nat // c < bound }) (bBody : { c : Nat // c < bound }),
        splitBoundedInitLast? bcs = some (bVars, bBody) ∧
        bVars.map Subtype.val = vs ∧ bBody.1 = body
  | [], _, _, h => by cases h
  | [x], vs, body, h => by
    dsimp only [List.map, splitInitLast?] at h
    cases h
    exact ⟨[], x, rfl, rfl, rfl⟩
  | x :: y :: zs, vs, body, h => by
    dsimp only [List.map] at h
    unfold splitInitLast? at h
    cases hrec : splitInitLast? (y.1 :: zs.map Subtype.val) with
    | none => rw [hrec] at h; cases h
    | some pair =>
      rcases pair with ⟨init, last⟩
      rw [hrec] at h
      cases h
      have hrec' : splitInitLast? ((y :: zs).map Subtype.val) = some (init, body) := hrec
      rcases splitBoundedInitLast?_of_splitInitLast? (y :: zs) init body hrec' with
        ⟨bVars, bBody, hbSp, hmap, hlast⟩
      refine ⟨x :: bVars, bBody, ?_, by simp [hmap], hlast⟩
      unfold splitBoundedInitLast?
      rw [hbSp]

theorem symAppArgsMatchB_spec {acc : Array ValidNodeInfo} :
    ∀ {cs : List Nat} {dom : List SmtSort},
      symAppArgsMatchB acc cs dom = true →
      (∀ c ∈ cs, c < acc.size) ∧
      (cs.map fun c => if h : c < acc.size then acc[c].sort else .bool) = dom
  | [], [], _ => ⟨(fun _ h => nomatch h), rfl⟩
  | [], _ :: _, h => by dsimp only [List.map, symAppArgsMatchB] at h; cases h
  | _ :: _, [], h => by dsimp only [List.map, symAppArgsMatchB] at h; cases h
  | c :: cs, s :: ss, h => by
    unfold symAppArgsMatchB at h
    by_cases hc : c < acc.size
    · simp only [hc, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
      rcases symAppArgsMatchB_spec h.2 with ⟨hmem, hmap⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hc
        · exact hmem x hx'
      · simp [hc, h.1, hmap]
    · simp [hc] at h

theorem allVarSymNodesB_spec {acc : Array ValidNodeInfo} :
    ∀ {vs : List Nat},
      allVarSymNodesB acc vs = true →
      ∀ v ∈ vs, ∃ hv : v < acc.size, acc[v].varSymId?.isSome = true
  | [], _, _, hm => nomatch hm
  | v :: vs, h, x, hx => by
    unfold allVarSymNodesB at h
    by_cases hv : v < acc.size
    · simp only [hv, ↓reduceDIte, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hv, h.1⟩
      · exact allVarSymNodesB_spec h.2 x hx'
    · simp [hv] at h

theorem evalBoundedList?_of_some {R : Type} {U D : Nat → Type} {i : Nat}
    {f : (y : Nat) → y < i → Option (DynVal R U D)}
    {g : (y : Nat) → y < i → DynVal R U D} :
    ∀ (bcs : List { c : Nat // c < i }),
      (∀ x ∈ bcs, f x.1 x.2 = some (g x.1 x.2)) →
      evalBoundedList? f bcs = some (bcs.map fun ⟨c, hc⟩ => g c hc)
  | [], _ => rfl
  | ⟨c, hc⟩ :: rest, h => by
    have hhead := h ⟨c, hc⟩ (List.mem_cons_self ..)
    have htail := evalBoundedList?_of_some rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [evalBoundedList?, hhead, htail]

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

private theorem arityCode_eq_of_beq {a b : ArityCode} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem validateTables?_sizes {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes)) :
    allSorts.size = d.nSorts ∧ allSyms.size = d.nSyms ∧ allNodes.size = d.nNodes := by
  rcases d.validateTables?_inv hvt with ⟨_, _, _, _, _, _, _, _, _, hS, hSy, hN, _, _, _⟩
  exact ⟨hS, hSy, hN⟩

/-! ## 2. Uniform Per-Node Validation & Strict-Binder Resolution Lemmas -/

/-- Unified per-node validation view over `PROB ‖ CERT`: exposes the exact `validateNodeRec?`
witness using `d.poolForNode nid` and `d.litsForNode nid`, avoiding `PROB`/`CERT` case splits. -/
theorem DagView.allNodes_node_local_spec {d : DagView} {allSorts : Array SmtSort}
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
  · simp only [hp, ↓reduceIte] at hbranch
    rcases hbranch with ⟨pSorts, pSyms, _, hpfxSy, _, hrec⟩
    rw [← d.poolForNode_prob hp, ← d.litsForNode_prob hp] at hrec
    have hls : ∀ h : r.sortId.toNat < pSorts.size, pSorts[r.sortId.toNat] = d.nodeSort nid := by
      intro h
      rcases validateNodeRec?_inv hrec with ⟨_, _, hInfoS, _, _, _, _⟩
      rw [← hInfoS h, hsortEq]
    exact ⟨r, info, pSorts, pSyms, pref, hr, hgetAll, hsortEq, hnatEq, hpsz, hppfx, hpfxSy,
      hls, hrec⟩
  · simp only [hp, ↓reduceIte] at hbranch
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
theorem DagView.varBinderAt?_of_varSymInfo {d : DagView} {allSorts : Array SmtSort}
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
  simp [hr, har, hrop, ha1, hsymRec', hsymKind, harZero, hretEq]
  decide

/-- Under `d.validateTables?` and `d.StrictBinders`, every binder variable list validated by
`allVarSymNodesB` resolves cleanly via `d.resolveBinderVars?`. -/
theorem DagView.resolveBinderVars?_of_strictBinders {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hvt : d.validateTables? = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) {pref : Array ValidNodeInfo} (hpfx : ArrayPrefix pref allNodes) :
    ∀ {vs : List Nat}, allVarSymNodesB pref vs = true →
      ∃ vars : List (Nat × SmtSort), d.resolveBinderVars? vs = some vars
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    unfold allVarSymNodesB at h
    by_cases hv : v < pref.size
    · simp only [hv, ↓reduceDIte, Bool.and_eq_true] at h
      have hvAll : v < allNodes.size := Nat.lt_of_lt_of_le hv hpfx.1
      have hprefEq : allNodes[v] = pref[v] :=
        Option.some.inj ((Array.getElem?_eq_getElem hvAll).symm.trans (hpfx.2 v hv))
      have hvsAll : allNodes[v].varSymId?.isSome = true := by rw [hprefEq]; exact h.1
      rcases d.varBinderAt?_of_varSymInfo hvt hsb hvAll hvsAll with ⟨pair, hpair⟩
      rcases d.resolveBinderVars?_of_strictBinders hvt hsb hpfx h.2 with ⟨rest, hrest⟩
      exact ⟨pair :: rest, by simp [resolveBinderVars?, hpair, hrest]⟩
    · simp [hv] at h

/-! ## 3. Modular Operator Typing Soundness (`evalDagPureOp?_sound`) -/

private theorem vals_of_map_1 {R : Type} {U D : Nat → Type} {s0 : SmtSort}
    {vals : List (DynVal R U D)} (h : vals.map Sigma.fst = [s0]) :
    ∃ x0 : Value R U D s0, vals = [⟨s0, x0⟩] := by
  cases vals with
  | nil => cases h
  | cons dv r =>
    cases r with
    | cons _ _ => cases h
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      rcases castDynVal?_of_fst h with ⟨x0, _, hdv⟩
      exact ⟨x0, by rw [hdv]⟩

private theorem vals_of_map_2 {R : Type} {U D : Nat → Type} {s0 s1 : SmtSort}
    {vals : List (DynVal R U D)} (h : vals.map Sigma.fst = [s0, s1]) :
    ∃ (x0 : Value R U D s0) (x1 : Value R U D s1), vals = [⟨s0, x0⟩, ⟨s1, x1⟩] := by
  cases vals with
  | nil => cases h
  | cons dv0 r1 =>
    cases r1 with
    | nil => cases h
    | cons dv1 r2 =>
      cases r2 with
      | cons _ _ => cases h
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        rcases castDynVal?_of_fst h.1 with ⟨x0, _, hdv0⟩
        rcases castDynVal?_of_fst h.2 with ⟨x1, _, hdv1⟩
        exact ⟨x0, x1, by rw [hdv0, hdv1]⟩

private theorem vals_of_map_3 {R : Type} {U D : Nat → Type} {s0 s1 s2 : SmtSort}
    {vals : List (DynVal R U D)} (h : vals.map Sigma.fst = [s0, s1, s2]) :
    ∃ (x0 : Value R U D s0) (x1 : Value R U D s1) (x2 : Value R U D s2),
      vals = [⟨s0, x0⟩, ⟨s1, x1⟩, ⟨s2, x2⟩] := by
  cases vals with
  | nil => cases h
  | cons dv0 r1 =>
    cases r1 with
    | nil => cases h
    | cons dv1 r2 =>
      cases r2 with
      | nil => cases h
      | cons dv2 r3 =>
        cases r3 with
        | cons _ _ => cases h
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
          rcases castDynVal?_of_fst h.1 with ⟨x0, _, hdv0⟩
          rcases castDynVal?_of_fst h.2.1 with ⟨x1, _, hdv1⟩
          rcases castDynVal?_of_fst h.2.2 with ⟨x2, _, hdv2⟩
          exact ⟨x0, x1, x2, by rw [hdv0, hdv1, hdv2]⟩

private theorem evalDagPureOp?_coreArith_sound {d : DagView} (M : Model d.sig)
    {acc : Array ValidNodeInfo} {op : NodeOp} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal M.R M.U M.D)}
    (htype : checkOpTypingB acc op children declSort = true)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (hdom : op = .boolTrue ∨ op = .boolFalse ∨ op = .not ∨ op = .and ∨ op = .or ∨ op = .xor ∨
      op = .implies ∨ op = .eq ∨ op = .distinct ∨ op = .ite ∨
      op = .intNegOp ∨ op = .intAbs ∨ op = .intPow2 ∨ op = .intLog2 ∨ op = .intDivByZero ∨
      op = .modByZero ∨ op = .intIsPow2 ∨ op = .intAdd ∨ op = .intMul ∨ op = .intSub ∨
      op = .intDiv ∨ op = .intMod ∨ op = .intDivTotal ∨ op = .intModTotal ∨
      op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt ∨
      op = .toReal ∨ op = .toInt ∨ op = .isInt ∨
      op = .realNegOp ∨ op = .realAbs ∨ op = .realDivByZero ∨ op = .realAdd ∨ op = .realMul ∨
      op = .realSub ∨ op = .realDiv ∨ op = .realDivTotal ∨
      op = .realLe ∨ op = .realLt ∨ op = .realGe ∨ op = .realGt) :
    ∃ v : M.Val declSort,
      evalDagPureOp? d M op declSort children vals = some ⟨declSort, v⟩ := by
  rcases hdom with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold checkOpTypingB at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
    rcases htype with ⟨_, rfl⟩; exact ⟨True, rfl⟩
  · unfold checkOpTypingB at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
    rcases htype with ⟨_, rfl⟩; exact ⟨False, rfl⟩
  · unfold checkOpTypingB at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
    rcases htype with ⟨hcs, rfl⟩; rw [hcs] at hsort
    rcases vals_of_map_1 hsort with ⟨P, rfl⟩
    refine ⟨Ops.Core.smtNot P, ?_⟩
    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynList?, castDynVal?,
      bind, Option.bind]
    simp only [↓reduceDIte]
  · unfold checkOpTypingB at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
    rcases htype with ⟨⟨_, hall⟩, rfl⟩; rw [← hsort] at hall
    rcases castDynList?_of_allEqSort .bool hall with ⟨ps, hps, _⟩
    refine ⟨foldLeft1 Ops.Core.smtAnd True ps, ?_⟩
    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]
    rw [hps]; rfl
  · unfold checkOpTypingB at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
    rcases htype with ⟨⟨_, hall⟩, rfl⟩; rw [← hsort] at hall
    rcases castDynList?_of_allEqSort .bool hall with ⟨ps, hps, _⟩
    refine ⟨foldLeft1 Ops.Core.smtOr False ps, ?_⟩
    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]
    rw [hps]; rfl
  · unfold checkOpTypingB at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
    rcases htype with ⟨⟨_, hall⟩, rfl⟩; rw [← hsort] at hall
    rcases castDynList?_of_allEqSort .bool hall with ⟨ps, hps, _⟩
    refine ⟨foldLeft1 Ops.Core.smtXor False ps, ?_⟩
    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]
    rw [hps]; rfl
  · unfold checkOpTypingB at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
    rcases htype with ⟨hcs, rfl⟩; rw [hcs] at hsort
    rcases vals_of_map_2 hsort with ⟨P, Q, rfl⟩
    refine ⟨Ops.Core.smtImp P Q, ?_⟩
    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynList?, castDynVal?,
      bind, Option.bind]
    simp only [↓reduceDIte]
  · unfold checkOpTypingB at htype; dsimp only at htype; rw [← hsort] at htype
    cases vals with
    | nil => simp at htype
    | cons dv0 r1 =>
      cases r1 with
      | nil => simp at htype
      | cons dv1 r2 =>
        simp only [List.map_cons, Bool.and_eq_true, beq_iff_eq] at htype
        rcases htype with ⟨hall, rfl⟩
        cases dv0 with
        | mk σ x0 =>
          have hallAll : allEqSort σ ((⟨σ, x0⟩ :: dv1 :: r2).map Sigma.fst) = true := by
            rw [List.map_cons, allEqSort, List.map_cons, hall]; simp
          rcases castDynList?_of_allEqSort σ hallAll with ⟨xs, hcxs, _⟩
          cases xs with
          | nil =>
            refine ⟨@Ops.Core.smtEqChain (Value M.R M.U M.D σ) [], ?_⟩
            dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]; rw [hcxs]; rfl
          | cons a r =>
            cases r with
            | nil =>
              refine ⟨Ops.Core.smtEqChain [a], ?_⟩
              dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]; rw [hcxs]; rfl
            | cons b r' =>
              cases r' with
              | nil =>
                refine ⟨a = b, ?_⟩
                dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]; rw [hcxs]; rfl
              | cons c r'' =>
                refine ⟨Ops.Core.smtEqChain (a :: b :: c :: r''), ?_⟩
                dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]; rw [hcxs]; rfl
  · unfold checkOpTypingB at htype; dsimp only at htype; rw [← hsort] at htype
    cases vals with
    | nil => simp at htype
    | cons dv0 r1 =>
      cases r1 with
      | nil => simp at htype
      | cons dv1 r2 =>
        simp only [List.map_cons, Bool.and_eq_true, beq_iff_eq] at htype
        rcases htype with ⟨hall, rfl⟩
        cases dv0 with
        | mk σ x0 =>
          have hallAll : allEqSort σ ((⟨σ, x0⟩ :: dv1 :: r2).map Sigma.fst) = true := by
            rw [List.map_cons, allEqSort, List.map_cons, hall]; simp
          rcases castDynList?_of_allEqSort σ hallAll with ⟨xs, hcxs, _⟩
          refine ⟨Ops.Core.smtDistinct xs, ?_⟩
          dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]; rw [hcxs]; rfl
  · unfold checkOpTypingB at htype; dsimp only at htype; rw [← hsort] at htype
    cases hms : vals.map Sigma.fst with
    | nil => rw [hms] at htype; simp at htype
    | cons s0 r1 =>
      cases s0 with
      | bool =>
        cases r1 with
        | nil => rw [hms] at htype; simp at htype
        | cons s1 r2 =>
          cases r2 with
          | nil => rw [hms] at htype; simp at htype
          | cons s2 r3 =>
            cases r3 with
            | cons _ _ => rw [hms] at htype; simp at htype
            | nil =>
              rw [hms] at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
              rcases htype with ⟨rfl, rfl⟩
              rcases vals_of_map_3 hms with ⟨c, t, e, rfl⟩
              refine ⟨Ops.Core.smtIte c t e, ?_⟩
              dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynVal?, bind,
                Option.bind]
              simp only [↓reduceDIte]
      | _ => rw [hms] at htype; simp at htype
  all_goals
    letI : RealField M.R := M.realField
    first
    | (unfold checkOpTypingB at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
       rcases htype with ⟨⟨_, hall⟩, rfl⟩; rw [← hsort] at hall
       first
       | (rcases castDynList?_of_allEqSort .int hall with ⟨ns, hns, _⟩
          dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]
          rw [hns]; exact ⟨_, rfl⟩)
       | (rcases castDynList?_of_allEqSort .real hall with ⟨xs, hxs, _⟩
          dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]
          rw [hxs]; exact ⟨_, rfl⟩))
    | (unfold checkOpTypingB at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
       rcases htype with ⟨hcs, rfl⟩; rw [hcs] at hsort
       first
       | (rcases vals_of_map_1 hsort with ⟨a, rfl⟩
          dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynList?, castDynVal?,
            bind, Option.bind]
          simp only [↓reduceDIte]; exact ⟨_, rfl⟩)
       | (rcases vals_of_map_2 hsort with ⟨a, b, rfl⟩
          dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynList?, castDynVal?,
            bind, Option.bind]
          simp only [↓reduceDIte]; exact ⟨_, rfl⟩))

private theorem evalDagPureOp?_bvIdx_sound {d : DagView} (M : Model d.sig)
    {acc : Array ValidNodeInfo} {op : NodeOp} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal M.R M.U M.D)}
    (htype : checkOpTypingB acc op children declSort = true)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (hnat : ∀ c ∈ children,
      (if h : c < acc.size then acc[c].natLit? else none) = d.natLitAt? c)
    (hdom : op = .bvextract ∨ op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
      op = .bvRotateLeft ∨ op = .bvRotateRight ∨ op = .intToBv) :
    ∃ v : M.Val declSort,
      evalDagPureOp? d M op declSort children vals = some ⟨declSort, v⟩ := by
  rcases hdom with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold checkOpTypingB at htype; dsimp only at htype
    cases children with
    | nil => simp at htype
    | cons cHi cs1 =>
      cases cs1 with
      | nil => simp at htype
      | cons cLo cs2 =>
        cases cs2 with
        | nil => simp at htype
        | cons cX cs3 =>
          cases cs3 with
          | cons _ _ => simp at htype
          | nil =>
            rw [← hsort] at htype
            cases hms : vals.map Sigma.fst with
            | nil => rw [hms] at htype; simp at htype
            | cons s0 r1 =>
              cases s0 with
              | int =>
                cases r1 with
                | nil => rw [hms] at htype; simp at htype
                | cons s1 r2 =>
                  cases s1 with
                  | int =>
                    cases r2 with
                    | nil => rw [hms] at htype; simp at htype
                    | cons s2 r3 =>
                      cases s2 with
                      | bv w =>
                        cases r3 with
                        | cons _ _ => rw [hms] at htype; simp at htype
                        | nil =>
                          rw [hms] at htype
                          dsimp only at htype
                          rw [hnat cHi (by simp), hnat cLo (by simp)] at htype
                          cases h1 : d.natLitAt? cHi with
                          | none => simp [h1] at htype
                          | some hi =>
                            cases h2 : d.natLitAt? cLo with
                            | none => simp [h1, h2] at htype
                            | some lo =>
                              simp only [h1, h2, Bool.and_eq_true, beq_iff_eq] at htype
                              rcases htype with ⟨_, rfl⟩
                              rcases vals_of_map_3 hms with ⟨_, _, x, rfl⟩
                              refine ⟨Ops.Bv.bvextract hi lo x, ?_⟩
                              dsimp only [evalDagPureOp?]
                              simp [h1, h2, bind, Option.bind]
                      | _ => rw [hms] at htype; simp at htype
                  | _ => rw [hms] at htype; simp at htype
              | _ => rw [hms] at htype; simp at htype
  all_goals
    unfold checkOpTypingB at htype; dsimp only at htype
    cases children with
    | nil => simp at htype
    | cons cK cs1 =>
      cases cs1 with
      | nil => simp at htype
      | cons cX cs2 =>
        cases cs2 with
        | cons _ _ => simp at htype
        | nil =>
          rw [← hsort] at htype
          cases hms : vals.map Sigma.fst with
          | nil => rw [hms] at htype; simp at htype
          | cons s0 r1 =>
            cases s0 with
            | int =>
              cases r1 with
              | nil => rw [hms] at htype; simp at htype
              | cons s1 r2 =>
                cases r2 with
                | cons _ _ => rw [hms] at htype; simp at htype
                | nil =>
                  cases s1 with
                  | bv w =>
                    rw [hms] at htype; dsimp only at htype
                    first
                    | exact (Bool.false_ne_true htype).elim
                    | (rw [hnat cK (by simp)] at htype
                       cases hK : d.natLitAt? cK with
                       | none => simp [hK] at htype
                       | some k =>
                         simp only [hK, Bool.and_eq_true, beq_iff_eq, Option.isSome_some] at htype
                         rcases htype with ⟨_, rfl⟩
                         rcases vals_of_map_2 hms with ⟨_, x, rfl⟩
                         dsimp only [evalDagPureOp?]; rw [hK]; exact ⟨_, rfl⟩)
                  | int =>
                    rw [hms] at htype; dsimp only at htype
                    first
                    | exact (Bool.false_ne_true htype).elim
                    | (rw [hnat cK (by simp)] at htype
                       cases hW : d.natLitAt? cK with
                       | none => simp [hW] at htype
                       | some w =>
                         simp only [hW, Bool.and_eq_true, beq_iff_eq] at htype
                         rcases htype with ⟨_, rfl⟩
                         rcases vals_of_map_2 hms with ⟨_, n, rfl⟩
                         dsimp only [evalDagPureOp?]; rw [hW]; exact ⟨_, rfl⟩)
                  | _ => rw [hms] at htype; simp at htype
            | _ => rw [hms] at htype; simp at htype

private theorem evalDagPureOp?_bvCore_sound {d : DagView} (M : Model d.sig)
    {acc : Array ValidNodeInfo} {op : NodeOp} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal M.R M.U M.D)}
    (htype : checkOpTypingB acc op children declSort = true)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (hdom : op = .bvnot ∨ op = .bvneg ∨ op = .bvnego ∨ op = .ubvToInt ∨ op = .sbvToInt ∨
      op = .bvSize ∨ op = .bvand ∨ op = .bvor ∨ op = .bvxor ∨ op = .bvadd ∨ op = .bvmul ∨
      op = .bvnand ∨ op = .bvnor ∨ op = .bvxnor ∨ op = .bvsub ∨ op = .bvudiv ∨ op = .bvurem ∨
      op = .bvsdiv ∨ op = .bvsrem ∨ op = .bvsmod ∨ op = .bvshl ∨ op = .bvlshr ∨ op = .bvashr ∨
      op = .bvcomp ∨ op = .bvconcat ∨ op = .bvult ∨ op = .bvule ∨ op = .bvugt ∨ op = .bvuge ∨
      op = .bvslt ∨ op = .bvsle ∨ op = .bvsgt ∨ op = .bvsge ∨ op = .bvuaddo ∨ op = .bvsaddo ∨
      op = .bvumulo ∨ op = .bvsmulo ∨ op = .bvusubo ∨ op = .bvssubo ∨ op = .bvsdivo) :
    ∃ v : M.Val declSort,
      evalDagPureOp? d M op declSort children vals = some ⟨declSort, v⟩ := by
  rcases hdom with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold checkOpTypingB at htype; dsimp only at htype
    first
    | (by_cases hlt : children.length < 2
       · simp [hlt] at htype
       · simp only [hlt, ↓reduceIte] at htype; rw [← hsort] at htype
         cases hsum : sumBvWidths? (vals.map Sigma.fst) with
         | none => simp [hsum] at htype
         | some tw =>
           simp only [hsum, Bool.and_eq_true, beq_iff_eq] at htype
           rcases htype with ⟨_, rfl⟩
           rcases evalBvConcat?_of_sumBvWidths? hsum with ⟨x, hx⟩
           refine ⟨x, ?_⟩
           dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]
           simp [hx, bind, Option.bind])
    | (cases hms : vals.map Sigma.fst with
       | nil => rw [← hsort, hms] at htype; simp at htype
       | cons s0 r1 =>
         cases s0 with
         | bv w =>
           cases r1 with
           | nil =>
             rw [← hsort, hms] at htype
             first
             | exact (Bool.false_ne_true htype).elim
             | (simp only [beq_iff_eq] at htype; subst htype
                rcases vals_of_map_1 hms with ⟨x, rfl⟩
                refine ⟨_, rfl⟩)
           | cons s1 r2 =>
             rw [← hsort, hms] at htype
             first
             | exact (Bool.false_ne_true htype).elim
             | (simp only [Bool.and_eq_true, beq_iff_eq] at htype
                rcases htype with ⟨hall, rfl⟩
                cases vals with
                | nil => cases hms
                | cons dv0 rv =>
                  simp only [List.map_cons, List.cons.injEq] at hms
                  rcases castDynVal?_of_fst hms.1 with ⟨x0, _, hdv0⟩
                  subst hdv0
                  have hallAll : allEqSort (.bv w) ((⟨.bv w, x0⟩ :: rv).map Sigma.fst) = true := by
                    rw [List.map_cons, allEqSort, hms.2, hall]; simp
                  rcases castDynList?_of_allEqSort (.bv w) hallAll with ⟨xs, hcxs, _⟩
                  dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]
                  rw [hcxs]; exact ⟨_, rfl⟩)
             | (cases s1 with
                | bv w2 =>
                  cases r2 with
                  | cons _ _ => simp at htype
                  | nil =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at htype
                    rcases htype with ⟨rfl, rfl⟩
                    rcases vals_of_map_2 hms with ⟨x, y, rfl⟩
                    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]
                    rw [castDynVal?_self]; exact ⟨_, rfl⟩
                | _ => simp at htype)
         | _ => rw [← hsort, hms] at htype; simp at htype)

private theorem evalDagPureOp?_arrSeq_sound {d : DagView} (M : Model d.sig)
    {acc : Array ValidNodeInfo} {op : NodeOp} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal M.R M.U M.D)}
    (htype : checkOpTypingB acc op children declSort = true)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (hdom : op = .arraySelect ∨ op = .arrayStore ∨ op = .arrayConst ∨ op = .purify ∨
      op = .arrayDeqDiff ∨ op = .seqEmpty ∨ op = .seqUnit ∨ op = .seqConcat ∨ op = .seqLen) :
    ∃ v : M.Val declSort,
      evalDagPureOp? d M op declSort children vals = some ⟨declSort, v⟩ := by
  rcases hdom with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold checkOpTypingB at htype; dsimp only at htype
    cases hms : vals.map Sigma.fst with
    | nil => rw [← hsort, hms] at htype; simp at htype
    | cons s0 r1 =>
      cases s0 with
      | array idx elem =>
        cases r1 with
        | nil => rw [← hsort, hms] at htype; simp at htype
        | cons s1 r2 =>
          cases r2 with
          | cons _ _ => rw [← hsort, hms] at htype; simp at htype
          | nil =>
            rw [← hsort, hms] at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
            rcases htype with ⟨rfl, rfl⟩
            rcases vals_of_map_2 hms with ⟨arr, i, rfl⟩
            refine ⟨Ops.Arrays.select arr i, ?_⟩
            dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynVal?, bind,
              Option.bind]
            simp only [↓reduceDIte]
      | _ => rw [← hsort, hms] at htype; simp at htype
  · unfold checkOpTypingB at htype; dsimp only at htype
    cases hms : vals.map Sigma.fst with
    | nil => rw [← hsort, hms] at htype; simp at htype
    | cons s0 r1 =>
      cases s0 with
      | array idx elem =>
        cases r1 with
        | nil => rw [← hsort, hms] at htype; simp at htype
        | cons s1 r2 =>
          cases r2 with
          | nil => rw [← hsort, hms] at htype; simp at htype
          | cons s2 r3 =>
            cases r3 with
            | cons _ _ => rw [← hsort, hms] at htype; simp at htype
            | nil =>
              rw [← hsort, hms] at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
              rcases htype with ⟨⟨rfl, rfl⟩, rfl⟩
              rcases vals_of_map_3 hms with ⟨arr, i, e, rfl⟩
              refine ⟨Ops.Arrays.store arr i e, ?_⟩
              dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynVal?, bind,
                Option.bind]
              simp only [↓reduceDIte]
      | _ => rw [← hsort, hms] at htype; simp at htype
  · unfold checkOpTypingB at htype; dsimp only at htype
    cases declSort with
    | array idx elem =>
      cases hms : vals.map Sigma.fst with
      | nil => rw [← hsort, hms] at htype; simp at htype
      | cons s0 r1 =>
        cases r1 with
        | cons _ _ => rw [← hsort, hms] at htype; simp at htype
        | nil =>
          rw [← hsort, hms] at htype; simp only [beq_iff_eq] at htype; subst htype
          rcases vals_of_map_1 hms with ⟨e, rfl⟩
          refine ⟨Ops.Arrays.constArray (α := Value M.R M.U M.D idx) e, ?_⟩
          dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynVal?, bind, Option.bind]
          simp only [↓reduceDIte]
    | _ => rw [← hsort] at htype; simp at htype
  · unfold checkOpTypingB at htype; dsimp only at htype
    cases hms : vals.map Sigma.fst with
    | nil => rw [← hsort, hms] at htype; simp at htype
    | cons s0 r1 =>
      cases r1 with
      | cons _ _ => rw [← hsort, hms] at htype; simp at htype
      | nil =>
        rw [← hsort, hms] at htype; simp only [beq_iff_eq] at htype; subst htype
        rcases vals_of_map_1 hms with ⟨x, rfl⟩
        exact ⟨Ops.Core.smtPurify x, rfl⟩
  · unfold checkOpTypingB at htype; dsimp only at htype
    cases hms : vals.map Sigma.fst with
    | nil => rw [← hsort, hms] at htype; simp at htype
    | cons s0 r1 =>
      cases s0 with
      | array i1 e1 =>
        cases r1 with
        | nil => rw [← hsort, hms] at htype; simp at htype
        | cons s1 r2 =>
          cases s1 with
          | array i2 e2 =>
            cases r2 with
            | cons _ _ => rw [← hsort, hms] at htype; simp at htype
            | nil =>
              rw [← hsort, hms] at htype; simp only [Bool.and_eq_true, beq_iff_eq] at htype
              rcases htype with ⟨⟨rfl, rfl⟩, rfl⟩
              rcases vals_of_map_2 hms with ⟨a, b, rfl⟩
              dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]
              rw [castDynVal?_self]; exact ⟨_, rfl⟩
          | _ => rw [← hsort, hms] at htype; simp at htype
      | _ => rw [← hsort, hms] at htype; simp at htype
  · unfold checkOpTypingB at htype; dsimp only at htype
    cases declSort with
    | seq elem => exact ⟨([] : List (Value M.R M.U M.D elem)), rfl⟩
    | _ =>
      dsimp only [SmtSort.isSeq] at htype
      rw [Bool.and_false] at htype
      cases htype
  · unfold checkOpTypingB at htype; dsimp only at htype
    cases hms : vals.map Sigma.fst with
    | nil => rw [← hsort, hms] at htype; simp at htype
    | cons s0 r1 =>
      cases r1 with
      | cons _ _ => rw [← hsort, hms] at htype; simp at htype
      | nil =>
        rw [← hsort, hms] at htype; simp only [beq_iff_eq] at htype; subst htype
        rcases vals_of_map_1 hms with ⟨x, rfl⟩
        exact ⟨[x], rfl⟩
  · unfold checkOpTypingB at htype; dsimp only at htype; rw [← hsort] at htype
    cases vals with
    | nil => simp at htype
    | cons dv0 r1 =>
      cases r1 with
      | nil => simp at htype
      | cons dv1 r2 =>
        cases dv0 with
        | mk s0 xs0 =>
          cases s0 with
          | seq elem =>
            simp only [List.map_cons, Bool.and_eq_true, beq_iff_eq] at htype
            rcases htype with ⟨hall, rfl⟩
            have hallAll : allEqSort (.seq elem)
                ((⟨.seq elem, xs0⟩ :: dv1 :: r2).map Sigma.fst) = true := by
              rw [List.map_cons, allEqSort, List.map_cons, hall]; simp
            rcases castDynList?_of_allEqSort (.seq elem) hallAll with ⟨xss, hcxss, _⟩
            refine ⟨xss.flatten, ?_⟩
            dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel]
            rw [hcxss]; rfl
          | _ => simp at htype
  · unfold checkOpTypingB at htype; dsimp only at htype
    cases hms : vals.map Sigma.fst with
    | nil => rw [← hsort, hms] at htype; simp at htype
    | cons s0 r1 =>
      cases s0 with
      | seq elem =>
        cases r1 with
        | cons _ _ => rw [← hsort, hms] at htype; simp at htype
        | nil =>
          rw [← hsort, hms] at htype; simp only [beq_iff_eq] at htype; subst htype
          rcases vals_of_map_1 hms with ⟨xs, rfl⟩
          exact ⟨(xs.length : Int), rfl⟩
      | _ => rw [← hsort, hms] at htype; simp at htype

/-- Non-binder operator typing soundness: whenever `checkOpTypingB acc op children declSort = true`
and `vals` match the declared child sorts and static `natLit?` annotations, `evalDagPureOp?`
returns `some ⟨declSort, v⟩` with zero fallback. -/
theorem evalDagPureOp?_sound {d : DagView} (M : Model d.sig)
    {acc : Array ValidNodeInfo} {op : NodeOp} {declSort : SmtSort}
    {children : List Nat} {vals : List (DynVal M.R M.U M.D)}
    (hnb : isBinderNodeOp op = false)
    (htype : checkOpTypingB acc op children declSort = true)
    (hsort : vals.map Sigma.fst =
      children.map fun c => if h : c < acc.size then acc[c].sort else .bool)
    (hnat : ∀ c ∈ children,
      (if h : c < acc.size then acc[c].natLit? else none) = d.natLitAt? c) :
    ∃ v : M.Val declSort,
      evalDagPureOp? d M op declSort children vals = some ⟨declSort, v⟩ := by
  cases op with
  | boolTrue | boolFalse | not | and | or | xor | implies | eq | distinct | ite
  | intNegOp | intAbs | intPow2 | intLog2 | intDivByZero | modByZero | intIsPow2
  | intAdd | intMul | intSub | intDiv | intMod | intDivTotal | intModTotal
  | intLe | intLt | intGe | intGt | toReal | toInt | isInt
  | realNegOp | realAbs | realDivByZero | realAdd | realMul | realSub | realDiv
  | realDivTotal | realLe | realLt | realGe | realGt =>
    exact evalDagPureOp?_coreArith_sound M htype hsort (by simp)
  | bvextract | bvZeroExtend | bvSignExtend | bvRepeat | bvRotateLeft | bvRotateRight | intToBv =>
    exact evalDagPureOp?_bvIdx_sound M htype hsort hnat (by simp)
  | bvnot | bvneg | bvnego | ubvToInt | sbvToInt | bvSize | bvand | bvor | bvxor | bvadd | bvmul
  | bvnand | bvnor | bvxnor | bvsub | bvudiv | bvurem | bvsdiv | bvsrem | bvsmod
  | bvshl | bvlshr | bvashr | bvcomp | bvconcat | bvult | bvule | bvugt | bvuge
  | bvslt | bvsle | bvsgt | bvsge | bvuaddo | bvsaddo | bvumulo | bvsmulo | bvusubo
  | bvssubo | bvsdivo =>
    exact evalDagPureOp?_bvCore_sound M htype hsort (by simp)
  | arraySelect | arrayStore | arrayConst | purify | arrayDeqDiff
  | seqEmpty | seqUnit | seqConcat | seqLen =>
    exact evalDagPureOp?_arrSeq_sound M htype hsort (by simp)
  | forallOp | existsOp => dsimp only [isBinderNodeOp] at hnb; cases hnb
  | _ => dsimp only [checkOpTypingB] at htype; cases htype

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
  by_cases hs : r.sortId.toNat < locSorts.size
  · simp only [hs, ↓reduceDIte, bind, Option.bind] at hrec
    have hds : locSorts[r.sortId.toNat] = d.nodeSort i := hlocS hs
    cases hop : NodeOp.ofUInt16? r.op with
    | none => simp [hop] at hrec
    | some op =>
      simp only [hop, har] at hrec
      by_cases hbad : op != .symRef || r.a1 != 0
      · simp [hbad] at hrec
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrec
        by_cases hsymL : r.a0.toNat < locSyms.size
        · simp only [hsymL, ↓reduceDIte] at hrec
          by_cases hok : locSyms[r.a0.toNat].2.args.isEmpty &&
              (locSyms[r.a0.toNat].2.ret == locSorts[r.sortId.toNat])
          · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hok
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
            · have hnotV : (sym.kind == .varSym) = false := by rw [hfun]; rfl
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
              simp only [hr, hop, har, hbad, Bool.false_eq_true, ↓reduceIte, hsymN, ↓reduceDIte,
                hsymRec, harZero, bne_self_eq_false, hnotV, hisF, bind, Option.bind, hca]
              exact congrArg some (dynVal_eq_cast hret' _)
            · have hisV : (sym.kind == .varSym) = true := by rw [hvar]; rfl
              refine ⟨(env r.a0.toNat (d.nodeSort i)).getD (M.defaultVal (d.nodeSort i)), ?_⟩
              unfold evalDagStep?
              simp only [hr, hop, har, hbad, Bool.false_eq_true, ↓reduceIte, hsymN, ↓reduceDIte,
                hsymRec, harZero, bne_self_eq_false, hisV, bind, Option.bind]
          · simp [hok] at hrec
        · simp [hsymL] at hrec
  · simp [hs] at hrec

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
  by_cases hs : r.sortId.toNat < locSorts.size
  · simp only [hs, ↓reduceDIte, bind, Option.bind] at hrec
    have hds : locSorts[r.sortId.toNat] = d.nodeSort i := hlocS hs
    cases hop : NodeOp.ofUInt16? r.op with
    | none => simp [hop] at hrec
    | some op =>
      simp only [hop, har] at hrec
      by_cases hbad : op != .symApp || r.a1.toNat < 2 ||
          r.a0.toNat + r.a1.toNat > (d.poolForNode i).size
      · simp [hbad] at hrec
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrec
        by_cases hOff : r.a0.toNat < (d.poolForNode i).size
        · simp only [hOff, ↓reduceDIte] at hrec
          by_cases hsymL : (d.poolForNode i)[r.a0.toNat].toNat < locSyms.size
          · simp only [hsymL, ↓reduceDIte] at hrec
            split at hrec
            · simp at hrec
            · rename_i hchk
              have hretLoc : locSyms[(d.poolForNode i)[r.a0.toNat].toNat].2.ret =
                  locSorts[r.sortId.toNat] := by
                by_cases he : locSyms[(d.poolForNode i)[r.a0.toNat].toNat].2.ret ==
                    locSorts[r.sortId.toNat]
                · exact beq_iff_eq.mp he
                · exfalso
                  have hne : (locSyms[(d.poolForNode i)[r.a0.toNat].toNat].2.ret !=
                      locSorts[r.sortId.toNat]) = true := by simp [bne, he]
                  exact hchk (by simp [hne])
              cases hpc : extractPoolChildren? (d.poolForNode i) pref.size
                  (r.a0.toNat + 1) (r.a1.toNat - 1) with
              | none => simp [hpc] at hrec
              | some argIds =>
                simp only [hpc] at hrec
                by_cases hm : symAppArgsMatchB pref argIds
                    locSyms[(d.poolForNode i)[r.a0.toNat].toNat].2.args
                · have hsymN : (d.poolForNode i)[r.a0.toNat].toNat < d.nSyms := by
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
                    rw [hih c hc env]
                    simp only [hcp, ↓reduceDIte]
                    exact (hprefSort c hcp).symm
                  rcases castDynArgs?_of_sorts hvalsSort with ⟨argsVal, hca⟩
                  have hret' : (d.sig.funs.get ⟨(d.poolForNode i)[r.a0.toNat].toNat, hFin⟩).ret =
                      d.nodeSort i := by
                    rw [hfEq, hretLoc, hds]
                  refine ⟨hret' ▸ M.symApply ⟨_, hFin⟩ argsVal, ?_⟩
                  unfold evalDagStep?
                  simp only [hr, hop, har, hbad, Bool.false_eq_true, ↓reduceIte, hOff, ↓reduceDIte,
                    hsymN, hbArgs, bind, Option.bind, hca]
                  exact congrArg some (dynVal_eq_cast hret' _)
                · simp [hm] at hrec
          · simp [hsymL] at hrec
        · simp [hOff] at hrec
  · simp [hs] at hrec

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
  unfold validateNodeRec? at hrec
  by_cases hs : r.sortId.toNat < locSorts.size
  · simp only [hs, ↓reduceDIte, bind, Option.bind] at hrec
    have hds : locSorts[r.sortId.toNat] = d.nodeSort i := hlocS hs
    cases hop : NodeOp.ofUInt16? r.op with
    | none => simp [hop] at hrec
    | some op =>
      simp only [hop, har] at hrec
      by_cases hlim : r.a0.toNat + r.a1.toNat > (d.litsForNode i).size
      · simp [hlim] at hrec
      · simp only [hlim, ↓reduceIte] at hrec
        cases hl : extractLitLimbs? (d.litsForNode i) r.a0.toNat r.a1.toNat with
        | none => simp [hl] at hrec
        | some limbs =>
          simp only [hl] at hrec
          cases op with
          | intPos =>
            by_cases hok : locSorts[r.sortId.toNat] == .int && nonZeroTopLimbB limbs
            · simp only [Bool.and_eq_true, beq_iff_eq] at hok
              have hdsI : SmtSort.int = d.nodeSort i := by rw [← hds, hok.1]
              refine ⟨hdsI ▸ (limbsToNat limbs : Int), ?_⟩
              unfold evalDagStep?
              simp only [hr, hop, har, hl, bind, Option.bind]
              exact congrArg some (dynVal_eq_cast hdsI _)
            · simp [hok] at hrec
          | intNeg =>
            by_cases hok : locSorts[r.sortId.toNat] == .int && !limbs.isEmpty &&
                nonZeroTopLimbB limbs
            · simp only [Bool.and_eq_true, beq_iff_eq] at hok
              have hdsI : SmtSort.int = d.nodeSort i := by rw [← hds, hok.1.1]
              refine ⟨hdsI ▸ (-(limbsToNat limbs : Int)), ?_⟩
              unfold evalDagStep?
              simp only [hr, hop, har, hl, bind, Option.bind]
              exact congrArg some (dynVal_eq_cast hdsI _)
            · simp [hok] at hrec
          | realLit =>
            by_cases hok : locSorts[r.sortId.toNat] == .real && (limbsToRat? limbs).isSome
            · simp only [Bool.and_eq_true, beq_iff_eq] at hok
              have hdsR : SmtSort.real = d.nodeSort i := by rw [← hds, hok.1]
              rcases eq_some_of_isSome hok.2 with ⟨q, hq⟩
              letI : RealField M.R := M.realField
              refine ⟨hdsR ▸ RealField.ofRat (R := M.R) q, ?_⟩
              unfold evalDagStep?
              simp only [hr, hop, har, hl, hq, bind, Option.bind]
              exact congrArg some (dynVal_eq_cast hdsR _)
            · simp [hok] at hrec
          | bvLit =>
            cases hbv : locSorts[r.sortId.toNat] with
            | bv w =>
              have hdsB : SmtSort.bv w = d.nodeSort i := by rw [← hds, hbv]
              refine ⟨hdsB ▸ BitVec.ofNat w (limbsToNat limbs), ?_⟩
              unfold evalDagStep?
              simp only [hr, hop, har, hl, ← hdsB, bind, Option.bind]
              exact congrArg some (dynVal_eq_cast hdsB _)
            | _ => simp [hbv] at hrec
          | strLit =>
            by_cases hok : locSorts[r.sortId.toNat] == .seq .char &&
                (limbsToSmtString? limbs).isSome
            · simp only [Bool.and_eq_true, beq_iff_eq] at hok
              have hdsS : SmtSort.seq .char = d.nodeSort i := by rw [← hds, hok.1]
              rcases eq_some_of_isSome hok.2 with ⟨cs, hcs⟩
              refine ⟨hdsS ▸ cs, ?_⟩
              unfold evalDagStep?
              simp only [hr, hop, har, hl, hcs, bind, Option.bind]
              exact congrArg some (dynVal_eq_cast hdsS _)
            · simp [hok] at hrec
          | _ => simp at hrec
  · simp [hs] at hrec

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
  unfold validateNodeRec? at hrec
  by_cases hs : r.sortId.toNat < locSorts.size
  · simp only [hs, ↓reduceDIte, bind, Option.bind] at hrec
    have hds : locSorts[r.sortId.toNat] = d.nodeSort i := hlocS hs
    cases hop : NodeOp.ofUInt16? r.op with
    | none => simp [hop] at hrec
    | some op =>
      simp only [hop, har] at hrec
      have hpcOk : ∃ children,
          extractPoolChildren? (d.poolForNode i) pref.size r.a0.toNat r.a1.toNat =
            some children ∧
          checkOpTypingB pref op children locSorts[r.sortId.toNat] = true := by
        by_cases hbi : isBinderNodeOp op
        · simp only [hbi, ↓reduceIte] at hrec
          split at hrec
          · simp at hrec
          · cases hpc : extractPoolChildren? (d.poolForNode i) pref.size r.a0.toNat r.a1.toNat with
            | none => simp [hpc] at hrec
            | some cs =>
              simp only [hpc] at hrec
              split at hrec
              · rename_i hty; exact ⟨cs, rfl, hty⟩
              · simp at hrec
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hrec
          split at hrec
          · simp at hrec
          · cases hpc : extractPoolChildren? (d.poolForNode i) pref.size r.a0.toNat r.a1.toNat with
            | none => simp [hpc] at hrec
            | some cs =>
              simp only [hpc] at hrec
              split at hrec
              · rename_i hty; exact ⟨cs, rfl, hty⟩
              · simp at hrec
      rcases hpcOk with ⟨children, hpc, hty⟩
      rw [hds] at hty
      have hpcI : extractPoolChildren? (d.poolForNode i) i r.a0.toNat r.a1.toNat =
          some children := by simpa [hpsz] using hpc
      rcases extractBoundedPoolChildren?_of_extractPoolChildren?
        (d.poolForNode i) i r.a0.toNat r.a1.toNat children hpcI with
        ⟨bChildren, hbChildren, hbMap⟩
      by_cases hfa : op == .forallOp
      · have hopEq : op = .forallOp := by
          cases op <;> first | rfl | exact (Bool.false_ne_true hfa).elim
        subst hopEq
        unfold checkOpTypingB at hty; dsimp only at hty
        by_cases hlen : children.length < 2
        · simp [hlen] at hty
        · simp only [hlen, ↓reduceIte] at hty
          cases hsp : splitInitLast? children with
          | none => simp [hsp] at hty
          | some pair =>
            rcases pair with ⟨varNodes, bodyNode⟩
            simp only [hsp, Bool.and_eq_true, beq_iff_eq] at hty
            rcases hty with ⟨⟨⟨_, hallV⟩, _⟩, hdsB⟩
            rw [← hbMap] at hsp
            rcases splitBoundedInitLast?_of_splitInitLast? bChildren varNodes bodyNode
              hsp with ⟨bVars, bBody, hbSp, hbVMap, _⟩
            refine ⟨?_, ?_, ?_⟩
            · intro dv hdv
              unfold evalDagStep? at hdv
              simp only [hr, hop, har, hbChildren, hbSp, bind, Option.bind] at hdv
              cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
              | none => rw [hrv] at hdv; cases hdv
              | some vars => rw [hrv] at hdv; cases hdv; exact hdsB.symm
            · intro op' hop' hnb'
              have hEq : op' = .forallOp := by
                unfold DagView.nodeOp? at hop'
                simp only [hr, hop, bind, Option.bind, Option.some.injEq] at hop'
                exact hop'.symm
              subst hEq; simp [isBinderNodeOp] at hnb'
            · intro hsb
              rcases d.resolveBinderVars?_of_strictBinders hvt hsb hppfx hallV with
                ⟨vars, hvars⟩
              have hvars' : d.resolveBinderVars? (bVars.map Subtype.val) = some vars := by
                rwa [hbVMap]
              refine ⟨hdsB.symm ▸ evalForallVars vars
                (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env, ?_⟩
              unfold evalDagStep?
              simp only [hr, hop, har, hbChildren, hbSp, bind, Option.bind]
              rw [hvars']
              exact congrArg some (dynVal_eq_cast hdsB.symm _)
      · by_cases hex : op == .existsOp
        · have hopEq : op = .existsOp := by
            cases op <;> first | rfl | exact (Bool.false_ne_true hex).elim
          subst hopEq
          unfold checkOpTypingB at hty; dsimp only at hty
          by_cases hlen : children.length < 2
          · simp [hlen] at hty
          · simp only [hlen, ↓reduceIte] at hty
            cases hsp : splitInitLast? children with
            | none => simp [hsp] at hty
            | some pair =>
              rcases pair with ⟨varNodes, bodyNode⟩
              simp only [hsp, Bool.and_eq_true, beq_iff_eq] at hty
              rcases hty with ⟨⟨⟨_, hallV⟩, _⟩, hdsB⟩
              rw [← hbMap] at hsp
              rcases splitBoundedInitLast?_of_splitInitLast? bChildren varNodes bodyNode
                hsp with ⟨bVars, bBody, hbSp, hbVMap, _⟩
              refine ⟨?_, ?_, ?_⟩
              · intro dv hdv
                unfold evalDagStep? at hdv
                simp only [hr, hop, har, hbChildren, hfa, Bool.false_eq_true, ↓reduceIte,
                  hbSp, bind, Option.bind] at hdv
                cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
                | none => rw [hrv] at hdv; cases hdv
                | some vars => rw [hrv] at hdv; cases hdv; exact hdsB.symm
              · intro op' hop' hnb'
                have hEq : op' = .existsOp := by
                  unfold DagView.nodeOp? at hop'
                  simp only [hr, hop, bind, Option.bind, Option.some.injEq] at hop'
                  exact hop'.symm
                subst hEq; simp [isBinderNodeOp] at hnb'
              · intro hsb
                rcases d.resolveBinderVars?_of_strictBinders hvt hsb hppfx hallV with
                  ⟨vars, hvars⟩
                have hvars' : d.resolveBinderVars? (bVars.map Subtype.val) = some vars := by
                  rwa [hbVMap]
                refine ⟨hdsB.symm ▸ evalExistsVars vars
                  (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env, ?_⟩
                unfold evalDagStep?
                simp only [hr, hop, har, hbChildren, hfa, Bool.false_eq_true, ↓reduceIte,
                  hbSp, bind, Option.bind]
                rw [hvars']
                exact congrArg some (dynVal_eq_cast hdsB.symm _)
        · have hnb : isBinderNodeOp op = false := by
            cases op with
            | forallOp => exact (hfa rfl).elim
            | existsOp => exact (hex rfl).elim
            | lambdaOp => dsimp only [checkOpTypingB] at hty; cases hty
            | _ => rfl
          have hms : (bChildren.map fun ⟨c, hc⟩ => ih c hc env).map Sigma.fst =
              (bChildren.map Subtype.val).map
                (fun c => if h : c < pref.size then pref[c].sort else .bool) := by
            rw [List.map_map, List.map_map]
            apply List.map_congr_left
            rintro ⟨c, hc⟩ _
            have hcp : c < pref.size := by omega
            dsimp only [Function.comp]
            rw [hih c hc env]
            simp only [hcp, ↓reduceDIte]
            exact (hprefSort c hcp).symm
          have hnat : ∀ c ∈ bChildren.map Subtype.val,
              (if h : c < pref.size then pref[c].natLit? else none) = d.natLitAt? c := by
            intro c hc
            rcases List.mem_map.mp hc with ⟨⟨c', hc'⟩, _, rfl⟩
            have hcp : c' < pref.size := by omega
            simp [hcp, hprefNat c' hcp]
          rw [← hbMap] at hty
          rcases evalDagPureOp?_sound M hnb hty hms hnat with ⟨v, hv⟩
          have hstep : evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
            unfold evalDagStep?
            simp only [hr, hop, har, hbChildren, hfa, hex, Bool.false_eq_true, ↓reduceIte,
              bind, Option.bind]
            exact hv
          exact ⟨fun dv hdv => by
            have := Option.some.inj (hstep.symm.trans hdv); rw [← this],
            fun _ _ _ => ⟨v, hstep⟩, fun _ => ⟨v, hstep⟩⟩
  · simp [hs] at hrec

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
    unfold validateNodeRec? at hrec
    by_cases hs : r.sortId.toNat < locSorts.size
    · simp only [hs, ↓reduceDIte, bind, Option.bind] at hrec
      cases hop : NodeOp.ofUInt16? r.op with
      | none => simp [hop] at hrec
      | some op =>
        simp only [hop, har] at hrec
        by_cases hbad : isNonOpNodeTag op || isBinderNodeOp op || r.a0 != 0 || r.a1 != 0
        · simp [hbad] at hrec
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrec
          by_cases hty : checkOpTypingB pref op [] locSorts[r.sortId.toNat]
          · have hnb : isBinderNodeOp op = false := by
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hbad; exact hbad.1.1.2
            rw [hlocS hs] at hty
            rcases evalDagPureOp?_sound M (vals := []) hnb hty rfl (fun _ hc => nomatch hc) with
              ⟨v, hv⟩
            have hstep : evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
              unfold evalDagStep?; simp only [hr, hop, har, bind, Option.bind]; exact hv
            exact mkAll hstep
          · simp [hty] at hrec
    · simp [hs] at hrec
  | inline1 =>
    unfold validateNodeRec? at hrec
    by_cases hs : r.sortId.toNat < locSorts.size
    · simp only [hs, ↓reduceDIte, bind, Option.bind] at hrec
      cases hop : NodeOp.ofUInt16? r.op with
      | none => simp [hop] at hrec
      | some op =>
        simp only [hop, har] at hrec
        by_cases hbad : isNonOpNodeTag op || isBinderNodeOp op ||
            r.a0.toNat ≥ pref.size || r.a1 != 0
        · simp [hbad] at hrec
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrec
          by_cases hty : checkOpTypingB pref op [r.a0.toNat] locSorts[r.sortId.toNat]
          · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hbad
            have hc0P : r.a0.toNat < pref.size := Nat.lt_of_not_ge hbad.1.2
            have hc0 : r.a0.toNat < i := by omega
            rw [hlocS hs] at hty
            have hms : [ih r.a0.toNat hc0 env].map Sigma.fst =
                [r.a0.toNat].map (fun c => if h : c < pref.size then pref[c].sort else .bool) := by
              simp [hc0P, hih r.a0.toNat hc0 env, hprefSort r.a0.toNat hc0P]
            have hnat : ∀ c ∈ [r.a0.toNat],
                (if h : c < pref.size then pref[c].natLit? else none) = d.natLitAt? c := by
              intro c hc; simp only [List.mem_singleton] at hc; subst hc
              simp [hc0P, hprefNat r.a0.toNat hc0P]
            rcases evalDagPureOp?_sound M hbad.1.1.2 hty hms hnat with ⟨v, hv⟩
            have hstep : evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
              unfold evalDagStep?
              simp only [hr, hop, har, hc0, ↓reduceDIte, bind, Option.bind, hv]
            exact mkAll hstep
          · simp [hty] at hrec
    · simp [hs] at hrec
  | inline2 =>
    unfold validateNodeRec? at hrec
    by_cases hs : r.sortId.toNat < locSorts.size
    · simp only [hs, ↓reduceDIte, bind, Option.bind] at hrec
      cases hop : NodeOp.ofUInt16? r.op with
      | none => simp [hop] at hrec
      | some op =>
        simp only [hop, har] at hrec
        by_cases hbad : isNonOpNodeTag op || isBinderNodeOp op ||
            r.a0.toNat ≥ pref.size || r.a1.toNat ≥ pref.size
        · simp [hbad] at hrec
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrec
          by_cases hty : checkOpTypingB pref op [r.a0.toNat, r.a1.toNat] locSorts[r.sortId.toNat]
          · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hbad
            have hc0P : r.a0.toNat < pref.size := Nat.lt_of_not_ge hbad.1.2
            have hc1P : r.a1.toNat < pref.size := Nat.lt_of_not_ge hbad.2
            have hc0 : r.a0.toNat < i := by omega
            have hc1 : r.a1.toNat < i := by omega
            rw [hlocS hs] at hty
            have hms : [ih r.a0.toNat hc0 env, ih r.a1.toNat hc1 env].map Sigma.fst =
                [r.a0.toNat, r.a1.toNat].map
                  (fun c => if h : c < pref.size then pref[c].sort else .bool) := by
              simp [hc0P, hc1P, hih r.a0.toNat hc0 env, hih r.a1.toNat hc1 env,
                hprefSort r.a0.toNat hc0P, hprefSort r.a1.toNat hc1P]
            have hnat : ∀ c ∈ [r.a0.toNat, r.a1.toNat],
                (if h : c < pref.size then pref[c].natLit? else none) = d.natLitAt? c := by
              intro c hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl
              · simp [hc0P, hprefNat r.a0.toNat hc0P]
              · simp [hc1P, hprefNat r.a1.toNat hc1P]
            rcases evalDagPureOp?_sound M hbad.1.1.2 hty hms hnat with ⟨v, hv⟩
            have hstep : evalDagStep? d M i ih env = some ⟨d.nodeSort i, v⟩ := by
              unfold evalDagStep?
              simp only [hr, hop, har, hc0, hc1, ↓reduceDIte, bind, Option.bind, hv]
            exact mkAll hstep
          · simp [hty] at hrec
    · simp [hs] at hrec

/-- **Headline Typing Soundness Theorem (`PROB ‖ CERT`)**:
Under `DagWf d.prob d.cert` alone, every node `i < d.nNodes` across `PROB.NODE ‖ CERT.NODEX`
evaluates to a `DynVal` whose sort tag equals `d.nodeSort i`. -/
theorem DagView.dagWf_evalDagNode_sort {d : DagView} (hwf : d.Wf) (M : Model d.sig) :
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
theorem DagView.dagWf_evalDagNode_typed {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨d.nodeSort i, d.evalDagVal M i env⟩ :=
  d.evalDagNode_eq_sigma_evalDagVal M i env (d.dagWf_evalDagNode_sort hwf M hi env)

/-- One-step zero-fallback soundness for all non-binder nodes under `d.Wf` alone. -/
theorem DagView.dagWf_evalDagStep?_some_nonBinder {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {op : NodeOp} (hop : d.nodeOp? i = some op)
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
theorem DagView.fullWf_evalDagStep?_some {d : DagView} (hfwf : d.FullWf) (M : Model d.sig)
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
  rcases hbind with rfl | rfl <;>
  · unfold validateNodeRec? at hrec
    split at hrec
    · dsimp only [isNonOpNodeTag, isBinderNodeOp] at hrec
      simp only [hop, har, ↓reduceIte, bind, Option.bind] at hrec
      split at hrec
      · simp at hrec
      · cases hpc : extractPoolChildren? (d.poolForNode i) pref.size r.a0.toNat r.a1.toNat with
        | none => simp [hpc] at hrec
        | some cs =>
          simp only [hpc] at hrec
          split at hrec
          · rename_i hty
            have hpcI : extractPoolChildren? (d.poolForNode i) i r.a0.toNat r.a1.toNat =
                some cs := by simpa [hpsz] using hpc
            rcases extractBoundedPoolChildren?_of_extractPoolChildren?
              (d.poolForNode i) i r.a0.toNat r.a1.toNat cs hpcI with ⟨bcs', hbcs', hmap'⟩
            have hbEq : bChildren = bcs' := Option.some.inj (hb.symm.trans hbcs')
            rcases hbEq with rfl
            unfold checkOpTypingB at hty; dsimp only at hty
            split at hty
            · simp at hty
            · cases hsp' : splitInitLast? cs with
              | none => simp [hsp'] at hty
              | some p' =>
                rcases p' with ⟨vs', body'⟩
                simp only [hsp', Bool.and_eq_true, beq_iff_eq] at hty
                rw [← hmap'] at hsp'
                rcases splitBoundedInitLast?_of_splitInitLast? bChildren vs' body' hsp' with
                  ⟨_, bBody', hbSp', _, hbodyEq⟩
                have hBB : bBody' = bBody :=
                  congrArg Prod.snd (Option.some.inj (hbSp'.symm.trans hsp))
                subst hBB
                have hbLt : body' < pref.size := by omega
                have hpb : pref[body'].sort = .bool := by simpa [hbLt] using hty.1.2
                have hgetB := hppfx.2 body' hbLt
                rcases d.allNodes_node_spec hvt (by omega : body' < d.nNodes) with
                  ⟨_, infoB, _, hgetAllB, hsortB, _, _⟩
                have hInfoEq : pref[body'] = infoB := Option.some.inj (hgetB.symm.trans hgetAllB)
                rw [hbodyEq, ← hsortB, ← hInfoEq, hpb]
          · simp at hrec
    · simp at hrec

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
  simp only [hr, bind, Option.bind] at hstep ⊢
  cases hop : NodeOp.ofUInt16? r.op with
  | none => simp [hop] at hstep
  | some op =>
    simp only [hop] at hstep ⊢
    cases har : r.ar with
    | symRef => simpa [har] using hstep
    | literal => simpa [har] using hstep
    | inline0 => simpa [har] using hstep
    | symApp =>
      simp only [har] at hstep ⊢
      by_cases hbad : op != .symApp || r.a1.toNat < 2 ||
          r.a0.toNat + r.a1.toNat > (d.poolForNode i).size
      · simp [hbad] at hstep
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        by_cases hOff : r.a0.toNat < (d.poolForNode i).size
        · simp only [hOff, ↓reduceDIte] at hstep ⊢
          by_cases hSym : (d.poolForNode i)[r.a0.toNat].toNat < d.nSyms
          · simp only [hSym, ↓reduceDIte] at hstep ⊢
            cases hb : extractBoundedPoolChildren? (d.poolForNode i) i
                (r.a0.toNat + 1) (r.a1.toNat - 1) with
            | none => simp [hb] at hstep
            | some bArgs =>
              simp only [hb] at hstep ⊢
              have hel : evalBoundedList? (fun y _ => d.evalDagNode? M y env) bArgs =
                  some (bArgs.map fun ⟨c, _⟩ => d.evalDagNode M c env) :=
                evalBoundedList?_of_some (g := fun y _ => d.evalDagNode M y env)
                  bArgs (fun x _ => hihEq x.1 x.2 env)
              rw [hel]
              exact hstep
          · simp [hSym] at hstep
        · simp [hOff] at hstep
    | inline1 =>
      simp only [har] at hstep ⊢
      by_cases hc0 : r.a0.toNat < i
      · simp only [hc0, ↓reduceDIte] at hstep ⊢
        simpa [hihEq r.a0.toNat hc0 env] using hstep
      · simp [hc0] at hstep
    | inline2 =>
      simp only [har] at hstep ⊢
      by_cases hc0 : r.a0.toNat < i
      · by_cases hc1 : r.a1.toNat < i
        · simp only [hc0, hc1, ↓reduceDIte] at hstep ⊢
          simpa [hihEq r.a0.toNat hc0 env, hihEq r.a1.toNat hc1 env] using hstep
        · simp [hc0, hc1] at hstep
      · simp [hc0] at hstep
    | pooled =>
      simp only [har] at hstep ⊢
      cases hb : extractBoundedPoolChildren? (d.poolForNode i) i r.a0.toNat r.a1.toNat with
      | none => simp [hb] at hstep
      | some bChildren =>
        simp only [hb] at hstep ⊢
        by_cases hfa : op == .forallOp
        · simp only [hfa, ↓reduceIte] at hstep ⊢
          cases hsp : splitBoundedInitLast? bChildren with
          | none => simp [hsp] at hstep
          | some pair =>
            rcases pair with ⟨bVars, bBody⟩
            simp only [hsp] at hstep
            dsimp only at hstep ⊢
            cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
            | none => rw [hrv] at hstep; cases hstep
            | some vars =>
              rw [hrv] at hstep
              dsimp only at hstep ⊢
              have hopEq : op = .forallOp := by
                cases op <;> first | rfl | exact (Bool.false_ne_true hfa).elim
              have hbodySort := binder_body_sort_bool hvt hi hop (Or.inl hopEq) har hpsz hppfx
                hrec hb hsp
              have hall : ∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩ := by
                intro env'; rcases hih bBody.1 bBody.2 env' with ⟨v, hv⟩
                exact ⟨(hbodySort ▸ v : Value M.R M.U M.D .bool),
                  by rw [hv, dynVal_eq_cast hbodySort v]⟩
              have hite : (@ite Bool
                  (∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩)
                  (Classical.propDecidable _) true false) = true := by simp [hall]
              simp only [hite, ↓reduceIte]
              rw [← hstep]
              congr 1; congr 1
              apply congrArg (fun k => evalForallVars vars k env)
              funext env'; rw [hihEq bBody.1 bBody.2 env']
        · simp only [hfa, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          by_cases hex : op == .existsOp
          · simp only [hex, ↓reduceIte] at hstep ⊢
            cases hsp : splitBoundedInitLast? bChildren with
            | none => simp [hsp] at hstep
            | some pair =>
              rcases pair with ⟨bVars, bBody⟩
              simp only [hsp] at hstep
              dsimp only at hstep ⊢
              cases hrv : d.resolveBinderVars? (bVars.map Subtype.val) with
              | none => rw [hrv] at hstep; cases hstep
              | some vars =>
                rw [hrv] at hstep
                dsimp only at hstep ⊢
                have hopEq : op = .existsOp := by
                  cases op <;> first | rfl | exact (Bool.false_ne_true hex).elim
                have hbodySort := binder_body_sort_bool hvt hi hop (Or.inr hopEq) har hpsz hppfx
                  hrec hb hsp
                have hall : ∀ env', ∃ P : Prop,
                    d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩ := by
                  intro env'; rcases hih bBody.1 bBody.2 env' with ⟨v, hv⟩
                  exact ⟨(hbodySort ▸ v : Value M.R M.U M.D .bool),
                    by rw [hv, dynVal_eq_cast hbodySort v]⟩
                have hite : (@ite Bool
                    (∀ env', ∃ P : Prop, d.evalDagNode? M bBody.1 env' = some ⟨.bool, P⟩)
                    (Classical.propDecidable _) true false) = true := by simp [hall]
                simp only [hite, ↓reduceIte]
                rw [← hstep]
                congr 1; congr 1
                apply congrArg (fun k => evalExistsVars vars k env)
                funext env'; rw [hihEq bBody.1 bBody.2 env']
          · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            have hel : evalBoundedList? (fun y _ => d.evalDagNode? M y env) bChildren =
                some (bChildren.map fun ⟨c, _⟩ => d.evalDagNode M c env) :=
              evalBoundedList?_of_some (g := fun y _ => d.evalDagNode M y env)
                bChildren (fun x _ => hihEq x.1 x.2 env)
            rw [hel]
            exact hstep

/-- **Full Zero-Fallback Typing Soundness (`d.FullWf`)**:
Under `d.Wf ∧ d.StrictBinders`, every node `i < d.nNodes` (including `forallOp`/`existsOp`)
evaluates cleanly in `evalDagNode?` with zero fallbacks at its exact declared sort. -/
theorem DagView.fullWf_evalDagNode?_sound {d : DagView} (hfwf : d.FullWf) (M : Model d.sig) :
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
theorem DagView.qf_dagWf_evalDagNode?_sound {d : DagView} (hwf : d.Wf) (hqf : d.QuantifierFree)
    (M : Model d.sig) :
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
      exact ⟨op, by simp [nodeOp?, hr, hop]⟩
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
theorem DagView.dagWf_sound_bundle {d : DagView} (hwf : d.Wf) :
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
theorem DagView.evalDagNode_bool_eq_holds {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) (hb : d.nodeSort i = .bool) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.bool, d.holdsNode M i env⟩ := by
  have hs : (d.evalDagNode M i env).1 = .bool := by
    rw [d.dagWf_evalDagNode_sort hwf M hi env, hb]
  cases h : d.evalDagNode M i env with
  | mk σ v =>
    rw [h] at hs
    dsimp only at hs
    subst hs
    simp [holdsNode, dynHolds, h]

theorem DagView.evalDagNode_boolTrue {d : DagView} (M : Model d.sig) {i : Nat} {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.boolTrue.toUInt16)
    (har : r.ar = .inline0) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.bool, True⟩ ∧ d.holdsNode M i env := by
  have hev : d.evalDagNode M i env = ⟨.bool, True⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, bind, Option.bind]
    rfl
  exact ⟨hev, by simp [holdsNode, hev, dynHolds]⟩

theorem DagView.evalDagNode_boolFalse {d : DagView} (M : Model d.sig) {i : Nat} {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.boolFalse.toUInt16)
    (har : r.ar = .inline0) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.bool, False⟩ ∧ ¬ d.holdsNode M i env := by
  have hev : d.evalDagNode M i env = ⟨.bool, False⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, bind, Option.bind]
    rfl
  exact ⟨hev, by simp [holdsNode, hev, dynHolds]⟩

/-- Semantic equation for unary `not` (`inline1`). -/
theorem DagView.evalDagNode_not {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.not.toUInt16)
    (har : r.ar = .inline1) (hc0 : r.a0.toNat < i) (hb0 : d.nodeSort r.a0.toNat = .bool)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.bool, ¬ d.holdsNode M r.a0.toNat env⟩ ∧
    (d.holdsNode M i env ↔ ¬ d.holdsNode M r.a0.toNat env) := by
  have hv0 := d.evalDagNode_bool_eq_holds hwf M (Nat.lt_trans hc0 hi) hb0 env
  have hev : d.evalDagNode M i env = ⟨.bool, ¬ d.holdsNode M r.a0.toNat env⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hc0, ↓reduceDIte, hv0, bind, Option.bind]
    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynList?, bind, Option.bind]
    rw [castDynVal?_self]
    rfl
  exact ⟨hev, by simp [holdsNode, hev, dynHolds]⟩

/-- Semantic equation for binary `implies` (`inline2`). -/
theorem DagView.evalDagNode_implies {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.implies.toUInt16)
    (har : r.ar = .inline2) (hc0 : r.a0.toNat < i) (hc1 : r.a1.toNat < i)
    (hb0 : d.nodeSort r.a0.toNat = .bool) (hb1 : d.nodeSort r.a1.toNat = .bool)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env =
      ⟨.bool, d.holdsNode M r.a0.toNat env → d.holdsNode M r.a1.toNat env⟩ ∧
    (d.holdsNode M i env ↔ (d.holdsNode M r.a0.toNat env → d.holdsNode M r.a1.toNat env)) := by
  have hv0 := d.evalDagNode_bool_eq_holds hwf M (Nat.lt_trans hc0 hi) hb0 env
  have hv1 := d.evalDagNode_bool_eq_holds hwf M (Nat.lt_trans hc1 hi) hb1 env
  have hev : d.evalDagNode M i env =
      ⟨.bool, d.holdsNode M r.a0.toNat env → d.holdsNode M r.a1.toNat env⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hc0, hc1, ↓reduceDIte, hv0, hv1,
      bind, Option.bind]
    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynList?, bind, Option.bind]
    rw [castDynVal?_self, castDynVal?_self]
    rfl
  exact ⟨hev, by simp [holdsNode, hev, dynHolds]⟩

/-- Direct soundness helper for `Wire.isImpliesNodeB` (used by `POP` scope discharge in PR 0.7):
under `d.Wf`, `isImpliesNodeB d.prob d.cert concl lhs rhs = true` implies `concl` is in bounds and
holds iff `lhs → rhs`. -/
theorem DagView.evalDagNode_isImpliesNodeB {d : DagView} (hwf : d.Wf) (M : Model d.sig)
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
    unfold isImpliesNodeB at himp
    by_cases hp : concl.toNat < d.prob.nodes.size
    · simp only [hp, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at himp
      exact ⟨d.prob.nodes[concl.toNat], by unfold nNodes; omega, d.nodeRec?_prob hp,
        himp.1.1.1, arityCode_eq_of_beq himp.1.1.2, himp.1.2, himp.2⟩
    · have hge : d.prob.nodes.size ≤ concl.toNat := Nat.le_of_not_lt hp
      by_cases hc : concl.toNat - d.prob.nodes.size < d.cert.nodesX.size
      · simp only [hp, hc, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at himp
        have hlt : concl.toNat < d.nNodes := by unfold nNodes; omega
        exact ⟨d.cert.nodesX[concl.toNat - d.prob.nodes.size], hlt, d.nodeRec?_cert hge hlt,
          himp.1.1.1, arityCode_eq_of_beq himp.1.1.2, himp.1.2, himp.2⟩
      · simp [hp, hc] at himp
  rcases hrecInfo with ⟨r, hconclLt, hr, hop, har, ha0, ha1⟩
  rcases d.allNodes_node_local_spec hvt hconclLt with
    ⟨r', _, locSorts, _, pref, hr', _, _, _, hpsz, hppfx, _, _, hrec⟩
  have hrEq : r' = r := Option.some.inj (hr'.symm.trans hr)
  rcases hrEq with rfl
  unfold validateNodeRec? at hrec
  split at hrec
  · simp only [hop, NodeOp.ofUInt16?_toUInt16, har, bind, Option.bind] at hrec
    split at hrec
    · simp at hrec
    · rename_i hnotbad
      dsimp only [isNonOpNodeTag, isBinderNodeOp] at hnotbad
      simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, not_or] at hnotbad
      have hc0P : r'.a0.toNat < pref.size := Nat.lt_of_not_ge hnotbad.1
      have hc1P : r'.a1.toNat < pref.size := Nat.lt_of_not_ge hnotbad.2
      have hc0 : r'.a0.toNat < concl.toNat := by omega
      have hc1 : r'.a1.toNat < concl.toNat := by omega
      split at hrec
      · rename_i hty
        unfold checkOpTypingB at hty
        simp only [List.map_cons, List.map_nil, hc0P, hc1P, ↓reduceDIte,
          Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hty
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
      · simp at hrec
  · simp at hrec

/-- Semantic equation for binary `and` (`inline2`). -/
theorem DagView.evalDagNode_and_inline2 {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.and.toUInt16)
    (har : r.ar = .inline2) (hc0 : r.a0.toNat < i) (hc1 : r.a1.toNat < i)
    (hb0 : d.nodeSort r.a0.toNat = .bool) (hb1 : d.nodeSort r.a1.toNat = .bool)
    (env : VarEnv M.R M.U M.D) :
    d.holdsNode M i env ↔ (d.holdsNode M r.a0.toNat env ∧ d.holdsNode M r.a1.toNat env) := by
  have hv0 := d.evalDagNode_bool_eq_holds hwf M (Nat.lt_trans hc0 hi) hb0 env
  have hv1 := d.evalDagNode_bool_eq_holds hwf M (Nat.lt_trans hc1 hi) hb1 env
  have hev : d.evalDagNode M i env =
      ⟨.bool, d.holdsNode M r.a0.toNat env ∧ d.holdsNode M r.a1.toNat env⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hc0, hc1, ↓reduceDIte, hv0, hv1,
      bind, Option.bind]
    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynList?, bind, Option.bind]
    rw [castDynVal?_self, castDynVal?_self]
    dsimp only [Option.getD, Option.bind]
    unfold foldLeft1; unfold foldLeft1; dsimp only [Ops.Core.smtAnd]
  simp [holdsNode, hev, dynHolds]

/-- Semantic equation for binary `or` (`inline2`). -/
theorem DagView.evalDagNode_or_inline2 {d : DagView} (hwf : d.Wf) (M : Model d.sig)
    {i : Nat} (hi : i < d.nNodes) {r : NodeRec}
    (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.or.toUInt16)
    (har : r.ar = .inline2) (hc0 : r.a0.toNat < i) (hc1 : r.a1.toNat < i)
    (hb0 : d.nodeSort r.a0.toNat = .bool) (hb1 : d.nodeSort r.a1.toNat = .bool)
    (env : VarEnv M.R M.U M.D) :
    d.holdsNode M i env ↔ (d.holdsNode M r.a0.toNat env ∨ d.holdsNode M r.a1.toNat env) := by
  have hv0 := d.evalDagNode_bool_eq_holds hwf M (Nat.lt_trans hc0 hi) hb0 env
  have hv1 := d.evalDagNode_bool_eq_holds hwf M (Nat.lt_trans hc1 hi) hb1 env
  have hev : d.evalDagNode M i env =
      ⟨.bool, d.holdsNode M r.a0.toNat env ∨ d.holdsNode M r.a1.toNat env⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hc0, hc1, ↓reduceDIte, hv0, hv1,
      bind, Option.bind]
    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynList?, bind, Option.bind]
    rw [castDynVal?_self, castDynVal?_self]
    dsimp only [Option.getD, Option.bind]
    unfold foldLeft1; unfold foldLeft1; dsimp only [Ops.Core.smtOr]
  simp [holdsNode, hev, dynHolds]

/-- Semantic equation for binary `eq` (`inline2`) at any common sort `σ`. -/
theorem DagView.evalDagNode_eq_inline2 {d : DagView} (hwf : d.Wf) (M : Model d.sig)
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
  have hev : d.evalDagNode M i env =
      ⟨.bool, (hs0 ▸ d.evalDagVal M r.a0.toNat env) = (hs1 ▸ d.evalDagVal M r.a1.toNat env)⟩ := by
    rw [d.evalDagNode_eq M i env]
    unfold evalDagStep evalDagStep?
    simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hc0, hc1, ↓reduceDIte, h0, h1,
      bind, Option.bind]
    dsimp only [evalDagPureOp?, evalTheoryOp?, toTheoryModel, castDynList?, bind, Option.bind]
    rw [castDynVal?_self, castDynVal?_self]
    rfl
  simp [holdsNode, hev, dynHolds, h0, h1]

/-- Semantic equation for `.intPos` literal nodes. -/
theorem DagView.evalDagNode_intPos {d : DagView} (M : Model d.sig) {i : Nat} {r : NodeRec}
    {limbs : List UInt64} (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.intPos.toUInt16)
    (har : r.ar = .literal)
    (hl : extractLitLimbs? (d.litsForNode i) r.a0.toNat r.a1.toNat = some limbs)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.int, (limbsToNat limbs : Int)⟩ := by
  rw [d.evalDagNode_eq M i env]
  unfold evalDagStep evalDagStep?
  simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hl, bind, Option.bind]
  rfl

/-- Semantic equation for `.intNeg` literal nodes. -/
theorem DagView.evalDagNode_intNeg {d : DagView} (M : Model d.sig) {i : Nat} {r : NodeRec}
    {limbs : List UInt64} (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.intNeg.toUInt16)
    (har : r.ar = .literal)
    (hl : extractLitLimbs? (d.litsForNode i) r.a0.toNat r.a1.toNat = some limbs)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.int, -(limbsToNat limbs : Int)⟩ := by
  rw [d.evalDagNode_eq M i env]
  unfold evalDagStep evalDagStep?
  simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hl, bind, Option.bind]
  rfl

/-- Semantic equation for `.bvLit` literal nodes at width `w`. -/
theorem DagView.evalDagNode_bvLit {d : DagView} (M : Model d.sig) {i w : Nat} {r : NodeRec}
    {limbs : List UInt64} (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.bvLit.toUInt16)
    (har : r.ar = .literal) (hsort : d.nodeSort i = .bv w)
    (hl : extractLitLimbs? (d.litsForNode i) r.a0.toNat r.a1.toNat = some limbs)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env = ⟨.bv w, BitVec.ofNat w (limbsToNat limbs)⟩ := by
  rw [d.evalDagNode_eq M i env]
  unfold evalDagStep evalDagStep?
  simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hl, bind, Option.bind]
  rw [hsort]
  rfl

/-- Semantic equation for `.varSym` `symRef` nodes. -/
theorem DagView.evalDagNode_symRef_var {d : DagView} (M : Model d.sig) {i : Nat} {r : NodeRec}
    {sym : SymRec} (hr : d.nodeRec? i = some r) (hop : r.op = NodeOp.symRef.toUInt16)
    (har : r.ar = .symRef) (ha1 : r.a1 = 0) (hsymLt : r.a0.toNat < d.nSyms)
    (hsym : d.symRec? r.a0.toNat = some sym) (har0 : sym.arity = 0) (hvk : sym.kind = .varSym)
    (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M i env =
      ⟨d.nodeSort i, (env r.a0.toNat (d.nodeSort i)).getD (M.defaultVal (d.nodeSort i))⟩ := by
  rw [d.evalDagNode_eq M i env]
  unfold evalDagStep evalDagStep?
  simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, ha1, hsymLt, hsym, har0, hvk,
    bne_self_eq_false, ↓reduceDIte, bind, Option.bind]
  have h1 : (NodeOp.symRef != NodeOp.symRef) = false := rfl
  have h2 : (SymKind.varSym == SymKind.varSym) = true := rfl
  simp [h1, h2]

end

end LeanQbe.T.Examples.Cpc.Dag
