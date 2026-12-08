/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Rules
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.StateLens
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes

/-!
# Sundance Checker Rules WP Proofs (Part 4b: `sc_check_subst_iter`)

Verifies the zero-recursion iterative substitution checker `sc_check_subst_iter` against
`scCheckSubstIterSpec` using `checkMem_eq_subwork_cells` + `region_carve_array32_frame` and a
continuation-style worklist invariant backed by `RulesBridges.{buildBinderArgsVal,
subst_step_var_bound, subst_step_same_leaf, subst_step_compound}`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Rules
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Binder Decoding & Continuation-Style Worklist Lemmas -/

private theorem decodeBinderVars_of_bounds {prob : SundanceProb} (hwf : ProbDagWf prob) :
    ∀ (nv off : Nat),
      (∀ k < nv, ∃ vtid, prob.pool[off + k]? = some vtid ∧
        ∃ vn, prob.nodes[vtid.toNat]? = some vn ∧
          vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
          ∃ srec, prob.syms[vn.a0.toNat]? = some srec ∧
            srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId) →
      ∃ (vs : List (Nat × SmtSort)) (hvsLen : vs.length = nv),
        decodeBinderVars (probToDag prob) off nv = some vs ∧
        ∀ k (hk : k < nv), ∃ vtid vn srec,
          prob.pool[off + k]? = some vtid ∧ prob.nodes[vtid.toNat]? = some vn ∧
          prob.syms[vn.a0.toNat]? = some srec ∧
          (vs[k]'(by omega)).1 = vn.a0.toNat ∧
          resolveSort prob.sorts srec.retSort.toNat = some (vs[k]'(by omega)).2
  | 0, _, _ => ⟨[], rfl, rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | nv + 1, off, hall => by
    obtain ⟨vt0, hvt0, vn0, hvn0, har0, hop0, ha10, sr0, hsr0, hk0, hsar0, hretEq0⟩ :=
      hall 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at hvt0
    have hvt0Lt : vt0.toNat < prob.nodes.size := by
      cases Nat.lt_or_ge vt0.toNat prob.nodes.size with
      | inl h => exact h
      | inr h => rw [Array.getElem?_eq_none h] at hvn0; cases hvn0
    have hret0 : sr0.retSort.toNat < prob.sorts.size := by
      rw [hretEq0]; exact (hwf.1.2 vt0.toNat hvt0Lt vn0 hvn0).2.1
    obtain ⟨σ0, hσ0, _⟩ := resolveSort_of_dagWf hwf.1 hret0
    obtain ⟨rest, hrlen, hrest, hrget⟩ := decodeBinderVars_of_bounds hwf nv (off + 1)
      (fun k hk => by
        obtain ⟨vtk, hvtk, vnk, hvnk, hark, hopk, ha1k, srk, hsrk, hkk, hsark, hretEqk⟩ :=
          hall (k + 1) (by omega)
        rw [show off + (k + 1) = off + 1 + k by omega] at hvtk
        exact ⟨vtk, hvtk, vnk, hvnk, hark, hopk, ha1k, srk, hsrk, hkk, hsark, hretEqk⟩)
    refine ⟨(vn0.a0.toNat, σ0) :: rest, by simp [hrlen], ?_, fun k hk => ?_⟩
    · unfold decodeBinderVars; dsimp only [probToDag, bind, Option.bind]
      dsimp only [probToDag] at hσ0 hrest
      rw [hvt0]; dsimp only
      rw [hvn0]; dsimp only
      have hcond1 : (vn0.ar != .symRef || NodeOp.ofUInt16? vn0.op != some .symRef || vn0.a1 != 0) =
          false := by rw [har0, hop0, NodeOp.ofUInt16?_toUInt16, ha10]; rfl
      rw [hcond1]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsr0]; dsimp only
      have hcond2 : (sr0.kind != .varSym || sr0.arity != 0 || sr0.retSort != vn0.sortId) =
          false := by
        have hvv : (SymKind.varSym != SymKind.varSym) = false := rfl
        rw [hk0, hsar0, hretEq0, hvv]; simp
      rw [hcond2]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hσ0]; dsimp only
      rw [hrest]
    · cases k with
      | zero => exact ⟨vt0, vn0, sr0, by simpa using hvt0, hvn0, hsr0, rfl, hσ0⟩
      | succ j =>
        obtain ⟨vtj, vnj, srj, hvtj, hvnj, hsrj, h1, h2⟩ := hrget j (by omega)
        exact ⟨vtj, vnj, srj, by rwa [show off + (j + 1) = off + 1 + j by omega],
          hvnj, hsrj, h1, h2⟩

private theorem getD_set_eq {α : Type} (l : List α) (i : Nat) (x d : α) (hi : i < l.length) :
    (l.set i x).getD i d = x := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_set_ne {α : Type} (l : List α) (i j : Nat) (x d : α) (hne : j ≠ i) :
    (l.set i x).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]

/-- Continuation-style worklist invariant for `sc_check_subst_iter`:
every live stack pair `(stk[2j], stk[2j+1])` is a valid node pair `< prob.nodes.size`, and
proving evaluation equality for all `j < sp` suffices to prove `body[vs := args] = inst`. -/
private def SubstContOk (prob : SundanceProb) (certBytes : List UInt8)
    (vs : List (Nat × SmtSort)) (targsOff bodyTid instTid : Nat)
    (stk : List (BitVec 32)) (sp : Nat) : Prop :=
  (∀ j < sp, (stk.getD (2 * j) 0#32).toNat < prob.nodes.size ∧
             (stk.getD (2 * j + 1) 0#32).toNat < prob.nodes.size) ∧
  ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (args : M.Args (vs.map Prod.snd)),
    (∀ k (hk : k < vs.length),
      evalDagNode (probToDag prob) M ρ (rd32Bs certBytes (targsOff + 4 * k)).toNat =
        some ⟨vs[k].2, argsValGetMap args k hk⟩) →
    (∀ j < sp,
      evalDagNode (probToDag prob) M (ρ.updateList vs args) (stk.getD (2 * j) 0#32).toNat =
      evalDagNode (probToDag prob) M ρ (stk.getD (2 * j + 1) 0#32).toNat) →
    evalDagNode (probToDag prob) M (ρ.updateList vs args) bodyTid =
      evalDagNode (probToDag prob) M ρ instTid

private theorem substCont_init {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff : Nat} {bodyTid instTid : BitVec 64}
    {stk0 : List (BitVec 32)} (hlen : 2 ≤ stk0.length)
    (hnnLt : prob.nodes.size < 2 ^ 32)
    (hb : bodyTid.toNat < prob.nodes.size) (hi : instTid.toNat < prob.nodes.size) :
    SubstContOk prob certBytes vs targsOff bodyTid.toNat instTid.toNat
      ((stk0.set 0 (BitVec.truncate 32 bodyTid)).set 1 (BitVec.truncate 32 instTid)) 1 := by
  have h0 : (((stk0.set 0 (BitVec.truncate 32 bodyTid)).set 1
      (BitVec.truncate 32 instTid)).getD 0 0#32).toNat = bodyTid.toNat := by
    rw [getD_set_ne _ 1 0 _ _ (by omega), getD_set_eq _ 0 _ _ (by omega)]
    simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : (((stk0.set 0 (BitVec.truncate 32 bodyTid)).set 1
      (BitVec.truncate 32 instTid)).getD 1 0#32).toNat = instTid.toNat := by
    rw [getD_set_eq _ 1 _ _ (by simp; omega)]
    simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun j hj => ?_, fun M ρ args _ hall => ?_⟩
  · have : j = 0 := by omega
    subst this; exact ⟨by rw [h0]; exact hb, by rw [h1]; exact hi⟩
  · have h := hall 0 (by omega)
    rw [h0, h1] at h; exact h

private theorem substCont_pop_eq {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid sp : Nat}
    {stk : List (BitVec 32)}
    (hcont : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp + 1))
    (htop : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (args : M.Args (vs.map Prod.snd)),
      (∀ k (hk : k < vs.length),
        evalDagNode (probToDag prob) M ρ (rd32Bs certBytes (targsOff + 4 * k)).toNat =
          some ⟨vs[k].2, argsValGetMap args k hk⟩) →
      evalDagNode (probToDag prob) M (ρ.updateList vs args) (stk.getD (2 * sp) 0#32).toNat =
        evalDagNode (probToDag prob) M ρ (stk.getD (2 * sp + 1) 0#32).toNat) :
    SubstContOk prob certBytes vs targsOff bodyTid instTid stk sp := by
  refine ⟨fun j hj => hcont.1 j (by omega), fun M ρ args hargs hall => hcont.2 M ρ args hargs
    fun j hj => ?_⟩
  by_cases hlt : j < sp
  · exact hall j hlt
  · have : j = sp := by omega
    subst this; exact htop M ρ args hargs

private theorem substCont_push1 {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid sp : Nat}
    {stk : List (BitVec 32)} {c0 c1 : BitVec 32}
    (hlen : 2 * sp + 2 ≤ stk.length)
    (hc0 : c0.toNat < prob.nodes.size) (hc1 : c1.toNat < prob.nodes.size)
    (hcont : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp + 1))
    (hstep : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (args : M.Args (vs.map Prod.snd)),
      evalDagNode (probToDag prob) M (ρ.updateList vs args) c0.toNat =
        evalDagNode (probToDag prob) M ρ c1.toNat →
      evalDagNode (probToDag prob) M (ρ.updateList vs args) (stk.getD (2 * sp) 0#32).toNat =
        evalDagNode (probToDag prob) M ρ (stk.getD (2 * sp + 1) 0#32).toNat) :
    SubstContOk prob certBytes vs targsOff bodyTid instTid
      ((stk.set (2 * sp) c0).set (2 * sp + 1) c1) (sp + 1) := by
  have hg0 : ((stk.set (2 * sp) c0).set (2 * sp + 1) c1).getD (2 * sp) 0#32 = c0 := by
    rw [getD_set_ne _ (2 * sp + 1) (2 * sp) _ _ (by omega), getD_set_eq _ (2 * sp) _ _ (by omega)]
  have hg1 : ((stk.set (2 * sp) c0).set (2 * sp + 1) c1).getD (2 * sp + 1) 0#32 = c1 := by
    rw [getD_set_eq _ (2 * sp + 1) _ _ (by simp; omega)]
  have hlt0 : ∀ j < sp, ((stk.set (2 * sp) c0).set (2 * sp + 1) c1).getD (2 * j) 0#32 =
      stk.getD (2 * j) 0#32 := fun j hj => by
    rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega)]
  have hlt1 : ∀ j < sp, ((stk.set (2 * sp) c0).set (2 * sp + 1) c1).getD (2 * j + 1) 0#32 =
      stk.getD (2 * j + 1) 0#32 := fun j hj => by
    rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega)]
  refine ⟨fun j hj => ?_, fun M ρ args hargs hall => hcont.2 M ρ args hargs fun j hj => ?_⟩
  · by_cases h : j < sp
    · rw [hlt0 j h, hlt1 j h]; exact hcont.1 j (by omega)
    · have : j = sp := by omega
      subst this; rw [hg0, hg1]; exact ⟨hc0, hc1⟩
  · by_cases h : j < sp
    · have := hall j (by omega); rwa [hlt0 j h, hlt1 j h] at this
    · have : j = sp := by omega
      subst j
      have := hall sp (by omega); rw [hg0, hg1] at this
      exact hstep M ρ args this

private theorem substCont_push2 {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid sp : Nat}
    {stk : List (BitVec 32)} {a0 b0 a1 b1 : BitVec 32}
    (hlen : 2 * sp + 4 ≤ stk.length)
    (ha0 : a0.toNat < prob.nodes.size) (hb0 : b0.toNat < prob.nodes.size)
    (ha1 : a1.toNat < prob.nodes.size) (hb1 : b1.toNat < prob.nodes.size)
    (hcont : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp + 1))
    (hstep : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (args : M.Args (vs.map Prod.snd)),
      evalDagNode (probToDag prob) M (ρ.updateList vs args) a0.toNat =
        evalDagNode (probToDag prob) M ρ b0.toNat →
      evalDagNode (probToDag prob) M (ρ.updateList vs args) a1.toNat =
        evalDagNode (probToDag prob) M ρ b1.toNat →
      evalDagNode (probToDag prob) M (ρ.updateList vs args) (stk.getD (2 * sp) 0#32).toNat =
        evalDagNode (probToDag prob) M ρ (stk.getD (2 * sp + 1) 0#32).toNat) :
    SubstContOk prob certBytes vs targsOff bodyTid instTid
      ((((stk.set (2 * sp) a0).set (2 * sp + 1) b0).set (2 * sp + 2) a1).set (2 * sp + 3) b1)
      (sp + 2) := by
  let stk' := (((stk.set (2 * sp) a0).set (2 * sp + 1) b0).set (2 * sp + 2) a1).set (2 * sp + 3) b1
  have hga0 : stk'.getD (2 * sp) 0#32 = a0 := by
    simp only [stk']
    rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega),
      getD_set_ne _ _ _ _ _ (by omega), getD_set_eq _ _ _ _ (by omega)]
  have hgb0 : stk'.getD (2 * sp + 1) 0#32 = b0 := by
    simp only [stk']
    rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega),
      getD_set_eq _ _ _ _ (by simp; omega)]
  have hga1 : stk'.getD (2 * (sp + 1)) 0#32 = a1 := by
    simp only [stk', show 2 * (sp + 1) = 2 * sp + 2 by omega]
    rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_eq _ _ _ _ (by simp; omega)]
  have hgb1 : stk'.getD (2 * (sp + 1) + 1) 0#32 = b1 := by
    simp only [stk', show 2 * (sp + 1) + 1 = 2 * sp + 3 by omega]
    rw [getD_set_eq _ _ _ _ (by simp; omega)]
  have hlt0 : ∀ j < sp, stk'.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 := fun j hj => by
    simp only [stk']
    rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega),
      getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega)]
  have hlt1 : ∀ j < sp, stk'.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32 := fun j hj => by
    simp only [stk']
    rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega),
      getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega)]
  refine ⟨fun j hj => ?_, fun M ρ args hargs hall => hcont.2 M ρ args hargs fun j hj => ?_⟩
  · by_cases h1 : j < sp
    · rw [hlt0 j h1, hlt1 j h1]; exact hcont.1 j (by omega)
    · by_cases h2 : j = sp
      · subst h2; rw [hga0, hgb0]; exact ⟨ha0, hb0⟩
      · have : j = sp + 1 := by omega
        subst this; rw [hga1, hgb1]; exact ⟨ha1, hb1⟩
  · by_cases h1 : j < sp
    · have := hall j (by omega); rwa [hlt0 j h1, hlt1 j h1] at this
    · have : j = sp := by omega
      subst j
      have e0 := hall sp (by omega); rw [hga0, hgb0] at e0
      have e1 := hall (sp + 1) (by omega); rw [hga1, hgb1] at e1
      exact hstep M ρ args e0 e1

private theorem substCont_push_many {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid sp n : Nat}
    {stk stk' : List (BitVec 32)}
    (hagree : ∀ j < sp, stk'.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧
      stk'.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32)
    (hnewB : ∀ k < n, (stk'.getD (2 * (sp + k)) 0#32).toNat < prob.nodes.size ∧
      (stk'.getD (2 * (sp + k) + 1) 0#32).toNat < prob.nodes.size)
    (hcont : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp + 1))
    (hstep : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (args : M.Args (vs.map Prod.snd)),
      (∀ k < n,
        evalDagNode (probToDag prob) M (ρ.updateList vs args)
          (stk'.getD (2 * (sp + k)) 0#32).toNat =
        evalDagNode (probToDag prob) M ρ (stk'.getD (2 * (sp + k) + 1) 0#32).toNat) →
      evalDagNode (probToDag prob) M (ρ.updateList vs args) (stk.getD (2 * sp) 0#32).toNat =
        evalDagNode (probToDag prob) M ρ (stk.getD (2 * sp + 1) 0#32).toNat) :
    SubstContOk prob certBytes vs targsOff bodyTid instTid stk' (sp + n) := by
  refine ⟨fun j hj => ?_, fun M ρ args hargs hall => hcont.2 M ρ args hargs fun j hj => ?_⟩
  · by_cases h : j < sp
    · obtain ⟨e0, e1⟩ := hagree j h; rw [e0, e1]; exact hcont.1 j (by omega)
    · have hk : j - sp < n := by omega
      have hjEq : sp + (j - sp) = j := by omega
      have := hnewB (j - sp) hk; rwa [hjEq] at this
  · by_cases h : j < sp
    · obtain ⟨e0, e1⟩ := hagree j h
      have := hall j (by omega); rwa [e0, e1] at this
    · have : j = sp := by omega
      subst j
      exact hstep M ρ args fun k hk => hall (sp + k) (by omega)

/-- Collapse carved `subWork` array + tail back into `CheckMem`. -/
private theorem unfocus_subwork {st : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs stk : List (BitVec 32)} {F R : Mem 64 → Prop} {cap : Nat}
    {m : Mem 64}
    (hMemEq : CheckMem st probBytes certBytes factTerms scopeWs litMapWs =
      (cell64 st.workPtr st.probPtr ⋆ cell64 (st.workPtr + 16) st.certPtr ⋆
       cell64 (st.workPtr + 32) st.workPtr ⋆ cell64 (st.workPtr + 48) st.nProbNodes ⋆
       cell64 (st.workPtr + 80) st.factOff ⋆ cell64 (st.workPtr + 104) st.subWorkOff ⋆
       cell64 (st.workPtr + 112) st.subWorkLen ⋆ bytes st.probPtr probBytes ⋆
       bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
       region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ F))
    (hstkLen : stk.length = 2 * cap) (hcapB : 8 * cap ≤ st.subWorkLen.toNat)
    (hm : (array (t := i32) (st.workPtr + st.subWorkOff) stk ⋆
      region (st.workPtr + st.subWorkOff + BitVec.ofNat 64 (4 * (2 * cap)))
        (st.subWorkLen.toNat - 4 * (2 * cap)) ⋆
      cell64 st.workPtr st.probPtr ⋆ cell64 (st.workPtr + 16) st.certPtr ⋆
      cell64 (st.workPtr + 32) st.workPtr ⋆ cell64 (st.workPtr + 48) st.nProbNodes ⋆
      cell64 (st.workPtr + 80) st.factOff ⋆ cell64 (st.workPtr + 104) st.subWorkOff ⋆
      cell64 (st.workPtr + 112) st.subWorkLen ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      F ⋆ R) m) :
    (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m := by
  have hfit : st.subWorkLen.toNat ≤ 2 ^ 64 := Nat.le_of_lt st.subWorkLen.isLt
  have h1 : (region (st.workPtr + st.subWorkOff) (4 * (2 * cap)) ⋆
      (region (st.workPtr + st.subWorkOff + BitVec.ofNat 64 (4 * (2 * cap)))
        (st.subWorkLen.toNat - 4 * (2 * cap)) ⋆
      cell64 st.workPtr st.probPtr ⋆ cell64 (st.workPtr + 16) st.certPtr ⋆
      cell64 (st.workPtr + 32) st.workPtr ⋆ cell64 (st.workPtr + 48) st.nProbNodes ⋆
      cell64 (st.workPtr + 80) st.factOff ⋆ cell64 (st.workPtr + 104) st.subWorkOff ⋆
      cell64 (st.workPtr + 112) st.subWorkLen ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      F ⋆ R)) m :=
    sep_mono (P := array (t := i32) (st.workPtr + st.subWorkOff) stk)
      (P' := region (st.workPtr + st.subWorkOff) (4 * (2 * cap)))
      (fun _ h => array_i32_to_region_len hstkLen (by omega) h) (by framecalc using hm)
  have h2 : ((region (st.workPtr + st.subWorkOff) (4 * (2 * cap)) ⋆
      region (st.workPtr + st.subWorkOff + BitVec.ofNat 64 (4 * (2 * cap)))
        (st.subWorkLen.toNat - 4 * (2 * cap))) ⋆
      (cell64 st.workPtr st.probPtr ⋆ cell64 (st.workPtr + 16) st.certPtr ⋆
      cell64 (st.workPtr + 32) st.workPtr ⋆ cell64 (st.workPtr + 48) st.nProbNodes ⋆
      cell64 (st.workPtr + 80) st.factOff ⋆ cell64 (st.workPtr + 104) st.subWorkOff ⋆
      cell64 (st.workPtr + 112) st.subWorkLen ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      F ⋆ R)) m := by
    framecalc using h1
  rw [region_merge_of_sum rfl (by omega : 4 * (2 * cap) + (st.subWorkLen.toNat - 4 * (2 * cap)) =
    st.subWorkLen.toNat) hfit] at h2
  rw [hMemEq]
  framecalc using h2

/-! ## 2. Loop Invariants for `sc_check_subst_iter` -/

/-- First loop invariant validating binder sort agreement and pairwise-distinct binder vars. -/
private def SubstBindInv (prob : SundanceProb) (certBytes : List UInt8)
    (vs : List (Nat × SmtSort)) (nv : Nat) (targsOff : Nat)
    (mem : Mem 64) (st : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (k, ()) := st
  ml = mem ∧ k.toNat ≤ nv ∧
    (∀ i (hi : i < k.toNat) (hiv : i < vs.length),
      ∃ tn, prob.nodes[(rd32Bs certBytes (targsOff + 4 * i)).toNat]? = some tn ∧
        resolveSort prob.sorts tn.sortId.toNat = some vs[i].2) ∧
    (∀ i j (hi : i < k.toNat) (hj : j < k.toNat) (hiv : i < vs.length) (hjv : j < vs.length),
      i ≠ j → vs[i].1 ≠ vs[j].1)

/-- Main worklist loop invariant for `sc_check_subst_iter` (4-conjunct StateLens heap!). -/
private def SubstWorkInv (st : SundanceStateView) (prob : SundanceProb)
    (probBytes certBytes : List UInt8) (Rest : Mem 64 → Prop)
    (vs : List (Nat × SmtSort)) (targsOff bodyTid instTid cap : Nat)
    (loopSt : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let (sp, budget, ()) := loopSt
  sp.toNat ≤ cap ∧ budget.toNat ≤ 4096 ∧
  ∃ stk : List (BitVec 32), stk.length = 2 * cap ∧
    SubstContOk prob certBytes vs targsOff bodyTid instTid stk sp.toNat ∧
    (array (t := i32) (st.workPtr + st.subWorkOff) stk ⋆
      bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml

/-- Inner loop invariant pushing pool children `[start ..< ulen)` onto `stk` at `sp0`. -/
private def SubstPushInv (st : SundanceStateView) (prob : SundanceProb)
    (probBytes certBytes : List UInt8) (Rest : Mem 64 → Prop)
    (stk0 : List (BitVec 32)) (sp0 upo wpo start ulen cap : Nat)
    (loopSt : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let (sp, ci, ()) := loopSt
  start ≤ ci.toNat ∧ ci.toNat ≤ ulen ∧ sp.toNat = sp0 + (ci.toNat - start) ∧ sp.toNat ≤ cap ∧
  ∃ stk : List (BitVec 32), stk.length = 2 * cap ∧
    (∀ j < sp0, stk.getD (2 * j) 0#32 = stk0.getD (2 * j) 0#32 ∧
      stk.getD (2 * j + 1) 0#32 = stk0.getD (2 * j + 1) 0#32) ∧
    (∀ k < ci.toNat - start,
      ∃ cu cw, prob.pool[upo + start + k]? = some cu ∧ prob.pool[wpo + start + k]? = some cw ∧
        (stk.getD (2 * (sp0 + k)) 0#32).toNat = cu.toNat ∧
        (stk.getD (2 * (sp0 + k) + 1) 0#32).toNat = cw.toNat) ∧
    (array (t := i32) (st.workPtr + st.subWorkOff) stk ⋆
      bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml

/-- Inner loop invariant searching bound variables `0 ..< nv` for `usym`. -/
private def SubstVarFindInv (_prob : SundanceProb) (certBytes : List UInt8)
    (vs : List (Nat × SmtSort)) (targsOff nv : Nat) (usym w : Nat)
    (mem : Mem 64) (st : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let (found, idx, ()) := st
  ml = mem ∧ idx.toNat ≤ nv ∧
    (found = 0#64 → ∀ i (_ : i < idx.toNat) (hiv : i < vs.length), vs[i].1 ≠ usym) ∧
    (found ≠ 0#64 → ∃ i, ∃ (_ : i < nv), ∃ (hiv : i < vs.length), vs[i].1 = usym ∧
      (rd32Bs certBytes (targsOff + 4 * i)).toNat = w)

/-! ## 3. WP Proof of `sc_check_subst_iter` -/

/-- Pure soundness helper for a `symApp` push loop completion. -/
private theorem subst_finish_symApp {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid sp0 : Nat}
    {stk0 stk : List (BitVec 32)} {nu nw : NodeRec}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob) (_hnnLt : prob.nodes.size < 2 ^ 32)
    (huLt : (stk0.getD (2 * sp0) 0#32).toNat < prob.nodes.size)
    (hwLt : (stk0.getD (2 * sp0 + 1) 0#32).toNat < prob.nodes.size)
    (hnu : prob.nodes[(stk0.getD (2 * sp0) 0#32).toNat]? = some nu)
    (hnw : prob.nodes[(stk0.getD (2 * sp0 + 1) 0#32).toNat]? = some nw)
    (hopEq : nu.op = nw.op) (harEq : nu.ar = nw.ar) (hsidEq : nu.sortId = nw.sortId)
    (haU : nu.ar = .symApp) (ha1Eq : nu.a1 = nw.a1) (hge1 : 1 ≤ nu.a1.toNat)
    (hpu : nu.a0.toNat + nu.a1.toNat ≤ prob.pool.size)
    (hpw : nw.a0.toNat + nw.a1.toNat ≤ prob.pool.size)
    (hsymEq : prob.pool[nu.a0.toNat]? = prob.pool[nw.a0.toNat]?)
    (hagree : ∀ j < sp0, stk.getD (2 * j) 0#32 = stk0.getD (2 * j) 0#32 ∧
      stk.getD (2 * j + 1) 0#32 = stk0.getD (2 * j + 1) 0#32)
    (hpushed : ∀ k < nu.a1.toNat - 1,
      ∃ cu cw, prob.pool[nu.a0.toNat + 1 + k]? = some cu ∧
        prob.pool[nw.a0.toNat + 1 + k]? = some cw ∧
        (stk.getD (2 * (sp0 + k)) 0#32).toNat = cu.toNat ∧
        (stk.getD (2 * (sp0 + k) + 1) 0#32).toNat = cw.toNat)
    (hcont : SubstContOk prob certBytes vs targsOff bodyTid instTid stk0 (sp0 + 1)) :
    SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp0 + (nu.a1.toNat - 1)) := by
  have huId : (UInt32.ofNat (stk0.getD (2 * sp0) 0#32).toNat).toNat =
      (stk0.getD (2 * sp0) 0#32).toNat := u32_ofNat_toNat (by omega)
  have hwId : (UInt32.ofNat (stk0.getD (2 * sp0 + 1) 0#32).toNat).toNat =
      (stk0.getD (2 * sp0 + 1) 0#32).toNat := u32_ofNat_toNat (by omega)
  refine substCont_push_many hagree (fun k hk => ?_) hcont fun M ρ args hall => ?_
  · obtain ⟨cu, cw, hcu, hcw, h1, h2⟩ := hpushed k hk
    have hcuLt := Nat.lt_trans (symApp_child_lt hwf huLt hnu haU hpu (k := 1 + k)
      (by omega) (by omega) (by rwa [← Nat.add_assoc])) huLt
    have hcwLt := Nat.lt_trans (symApp_child_lt hwf hwLt hnw (harEq ▸ haU) hpw (k := 1 + k)
      (by omega) (by have := congrArg UInt32.toNat ha1Eq; omega) (by rwa [← Nat.add_assoc])) hwLt
    exact ⟨by omega, by omega⟩
  · have hstep := subst_step_compound hwf htyp M ρ (ρ.updateList vs args)
      (u := UInt32.ofNat (stk0.getD (2 * sp0) 0#32).toNat)
      (w := UInt32.ofNat (stk0.getD (2 * sp0 + 1) 0#32).toNat)
      (by rwa [huId]) (by rwa [hwId]) hopEq harEq hsidEq
      (Or.inr (Or.inr (Or.inl ⟨haU, ha1Eq, hge1, hpu, hpw, hsymEq, fun k hk => by
        obtain ⟨cu, cw, hcu, hcw, h1, h2⟩ := hpushed k hk
        have he := hall k hk; rw [h1, h2] at he
        exact ⟨cu, cw, hcu, hcw, he⟩⟩)))
    simpa [huId, hwId] using hstep

/-- Pure soundness helper for a non-quantifier `pooled` push loop completion. -/
private theorem subst_finish_pooled {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid sp0 : Nat}
    {stk0 stk : List (BitVec 32)} {nu nw : NodeRec}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (huLt : (stk0.getD (2 * sp0) 0#32).toNat < prob.nodes.size)
    (hwLt : (stk0.getD (2 * sp0 + 1) 0#32).toNat < prob.nodes.size)
    (hnu : prob.nodes[(stk0.getD (2 * sp0) 0#32).toNat]? = some nu)
    (hnw : prob.nodes[(stk0.getD (2 * sp0 + 1) 0#32).toNat]? = some nw)
    (hopEq : nu.op = nw.op) (harEq : nu.ar = nw.ar) (hsidEq : nu.sortId = nw.sortId)
    (haU : nu.ar = .pooled) (hnf : nu.op ≠ NodeOp.forallOp.toUInt16)
    (hne : nu.op ≠ NodeOp.existsOp.toUInt16) (ha1Eq : nu.a1 = nw.a1)
    (hpu : nu.a0.toNat + nu.a1.toNat ≤ prob.pool.size)
    (hpw : nw.a0.toNat + nw.a1.toNat ≤ prob.pool.size)
    (hagree : ∀ j < sp0, stk.getD (2 * j) 0#32 = stk0.getD (2 * j) 0#32 ∧
      stk.getD (2 * j + 1) 0#32 = stk0.getD (2 * j + 1) 0#32)
    (hpushed : ∀ k < nu.a1.toNat,
      ∃ cu cw, prob.pool[nu.a0.toNat + 0 + k]? = some cu ∧
        prob.pool[nw.a0.toNat + 0 + k]? = some cw ∧
        (stk.getD (2 * (sp0 + k)) 0#32).toNat = cu.toNat ∧
        (stk.getD (2 * (sp0 + k) + 1) 0#32).toNat = cw.toNat)
    (hcont : SubstContOk prob certBytes vs targsOff bodyTid instTid stk0 (sp0 + 1)) :
    SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp0 + nu.a1.toNat) := by
  have huId : (UInt32.ofNat (stk0.getD (2 * sp0) 0#32).toNat).toNat =
      (stk0.getD (2 * sp0) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
  have hwId : (UInt32.ofNat (stk0.getD (2 * sp0 + 1) 0#32).toNat).toNat =
      (stk0.getD (2 * sp0 + 1) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
  refine substCont_push_many hagree (fun k hk => ?_) hcont fun M ρ args hall => ?_
  · obtain ⟨cu, cw, hcu, hcw, h1, h2⟩ := hpushed k hk
    simp only [Nat.add_zero] at hcu hcw
    have hcuLt := Nat.lt_trans (pooled_child_lt hwf huLt hnu haU hnf hne hpu hk hcu) huLt
    have hcwLt := Nat.lt_trans (pooled_child_lt hwf hwLt hnw (harEq ▸ haU) (hopEq ▸ hnf)
      (hopEq ▸ hne) hpw (by rw [← ha1Eq]; exact hk) hcw) hwLt
    exact ⟨by omega, by omega⟩
  · have hstep := subst_step_compound hwf htyp M ρ (ρ.updateList vs args)
      (u := UInt32.ofNat (stk0.getD (2 * sp0) 0#32).toNat)
      (w := UInt32.ofNat (stk0.getD (2 * sp0 + 1) 0#32).toNat)
      (by rwa [huId]) (by rwa [hwId]) hopEq harEq hsidEq
      (Or.inr (Or.inr (Or.inr ⟨haU, hnf, hne, ha1Eq, hpu, hpw, fun k hk => by
        obtain ⟨cu, cw, hcu, hcw, h1, h2⟩ := hpushed k hk
        simp only [Nat.add_zero] at hcu hcw
        have he := hall k hk; rw [h1, h2] at he
        exact ⟨cu, cw, hcu, hcw, he⟩⟩)))
    simpa [huId, hwId] using hstep

private theorem subst_inline1_cont {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid sp0 : Nat}
    {stk : List (BitVec 32)} {nu nw : NodeRec} {c0Bv c1Bv : BitVec 32}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob) (hlen : 2 * sp0 + 2 ≤ stk.length)
    (huLt : (stk.getD (2 * sp0) 0#32).toNat < prob.nodes.size)
    (hwLt : (stk.getD (2 * sp0 + 1) 0#32).toNat < prob.nodes.size)
    (hnu : prob.nodes[(stk.getD (2 * sp0) 0#32).toNat]? = some nu)
    (hnw : prob.nodes[(stk.getD (2 * sp0 + 1) 0#32).toNat]? = some nw)
    (hopEq : nu.op = nw.op) (harEq : nu.ar = nw.ar) (hsidEq : nu.sortId = nw.sortId)
    (ha1 : nu.ar = .inline1) (ha1Eq : nu.a1 = nw.a1)
    (hc0N : c0Bv.toNat = nu.a0.toNat) (hc1N : c1Bv.toNat = nw.a0.toNat)
    (hcont : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp0 + 1)) :
    SubstContOk prob certBytes vs targsOff bodyTid instTid
      ((stk.set (2 * sp0) c0Bv).set (2 * sp0 + 1) c1Bv) (sp0 + 1) := by
  have huId : (UInt32.ofNat (stk.getD (2 * sp0) 0#32).toNat).toNat =
      (stk.getD (2 * sp0) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
  have hwId : (UInt32.ofNat (stk.getD (2 * sp0 + 1) 0#32).toNat).toNat =
      (stk.getD (2 * sp0 + 1) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
  have huc0 := Nat.lt_trans (inline1_child_lt hwf huLt hnu ha1) huLt
  have hwc0 := Nat.lt_trans (inline1_child_lt hwf hwLt hnw (harEq ▸ ha1)) hwLt
  exact substCont_push1 hlen (by omega) (by omega) hcont fun M ρ args he => by
    rw [hc0N, hc1N] at he
    have hs := subst_step_compound hwf htyp M ρ (ρ.updateList vs args)
      (u := UInt32.ofNat (stk.getD (2 * sp0) 0#32).toNat)
      (w := UInt32.ofNat (stk.getD (2 * sp0 + 1) 0#32).toNat)
      (by rwa [huId]) (by rwa [hwId]) hopEq harEq hsidEq (Or.inl ⟨ha1, ha1Eq, he⟩)
    simpa [huId, hwId] using hs

private theorem subst_inline2_cont {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid sp0 : Nat}
    {stk : List (BitVec 32)} {nu nw : NodeRec} {a0Bv b0Bv a1Bv b1Bv : BitVec 32}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob) (hlen : 2 * sp0 + 4 ≤ stk.length)
    (huLt : (stk.getD (2 * sp0) 0#32).toNat < prob.nodes.size)
    (hwLt : (stk.getD (2 * sp0 + 1) 0#32).toNat < prob.nodes.size)
    (hnu : prob.nodes[(stk.getD (2 * sp0) 0#32).toNat]? = some nu)
    (hnw : prob.nodes[(stk.getD (2 * sp0 + 1) 0#32).toNat]? = some nw)
    (hopEq : nu.op = nw.op) (harEq : nu.ar = nw.ar) (hsidEq : nu.sortId = nw.sortId)
    (ha2 : nu.ar = .inline2)
    (ha0N : a0Bv.toNat = nu.a0.toNat) (hb0N : b0Bv.toNat = nw.a0.toNat)
    (ha1N : a1Bv.toNat = nu.a1.toNat) (hb1N : b1Bv.toNat = nw.a1.toNat)
    (hcont : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp0 + 1)) :
    SubstContOk prob certBytes vs targsOff bodyTid instTid
      ((((stk.set (2 * sp0) a0Bv).set (2 * sp0 + 1) b0Bv).set (2 * sp0 + 2) a1Bv).set
        (2 * sp0 + 3) b1Bv) (sp0 + 2) := by
  have huId : (UInt32.ofNat (stk.getD (2 * sp0) 0#32).toNat).toNat =
      (stk.getD (2 * sp0) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
  have hwId : (UInt32.ofNat (stk.getD (2 * sp0 + 1) 0#32).toNat).toNat =
      (stk.getD (2 * sp0 + 1) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
  obtain ⟨hu0, hu1⟩ := inline2_children_lt hwf huLt hnu ha2
  obtain ⟨hw0, hw1⟩ := inline2_children_lt hwf hwLt hnw (harEq ▸ ha2)
  exact substCont_push2 hlen (by omega) (by omega) (by omega) (by omega) hcont
    fun M ρ args e0 e1 => by
      rw [ha0N, hb0N] at e0; rw [ha1N, hb1N] at e1
      have hs := subst_step_compound hwf htyp M ρ (ρ.updateList vs args)
        (u := UInt32.ofNat (stk.getD (2 * sp0) 0#32).toNat)
        (w := UInt32.ofNat (stk.getD (2 * sp0 + 1) 0#32).toNat)
        (by rwa [huId]) (by rwa [hwId]) hopEq harEq hsidEq (Or.inr (Or.inl ⟨ha2, e0, e1⟩))
      simpa [huId, hwId] using hs

private theorem subst_push_step_agree {stk0 stkC : List (BitVec 32)} {sp0 spC : Nat}
    {c0Bv c1Bv : BitVec 32} (hspLe : sp0 ≤ spC)
    (hagree : ∀ j < sp0, stkC.getD (2 * j) 0#32 = stk0.getD (2 * j) 0#32 ∧
      stkC.getD (2 * j + 1) 0#32 = stk0.getD (2 * j + 1) 0#32) :
    ∀ j < sp0, ((stkC.set (2 * spC) c0Bv).set (2 * spC + 1) c1Bv).getD (2 * j) 0#32 =
        stk0.getD (2 * j) 0#32 ∧
      ((stkC.set (2 * spC) c0Bv).set (2 * spC + 1) c1Bv).getD (2 * j + 1) 0#32 =
        stk0.getD (2 * j + 1) 0#32 := by
  intro j hj
  rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega),
      getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega)]
  exact hagree j hj

private theorem subst_push_step_pushed {prob : SundanceProb} {stkC : List (BitVec 32)}
    {sp0 spC upo wpo start ci : Nat} {c0Bv c1Bv : BitVec 32} {cu cw : UInt32}
    (hlen : 2 * spC + 2 ≤ stkC.length) (hstart : start ≤ ci) (hsp : spC = sp0 + (ci - start))
    (hpushed : ∀ k < ci - start,
      ∃ a b, prob.pool[upo + start + k]? = some a ∧ prob.pool[wpo + start + k]? = some b ∧
        (stkC.getD (2 * (sp0 + k)) 0#32).toNat = a.toNat ∧
        (stkC.getD (2 * (sp0 + k) + 1) 0#32).toNat = b.toNat)
    (hcu : prob.pool[upo + ci]? = some cu) (hcw : prob.pool[wpo + ci]? = some cw)
    (hc0 : c0Bv.toNat = cu.toNat) (hc1 : c1Bv.toNat = cw.toNat) :
    ∀ k < (ci + 1) - start,
      ∃ a b, prob.pool[upo + start + k]? = some a ∧ prob.pool[wpo + start + k]? = some b ∧
        (((stkC.set (2 * spC) c0Bv).set (2 * spC + 1) c1Bv).getD (2 * (sp0 + k)) 0#32).toNat =
          a.toNat ∧
        (((stkC.set (2 * spC) c0Bv).set (2 * spC + 1) c1Bv).getD (2 * (sp0 + k) + 1) 0#32).toNat =
          b.toNat := by
  intro k hk
  by_cases hkl : k < ci - start
  · obtain ⟨a, b, ha, hb, e0, e1⟩ := hpushed k hkl
    refine ⟨a, b, ha, hb, ?_, ?_⟩
    · rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega)]; exact e0
    · rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega)]; exact e1
  · have hkE : k = ci - start := by omega
    subst hkE
    have hpu : upo + start + (ci - start) = upo + ci := by omega
    have hpw : wpo + start + (ci - start) = wpo + ci := by omega
    refine ⟨cu, cw, by rwa [hpu], by rwa [hpw], ?_, ?_⟩
    · rw [← hsp, getD_set_ne _ _ _ _ _ (by omega), getD_set_eq _ _ _ _ (by omega)]; exact hc0
    · rw [← hsp, getD_set_eq _ _ _ _ (by simp; omega)]; exact hc1

private theorem subst_symRef_symLt {prob : SundanceProb} (htyp : ProbTyped prob)
    {id : Nat} {nu : NodeRec} (hid : id < prob.nodes.size)
    (hnu : prob.nodes[id]? = some nu) (_hopS : nu.op = NodeOp.symRef.toUInt16)
    (harS : nu.ar = .symRef) : nu.a0.toNat < prob.syms.size := by
  obtain ⟨nu', hnu', _, _, hbody⟩ := htyp.2 id hid
  rw [hnu, Option.some.injEq] at hnu'; subst hnu'
  rw [harS] at hbody
  obtain ⟨_, _, sr, hsr, _⟩ := hbody
  cases Nat.lt_or_ge nu.a0.toNat prob.syms.size with
  | inl h => exact h
  | inr h => rw [Array.getElem?_eq_none h] at hsr; cases hsr

private theorem subst_same_leaf_cont {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid sp0 : Nat}
    {stk : List (BitVec 32)} {nu : NodeRec}
    (hnu : prob.nodes[(stk.getD (2 * sp0) 0#32).toNat]? = some nu)
    (huw : (stk.getD (2 * sp0) 0#32).toNat = (stk.getD (2 * sp0 + 1) 0#32).toNat)
    (hleaf : (nu.ar = .symRef ∧ nu.op = NodeOp.symRef.toUInt16 ∧
        ∀ p ∈ vs, p.1 ≠ nu.a0.toNat) ∨
      (nu.ar = .symRef ∧ nu.op = NodeOp.symRef.toUInt16 ∧
        ∃ sr, prob.syms[nu.a0.toNat]? = some sr ∧ sr.kind ≠ .varSym) ∨
      (nu.ar = .inline0 ∨ nu.ar = .literal))
    (hcont : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp0 + 1)) :
    SubstContOk prob certBytes vs targsOff bodyTid instTid stk sp0 := by
  have huId : (UInt32.ofNat (stk.getD (2 * sp0) 0#32).toNat).toNat =
      (stk.getD (2 * sp0) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
  refine substCont_pop_eq hcont fun M ρ args _ => ?_
  rw [← huw]
  have hs := subst_step_same_leaf (vs := vs) (args := args) M ρ
    (u := UInt32.ofNat (stk.getD (2 * sp0) 0#32).toNat) (by rwa [huId]) hleaf
  simpa [huId] using hs

private theorem subst_var_bound_cont {prob : SundanceProb} {certBytes : List UInt8}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid sp0 idx : Nat}
    {stk : List (BitVec 32)} {nu : NodeRec} {usr : SymRec}
    (htyp : ProbTyped prob)
    (hndAll : ∀ i j (_ : i < vs.length) (_ : j < vs.length), i ≠ j → vs[i].1 ≠ vs[j].1)
    (hidx : idx < vs.length)
    (hnu : prob.nodes[(stk.getD (2 * sp0) 0#32).toNat]? = some nu)
    (hopS : nu.op = NodeOp.symRef.toUInt16) (harS : nu.ar = .symRef)
    (husr : prob.syms[nu.a0.toNat]? = some usr) (hvarK : usr.kind = .varSym)
    (hvi1 : vs[idx].1 = nu.a0.toNat)
    (hret : resolveSort prob.sorts usr.retSort.toNat = some vs[idx].2)
    (hwi : (rd32Bs certBytes (targsOff + 4 * idx)).toNat = (stk.getD (2 * sp0 + 1) 0#32).toNat)
    (hcont : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp0 + 1)) :
    SubstContOk prob certBytes vs targsOff bodyTid instTid stk sp0 := by
  have huId : (UInt32.ofNat (stk.getD (2 * sp0) 0#32).toNat).toNat =
      (stk.getD (2 * sp0) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
  have hwId : (UInt32.ofNat (stk.getD (2 * sp0 + 1) 0#32).toNat).toNat =
      (stk.getD (2 * sp0 + 1) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
  refine substCont_pop_eq hcont fun M ρ args hargs => ?_
  have hwV := hargs idx hidx; rw [hwi] at hwV
  have hs := subst_step_var_bound htyp M ρ hndAll hidx
    (u := UInt32.ofNat (stk.getD (2 * sp0) 0#32).toNat)
    (w := UInt32.ofNat (stk.getD (2 * sp0 + 1) 0#32).toNat)
    (by rwa [huId]) hopS harS husr hvarK hvi1.symm hret (by rwa [hwId])
  simpa [huId, hwId] using hs

private theorem wp_subst_bind_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms : List (BitVec 32)}
    {F R : Mem 64 → Prop} {mem : Mem 64}
    {bpo nv targsOff symOff nodeOff poolOff : BitVec 64}
    {vs : List (Nat × SmtSort)} {bodyDone : Expr Val Cont [i64]}
    (hv : ProbWireView probBytes prob) (hcv : CertWireView certBytes cert)
    (hnNodesEq : st.nProbNodes.toNat = prob.nodes.size)
    (hbpoB : bpo.toNat + nv.toNat ≤ prob.pool.size)
    (htargsB : targsOff.toNat + 4 * nv.toNat ≤ certBytes.length)
    (hsymO : symOff.toNat = prob.hdr.layout.symOff)
    (hnodeO : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoolO : poolOff.toNat = prob.hdr.layout.poolOff)
    (hvsLen : vs.length = nv.toNat)
    (hvsGet : ∀ k (hk : k < nv.toNat),
      ∃ vtid vn srec, prob.pool[bpo.toNat + k]? = some vtid ∧
        prob.nodes[vtid.toNat]? = some vn ∧ prob.syms[vn.a0.toNat]? = some srec ∧
        (vs[k]'(by omega)).1 = vn.a0.toNat ∧
        resolveSort prob.sorts srec.retSort.toNat = some (vs[k]'(by omega)).2)
    (hm : (cell64 st.workPtr st.probPtr ⋆ cell64 (st.workPtr + 16) st.certPtr ⋆
        cell64 (st.workPtr + 32) st.workPtr ⋆ cell64 (st.workPtr + 48) st.nProbNodes ⋆
        cell64 (st.workPtr + 80) st.factOff ⋆ cell64 (st.workPtr + 104) st.subWorkOff ⋆
        cell64 (st.workPtr + 112) st.subWorkLen ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ F ⋆ R) mem)
    (hret0 : Q (0#64, ()) mem)
    (hDone :
      (∀ i < nv.toNat, ∀ hiv : i < vs.length,
        ∃ tn, prob.nodes[(rd32Bs certBytes (targsOff.toNat + 4 * i)).toNat]? = some tn ∧
          resolveSort prob.sorts tn.sortId.toNat = some (vs[i]'hiv).2) →
      (∀ i j (hi : i < vs.length) (hj : j < vs.length), i ≠ j →
        (vs[i]'hi).1 ≠ (vs[j]'hj).1) →
      wp Γ Q X bodyDone mem) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun ⟨J, ⟨⟩⟩ => .cons (fun ⟨k, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var k, Arg.var nv, ())) fun ⟨c, ⟨⟩⟩ =>
            .jnz (Arg.var c)
              (.let_ (Op.mk (.add i64) (Arg.var bpo, Arg.var k, ())) fun ⟨o1, ⟨⟩⟩ =>
                .let_ (Op.mk (.mul i64) (Arg.var o1, Arg.imm 4, ())) fun ⟨o2, ⟨⟩⟩ =>
                  .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var o2, ())) fun ⟨o3, ⟨⟩⟩ =>
                    .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                      (Arg.var st.probPtr, Arg.var o3, ()) fun ⟨vtid, ⟨⟩⟩ =>
                      .let_ (Op.mk (.mul i64) (Arg.var vtid, Arg.imm 16, ())) fun ⟨v1, ⟨⟩⟩ =>
                        .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var v1, ())) fun ⟨v2, ⟨⟩⟩ =>
                          .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                            (Arg.var st.probPtr, Arg.var v2, ()) fun ⟨vk, ⟨⟩⟩ =>
                      .let_ (Op.mk (.mul i64) (Arg.var k, Arg.imm 4, ())) fun ⟨t1, ⟨⟩⟩ =>
                        .let_ (Op.mk (.add i64) (Arg.var targsOff, Arg.var t1, ())) fun ⟨t2, ⟨⟩⟩ =>
                          .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                            (Arg.var st.certPtr, Arg.var t2, ()) fun ⟨tk, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 48, ())) fun ⟨p48, ⟨⟩⟩ =>
                              .load i64 (Arg.var p48) fun npn =>
                                .let_ (Op.mk (.cmp .uge i64 .bool (by decide))
                                  (Arg.var tk, Arg.var npn, ())) fun ⟨c2, ⟨⟩⟩ =>
                                  .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var vk, Arg.imm 16, ())) fun ⟨s1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var symOff, Arg.var s1, ())) fun ⟨s2, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var s2, Arg.imm 8, ())) fun ⟨s3, ⟨⟩⟩ =>
                                          .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                            (Arg.var st.probPtr, Arg.var s3, ()) fun ⟨vret, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var tk, Arg.imm 16, ())) fun ⟨n1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var n1, ())) fun ⟨n2, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var n2, Arg.imm 12, ())) fun ⟨n3, ⟨⟩⟩ =>
                                                  .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var n3, ()) fun ⟨tsid, ⟨⟩⟩ =>
                                                    .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
      (Arg.var tsid, Arg.var vret, ())) fun ⟨c3, ⟨⟩⟩ =>
                                                      .jnz (Arg.var c3) (.ret (Arg.imm 0, ()))
                                                        (.group (sig := [[i64]])
                                                          (fun ⟨Jj, ⟨⟩⟩ => .cons (fun ⟨j, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
      (Arg.var j, Arg.var k, ())) fun ⟨cj, ⟨⟩⟩ =>
                                                              .jnz (Arg.var cj)
      (.let_ (Op.mk (.add i64) (Arg.var bpo, Arg.var j, ())) fun ⟨q1, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var q1, Arg.imm 4, ())) fun ⟨q2, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var q2, ())) fun ⟨q3, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var q3, ()) fun ⟨jtid, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var jtid, Arg.imm 16, ())) fun ⟨j1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var j1, ())) fun ⟨j2, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var j2, ()) fun ⟨vj, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
      (Arg.var vj, Arg.var vk, ())) fun ⟨ce, ⟨⟩⟩ =>
      .jnz (Arg.var ce) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var j, Arg.imm 1, ())) fun ⟨j', ⟨⟩⟩ =>
      .jump Jj (Arg.var j', ())))
      (.let_ (Op.mk (.add i64) (Arg.var k, Arg.imm 1, ())) fun ⟨k', ⟨⟩⟩ =>
                                                                  .jump J (Arg.var k', ()))) .nil)
      (fun ⟨Jj, ⟨⟩⟩ => .jump Jj (Arg.imm 0, ())))))
              bodyDone) .nil)
        (fun ⟨J, ⟨⟩⟩ => .jump J (Arg.imm 0, ()))) mem := by
  have hlen60 := hv.len_lt; have hclen60 := hcv.len_lt
  have hsymB := hv.sym_bound; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  sym =>
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (SubstBindInv prob certBytes vs nv.toNat targsOff.toNat mem)
        (fun (k, ()) _ => nv.toNat - k.toNat) ?_ ?_
    · ftactic => rintro J hJ
      fsteps
      tactic => exact ⟨rfl, Nat.zero_le _, fun _ hi _ => (Nat.not_lt_zero _ hi).elim,
        fun _ _ hi _ _ _ => (Nat.not_lt_zero _ hi).elim⟩
    · ftactic =>
        rintro J ⟨k, ⟨⟩⟩ ml ⟨rfl, hkLe, htargsOk, hndOk⟩ ih
        try dsimp only [Blocks.get]
      fsteps_nogrp
      · ftactic =>
          have hkLt : k.toNat < nv.toNat := by bv_omega
          obtain ⟨vtid, vnk, srk, hvtP, hvnk, hsrk, hvs1, hvs2⟩ := hvsGet k.toNat hkLt
          have hpk := hv.pool_get (bpo.toNat + k.toNat) (by omega)
          rw [hvtP, Option.some.injEq] at hpk
          have hvtLt : vtid.toNat < prob.nodes.size := by
            cases Nat.lt_or_ge vtid.toNat prob.nodes.size with
            | inl h => exact h
            | inr h => rw [Array.getElem?_eq_none h] at hvnk; cases hvnk
          obtain ⟨vnk', hvnk', hvnka0, _, _, _, _⟩ := hv.node_get vtid.toNat hvtLt
          rw [hvnk, Option.some.injEq] at hvnk'; subst vnk'
          have hsymLt : vnk.a0.toNat < prob.syms.size := by
            cases Nat.lt_or_ge vnk.a0.toNat prob.syms.size with
            | inl h => exact h
            | inr h => rw [Array.getElem?_eq_none h] at hsrk; cases hsrk
          obtain ⟨srk', hsrk', _, _, hretW, _⟩ := hv.sym_get vnk.a0.toNat hsymLt
          rw [hsrk, Option.some.injEq] at hsrk'; subst srk'
        fcall hRd32
        ftactic =>
          have hvtidEq := rd32Bv64_u32_of_off (poolOff + (bpo + k) * 4) (by bv_omega) hpk
          generalize hgvt : rd32Bv64 probBytes (poolOff + (bpo + k) * 4).toNat = vtidBv
          rw [hgvt] at hvtidEq; clear hgvt
        fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hvkEq := rd32Bv64_u32_of_off (nodeOff + vtidBv * 16) (by bv_omega) hvnka0
          have htkEq := rd32Bv64_eq_rd32Bs_of_off certBytes (targsOff + k * 4)
            (targsOff.toNat + 4 * k.toNat) (by bv_omega)
          generalize hgvk : rd32Bv64 probBytes (nodeOff + vtidBv * 16).toNat = vkBv
          generalize hgtk : rd32Bv64 certBytes (targsOff + k * 4).toNat = tkBv
          rw [hgvk] at hvkEq; rw [hgtk] at htkEq; clear hgvk hgtk
        fsteps_nogrp
        ftactic =>
          have htkLt : tkBv.toNat < prob.nodes.size := by bv_omega
          obtain ⟨tn, htn, _, _, _, _, htns⟩ := hv.node_get tkBv.toNat htkLt
        fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hvrEq := rd32Bv64_u32_of_off (symOff + vkBv * 16 + 8) (by bv_omega) hretW
          have htsEq := rd32Bv64_u32_of_off (nodeOff + tkBv * 16 + 12) (by bv_omega) htns
          generalize hgvr : rd32Bv64 probBytes (symOff + vkBv * 16 + 8).toNat = vretBv
          generalize hgts : rd32Bv64 probBytes (nodeOff + tkBv * 16 + 12).toNat = tsidBv
          rw [hgvr] at hvrEq; rw [hgts] at htsEq; clear hgvr hgts
        fsteps_nogrp
        ftactic =>
          have htsEqR : tn.sortId = srk.retSort := u32_eq_of_toNat (by bv_omega)
          refine wp_loop_inv (ts := [i64])
            (fun (j, ()) ml2 => ml2 = ml ∧ j.toNat ≤ k.toNat ∧
              ∀ i (_ : i < j.toNat) (hiv : i < vs.length), (vs[i]'hiv).1 ≠ vnk.a0.toNat)
            (fun (j, ()) _ => k.toNat - j.toNat) ?_ ?_
        · ftactic => rintro Jj hJj
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ hi _ => (Nat.not_lt_zero _ hi).elim⟩
        · ftactic =>
            rintro Jj ⟨j, ⟨⟩⟩ ml2 ⟨rfl, hjLe, hneJ⟩ ihJ
            try dsimp only [Blocks.get]
          fsteps_nogrp
          · ftactic =>
              have hjLt : j.toNat < k.toNat := by bv_omega
              obtain ⟨jtid, vnj, _, hjP, hvnj, _, hvsj1, _⟩ := hvsGet j.toNat (by omega)
              have hpj := hv.pool_get (bpo.toNat + j.toNat) (by omega)
              rw [hjP, Option.some.injEq] at hpj
              have hjtLt : jtid.toNat < prob.nodes.size := by
                cases Nat.lt_or_ge jtid.toNat prob.nodes.size with
                | inl h => exact h
                | inr h => rw [Array.getElem?_eq_none h] at hvnj; cases hvnj
              obtain ⟨vnj', hvnj', hvnja0, _, _, _, _⟩ := hv.node_get jtid.toNat hjtLt
              rw [hvnj, Option.some.injEq] at hvnj'; subst vnj'
            fcall hRd32
            ftactic =>
              have hjtidEq := rd32Bv64_u32_of_off (poolOff + (bpo + j) * 4) (by bv_omega) hpj
              generalize hgj : rd32Bv64 probBytes (poolOff + (bpo + j) * 4).toNat = jtidBv
              rw [hgj] at hjtidEq; clear hgj
            fsteps_nogrp; fcall hRd32
            ftactic =>
              have hvjEq := rd32Bv64_u32_of_off (nodeOff + jtidBv * 16) (by bv_omega) hvnja0
              generalize hgvj : rd32Bv64 probBytes (nodeOff + jtidBv * 16).toNat = vjBv
              rw [hgvj] at hvjEq; clear hgvj
            fsteps_nogrp
            · tactic => bv_omega
            · tactic =>
                refine ⟨rfl, by bv_omega, fun i hi hiv => ?_⟩
                by_cases hil : i < j.toNat
                · exact hneJ i hil hiv
                · have hieq : i = j.toNat := by bv_omega
                  subst hieq; rw [hvsj1]; bv_omega
          · tactic => bv_omega
          · tactic =>
              have hjEq : j.toNat = k.toNat := by bv_omega
              rw [hjEq] at hneJ
              refine ⟨rfl, by bv_omega, fun i hi hiv => ?_, fun i₁ i₂ h1 h2 h1v h2v hne => ?_⟩
              · by_cases hil : i < k.toNat
                · exact htargsOk i hil hiv
                · have hieq : i = k.toNat := by bv_omega
                  subst hieq; exact ⟨tn, by rwa [← htkEq], by rw [htsEqR]; exact hvs2⟩
              · by_cases h1l : i₁ < k.toNat <;> by_cases h2l : i₂ < k.toNat
                · exact hndOk i₁ i₂ h1l h2l h1v h2v hne
                · have h2e : i₂ = k.toNat := by bv_omega
                  subst h2e; rw [hvs1]; exact hneJ i₁ h1l h1v
                · have h1e : i₁ = k.toNat := by bv_omega
                  subst h1e; rw [hvs1]; exact Ne.symm (hneJ i₂ h2l h2v)
                · bv_omega
      · tactic =>
          have hkEq : k.toNat = nv.toNat := by bv_omega
          rw [hkEq] at htargsOk hndOk
          exact hDone htargsOk (fun i j hi hj hne => hndOk i j (by omega) (by omega) hi hj hne)

private def pushLoopExpr (probPtr stkPtr poolOff upoBv wpoBv ulenBv spInit capBv : BitVec 64)
    (ci0 : Nat) (Jout : Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun ⟨Jp, ⟨⟩⟩ => .cons (fun ⟨spC, ci, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var ci, Arg.var ulenBv, ()))
        fun ⟨c1, ⟨⟩⟩ =>
        .jnz (Arg.var c1)
          (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var spC, Arg.var capBv, ()))
            fun ⟨c2, ⟨⟩⟩ =>
            .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
              (.let_ (Op.mk (.mul i64) (Arg.var spC, Arg.imm 2, ())) fun ⟨s1, ⟨⟩⟩ =>
                .let_ (Op.mk (.mul i64) (Arg.var s1, Arg.imm 4, ())) fun ⟨s2, ⟨⟩⟩ =>
                  .let_ (Op.mk (.add i64) (Arg.var stkPtr, Arg.var s2, ())) fun ⟨s3, ⟨⟩⟩ =>
                    .let_ (Op.mk (.add i64) (Arg.var upoBv, Arg.var ci, ())) fun ⟨o1, ⟨⟩⟩ =>
                      .let_ (Op.mk (.mul i64) (Arg.var o1, Arg.imm 4, ())) fun ⟨o2, ⟨⟩⟩ =>
                        .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var o2, ())) fun ⟨o3, ⟨⟩⟩ =>
                          .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                            (Arg.var probPtr, Arg.var o3, ()) fun ⟨u1, ⟨⟩⟩ =>
                            .let_ (Op.mk (.trunc 64 32) (Arg.var u1, ())) fun ⟨u1t, ⟨⟩⟩ =>
                              .store (t := i32) (Arg.var u1t) (Arg.var s3)
      (.let_ (Op.mk (.mul i64) (Arg.var spC, Arg.imm 2, ())) fun ⟨t1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var t1, Arg.imm 1, ())) fun ⟨t2, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var t2, Arg.imm 4, ())) fun ⟨t3, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var stkPtr, Arg.var t3, ())) fun ⟨t4, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var wpoBv, Arg.var ci, ())) fun ⟨p1, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var p1, Arg.imm 4, ())) fun ⟨p2, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p2, ())) fun ⟨p3, ⟨⟩⟩ =>
                                              .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                                (Arg.var probPtr, Arg.var p3, ()) fun ⟨w1, ⟨⟩⟩ =>
      .let_ (Op.mk (.trunc 64 32) (Arg.var w1, ())) fun ⟨w1t, ⟨⟩⟩ =>
                                                  .store (t := i32) (Arg.var w1t) (Arg.var t4)
      (.let_ (Op.mk (.add i64) (Arg.var spC, Arg.imm 1, ()))
                                                      fun ⟨spN, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var ci, Arg.imm 1, ()))
                                                        fun ⟨ciN, ⟨⟩⟩ =>
                                                        .jump Jp (Arg.var spN, Arg.var ciN, ())))))
          (.jump Jout (Arg.var spC, ()))) .nil)
    (fun ⟨Jp, ⟨⟩⟩ => .jump Jp (Arg.var spInit, Arg.imm (BitVec.ofNat 64 ci0), ()))

private theorem wp_subst_push_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes certBytes : List UInt8} {Rest : Mem 64 → Prop} {ml2 : Mem 64}
    {poolOff upoBv wpoBv ulenBv spInit capBv : BitVec 64}
    {ci0 : Nat} {nu nw : NodeRec} {stk : List (BitVec 32)} {Jout : Cont [i64]}
    (hv : ProbWireView probBytes prob)
    (hpoolO : poolOff.toNat = prob.hdr.layout.poolOff)
    (hupoE : upoBv.toNat = nu.a0.toNat) (hwpoE : wpoBv.toNat = nw.a0.toNat)
    (hulenE : ulenBv.toNat = nu.a1.toNat) (ha1Eq : nu.a1 = nw.a1)
    (hci0Le : ci0 ≤ nu.a1.toNat) (hcapMax : capBv.toNat ≤ 2048)
    (hspLe : spInit.toNat ≤ capBv.toNat)
    (hpu : nu.a0.toNat + nu.a1.toNat ≤ prob.pool.size)
    (hpw : nw.a0.toNat + nw.a1.toNat ≤ prob.pool.size)
    (hstkLen : stk.length = 2 * capBv.toNat)
    (hm2 : (array (t := i32) (st.workPtr + st.subWorkOff) stk ⋆
        bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml2)
    (hret0Any : ∀ stk' ml', stk'.length = 2 * capBv.toNat →
      (array (t := i32) (st.workPtr + st.subWorkOff) stk' ⋆
        bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml' → Q (0#64, ()) ml')
    (hDone : ∀ (spC : BitVec 64) (stkC : List (BitVec 32)) (ml3 : Mem 64),
      spC.toNat = spInit.toNat + (nu.a1.toNat - ci0) →
      spC.toNat ≤ capBv.toNat → stkC.length = 2 * capBv.toNat →
      (∀ k < spInit.toNat,
        stkC.getD (2 * k) 0#32 = stk.getD (2 * k) 0#32 ∧
        stkC.getD (2 * k + 1) 0#32 = stk.getD (2 * k + 1) 0#32) →
      (∀ k < nu.a1.toNat - ci0,
        ∃ cu cw, prob.pool[nu.a0.toNat + ci0 + k]? = some cu ∧
          prob.pool[nw.a0.toNat + ci0 + k]? = some cw ∧
          (stkC.getD (2 * (spInit.toNat + k)) 0#32).toNat = cu.toNat ∧
          (stkC.getD (2 * (spInit.toNat + k) + 1) 0#32).toNat = cw.toNat) →
      (array (t := i32) (st.workPtr + st.subWorkOff) stkC ⋆
        bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml3 →
      Jout (spC, ()) ml3) :
    wp Γ Q X (pushLoopExpr st.probPtr (st.workPtr + st.subWorkOff) poolOff upoBv wpoBv ulenBv
      spInit capBv ci0 Jout) ml2 := by
  unfold pushLoopExpr
  have hlen60 := hv.len_lt; have hpoolB := hv.pool_bound
  have hci064 : (BitVec.ofNat 64 ci0).toNat = ci0 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  sym =>
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (SubstPushInv st prob probBytes certBytes Rest stk spInit.toNat
          nu.a0.toNat nw.a0.toNat ci0 nu.a1.toNat capBv.toNat)
        (fun (_, ci, ()) _ => nu.a1.toNat - ci.toNat) ?_ ?_
    · ftactic => rintro Jp hJp
      fsteps
      tactic => exact ⟨by omega, by omega, by omega, hspLe,
        stk, hstkLen, fun _ _ => ⟨rfl, rfl⟩, fun _ hk => by omega, hm2⟩
    · ftactic =>
        rintro Jp ⟨spC, ci, ⟨⟩⟩ ml3
          ⟨hci1, hciLe, hspCEq, hspCLe, stkC, hstkCLen, hagreeC, hpushedC, hm3⟩ ihP
        try dsimp only [Blocks.get]
      fsteps_nogrp
      · tactic => exact hret0Any stkC ml3 hstkCLen hm3
      · ftactic =>
          have hciLt : ci.toNat < nu.a1.toNat := by bv_omega
          have ha1N : nu.a1.toNat = nw.a1.toNat := congrArg UInt32.toNat ha1Eq
          have hspCLt : spC.toNat < capBv.toNat := by omega
          have hupC := hv.pool_get (nu.a0.toNat + ci.toNat) (by omega)
          have hwpC := hv.pool_get (nw.a0.toNat + ci.toNat) (by omega)
        fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
        · tactic => bv_omega
        · tactic =>
            have hc0E := rd32Bv64_eq_rd32Bs_of_off probBytes
              (poolOff + (upoBv + ci) * 4)
              (prob.hdr.layout.poolOff + 4 * (nu.a0.toNat + ci.toNat)) (by bv_omega)
            have hc1E := rd32Bv64_eq_rd32Bs_of_off probBytes
              (poolOff + (wpoBv + ci) * 4)
              (prob.hdr.layout.poolOff + 4 * (nw.a0.toNat + ci.toNat)) (by bv_omega)
            have h0Lt : (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 *
              (nu.a0.toNat + ci.toNat))).toNat < 2 ^ 32 :=
              UInt32.toNat_lt_size _
            have h1Lt : (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 *
              (nw.a0.toNat + ci.toNat))).toNat < 2 ^ 32 :=
              UInt32.toNat_lt_size _
            have hci1N : (ci + 1).toNat = ci.toNat + 1 := by bv_omega
            refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega,
              (stkC.set (2 * spC.toNat) (BitVec.truncate 32
                (rd32Bv64 probBytes (poolOff + (upoBv + ci) * 4).toNat))).set (2 * spC.toNat + 1)
                (BitVec.truncate 32 (rd32Bv64 probBytes (poolOff + (wpoBv + ci) * 4).toNat)),
              by simp [hstkCLen], subst_push_step_agree (spC :=
                spC.toNat) (by omega) hagreeC, ?_, ?_⟩
            · rw [hci1N]
              exact subst_push_step_pushed (by omega) hci1 hspCEq hpushedC hupC hwpC
                (by rw [BitVec.toNat_setWidth, hc0E]; exact Nat.mod_eq_of_lt h0Lt)
                (by rw [BitVec.toNat_setWidth, hc1E]; exact Nat.mod_eq_of_lt h1Lt)
            · have hIdx0 : (spC * 2#64 * 4#64).toNat / 4 = 2 * spC.toNat := by bv_omega
              have hIdx1 : ((spC * 2#64 + 1#64) * 4#64).toNat / 4 = 2 * spC.toNat + 1 := by bv_omega
              simpa only [hIdx0, hIdx1] using (by framecalc :
                (array (t := i32) (st.workPtr + st.subWorkOff)
                  ((stkC.set ((spC * 2#64 * 4#64).toNat / 4) (BitVec.truncate 32
                    (rd32Bv64 probBytes (poolOff + (upoBv + ci) * 4).toNat))).set
                    (((spC * 2#64 + 1#64) * 4#64).toNat / 4)
                    (BitVec.truncate 32 (rd32Bv64 probBytes (poolOff + (wpoBv + ci) * 4).toNat))) ⋆
                  bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) _)
      · tactic =>
          have hciEq : ci.toNat = nu.a1.toNat := by bv_omega
          rw [hciEq] at hspCEq hpushedC
          exact hDone spC stkC ml3 hspCEq hspCLe hstkCLen hagreeC hpushedC hm3

private theorem arityCode_eq_of_toUInt16_toNat_eq {a b : ArityCode}
    (h : a.toUInt16.toNat = b.toUInt16.toNat) : a = b := by
  cases a <;> cases b <;> simp [ArityCode.toUInt16] at h ⊢

private theorem wp_let_cmp_ne_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (he : a = b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym =>
    fsteps_nogrp
    tactic => exact he (by assumption)

private theorem wp_let_cmp_eq_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont [i64]}
    (ht : a = b → wp Γ Q X t m) (he : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) t e) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact ht (by assumption)
    · tactic => exact he (by assumption)

private theorem wp_let_cmp_ugt_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont [i64]}
    (ht : b.toNat < a.toNat → wp Γ Q X t m) (he : ¬ b.toNat < a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) t e) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact ht (by assumption)
    · tactic => exact he (by assumption)

private theorem wp_subst_inline1 {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes certBytes : List UInt8} {Rest : Mem 64 → Prop} {ml2 : Mem 64}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid : Nat}
    {nodeOff uBv wBv sp0 capBv budget : BitVec 64} {nu nw : NodeRec}
    {stk : List (BitVec 32)} {Jcomp : Cont [i64]}
    (hv : ProbWireView probBytes prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnodeO : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hcapMax : capBv.toNat ≤ 2048) (hbudLe : (budget - 1).toNat ≤ 4096)
    (hstkLen : stk.length = 2 * capBv.toNat)
    (huLt : (stk.getD (2 * sp0.toNat) 0#32).toNat < prob.nodes.size)
    (hwLt : (stk.getD (2 * sp0.toNat + 1) 0#32).toNat < prob.nodes.size)
    (huExt : uBv.toNat = (stk.getD (2 * sp0.toNat) 0#32).toNat)
    (hwExt : wBv.toNat = (stk.getD (2 * sp0.toNat + 1) 0#32).toNat)
    (hnu : prob.nodes[(stk.getD (2 * sp0.toNat) 0#32).toNat]? = some nu)
    (hnw : prob.nodes[(stk.getD (2 * sp0.toNat + 1) 0#32).toNat]? = some nw)
    (hua0 : nu.a0 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat) 0#32).toNat))
    (hua1 : nu.a1 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat) 0#32).toNat + 4))
    (hwa0 : nw.a0 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat + 1) 0#32).toNat))
    (hwa1 : nw.a1 = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD
      (2 * sp0.toNat + 1) 0#32).toNat + 4))
    (hopEq : nu.op = nw.op) (harEq : nu.ar = nw.ar) (hsidEq : nu.sortId = nw.sortId)
    (ha1 : nu.ar = .inline1)
    (hcont' : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp0.toNat + 1))
    (hm2 : (array (t := i32) (st.workPtr + st.subWorkOff) stk ⋆
        bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml2)
    (hret0W : Q (0#64, ()) ml2)
    (hJcomp : ∀ xs ml',
      SubstWorkInv st prob probBytes certBytes Rest vs targsOff bodyTid instTid capBv.toNat
        (xs.1, budget - 1, ()) ml' → Jcomp xs ml') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (Arg.var (nodeOff + uBv * 16), Arg.imm 4, ())) fun ⟨p1, ⟨⟩⟩ =>
        .call (as :=
          [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var st.probPtr, Arg.var p1, ()) fun ⟨ua1, ⟨⟩⟩ =>
          .let_ (Op.mk (.add i64) (Arg.var (nodeOff + wBv * 16), Arg.imm 4, ())) fun ⟨p2, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var st.probPtr, Arg.var p2, ())
        fun ⟨wa1, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var ua1, Arg.var wa1, ())) fun ⟨c1, ⟨⟩⟩ =>
                .jnz (Arg.var c1) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var sp0, Arg.var capBv, ()))
        fun ⟨c2, ⟨⟩⟩ =>
                    .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
                      (.let_ (Op.mk (.mul i64) (Arg.var sp0, Arg.imm 2, ())) fun ⟨s1, ⟨⟩⟩ =>
                        .let_ (Op.mk (.mul i64) (Arg.var s1, Arg.imm 4, ())) fun ⟨s2, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var (st.workPtr + st.subWorkOff), Arg.var s2, ()))
        fun ⟨s3, ⟨⟩⟩ =>
                            .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var (nodeOff + uBv * 16), ()) fun ⟨uc0, ⟨⟩⟩ =>
                              .let_ (Op.mk (.trunc 64 32) (Arg.var uc0, ())) fun ⟨uc0t, ⟨⟩⟩ =>
                                .store (t := i32) (Arg.var uc0t) (Arg.var s3)
      (.let_ (Op.mk (.mul i64) (Arg.var sp0, Arg.imm 2, ())) fun ⟨t1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var t1, Arg.imm 1, ())) fun ⟨t2, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var t2, Arg.imm 4, ())) fun ⟨t3, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var (st.workPtr + st.subWorkOff), Arg.var t3, ()))
        fun ⟨t4, ⟨⟩⟩ =>
                                          .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var (nodeOff + wBv * 16), ()) fun ⟨wc0, ⟨⟩⟩ =>
      .let_ (Op.mk (.trunc 64 32) (Arg.var wc0, ())) fun ⟨wc0t, ⟨⟩⟩ =>
                                              .store (t := i32) (Arg.var wc0t) (Arg.var t4)
      (.let_ (Op.mk (.add i64) (Arg.var sp0, Arg.imm 1, ())) fun ⟨spN, ⟨⟩⟩ =>
                                                  .jump Jcomp (Arg.var spN, ())))))) ml2 := by
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hua1E := rd32Bv64_u32_of_off (nodeOff + uBv * 16 + 4) (by bv_omega) hua1
      have hwa1E := rd32Bv64_u32_of_off (nodeOff + wBv * 16 + 4) (by bv_omega) hwa1
      generalize hgu1 : rd32Bv64 probBytes (nodeOff + uBv * 16 + 4).toNat = ua1Bv
      generalize hgw1 : rd32Bv64 probBytes (nodeOff + wBv * 16 + 4).toNat = wa1Bv
      rw [hgu1] at hua1E; rw [hgw1] at hwa1E; clear hgu1 hgw1
    fsteps_nogrp
    ftactic =>
      have ha1Eq : nu.a1 = nw.a1 := u32_eq_of_toNat (by bv_omega)
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    tactic =>
      have hc0E := rd32Bv64_u32_of_off (nodeOff + uBv * 16) (by bv_omega) hua0
      have hc1E := rd32Bv64_u32_of_off (nodeOff + wBv * 16) (by bv_omega) hwa0
      have hIdx0 : (sp0 * 2#64 * 4#64).toNat / 4 = 2 * sp0.toNat := by bv_omega
      have hIdx1 : ((sp0 * 2#64 + 1#64) * 4#64).toNat / 4 = 2 * sp0.toNat + 1 := by bv_omega
      refine ⟨by bv_omega, hbudLe,
        (stk.set (2 * sp0.toNat) (BitVec.truncate 32 (rd32Bv64 probBytes
          (nodeOff + uBv * 16).toNat))).set
          (2 * sp0.toNat + 1) (BitVec.truncate 32 (rd32Bv64 probBytes (nodeOff + wBv * 16).toNat)),
        by simp [hstkLen], ?_, ?_⟩
      · rw [show (sp0 + 1).toNat = sp0.toNat + 1 by bv_omega]
        exact subst_inline1_cont hwf htyp (by omega) huLt hwLt hnu hnw hopEq harEq hsidEq ha1 ha1Eq
          (by rw [BitVec.toNat_setWidth, hc0E]; exact Nat.mod_eq_of_lt (UInt32.toNat_lt_size _))
          (by rw [BitVec.toNat_setWidth, hc1E]
              exact Nat.mod_eq_of_lt (UInt32.toNat_lt_size _)) hcont'
      · simpa only [hIdx0, hIdx1] using (by framecalc :
          (array (t := i32) (st.workPtr + st.subWorkOff)
            ((stk.set ((sp0 * 2#64 * 4#64).toNat / 4)
              (BitVec.truncate 32 (rd32Bv64 probBytes (nodeOff + uBv * 16).toNat))).set
              (((sp0 * 2#64 + 1#64) * 4#64).toNat / 4)
              (BitVec.truncate 32 (rd32Bv64 probBytes (nodeOff + wBv * 16).toNat))) ⋆
            bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) _)

private theorem wp_subst_inline2 {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes certBytes : List UInt8} {Rest : Mem 64 → Prop} {ml2 : Mem 64}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid : Nat}
    {nodeOff uBv wBv sp0 capBv budget : BitVec 64} {nu nw : NodeRec}
    {stk : List (BitVec 32)} {Jout : Cont [i64]}
    (hv : ProbWireView probBytes prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnodeO : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hcapMax : capBv.toNat ≤ 2048) (hspLe : sp0.toNat ≤ capBv.toNat)
    (hbudLe : (budget - 1).toNat ≤ 4096) (hstkLen : stk.length = 2 * capBv.toNat)
    (huLt : (stk.getD (2 * sp0.toNat) 0#32).toNat < prob.nodes.size)
    (hwLt : (stk.getD (2 * sp0.toNat + 1) 0#32).toNat < prob.nodes.size)
    (huExt : uBv.toNat = (stk.getD (2 * sp0.toNat) 0#32).toNat)
    (hwExt : wBv.toNat = (stk.getD (2 * sp0.toNat + 1) 0#32).toNat)
    (hnu : prob.nodes[(stk.getD (2 * sp0.toNat) 0#32).toNat]? = some nu)
    (hnw : prob.nodes[(stk.getD (2 * sp0.toNat + 1) 0#32).toNat]? = some nw)
    (hua0 : nu.a0 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat) 0#32).toNat))
    (hua1 : nu.a1 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat) 0#32).toNat + 4))
    (hwa0 : nw.a0 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat + 1) 0#32).toNat))
    (hwa1 : nw.a1 = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD
      (2 * sp0.toNat + 1) 0#32).toNat + 4))
    (hopEq : nu.op = nw.op) (harEq : nu.ar = nw.ar) (hsidEq : nu.sortId = nw.sortId)
    (ha2 : nu.ar = .inline2)
    (hcont' : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp0.toNat + 1))
    (hm2 : (array (t := i32) (st.workPtr + st.subWorkOff) stk ⋆
        bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml2)
    (hret0W : Q (0#64, ()) ml2)
    (hJout : ∀ xs ml',
      SubstWorkInv st prob probBytes certBytes Rest vs targsOff bodyTid instTid capBv.toNat
        (xs.1, budget - 1, ()) ml' → Jout xs ml') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (Arg.var sp0, Arg.imm 2, ())) fun ⟨sp2, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var sp2, Arg.var capBv, ()))
          fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1) (.ret (Arg.imm 0, ()))
            (.let_ (Op.mk (.mul i64) (Arg.var sp0, Arg.imm 2, ())) fun ⟨a1, ⟨⟩⟩ =>
              .let_ (Op.mk (.mul i64) (Arg.var a1, Arg.imm 4, ())) fun ⟨a2, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var (st.workPtr + st.subWorkOff), Arg.var a2, ()))
        fun ⟨a3, ⟨⟩⟩ =>
                  .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                    (Arg.var st.probPtr, Arg.var (nodeOff + uBv * 16), ()) fun ⟨r0, ⟨⟩⟩ =>
                    .let_ (Op.mk (.trunc 64 32) (Arg.var r0, ())) fun ⟨r0t, ⟨⟩⟩ =>
                      .store (t := i32) (Arg.var r0t) (Arg.var a3)
                        (.let_ (Op.mk (.mul i64) (Arg.var sp0, Arg.imm 2, ())) fun ⟨b1, ⟨⟩⟩ =>
                          .let_ (Op.mk (.add i64) (Arg.var b1, Arg.imm 1, ())) fun ⟨b2, ⟨⟩⟩ =>
                            .let_ (Op.mk (.mul i64) (Arg.var b2, Arg.imm 4, ())) fun ⟨b3, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var (st.workPtr + st.subWorkOff), Arg.var b3, ()))
        fun ⟨b4, ⟨⟩⟩ =>
                                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var (nodeOff + wBv * 16), ()) fun ⟨r1, ⟨⟩⟩ =>
                                  .let_ (Op.mk (.trunc 64 32) (Arg.var r1, ())) fun ⟨r1t, ⟨⟩⟩ =>
                                    .store (t := i32) (Arg.var r1t) (Arg.var b4)
      (.let_ (Op.mk (.add i64) (Arg.var sp0, Arg.imm 1, ())) fun ⟨c0, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var c0, Arg.imm 2, ())) fun ⟨c1, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var c1, Arg.imm 4, ())) fun ⟨c2, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var (st.workPtr + st.subWorkOff), Arg.var c2, ()))
        fun ⟨c3, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var (nodeOff + uBv * 16), Arg.imm 4, ())) fun ⟨u4, ⟨⟩⟩ =>
                                                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var u4, ()) fun ⟨r2, ⟨⟩⟩ =>
      .let_ (Op.mk (.trunc 64 32) (Arg.var r2, ())) fun ⟨r2t, ⟨⟩⟩ =>
                                                    .store (t := i32) (Arg.var r2t) (Arg.var c3)
      (.let_ (Op.mk (.add i64) (Arg.var sp0, Arg.imm 1, ())) fun ⟨d0, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var d0, Arg.imm 2, ())) fun ⟨d1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var d1, Arg.imm 1, ())) fun ⟨d2, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var d2, Arg.imm 4, ())) fun ⟨d3, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var (st.workPtr + st.subWorkOff), Arg.var d3, ()))
        fun ⟨d4, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var (nodeOff + wBv * 16), Arg.imm 4, ())) fun ⟨w4, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var w4, ()) fun ⟨r3, ⟨⟩⟩ =>
      .let_ (Op.mk (.trunc 64 32) (Arg.var r3, ())) fun ⟨r3t, ⟨⟩⟩ =>
      .store (t := i32) (Arg.var r3t) (Arg.var d4)
      (.let_ (Op.mk (.add i64) (Arg.var sp0, Arg.imm 2, ())) fun ⟨spN, ⟨⟩⟩ =>
      .jump Jout (Arg.var spN, ()))))))) ml2 := by
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    tactic =>
      have ha0E := rd32Bv64_u32_of_off (nodeOff + uBv * 16) (by bv_omega) hua0
      have hb0E := rd32Bv64_u32_of_off (nodeOff + wBv * 16) (by bv_omega) hwa0
      have ha1E := rd32Bv64_u32_of_off (nodeOff + uBv * 16 + 4) (by bv_omega) hua1
      have hb1E := rd32Bv64_u32_of_off (nodeOff + wBv * 16 + 4) (by bv_omega) hwa1
      have hI0 : (sp0 * 2#64 * 4#64).toNat / 4 = 2 * sp0.toNat := by bv_omega
      have hI1 : ((sp0 * 2#64 + 1#64) * 4#64).toNat / 4 = 2 * sp0.toNat + 1 := by bv_omega
      have hI2 : ((sp0 + 1#64) * 2#64 * 4#64).toNat / 4 = 2 * sp0.toNat + 2 := by bv_omega
      have hI3 : (((sp0 + 1#64) * 2#64 + 1#64) * 4#64).toNat / 4 = 2 * sp0.toNat + 3 := by bv_omega
      have hsp2Le : sp0.toNat + 2 ≤ capBv.toNat := by bv_omega
      refine ⟨by bv_omega, hbudLe,
        (((stk.set (2 * sp0.toNat) (BitVec.truncate 32 (rd32Bv64 probBytes
          (nodeOff + uBv * 16).toNat))).set
          (2 * sp0.toNat + 1) (BitVec.truncate 32 (rd32Bv64 probBytes
            (nodeOff + wBv * 16).toNat))).set
          (2 * sp0.toNat + 2) (BitVec.truncate 32 (rd32Bv64 probBytes
            (nodeOff + uBv * 16 + 4).toNat))).set
          (2 * sp0.toNat + 3) (BitVec.truncate 32 (rd32Bv64 probBytes
            (nodeOff + wBv * 16 + 4).toNat)),
        by simp [hstkLen], ?_, ?_⟩
      · rw [show (sp0 + 2).toNat = sp0.toNat + 2 by bv_omega]
        exact subst_inline2_cont hwf htyp (by omega) huLt hwLt hnu hnw hopEq harEq hsidEq ha2
          (by rw [BitVec.toNat_setWidth, ha0E]; exact Nat.mod_eq_of_lt (UInt32.toNat_lt_size _))
          (by rw [BitVec.toNat_setWidth, hb0E]; exact Nat.mod_eq_of_lt (UInt32.toNat_lt_size _))
          (by rw [BitVec.toNat_setWidth, ha1E]; exact Nat.mod_eq_of_lt (UInt32.toNat_lt_size _))
          (by rw [BitVec.toNat_setWidth, hb1E]
              exact Nat.mod_eq_of_lt (UInt32.toNat_lt_size _)) hcont'
      · simpa only [hI0, hI1, hI2, hI3] using (by framecalc :
          (array (t := i32) (st.workPtr + st.subWorkOff)
            ((((stk.set ((sp0 * 2#64 * 4#64).toNat / 4)
              (BitVec.truncate 32 (rd32Bv64 probBytes (nodeOff + uBv * 16).toNat))).set
              (((sp0 * 2#64 + 1#64) * 4#64).toNat / 4)
              (BitVec.truncate 32 (rd32Bv64 probBytes (nodeOff + wBv * 16).toNat))).set
              (((sp0 + 1#64) * 2#64 * 4#64).toNat / 4)
              (BitVec.truncate 32 (rd32Bv64 probBytes (nodeOff + uBv * 16 + 4).toNat))).set
              ((((sp0 + 1#64) * 2#64 + 1#64) * 4#64).toNat / 4)
              (BitVec.truncate 32 (rd32Bv64 probBytes (nodeOff + wBv * 16 + 4).toNat))) ⋆
            bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) _)

private theorem wp_subst_symapp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes certBytes : List UInt8} {Rest : Mem 64 → Prop} {ml2 : Mem 64}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid : Nat}
    {nodeOff poolOff uBv wBv sp0 capBv budget : BitVec 64} {nu nw : NodeRec}
    {stk : List (BitVec 32)} {Jout : Cont [i64]}
    (hv : ProbWireView probBytes prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnodeO : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoolO : poolOff.toNat = prob.hdr.layout.poolOff)
    (hcapMax : capBv.toNat ≤ 2048) (hspLe : sp0.toNat ≤ capBv.toNat)
    (hbudLe : (budget - 1).toNat ≤ 4096) (hstkLen : stk.length = 2 * capBv.toNat)
    (huLt : (stk.getD (2 * sp0.toNat) 0#32).toNat < prob.nodes.size)
    (hwLt : (stk.getD (2 * sp0.toNat + 1) 0#32).toNat < prob.nodes.size)
    (huExt : uBv.toNat = (stk.getD (2 * sp0.toNat) 0#32).toNat)
    (hwExt : wBv.toNat = (stk.getD (2 * sp0.toNat + 1) 0#32).toNat)
    (hnu : prob.nodes[(stk.getD (2 * sp0.toNat) 0#32).toNat]? = some nu)
    (hnw : prob.nodes[(stk.getD (2 * sp0.toNat + 1) 0#32).toNat]? = some nw)
    (hua0 : nu.a0 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat) 0#32).toNat))
    (hua1 : nu.a1 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat) 0#32).toNat + 4))
    (hwa0 : nw.a0 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat + 1) 0#32).toNat))
    (hwa1 : nw.a1 = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD
      (2 * sp0.toNat + 1) 0#32).toNat + 4))
    (hopEq : nu.op = nw.op) (harEq : nu.ar = nw.ar) (hsidEq : nu.sortId = nw.sortId)
    (haA : nu.ar = .symApp)
    (hcont' : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp0.toNat + 1))
    (hm2 : (array (t := i32) (st.workPtr + st.subWorkOff) stk ⋆
        bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml2)
    (hret0Any : ∀ stk' ml', stk'.length = 2 * capBv.toNat →
      (array (t := i32) (st.workPtr + st.subWorkOff) stk' ⋆
        bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml' → Q (0#64, ()) ml')
    (hJout : ∀ xs ml',
      SubstWorkInv st prob probBytes certBytes Rest vs targsOff bodyTid instTid capBv.toNat
        (xs.1, budget - 1, ()) ml' → Jout xs ml') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var st.probPtr, Arg.var (nodeOff + uBv * 16), ()) fun ⟨upo, ⟨⟩⟩ =>
        .let_ (Op.mk (.add i64) (Arg.var (nodeOff + uBv * 16), Arg.imm 4, ())) fun ⟨p1, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var st.probPtr, Arg.var p1, ())
        fun ⟨ulen, ⟨⟩⟩ =>
            .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
              (Arg.var st.probPtr, Arg.var (nodeOff + wBv * 16), ()) fun ⟨wpo, ⟨⟩⟩ =>
              .let_ (Op.mk (.add i64) (Arg.var (nodeOff + wBv * 16), Arg.imm 4, ())) fun ⟨p4, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var st.probPtr, Arg.var p4, ())
        fun ⟨wlen, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var ulen, Arg.var wlen, ()))
        fun ⟨c1, ⟨⟩⟩ =>
                    .jnz (Arg.var c1) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var ulen, Arg.imm 1, ())) fun ⟨c2, ⟨⟩⟩ =>
                        .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
                          (.let_ (Op.mk (.mul i64) (Arg.var upo, Arg.imm 4, ())) fun ⟨q1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var q1, ())) fun ⟨q2, ⟨⟩⟩ =>
                              .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                (Arg.var st.probPtr, Arg.var q2, ()) fun ⟨us0, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var wpo, Arg.imm 4, ())) fun ⟨r1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var r1, ())) fun ⟨r2, ⟨⟩⟩ =>
                                    .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                      (Arg.var st.probPtr, Arg.var r2, ()) fun ⟨ws0, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var us0, Arg.var ws0, ())) fun ⟨c3, ⟨⟩⟩ =>
                                        .jnz (Arg.var c3) (.ret (Arg.imm 0, ()))
      (pushLoopExpr st.probPtr (st.workPtr + st.subWorkOff) poolOff
                                            upo wpo ulen sp0 capBv 1 Jout)))) ml2 := by
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  have hnnLt := hv.nNodes_lt
  have hret0W : Q (0#64, ()) ml2 := hret0Any stk ml2 hstkLen hm2
  obtain ⟨huGe1, hpu⟩ := pool_bound_of_typed_symApp htyp huLt hnu haA
  obtain ⟨hwGe1, hpw⟩ := pool_bound_of_typed_symApp htyp hwLt hnw (harEq ▸ haA)
  sym =>
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hupoE := rd32Bv64_u32_of_off (nodeOff + uBv * 16) (by bv_omega) hua0
      have hulenE := rd32Bv64_u32_of_off (nodeOff + uBv * 16 + 4) (by bv_omega) hua1
      have hwpoE := rd32Bv64_u32_of_off (nodeOff + wBv * 16) (by bv_omega) hwa0
      have hwlenE := rd32Bv64_u32_of_off (nodeOff + wBv * 16 + 4) (by bv_omega) hwa1
      generalize gup : rd32Bv64 probBytes (nodeOff + uBv * 16).toNat = upoBv
      generalize gul : rd32Bv64 probBytes (nodeOff + uBv * 16 + 4).toNat = ulenBv
      generalize gwp : rd32Bv64 probBytes (nodeOff + wBv * 16).toNat = wpoBv
      generalize gwl : rd32Bv64 probBytes (nodeOff + wBv * 16 + 4).toNat = wlenBv
      rw [gup] at hupoE; rw [gul] at hulenE; rw [gwp] at hwpoE; rw [gwl] at hwlenE
      clear gup gul gwp gwl
    fsteps_nogrp
    · tactic => exact hret0W
    ftactic =>
      have ha1Eq : nu.a1 = nw.a1 := u32_eq_of_toNat (by bv_omega)
      have hup0 := hv.pool_get nu.a0.toNat (by omega)
      have hwp0 := hv.pool_get nw.a0.toNat (by omega)
    fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hus0 := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + upoBv * 4)
        (prob.hdr.layout.poolOff + 4 * nu.a0.toNat) (by bv_omega)
      have hws0 := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + wpoBv * 4)
        (prob.hdr.layout.poolOff + 4 * nw.a0.toNat) (by bv_omega)
      generalize gus0 : rd32Bv64 probBytes (poolOff + upoBv * 4).toNat = us0Bv
      generalize gws0 : rd32Bv64 probBytes (poolOff + wpoBv * 4).toNat = ws0Bv
      rw [gus0] at hus0; rw [gws0] at hws0; clear gus0 gws0
    fsteps_nogrp
    · tactic => exact hret0W
    tactic =>
      have hsymEq : prob.pool[nu.a0.toNat]? = prob.pool[nw.a0.toNat]? := by
        rw [hup0, hwp0]; congr 1; exact u32_eq_of_toNat (by bv_omega)
      exact wp_subst_push_loop (ci0 := 1) hRd32 hv hpoolO hupoE hwpoE hulenE ha1Eq huGe1
        hcapMax hspLe hpu hpw hstkLen hm2 hret0Any
        (fun spC stkC ml3 hspCEq hspCLe hstkCLen hagreeC hpushedC hm3 =>
          hJout (spC, ()) ml3 ⟨hspCLe, hbudLe, stkC, hstkCLen, by
            rw [hspCEq]
            exact subst_finish_symApp hwf htyp hnnLt huLt hwLt hnu hnw hopEq harEq hsidEq
              haA ha1Eq huGe1 hpu hpw hsymEq hagreeC hpushedC hcont', hm3⟩)

private theorem wp_subst_pooled {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes certBytes : List UInt8} {Rest : Mem 64 → Prop} {ml2 : Mem 64}
    {vs : List (Nat × SmtSort)} {targsOff bodyTid instTid : Nat}
    {nodeOff poolOff uBv wBv uw2Bv sp0 capBv budget : BitVec 64} {nu nw : NodeRec}
    {stk : List (BitVec 32)} {Jout : Cont [i64]}
    (hv : ProbWireView probBytes prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnodeO : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoolO : poolOff.toNat = prob.hdr.layout.poolOff)
    (hcapMax : capBv.toNat ≤ 2048) (hspLe : sp0.toNat ≤ capBv.toNat)
    (hbudLe : (budget - 1).toNat ≤ 4096) (hstkLen : stk.length = 2 * capBv.toNat)
    (huLt : (stk.getD (2 * sp0.toNat) 0#32).toNat < prob.nodes.size)
    (hwLt : (stk.getD (2 * sp0.toNat + 1) 0#32).toNat < prob.nodes.size)
    (huExt : uBv.toNat = (stk.getD (2 * sp0.toNat) 0#32).toNat)
    (hwExt : wBv.toNat = (stk.getD (2 * sp0.toNat + 1) 0#32).toNat)
    (huopE : (uw2Bv &&& 65535#64).toNat = nu.op.toNat)
    (hnu : prob.nodes[(stk.getD (2 * sp0.toNat) 0#32).toNat]? = some nu)
    (hnw : prob.nodes[(stk.getD (2 * sp0.toNat + 1) 0#32).toNat]? = some nw)
    (hua0 : nu.a0 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat) 0#32).toNat))
    (hua1 : nu.a1 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat) 0#32).toNat + 4))
    (hwa0 : nw.a0 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat + 1) 0#32).toNat))
    (hwa1 : nw.a1 = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD
      (2 * sp0.toNat + 1) 0#32).toNat + 4))
    (hopEq : nu.op = nw.op) (harEq : nu.ar = nw.ar) (hsidEq : nu.sortId = nw.sortId)
    (haP : nu.ar = .pooled)
    (hcont' : SubstContOk prob certBytes vs targsOff bodyTid instTid stk (sp0.toNat + 1))
    (hm2 : (array (t := i32) (st.workPtr + st.subWorkOff) stk ⋆
        bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml2)
    (hret0Any : ∀ stk' ml', stk'.length = 2 * capBv.toNat →
      (array (t := i32) (st.workPtr + st.subWorkOff) stk' ⋆
        bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml' → Q (0#64, ()) ml')
    (hJout : ∀ xs ml',
      SubstWorkInv st prob probBytes certBytes Rest vs targsOff bodyTid instTid capBv.toNat
        (xs.1, budget - 1, ()) ml' → Jout xs ml') :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var (uw2Bv &&& 65535#64), Arg.imm 160,
        ())) fun ⟨c1, ⟨⟩⟩ =>
        .jnz (Arg.var c1)
      (.let_ (Op.mk (.cmp .ne i64 .bool (by decide))
        (Arg.var (uw2Bv &&& 65535#64), Arg.imm 161, ())) fun ⟨c2, ⟨⟩⟩ =>
            .jnz (Arg.var c2)
              (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                (Arg.var st.probPtr, Arg.var (nodeOff + uBv * 16), ()) fun ⟨upo, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var (nodeOff + uBv * 16), Arg.imm 4, ())) fun ⟨p1, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var st.probPtr, Arg.var p1, ())
        fun ⟨ulen, ⟨⟩⟩ =>
                    .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                      (Arg.var st.probPtr, Arg.var (nodeOff + wBv * 16), ()) fun ⟨wpo, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var (nodeOff + wBv * 16), Arg.imm 4, ())) fun ⟨p4, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var st.probPtr, Arg.var p4, ())
        fun ⟨wlen, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var ulen, Arg.var wlen, ()))
        fun ⟨c3, ⟨⟩⟩ =>
                            .jnz (Arg.var c3) (.ret (Arg.imm 0, ()))
                              (pushLoopExpr st.probPtr (st.workPtr + st.subWorkOff) poolOff
                                upo wpo ulen sp0 capBv 0 Jout))
              (.ret (Arg.imm 0, ())))
          (.ret (Arg.imm 0, ()))) ml2 := by
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound
  have hret0W : Q (0#64, ()) ml2 := hret0Any stk ml2 hstkLen hm2
  have hpu := pool_bound_of_typed_pooled htyp huLt hnu haP
  have hpw := pool_bound_of_typed_pooled htyp hwLt hnw (harEq ▸ haP)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnf : nu.op ≠ NodeOp.forallOp.toUInt16 := by
          intro h; rw [h] at huopE; change (uw2Bv &&& 65535#64).toNat = 160 at huopE; bv_omega
        have hne : nu.op ≠ NodeOp.existsOp.toUInt16 := by
          intro h; rw [h] at huopE; change (uw2Bv &&& 65535#64).toNat = 161 at huopE; bv_omega
      fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
      fcall hRd32; fsteps_nogrp; fcall hRd32
      ftactic =>
        have hupoE := rd32Bv64_u32_of_off (nodeOff + uBv * 16) (by bv_omega) hua0
        have hulenE := rd32Bv64_u32_of_off (nodeOff + uBv * 16 + 4) (by bv_omega) hua1
        have hwpoE := rd32Bv64_u32_of_off (nodeOff + wBv * 16) (by bv_omega) hwa0
        have hwlenE := rd32Bv64_u32_of_off (nodeOff + wBv * 16 + 4) (by bv_omega) hwa1
        generalize gup : rd32Bv64 probBytes (nodeOff + uBv * 16).toNat = upoBv
        generalize gul : rd32Bv64 probBytes (nodeOff + uBv * 16 + 4).toNat = ulenBv
        generalize gwp : rd32Bv64 probBytes (nodeOff + wBv * 16).toNat = wpoBv
        generalize gwl : rd32Bv64 probBytes (nodeOff + wBv * 16 + 4).toNat = wlenBv
        rw [gup] at hupoE; rw [gul] at hulenE; rw [gwp] at hwpoE; rw [gwl] at hwlenE
        clear gup gul gwp gwl
      fsteps_nogrp
      · tactic => exact hret0W
      tactic =>
        have ha1Eq : nu.a1 = nw.a1 := u32_eq_of_toNat (by bv_omega)
        exact wp_subst_push_loop (ci0 := 0) hRd32 hv hpoolO hupoE hwpoE hulenE ha1Eq (Nat.zero_le _)
          hcapMax hspLe hpu hpw hstkLen hm2 hret0Any
          (fun spC stkC ml3 hspCEq hspCLe hstkCLen hagreeC hpushedC hm3 =>
            hJout (spC, ()) ml3 ⟨hspCLe, hbudLe, stkC, hstkCLen, by
              rw [hspCEq, Nat.sub_zero]
              exact subst_finish_pooled hwf htyp huLt hwLt hnu hnw hopEq harEq hsidEq
                haP hnf hne ha1Eq hpu hpw hagreeC hpushedC hcont', hm3⟩)
    all_goals tactic => exact hret0W

private theorem wp_subst_symref_body {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {Rest : Mem 64 → Prop} {ml2 : Mem 64}
    {vs : List (Nat × SmtSort)} {bodyTid instTid : Nat}
    {bpo nv targsOff symOff nodeOff poolOff uBv wBv sp0 capBv budget : BitVec 64}
    {nu : NodeRec} {stk : List (BitVec 32)} {Jnext : Cont [i64]}
    (hv : ProbWireView probBytes prob) (hcv : CertWireView certBytes cert)
    (htyp : ProbTyped prob)
    (hbpoB : bpo.toNat + nv.toNat ≤ prob.pool.size)
    (htargsB : targsOff.toNat + 4 * nv.toNat ≤ certBytes.length)
    (hsymO : symOff.toNat = prob.hdr.layout.symOff)
    (hnodeO : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoolO : poolOff.toNat = prob.hdr.layout.poolOff)
    (hvsLen : vs.length = nv.toNat)
    (hvsGet : ∀ k (hk : k < nv.toNat),
      ∃ vtid vn srec, prob.pool[bpo.toNat + k]? = some vtid ∧
        prob.nodes[vtid.toNat]? = some vn ∧ prob.syms[vn.a0.toNat]? = some srec ∧
        (vs[k]'(by omega)).1 = vn.a0.toNat ∧
        resolveSort prob.sorts srec.retSort.toNat = some (vs[k]'(by omega)).2)
    (hndAll : ∀ i j (hi : i < vs.length) (hj : j < vs.length), i ≠ j →
      (vs[i]'hi).1 ≠ (vs[j]'hj).1)
    (hspLe : sp0.toNat ≤ capBv.toNat) (hbudLe : (budget - 1).toNat ≤ 4096)
    (hstkLen : stk.length = 2 * capBv.toNat)
    (huLt : (stk.getD (2 * sp0.toNat) 0#32).toNat < prob.nodes.size)
    (huExt : uBv.toNat = (stk.getD (2 * sp0.toNat) 0#32).toNat)
    (hwExt : wBv.toNat = (stk.getD (2 * sp0.toNat + 1) 0#32).toNat)
    (hnu : prob.nodes[(stk.getD (2 * sp0.toNat) 0#32).toNat]? = some nu)
    (hua0 : nu.a0 =
      rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * (stk.getD (2 * sp0.toNat) 0#32).toNat))
    (hopS : nu.op = NodeOp.symRef.toUInt16)
    (harS : nu.ar = .symRef)
    (hcont' : SubstContOk prob certBytes vs targsOff.toNat bodyTid instTid stk (sp0.toNat + 1))
    (hm2 : (array (t := i32) (st.workPtr + st.subWorkOff) stk ⋆
        bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml2)
    (hret0W : Q (0#64, ()) ml2)
    (hJnext : ∀ xs ml',
      SubstWorkInv st prob probBytes certBytes Rest vs targsOff.toNat bodyTid instTid capBv.toNat
        (xs.1, budget - 1, ()) ml' → Jnext xs ml') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var st.probPtr, Arg.var (nodeOff + uBv * 16), ()) fun ⟨usym, ⟨⟩⟩ =>
        .let_ (Op.mk (.mul i64) (Arg.var usym, Arg.imm 16, ())) fun ⟨s1, ⟨⟩⟩ =>
          .let_ (Op.mk (.add i64) (Arg.var symOff, Arg.var s1, ())) fun ⟨s2, ⟨⟩⟩ =>
            .let_ (Op.mk (.add i64) (Arg.var s2, Arg.imm 4, ())) fun ⟨s3, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var st.probPtr, Arg.var s3, ())
        fun ⟨sw1, ⟨⟩⟩ =>
                .let_ (Op.mk (.and i64) (Arg.var sw1, Arg.imm 255, ())) fun ⟨skind, ⟨⟩⟩ =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jnext (Arg.var sp0, ())) .nil)
                    fun ⟨Jsk, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var skind, Arg.imm 1, ())) fun ⟨c1, ⟨⟩⟩ =>
                      .jnz (Arg.var c1)
                        (.group (sig := [[i64, i64]])
                          (fun ⟨Jv, ⟨⟩⟩ => .cons (fun ⟨found, idx, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var idx, Arg.var nv, ())) fun ⟨c2, ⟨⟩⟩ =>
                              .jnz (Arg.var c2)
                                (.let_ (Op.mk (.add i64) (Arg.var bpo, Arg.var idx, ()))
                                   fun ⟨o1, ⟨⟩⟩ =>
                                  .let_ (Op.mk (.mul i64) (Arg.var o1, Arg.imm 4, ()))
                                    fun ⟨o2, ⟨⟩⟩ =>
                                    .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var o2, ()))
                                      fun ⟨o3, ⟨⟩⟩ =>
                                      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                        (Arg.var st.probPtr, Arg.var o3, ()) fun ⟨btid, ⟨⟩⟩ =>
                                .group (sig := [[i64]])
                                  (fun _ => .cons (fun ⟨f', ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var idx, Arg.imm 1, ())) fun ⟨idx', ⟨⟩⟩ =>
                                      .jump Jv (Arg.var f', Arg.var idx', ())) .nil)
                                  fun ⟨Jfi, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var btid, Arg.imm 16, ())) fun ⟨b1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var b1, ())) fun ⟨b2, ⟨⟩⟩ =>
                                        .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                          (Arg.var st.probPtr, Arg.var b2, ()) fun ⟨vi, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var vi, Arg.var usym, ())) fun ⟨ce, ⟨⟩⟩ =>
                                            .jnz (Arg.var ce)
      (.let_ (Op.mk (.mul i64) (Arg.var idx, Arg.imm 4, ())) fun ⟨t1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var targsOff, Arg.var t1, ())) fun ⟨t2, ⟨⟩⟩ =>
                                                  .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.certPtr, Arg.var t2, ()) fun ⟨want, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var wBv, Arg.var want, ())) fun ⟨cn, ⟨⟩⟩ =>
                                                      .jnz (Arg.var cn) (.ret (Arg.imm 0, ()))
                                                        (.jump Jfi (Arg.imm 1, ())))
                                              (.jump Jfi (Arg.var found, ())))
      (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var found, Arg.imm 0, ())) fun ⟨cf, ⟨⟩⟩ =>
                                  .jnz (Arg.var cf)
      (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var uBv, Arg.var wBv, ()))
        fun ⟨cuw, ⟨⟩⟩ =>
                                      .jnz (Arg.var cuw) (.ret (Arg.imm 0, ())) (.jump Jsk ()))
                                    (.jump Jsk ()))) .nil)
                          (fun ⟨Jv, ⟨⟩⟩ => .jump Jv (Arg.imm 0, Arg.imm 0, ())))
      (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var uBv, Arg.var wBv, ()))
        fun ⟨cuw, ⟨⟩⟩ =>
                          .jnz (Arg.var cuw) (.ret (Arg.imm 0, ())) (.jump Jsk ()))) ml2 := by
  have hlen60 := hv.len_lt; have hclen60 := hcv.len_lt
  have hsymB := hv.sym_bound; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  have husymLt := subst_symRef_symLt htyp huLt hnu hopS harS
  obtain ⟨usr, husr, husk, _, _, _⟩ := hv.sym_get nu.a0.toNat husymLt
  sym =>
    fcall hRd32
    ftactic =>
      have husEq := rd32Bv64_u32_of_off (nodeOff + uBv * 16) (by bv_omega) hua0
      generalize hgus : rd32Bv64 probBytes (nodeOff + uBv * 16).toNat = usymBv
      rw [hgus] at husEq; clear hgus
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hskEq := rd32Bv64_u8_of_off (symOff + usymBv * 16 + 4) (by bv_omega) husk
      generalize hgsk : rd32Bv64 probBytes (symOff + usymBv * 16 + 4).toNat = sw1Bv
      rw [hgsk] at hskEq; clear hgsk
    fsteps_nogrp
    ftactic =>
      refine wp_join_grp_mem
        (fun _ => SubstWorkInv st prob probBytes certBytes Rest vs targsOff.toNat
          bodyTid instTid capBv.toNat (sp0, budget - 1, ()) ml2) ?_ ?_
    · ftactic => rintro _ hInvS
      fsteps_nogrp
      tactic => exact hInvS
    · ftactic => rintro Jsk hJsk
      fsteps_nogrp
      · -- `skind == SC_SYM_VAR`
        ftactic =>
          have hvarK : usr.kind = .varSym := by
            have h1 : usr.kind.toUInt8.toNat = 1 := by
              rw [← hskEq]; have hc' : sw1Bv &&& 255#64 = 1#64 := by assumption
              rw [hc']; rfl
            cases hsk : usr.kind <;> rw [hsk] at h1 <;> simp [SymKind.toUInt8] at h1
          refine wp_loop_inv (ts := [i64, i64])
            (SubstVarFindInv prob certBytes vs targsOff.toNat nv.toNat nu.a0.toNat
              wBv.toNat ml2)
            (fun (_, idx, ()) _ => nv.toNat - idx.toNat) ?_ ?_
        · ftactic => rintro Jv hJv
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _,
            fun _ _ hi _ => (Nat.not_lt_zero _ hi).elim,
            fun h => absurd rfl h⟩
        · ftactic =>
            rintro Jv ⟨found, idx, ⟨⟩⟩ ml3 ⟨rfl, hidxLe, hnfV, hfV⟩ ihV
            try dsimp only [Blocks.get]
          fsteps_nogrp
          · ftactic =>
              have hidxLt : idx.toNat < nv.toNat := by bv_omega
              obtain ⟨btid, vni, _, hbiP, hvni, _, hvsi1, _⟩ := hvsGet idx.toNat hidxLt
              have hpi := hv.pool_get (bpo.toNat + idx.toNat) (by omega)
              rw [hbiP, Option.some.injEq] at hpi
              have hbtLt : btid.toNat < prob.nodes.size := by
                cases Nat.lt_or_ge btid.toNat prob.nodes.size with
                | inl h => exact h
                | inr h => rw [Array.getElem?_eq_none h] at hvni; cases hvni
              obtain ⟨vni', hvni', hvnia0, _, _, _, _⟩ := hv.node_get btid.toNat hbtLt
              rw [hvni, Option.some.injEq] at hvni'; subst vni'
            fcall hRd32
            ftactic =>
              have hbtEq := rd32Bv64_u32_of_off (poolOff + (bpo + idx) * 4) (by bv_omega) hpi
              generalize hgbt : rd32Bv64 probBytes (poolOff + (bpo + idx) * 4).toNat = btidBv
              rw [hgbt] at hbtEq; clear hgbt
              refine wp_join_grp_mem (fun (f', ()) =>
                SubstVarFindInv prob certBytes vs targsOff.toNat nv.toNat nu.a0.toNat
                  wBv.toNat ml3 (f', idx + 1, ()) ml3) ?_ ?_
            · ftactic => rintro ⟨f', ⟨⟩⟩ hInvF
              fsteps_nogrp
              · tactic => bv_omega
              · tactic => exact hInvF
            · ftactic => rintro Jfi hJfi
              fsteps_nogrp; fcall hRd32
              ftactic =>
                have hviEq := rd32Bv64_u32_of_off (nodeOff + btidBv * 16) (by bv_omega) hvnia0
                generalize hgvi : rd32Bv64 probBytes (nodeOff + btidBv * 16).toNat = viBv
                rw [hgvi] at hviEq; clear hgvi
              fsteps_nogrp
              · fcall hRd32
                ftactic =>
                  have hwantEq := rd32Bv64_eq_rd32Bs_of_off certBytes
                    (targsOff + idx * 4) (targsOff.toNat + 4 * idx.toNat) (by bv_omega)
                  generalize hgwa : rd32Bv64 certBytes (targsOff + idx * 4).toNat = wantBv
                  rw [hgwa] at hwantEq; clear hgwa
                fsteps_nogrp
                tactic =>
                  refine ⟨rfl, by bv_omega, fun h => absurd h (by decide),
                    fun _ => ⟨idx.toNat, hidxLt, by omega, by rw [hvsi1]; bv_omega,
                      by bv_omega⟩⟩
              · tactic =>
                  refine ⟨rfl, by bv_omega, fun hf0 i hi hiv => ?_, hfV⟩
                  by_cases hil : i < idx.toNat
                  · exact hnfV hf0 i hil hiv
                  · have : i = idx.toNat := by bv_omega
                    subst this; rw [hvsi1]; bv_omega
          all_goals ftactic =>
            try first
              | exact hret0W
              | (have hidxEq : idx.toNat = nv.toNat := by bv_omega
                 have huwE : (stk.getD (2 * sp0.toNat) 0#32).toNat =
                     (stk.getD (2 * sp0.toNat + 1) 0#32).toNat := by
                   have hEq : uBv = wBv := by assumption
                   have hN := congrArg BitVec.toNat hEq; omega
                 have hnb : ∀ p ∈ vs, p.1 ≠ nu.a0.toNat := by
                   intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
                   exact hnfV (by assumption) i (by omega) hi
                 exact ⟨hspLe, hbudLe, stk, hstkLen,
                   subst_same_leaf_cont hnu huwE (Or.inl ⟨harS, hopS, hnb⟩) hcont', hm2⟩)
              | (obtain ⟨i, hi, hiv, hvi1, hwi⟩ := hfV (by assumption)
                 obtain ⟨_, vni, sri, _, _, hsri, hvsi1, hvsi2⟩ := hvsGet i hi
                 have hsrEq : usr = sri := by
                   have hvEq : nu.a0.toNat = vni.a0.toNat := by omega
                   rw [hvEq, hsri, Option.some.injEq] at husr; exact husr.symm
                 exact ⟨hspLe, hbudLe, stk, hstkLen,
                   subst_var_bound_cont htyp hndAll hiv hnu hopS harS husr hvarK
                     hvi1 (by rw [hsrEq]; exact hvsi2) (by omega) hcont', hm2⟩)
      · -- `skind ≠ SC_SYM_VAR`: constant `symRef`, requires `u == w`
        fsteps_nogrp
        tactic =>
          have hnv : usr.kind ≠ .varSym := by
            intro h; rw [h] at hskEq
            have h1 : (sw1Bv &&& 255#64).toNat = 1 := by simpa [SymKind.toUInt8] using hskEq
            have hne : sw1Bv &&& 255#64 ≠ 1#64 := by assumption
            exact hne (BitVec.eq_of_toNat_eq h1)
          have huwE : (stk.getD (2 * sp0.toNat) 0#32).toNat =
              (stk.getD (2 * sp0.toNat + 1) 0#32).toNat := by
            have hEq : uBv = wBv := by assumption
            have hN := congrArg BitVec.toNat hEq; omega
          exact ⟨hspLe, hbudLe, stk, hstkLen,
            subst_same_leaf_cont hnu huwE
              (Or.inr (Or.inl ⟨harS, hopS, usr, husr, hnv⟩)) hcont', hm2⟩

private theorem wp_cap_clamp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {swLen : BitVec 64} {Jcap : Cont [i64]}
    (hsub64 : 64 ≤ swLen.toNat)
    (hJcap : ∀ xs : Tup Val [i64],
      8 ≤ xs.1.toNat ∧ xs.1.toNat ≤ 2048 ∧ 8 * xs.1.toNat ≤ swLen.toNat → Jcap xs m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
      (Arg.var (swLen >>> (OfNat.ofNat 3 : Val i64)), Arg.imm 2048, ())) fun ⟨c, ⟨⟩⟩ =>
      .jnz (Arg.var c) (.jump Jcap (Arg.imm 2048, ()))
        (.jump Jcap (Arg.var (swLen >>> (OfNat.ofNat 3 : Val i64)), ()))) m := by
  have hshr : (swLen >>> (OfNat.ofNat 3 : Val i64)).toNat = swLen.toNat / 8 := by
    change (swLen >>> (3 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight]
    exact Nat.shiftRight_eq_div_pow _ 3
  exact wp_let_cmp_ugt_imm
    (fun hgt => hJcap (2048#64, ()) ⟨by decide, by decide, by
      rw [hshr] at hgt; change 2048 < _ at hgt; change 8 * 2048 ≤ _; omega⟩)
    (fun hle => hJcap (swLen >>> (OfNat.ofNat 3 : Val i64), ())
      ⟨by rw [hshr]; omega,
       by rw [hshr] at hle ⊢; change ¬ 2048 < _ at hle; omega,
       by rw [hshr]; omega⟩)

/-- `sc_check_subst_iter` satisfies `scCheckSubstIterSpec`. -/
theorem sc_check_subst_iter_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec) :
    ∀ xs m Q X, scCheckSubstIterSpec xs m Q X →
      Func.wp Γ sc_check_subst_iter_body xs m Q X := by
  rintro ⟨statePtr, bodyTid, instTid, bpo, nv, targsOff, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs, R,
      rfl, hInv, htyp, hbodyLt, hinstLt, hbpoB, htargsB, hbindB, hm, hQ⟩
  unfold Func.wp sc_check_subst_iter_body
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnNodesEq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hInv
  have hwf : ProbDagWf prob := hcdag.1
  have hv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64; have hph := hv.hdr_eq
  have hclen60 := hcv.len_lt
  have hsymB := hv.sym_bound; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  have hnnLt := hv.nNodes_lt
  obtain ⟨vs, hvsLen, hvsDec, hvsGet⟩ := decodeBinderVars_of_bounds hwf nv.toNat bpo.toNat hbindB
  obtain ⟨F, hMemEq⟩ := checkMem_eq_subwork_cells st probBytes certBytes factTerms scopeWs litMapWs
  have hret0 : Q (0#64, ()) mem := hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  rw [hMemEq] at hm
  sym =>
    fsteps_nogrp
    · tactic => exact hret0
    fcall hProbSec; fsteps_nogrp; fcall hProbSec; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hsub64 : 64 ≤ st.subWorkLen.toNat := by bv_omega
      have hsymO := probSecOff_bv64_toNat hph (1 : BitVec 64) (by simp [probSecOff]; omega)
      have hnodeO := probSecOff_bv64_toNat hph (2 : BitVec 64) (by simp [probSecOff]; omega)
      have hpoolO := probSecOff_bv64_toNat hph (3 : BitVec 64) (by simp [probSecOff]; omega)
      generalize hgs : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (1 : BitVec 64).toNat) = symOff
      generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (3 : BitVec 64).toNat) = poolOff
      rw [hgs] at hsymO; rw [hgn] at hnodeO; rw [hgp] at hpoolO; clear hgs hgn hgp
      change symOff.toNat = prob.hdr.layout.symOff at hsymO
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnodeO
      change poolOff.toNat = prob.hdr.layout.poolOff at hpoolO
      refine wp_subst_bind_loop hRd32 hv hcv hnNodesEq hbpoB htargsB hsymO hnodeO hpoolO
        hvsLen hvsGet hm hret0 fun htargsOk hndAll => ?_
      have hbuildArgs : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          ∃ args : M.Args (vs.map Prod.snd),
            ∀ i (hi : i < vs.length),
              evalDagNode (probToDag prob) M ρ (rd32Bs certBytes (targsOff.toNat + 4 * i)).toNat =
                some ⟨(vs[i]'hi).2, argsValGetMap args i hi⟩ := by
        intro M ρ
        let targs : List TermId :=
          List.ofFn (fun i : Fin nv.toNat => rd32Bs certBytes (targsOff.toNat + 4 * i.val))
        have htl : vs.length = targs.length := by simp [targs, hvsLen]
        obtain ⟨args, hargs⟩ := buildBinderArgsVal hwf htyp M ρ vs targs htl (fun i hi => by
          simp only [targs, List.getElem_ofFn]
          exact htargsOk i (by omega) hi)
        exact ⟨args, fun i hi => by
          have h := hargs i hi; simp only [targs, List.getElem_ofFn] at h; exact h⟩
    fsteps_nogrp
    ftactic =>
      refine wp_join_grp_mem
        (fun (capBv, ()) => 8 ≤ capBv.toNat ∧ capBv.toNat ≤ 2048 ∧
          8 * capBv.toNat ≤ st.subWorkLen.toNat) ?_ ?_
    · ftactic =>
        rintro ⟨capBv, ⟨⟩⟩ ⟨hcap8, hcapMax, hcapB⟩
        have hmSub : (region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
            (cell64 st.workPtr st.probPtr ⋆ cell64 (st.workPtr + 16) st.certPtr ⋆
             cell64 (st.workPtr + 32) st.workPtr ⋆ cell64 (st.workPtr + 48) st.nProbNodes ⋆
             cell64 (st.workPtr + 80) st.factOff ⋆ cell64 (st.workPtr + 104) st.subWorkOff ⋆
             cell64 (st.workPtr + 112) st.subWorkLen ⋆ bytes st.probPtr probBytes ⋆
             bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
             F ⋆ R)) mem := by framecalc using hm
        obtain ⟨stk0, hstk0Len, hmStk⟩ := region_carve_array32_frame (cnt := 2 * capBv.toNat)
          (by omega) (Nat.le_of_lt st.subWorkLen.isLt) hmSub
        clear hm hmSub
      fsteps_nogrp
      ftactic =>
        rename_i _m0 pk0 pk0E pk0L _hm0 mInit pk1 pk1E pk1L hmInit
        have hpk1Eq : pk1 = (stk0.set 0 (BitVec.truncate 32 bodyTid)).set 1
            (BitVec.truncate 32 instTid) := by
          rw [pk1E, pk0E]
        have hPack : ∃ (Rest : Mem 64 → Prop),
            (array (t := i32) (st.workPtr + st.subWorkOff) pk1 ⋆
              bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) mInit ∧
            (∀ (stk' : List (BitVec 32)) (ml' : Mem 64), stk'.length = 2 * capBv.toNat →
              (array (t := i32) (st.workPtr + st.subWorkOff) stk' ⋆
                bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆ Rest) ml' →
              (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) ml') :=
          ⟨region (st.workPtr + st.subWorkOff + BitVec.ofNat 64 (4 * (2 * capBv.toNat)))
              (st.subWorkLen.toNat - 4 * (2 * capBv.toNat)) ⋆
            cell64 st.workPtr st.probPtr ⋆ cell64 (st.workPtr + 16) st.certPtr ⋆
            cell64 (st.workPtr + 32) st.workPtr ⋆ cell64 (st.workPtr + 48) st.nProbNodes ⋆
            cell64 (st.workPtr + 80) st.factOff ⋆ cell64 (st.workPtr + 104) st.subWorkOff ⋆
            cell64 (st.workPtr + 112) st.subWorkLen ⋆
            array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ F ⋆ R,
           by framecalc using hmInit,
           fun stk' ml' hl hm' => unfocus_subwork hMemEq hl hcapB (by framecalc using hm')⟩
        obtain ⟨Rest, hmStk4, hUnf⟩ := hPack
        clear hmStk hmInit
        refine wp_loop_inv (ts := [i64, i64])
          (SubstWorkInv st prob probBytes certBytes Rest vs targsOff.toNat
            bodyTid.toNat instTid.toNat capBv.toNat)
          (fun (_, budget, ()) _ => budget.toNat) ?_ ?_
      · ftactic => rintro Jw hJw
        fsteps
        tactic =>
          refine ⟨by bv_omega, by bv_omega, pk1, by rw [pk1L, pk0L, hstk0Len], ?_, hmStk4⟩
          rw [hpk1Eq]
          exact substCont_init (by omega) hnnLt hbodyLt hinstLt
      · ftactic =>
          rintro Jw ⟨sp, budget, ⟨⟩⟩ ml2 hinvW ihW
          rcases hinvW with ⟨hspLe, hbudLe, stk, hstkLen, hcont, hm2⟩
          try dsimp only [Blocks.get]
        fsteps
        · -- `sp > 0 && budget > 0`: popped `(u, w)`, now at `fcall hRd32` for `uw2`
          ftactic =>
            have hspPos : 0 < sp.toNat := by bv_omega
            have hbudPos : 0 < budget.toNat := by bv_omega
            have hspSub : (sp - 1).toNat = sp.toNat - 1 := by bv_omega
            have hbudSub : (budget - 1).toNat = budget.toNat - 1 := by bv_omega
            have hspEq : (sp - 1).toNat + 1 = sp.toNat := by omega
            have hcont' : SubstContOk prob certBytes vs targsOff.toNat bodyTid.toNat
                instTid.toNat stk ((sp - 1).toNat + 1) := by rwa [hspEq]
            obtain ⟨huLt, hwLt⟩ := hcont'.1 (sp - 1).toNat (by omega)
            have hret0W : Q (0#64, ()) ml2 := hQ 0#64 ml2 (Or.inl rfl)
              (hUnf stk ml2 hstkLen hm2) (fun h => absurd h (by decide))
            obtain ⟨nu, hnu, hua0, hua1, huop, huar, husid⟩ :=
              hv.node_get (stk.getD (2 * (sp - 1).toNat) 0#32).toNat huLt
            obtain ⟨nw, hnw, hwa0, hwa1, hwop, hwar, hwsid⟩ :=
              hv.node_get (stk.getD (2 * (sp - 1).toNat + 1) 0#32).toNat hwLt
            have huIdx : ((sp - 1#64) * 2#64 * 4#64).toNat / 4 = 2 * (sp - 1).toNat := by
              bv_omega
            have hwIdx : (((sp - 1#64) * 2#64 + 1#64) * 4#64).toNat / 4 =
                2 * (sp - 1).toNat + 1 := by bv_omega
            have huExt : (BitVec.setWidth 64
                (stk[((sp - 1#64) * 2#64 * 4#64).toNat / 4]'(by omega))).toNat =
                (stk.getD (2 * (sp - 1).toNat) 0#32).toNat := by
              have hlt32 : (stk[2 * (sp - 1).toNat]'(by omega)).toNat < 2 ^ 64 :=
                Nat.lt_trans (BitVec.isLt _) (by decide)
              simp only [huIdx, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some]
            have hwExt : (BitVec.setWidth 64
                (stk[(((sp - 1#64) * 2#64 + 1#64) * 4#64).toNat / 4]'(by omega))).toNat =
                (stk.getD (2 * (sp - 1).toNat + 1) 0#32).toNat := by
              have hlt32 : (stk[2 * (sp - 1).toNat + 1]'(by omega)).toNat < 2 ^ 64 :=
                Nat.lt_trans (BitVec.isLt _) (by decide)
              simp only [hwIdx, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some]
            have huId : (UInt32.ofNat (stk.getD (2 * (sp - 1).toNat) 0#32).toNat).toNat =
                (stk.getD (2 * (sp - 1).toNat) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
            have hwId : (UInt32.ofNat (stk.getD (2 * (sp - 1).toNat + 1) 0#32).toNat).toNat =
                (stk.getD (2 * (sp - 1).toNat + 1) 0#32).toNat := u32_ofNat_toNat (BitVec.isLt _)
            generalize hgu : BitVec.setWidth 64
              (stk[((sp - 1#64) * 2#64 * 4#64).toNat / 4]'(by omega)) = uBv
            generalize hgw : BitVec.setWidth 64
              (stk[(((sp - 1#64) * 2#64 + 1#64) * 4#64).toNat / 4]'(by omega)) = wBv
            rw [hgu] at huExt; rw [hgw] at hwExt; clear hgu hgw
          fcall hRd32
          ftactic =>
            have huopE := rd32Bv64_u16_of_off (nodeOff + uBv * 16 + 8) (by bv_omega) huop
            have huarE := rd32Bv64_hi16_u16_of_off (nodeOff + uBv * 16 + 8) (by bv_omega) huar
            generalize hguw : rd32Bv64 probBytes (nodeOff + uBv * 16 + 8).toNat = uw2Bv
            rw [hguw] at huopE huarE; clear hguw
          fsteps_nogrp
          ftactic =>
            refine wp_join_grp
              (fun (sp', ()) ml' => SubstWorkInv st prob probBytes certBytes Rest vs
                targsOff.toNat bodyTid.toNat instTid.toNat capBv.toNat (sp', budget - 1, ()) ml')
              ?_ ?_
          · ftactic => rintro ⟨sp', ⟨⟩⟩ ml' hInvN
            fsteps_nogrp
            · tactic => bv_omega
            · tactic => exact hInvN
          · ftactic =>
              rintro Jnext hJnext
              refine wp_join_grp_mem
                (fun _ => uw2Bv >>> (16 : BitVec 64) = 5 → uw2Bv &&& 65535#64 ≠ 0) ?_ ?_
            · -- `else if (uar == 0 || uar == 4)` or compound `else`
              ftactic =>
                rintro _ _hNotSym
                clear hret0 hProbSec hvsGet hndAll hbuildArgs hsymB hvsDec hvsLen hph hlen64
                  hclen60 hcv hsymO hsub64
                refine wp_join_grp (fun p ml' => Jnext p ml') (fun _ _ h => h)
                  fun Jnext' hJnext' => ?_
                refine wp_join_grp_mem
                  (fun _ => uw2Bv >>> (16 : BitVec 64) = 0 ∨ uw2Bv >>> (16 : BitVec 64) = 4) ?_ ?_
              · tactic =>
                  rintro _ h04
                  exact wp_let_cmp_ne_ret0 hret0W fun hEq => by
                    have huwE : (stk.getD (2 * (sp - 1).toNat) 0#32).toNat =
                        (stk.getD (2 * (sp - 1).toNat + 1) 0#32).toNat := by
                      have hN := congrArg BitVec.toNat hEq; omega
                    have hleaf : nu.ar = .inline0 ∨ nu.ar = .literal := by
                      rcases h04 with h0 | h4
                      · exact Or.inl ((arityCode_of_toNat huarE.symm).1 (by rw [h0]; rfl))
                      · exact Or.inr ((arityCode_of_toNat huarE.symm).2.2.2.2.1 (by rw [h4]; rfl))
                    exact hJnext' (sp - 1, ()) ml2 (hJnext (sp - 1, ()) ml2
                      ⟨by omega, by omega, stk, hstkLen,
                       subst_same_leaf_cont hnu huwE (Or.inr (Or.inr hleaf)) hcont', hm2⟩)
              · ftactic =>
                  rintro Jleaf hJleaf
                  refine wp_let_cmp_eq_imm (fun h0 => hJleaf () (Or.inl h0)) fun _ =>
                    wp_let_cmp_eq_imm (fun h4 => hJleaf () (Or.inr h4)) fun _ => ?_
                -- Compound `else`: `ww2 == uw2`, `wsid == usid`, `inline1/2/symApp/pooled`
                fsteps_nogrp; fcall hRd32
                ftactic =>
                  have hwopE := rd32Bv64_u16_of_off (nodeOff + wBv * 16 + 8) (by bv_omega) hwop
                  have hwarE := rd32Bv64_hi16_u16_of_off (nodeOff + wBv * 16 + 8) (by bv_omega) hwar
                  generalize hgww : rd32Bv64 probBytes (nodeOff + wBv * 16 + 8).toNat = ww2Bv
                  rw [hgww] at hwopE hwarE; clear hgww
                  refine wp_let_cmp_ne_ret0 hret0W fun hwEqU => ?_
                fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                ftactic =>
                  have hwsE := rd32Bv64_u32_of_off (nodeOff + wBv * 16 + 12) (by bv_omega) hwsid
                  have husE := rd32Bv64_u32_of_off (nodeOff + uBv * 16 + 12) (by bv_omega) husid
                  generalize hgws : rd32Bv64 probBytes (nodeOff + wBv * 16 + 12).toNat = wsidBv
                  generalize hgus : rd32Bv64 probBytes (nodeOff + uBv * 16 + 12).toNat = usidBv
                  rw [hgws] at hwsE; rw [hgus] at husE; clear hgws hgus
                  refine wp_let_cmp_ne_ret0 hret0W fun hwsEqUs => ?_
                  have hopEq : nu.op = nw.op := u16_eq_of_toNat (by rw [← huopE, ← hwopE, hwEqU])
                  have harEq : nu.ar = nw.ar :=
                    arityCode_eq_of_toUInt16_toNat_eq (by rw [← huarE, ← hwarE, hwEqU])
                  have hsidEq : nu.sortId = nw.sortId := u32_eq_of_toNat (by bv_omega)
                  refine wp_join_grp (fun p ml' => Jnext' p ml') (fun _ _ h => h)
                    fun Jcomp hJcomp0 => ?_
                  have hJcomp : ∀ xs ml',
                      SubstWorkInv st prob probBytes certBytes Rest vs targsOff.toNat bodyTid.toNat
                        instTid.toNat capBv.toNat (xs.1, budget - 1, ()) ml' → Jcomp xs ml' :=
                    fun xs ml' h => hJcomp0 xs ml' (hJnext' xs ml' (hJnext xs ml' h))
                  refine wp_let_cmp_eq_imm ?_ ?_
                · -- `inline1`
                  tactic =>
                    intro hEq1
                    exact wp_subst_inline1 hRd32 hv hwf htyp hnodeO hcapMax (by omega) hstkLen
                      huLt hwLt huExt hwExt hnu hnw hua0 hua1 hwa0 hwa1 hopEq harEq hsidEq
                      (arityCode_eq_inline1_of_shr16 huarE hEq1) hcont' hm2 hret0W hJcomp
                · ftactic =>
                    intro _
                    refine wp_join_grp (fun p ml' => Jcomp p ml') (fun _ _ h => h)
                      fun J2 hJ2 => wp_let_cmp_eq_imm ?_ ?_
                  · -- `inline2`
                    tactic =>
                      intro hEq2
                      exact wp_subst_inline2 hRd32 hv hwf htyp hnodeO hcapMax (by omega)
                        (by omega) hstkLen huLt hwLt huExt hwExt hnu hnw hua0 hua1 hwa0 hwa1
                        hopEq harEq hsidEq (arityCode_eq_inline2_of_shr16 huarE hEq2) hcont' hm2
                        hret0W (fun xs ml' h => hJ2 xs ml' (hJcomp xs ml' h))
                  · ftactic =>
                      intro _
                      refine wp_join_grp (fun p ml' => J2 p ml') (fun _ _ h => h)
                        fun J6 hJ6 => wp_let_cmp_eq_imm ?_ ?_
                    · -- `symApp`
                      tactic =>
                        intro hEq6
                        exact wp_subst_symapp hRd32 hv hwf htyp hnodeO hpoolO hcapMax
                          (by omega) (by omega) hstkLen huLt hwLt huExt hwExt hnu hnw
                          hua0 hua1 hwa0 hwa1 hopEq harEq hsidEq
                          (arityCode_eq_symApp_of_shr16 huarE hEq6) hcont' hm2
                          (fun stk' ml' hl hm' => hQ 0#64 ml' (Or.inl rfl)
                            (hUnf stk' ml' hl hm') (fun h => absurd h (by decide)))
                          (fun xs ml' h => hJ6 xs ml' (hJ2 xs ml' (hJcomp xs ml' h)))
                    · ftactic =>
                        intro _
                        refine wp_let_cmp_eq_imm ?_ ?_
                      · -- `pooled` (non-quantifier)
                        tactic =>
                          intro hEq3
                          exact wp_subst_pooled hRd32 hv hwf htyp hnodeO hpoolO hcapMax
                            (by omega) (by omega) hstkLen huLt hwLt huExt hwExt huopE
                            hnu hnw hua0 hua1 hwa0 hwa1 hopEq harEq hsidEq
                            (arityCode_eq_pooled_of_shr16 huarE hEq3) hcont' hm2
                            (fun stk' ml' hl hm' => hQ 0#64 ml' (Or.inl rfl)
                              (hUnf stk' ml' hl hm') (fun h => absurd h (by decide)))
                            (fun xs ml' h => hJ6 xs ml' (hJ2 xs ml' (hJcomp xs ml' h)))
                      · tactic => intro _; exact hret0W
            · -- `if (uar == 5 && uop == 0)` (`symRef`)
              tactic =>
                rintro Jelse hJelse
                refine wp_let_cmp_eq_imm ?_ fun hne5 => hJelse () (fun h5 => absurd h5 hne5)
                intro h5
                refine wp_let_cmp_eq_imm ?_ fun hne0 => hJelse () (fun _ => hne0)
                intro hopEq0
                have hopS : nu.op = NodeOp.symRef.toUInt16 :=
                  u16_eq_of_toNat (by change nu.op.toNat = 0; bv_omega)
                have harS : nu.ar = .symRef :=
                  (arityCode_of_toNat huarE.symm).2.2.2.2.2.1 (congrArg BitVec.toNat h5)
                exact wp_subst_symref_body hRd32 hv hcv htyp hbpoB htargsB hsymO hnodeO hpoolO
                  hvsLen hvsGet hndAll (by omega) (by omega) hstkLen huLt huExt hwExt hnu hua0
                  hopS harS hcont' hm2 hret0W hJnext
        all_goals
          tactic =>
            first
            | exact hQ 0#64 ml2 (Or.inl rfl)
                (hUnf stk ml2 hstkLen hm2) (fun h => absurd h (by decide))
            | (refine hQ 1#64 ml2 (Or.inr rfl)
                (hUnf stk ml2 hstkLen hm2) fun _ M ρ => ?_
               obtain ⟨args, hargs⟩ := hbuildArgs M ρ
               have hsp0 : sp.toNat = 0 := by bv_omega
               rw [hsp0] at hcont
               exact ⟨vs, args, hvsDec, hcont.2 M ρ args hargs
                 fun _ hj => (Nat.not_lt_zero _ hj).elim⟩)
    · tactic => exact fun Jcap hJcap => wp_cap_clamp hsub64 hJcap

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
