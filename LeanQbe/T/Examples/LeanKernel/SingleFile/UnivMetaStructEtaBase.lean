/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Struct-Eta & 1-Field Projection Meta-Theory Core (`SingleFile/UnivMetaStructEtaBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) core foundations closing Wave-E5's
`NoMultiFieldStruct` & `hasEta = false` gap for real `bs_kissat` (`String`, `ByteArray`, `Prod`-
style non-recursive structures):

1. **Semantic Depth-0 Non-Pi Struct Invariant (`DStructDepth0`) & `oc`-General `DepthModel`
   Disjointness (`0` CR, `0` `CtxWfCastB`!):**
   - `DStructDepth0 H M I`, `pi_ne_sort_of_dEnvModel_oc`, `pi_sort_disj_pos_of_dEnvModel_oc`,
     `pi_ne_structDepth0_oc`, `structDepth0_inhab_not_pi_oc`, `structDepth0_not_prop_oc`,
     `nat_not_unitLike_of_dEnvModel_oc`.
2. **Covariant `StructProjEtaEnvOk` & General-`oc` `CtxWfCastB`-Guarded CR Core
   (`CrMetaStructEtaWf`):**
   - `StructProjEtaEnvOk`: captures Lean 4's `init_projs_eta` invariants (`hasProjections`,
     `hasEta`, `oc`, `consts_noLetProj`, `consts_ty_sort`, `ctor` metadata) without
     `NoMultiFieldStruct` or `hasEta = false`;
   - `PiInjCastBWf`, `TypeTransferCastBWf`, `CrMetaStructEtaWf`: general-`oc` `CtxWfCastB`-guarded
     CR core (zero unguarded-`Γ` `→ False` smuggling!).
3. **Two NEW Machine-Checked Upstream Unguarded-`Γ` Obstructions (`0` `sorry`!):**
   - `obstruct_structEtaProjTyped_unguarded_false`: upstream unguarded
     `TcDefEqStructCastBMetaCore.struct_eta_proj_typed` is **PROVABLY `False`** on EVERY closed
     env containing ANY inhabited `hasEta = true` 1-field struct (`String`, `ByteArray`, ...);
   - `obstruct_etaStructRule_unguarded_false`: upstream unguarded
     `WhnfRecCicRulesCastBLinked.eta_struct_rule` is **PROVABLY `False`** on the exact same
     ill-formed context;
   - `ctxWf_rejects_structEta_illformed_ctx`: `CtxWfCastB` and `CtxWf13` reject that context.
4. **Full 11-Constructor `TrExprS` Head Context Conversion INCLUDING `.proj`!**
   - `trProj_ctxConv_prefix_noWf`, `trExprS_ctxConv_head_all`, and `trExprS_ctxConv_head_wf` —
     completely dropping `NoMultiFieldStruct` and `lkExprNoProj`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (hasTypeCastB_lift_closed0
  isDefEqCastB_lift_closed0 isDefEqCastB_mono_u)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaStructEtaBase leaked arch imports: {arch.toList}"

private theorem vLCtxToVCtx_append_se (r1 r2 : List (Option LkName × VLocalDecl)) :
    vLCtxToVCtx (r1 ++ r2) = vLCtxToVCtx r1 ++ vLCtxToVCtx r2 := by
  induction r1 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨_, d⟩
    cases d with
    | vlam _ => simp [vLCtxToVCtx, ih]
    | vlet _ _ => exact ih

private theorem vLCtxLookupBVar_lam_ty_indep_se :
    ∀ (pre : List (Option LkName × VLocalDecl)) (fv? : Option LkName) (A1 A2 : VExpr)
      (tail : List (Option LkName × VLocalDecl)) (i : Nat),
      vLCtxLookupBVar (pre ++ (fv?, .vlam A1) :: tail) i =
        vLCtxLookupBVar (pre ++ (fv?, .vlam A2) :: tail) i
  | [], _, _, _, _, 0 => rfl
  | [], _, _, _, _, _ + 1 => rfl
  | (_, .vlam _) :: _, _, _, _, _, 0 => rfl
  | (_, .vlam _) :: pre, fv?, A1, A2, tail, j + 1 => by
    simp only [List.cons_append, vLCtxLookupBVar]
    rw [vLCtxLookupBVar_lam_ty_indep_se pre fv? A1 A2 tail j]
  | (_, .vlet _ _) :: _, _, _, _, _, 0 => rfl
  | (_, .vlet _ _) :: pre, fv?, A1, A2, tail, j + 1 =>
    vLCtxLookupBVar_lam_ty_indep_se pre fv? A1 A2 tail j

private theorem vLCtxLookupFVar_lam_ty_indep_se :
    ∀ (pre : List (Option LkName × VLocalDecl)) (fv? : Option LkName) (A1 A2 : VExpr)
      (tail : List (Option LkName × VLocalDecl)) (id : LkName),
      vLCtxLookupFVar (pre ++ (fv?, .vlam A1) :: tail) id =
        vLCtxLookupFVar (pre ++ (fv?, .vlam A2) :: tail) id
  | [], none, _, _, _, _ => rfl
  | [], some _, _, _, _, _ => rfl
  | (none, .vlam _) :: pre, fv?, A1, A2, tail, id => by
    simp only [List.cons_append, vLCtxLookupFVar]
    rw [vLCtxLookupFVar_lam_ty_indep_se pre fv? A1 A2 tail id]
  | (some _, .vlam _) :: pre, fv?, A1, A2, tail, id => by
    simp only [List.cons_append, vLCtxLookupFVar]
    rw [vLCtxLookupFVar_lam_ty_indep_se pre fv? A1 A2 tail id]
  | (none, .vlet _ _) :: pre, fv?, A1, A2, tail, id =>
    vLCtxLookupFVar_lam_ty_indep_se pre fv? A1 A2 tail id
  | (some _, .vlet _ _) :: pre, fv?, A1, A2, tail, id => by
    simp only [List.cons_append, vLCtxLookupFVar]
    rw [vLCtxLookupFVar_lam_ty_indep_se pre fv? A1 A2 tail id]

private theorem not_mem_rawPi_pair_empty_se {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {x A : H.Val} {B : H.Val → H.Val} (h : H.mem (H.pair H.empty x) (H.rawPi A B)) : False := by
  have hm : H.mem (H.singleton H.empty) (H.pair H.empty x) := H.mem_insert.mpr (Or.inl rfl)
  obtain ⟨a, _, _, _, hEq⟩ := (H.mem_rawPi.mp h).1 _ hm
  have ha : H.mem (H.singleton a) (H.singleton H.empty) := by
    rw [hEq]; exact H.mem_insert.mpr (Or.inl rfl)
  have hs : H.singleton a = H.empty := H.mem_singleton.mp ha
  exact H.not_mem_empty a (hs ▸ H.mem_singleton.mpr rfl)

private theorem not_mem_rawPi_dType_false_se {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {d : Nat} {car pt A : H.Val} {B : H.Val → H.Val}
    (hpt : H.mem pt car) (h : H.mem (dType H false d car pt) (H.rawPi A B)) : False := by
  let u := H.pair H.empty (H.natVal d)
  let v := H.pair car pt
  have hxEq : dType H false d car pt = H.pair u v := rfl
  rw [hxEq] at h
  have huMem : H.mem (H.singleton u) (H.pair u v) := H.mem_insert.mpr (Or.inl rfl)
  obtain ⟨a, _, _, _, huEq⟩ := (H.mem_rawPi.mp h).1 _ huMem
  have haEq : H.singleton a = u :=
    H.mem_singleton.mp (by rw [huEq]; exact H.mem_insert.mpr (Or.inl rfl))
  have h0Mem : H.mem (H.singleton H.empty) u := H.mem_insert.mpr (Or.inl rfl)
  have haVal : a = H.singleton H.empty := (H.mem_singleton.mp (haEq ▸ h0Mem)).symm
  have hdMem : H.mem (H.insert H.empty (H.singleton (H.natVal d))) u :=
    H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
  have hdEq : H.insert H.empty (H.singleton (H.natVal d)) = H.singleton H.empty := by
    rw [← haVal]; exact H.mem_singleton.mp (haEq ▸ hdMem)
  have hnd : H.natVal d = H.empty :=
    H.mem_singleton.mp (hdEq ▸ H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl)))
  have hu0 : u = H.pair H.empty H.empty := by simp only [u, hnd]
  have huSing : u = H.singleton (H.singleton H.empty) := by rw [← haVal, haEq]
  have huvMem : H.mem (H.insert u (H.singleton v)) (H.pair u v) :=
    H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
  obtain ⟨a', _, z', _, huvEq⟩ := (H.mem_rawPi.mp h).1 _ huvMem
  have hcarEmpty : ∀ (hvu : v = u), False := fun hvu => by
    rw [hu0] at hvu; exact H.not_mem_empty pt ((H.pair_inj hvu).1 ▸ hpt)
  have ha'In : H.mem (H.singleton a') (H.insert u (H.singleton v)) := by
    rw [huvEq]; exact H.mem_insert.mpr (Or.inl rfl)
  rcases H.mem_insert.mp ha'In with h1 | h1
  · have ha'Val : a' = H.singleton H.empty := by
      have hm : H.mem a' (H.singleton (H.singleton H.empty)) := by
        rw [← huSing, ← h1]; exact H.mem_singleton.mpr rfl
      exact H.mem_singleton.mp hm
    have hvIn : H.mem v (H.pair a' z') := by
      rw [← huvEq]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    rcases H.mem_insert.mp hvIn with hv1 | hv1
    · exact hcarEmpty (hv1.trans h1)
    · have hv2 : v = H.insert a' (H.singleton z') := H.mem_singleton.mp hv1
      have ha'v : H.mem (H.singleton H.empty) (H.pair car pt) := by
        rw [← ha'Val]; change H.mem a' v; rw [hv2]; exact H.mem_insert.mpr (Or.inl rfl)
      rcases H.mem_insert.mp ha'v with hc1 | hc1
      · have hce : car = H.empty := H.mem_singleton.mp (hc1 ▸ H.mem_singleton.mpr rfl)
        exact H.not_mem_empty pt (hce ▸ hpt)
      · have hc2 : H.singleton H.empty = H.insert car (H.singleton pt) := H.mem_singleton.mp hc1
        have hce : car = H.empty := H.mem_singleton.mp (hc2.symm ▸ H.mem_insert.mpr (Or.inl rfl))
        exact H.not_mem_empty pt (hce ▸ hpt)
  · have h1' : H.singleton a' = v := H.mem_singleton.mp h1
    have hazIn : H.mem (H.insert a' (H.singleton z')) (H.insert u (H.singleton v)) := by
      rw [huvEq]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    rcases H.mem_insert.mp hazIn with haz1 | haz1
    · have ha'u : H.mem a' (H.singleton (H.singleton H.empty)) := by
        rw [← huSing, ← haz1]; exact H.mem_insert.mpr (Or.inl rfl)
      have ha'Val : a' = H.singleton H.empty := H.mem_singleton.mp ha'u
      exact hcarEmpty (h1'.symm.trans (by rw [ha'Val, huSing]))
    · have haz2 : H.insert a' (H.singleton z') = H.singleton a' :=
        (H.mem_singleton.mp haz1).trans h1'.symm
      have huIn : H.mem u (H.pair a' z') := by
        rw [← huvEq]; exact H.mem_insert.mpr (Or.inl rfl)
      rcases H.mem_insert.mp huIn with hu1 | hu1
      · exact hcarEmpty (h1'.symm.trans hu1.symm)
      · exact hcarEmpty (h1'.symm.trans ((H.mem_singleton.mp hu1).trans haz2).symm)

private def PrefixClosedSe (Δ : List VExpr) (k : Nat) : Prop :=
  ∀ (i : Nat) (hi : i < Δ.length), (Δ[i]'hi).ClosedN (Δ.length - 1 - i + k)

private theorem prefixClosedSe_nil (k : Nat) : PrefixClosedSe [] k :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

private theorem prefixClosedSe_cons {Δ : List VExpr} {k : Nat} {A : VExpr}
    (hΔ : PrefixClosedSe Δ k) (hA : A.ClosedN (Δ.length + k)) :
    PrefixClosedSe (A :: Δ) k := by
  intro i hi
  cases i with
  | zero => simpa using hA
  | succ j =>
    simpa [Nat.sub_sub, Nat.add_comm] using hΔ j (Nat.lt_of_succ_lt_succ hi)

private theorem vLookup_append_ge_se {Δ tail : List VExpr} {i : Nat} {T : VExpr}
    (hl : VLookup (Δ ++ tail) i T) (hi : Δ.length ≤ i) :
    ∃ A, tail[i - Δ.length]? = some A ∧ T = A.liftN (i + 1) 0 := by
  obtain ⟨A, hget, rfl⟩ := (VLookup.iff_getElem? _ _ _).mp hl
  rw [List.getElem?_append_right hi] at hget
  exact ⟨A, hget, rfl⟩

public section

/-! ## 1. `DStructDepth0` & `oc`-General `DepthModel` Disjointness (`0` CR, `0` `CtxWfCastB`!) -/

/-- Semantic depth-0 non-`Prop` non-Pi structure predicate inside `DepthModel`:
holds for every non-recursive 0-param `Sort 1` structure modeled by
`dEnvModel_addInduct_nonRec1FieldType_depth0` (including `String` and `ByteArray` in `bs_kissat`),
and lifts monotonically across every later environment extension! -/
@[expose] def DStructDepth0 {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : VName → List Nat → H.Val) (I : VName) : Prop :=
  ∀ us : List Nat,
    IsDType H (M I us) ∧
    ¬ dIsProp H (M I us) ∧
    dDepth H (M I us) = 0 ∧
    ∀ x, H.mem x (effCar H (M I us)) → ∀ A B, ¬ H.mem x (H.rawPi A B)

theorem dStructDepth0_mono_M {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {M M' : VName → List Nat → H.Val} {I : VName}
    (hS : DStructDepth0 H M I) (hag : ∀ us, M' I us = M I us) :
    DStructDepth0 H M' I := fun us => by rw [hag us]; exact hS us

/-- `oc`-general unconditional `∀ ≠ Sort` disjointness from `DEnvModel` + `DOneCtorProjSem`! -/
theorem pi_ne_sort_of_dEnvModel_oc {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    {U Γ A B w u}
    (hPiS : IsDefEqCastB InBound bud env oc U v Γ (.forallE A B) (.sort w) (.sort u)) : False := by
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  have hVal := (dEval_sound_oc H hcl hM h1c hPiS hρ).1
  have hD := congrArg (dDepth H) hVal
  simp only [dEval, dDepth_dPi] at hD
  have hU0 : ∀ (k : Nat) (hk : InBound k), dDepth H (dU H k hk) = 0 := fun k hk => by
    cases k <;> simp [dU, dDepth_dType]
  have hSort0 : dDepth H (dSort H (w.eval v)) = 0 := by
    unfold dSort; split
    · exact hU0 _ _
    · exact dDepth_dType H false 0 _ _
  rw [hSort0] at hD; exact Nat.succ_ne_zero _ hD

/-- `oc`-general unconditional `pi_sort_disj` for non-`Prop` / out-of-bound sorts (`0` CR!). -/
theorem pi_sort_disj_pos_of_dEnvModel_oc {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    {U Γ e A B w} (hw : w.eval v ≠ 0 ∨ ¬ InBound (w.eval v))
    (h1 : HasTypeCastB InBound bud env oc U v Γ e (.forallE A B))
    (h2 : HasTypeCastB InBound bud env oc U v Γ e (.sort w)) : False := by
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  have hmPi := (dEval_sound_oc H hcl hM h1c h1 hρ).2
  have hmSort := (dEval_sound_oc H hcl hM h1c h2 hρ).2
  dsimp only [dEval] at hmPi hmSort
  by_cases hp : ∀ x, H.mem x (effCar H (dEval H M v ρ A)) →
      effIsProp H (dEval H M v (x :: ρ) B)
  · have hCarPi : effCar H (dPi H (dEval H M v ρ A) (fun x => dEval H M v (x :: ρ) B)) =
        H.singleton H.empty := by
      unfold dPi; rw [ite_eq_left hp]; exact effCar_dProp H _
    rw [hCarPi] at hmPi
    have hxE : dEval H M v ρ e = H.empty := H.mem_singleton.mp hmPi
    rw [hxE] at hmSort
    unfold dSort at hmSort
    split at hmSort
    · next hb =>
      exact not_mem_empty_effCar H (fun ⟨_, hisP⟩ => by
        generalize w.eval v = k at hb hisP
        cases k with
        | zero => exact Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp hisP)
        | succ _ => exact Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp hisP)) hmSort
    · have hCarU : effCar H (dUnit H) = H.singleton (dDefault H) :=
        effCar_dType H (isDType_dUnit H)
      rw [hCarU] at hmSort
      exact dDefault_ne_empty H (H.mem_singleton.mp hmSort).symm
  · have hCarPi : effCar H (dPi H (dEval H M v ρ A) (fun x => dEval H M v (x :: ρ) B)) =
        H.rawPi (effCar H (dEval H M v ρ A)) (fun x => effCar H (dEval H M v (x :: ρ) B)) := by
      rw [effCar_dPi]; unfold dPi; rw [ite_eq_right hp, dCar_dType]
    rw [hCarPi] at hmPi
    unfold dSort at hmSort
    split at hmSort
    · next hb =>
      have hne0 : w.eval v ≠ 0 := hw.elim id (fun h => absurd hb h)
      generalize w.eval v = k at hb hne0 hmSort
      cases k with
      | zero => exact hne0 rfl
      | succ m =>
        rw [effCar_dU H (m + 1) hb] at hmSort
        obtain ⟨_, ⟨isP, d, car, pt, hEq, hpt, _, _⟩, hnotP, _⟩ := H.mem_sep.mp hmSort
        cases isP with
        | true => exact hnotP (hEq ▸ (dIsProp_dType H true d car pt).mpr rfl)
        | false => rw [hEq] at hmPi; exact not_mem_rawPi_dType_false_se H hpt hmPi
    · have hCarU : effCar H (dUnit H) = H.singleton (dDefault H) :=
        effCar_dType H (isDType_dUnit H)
      rw [hCarU] at hmSort
      rw [H.mem_singleton.mp hmSort] at hmPi
      exact not_mem_rawPi_pair_empty_se H hmPi

/-- `oc`-general unconditional `∀ ≠ I` disjointness for any `DStructDepth0` structure `I`
(`0` CR!). -/
theorem pi_ne_structDepth0_oc {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    {I : VName} (hS : DStructDepth0 H M I) {U Γ A B ls u}
    (hEq : IsDefEqCastB InBound bud env oc U v Γ (.forallE A B) (.const I ls) (.sort u)) :
    False := by
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  have hVal := (dEval_sound_oc H hcl hM h1c hEq hρ).1
  have hD := congrArg (dDepth H) hVal
  simp only [dEval, dDepth_dPi] at hD
  rw [(hS _).2.2.1] at hD; exact Nat.succ_ne_zero _ hD

/-- `oc`-general unconditional non-Pi inhabitant disjointness for any `DStructDepth0` structure `I`
(`0` CR, `0` `CtxWf`!): NO term `e` can simultaneously inhabit `I.{ls}` and `∀ A, B`! -/
theorem structDepth0_inhab_not_pi_oc {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    {I : VName} (hS : DStructDepth0 H M I) {U Γ e ls A B}
    (h1 : HasTypeCastB InBound bud env oc U v Γ e (.const I ls))
    (h2 : HasTypeCastB InBound bud env oc U v Γ e (.forallE A B)) : False := by
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  have hmI := (dEval_sound_oc H hcl hM h1c h1 hρ).2
  have hmPi := (dEval_sound_oc H hcl hM h1c h2 hρ).2
  dsimp only [dEval] at hmI hmPi
  have ⟨_, hnp, _, hNotPi⟩ := hS (ls.map (VLevel.eval v))
  by_cases hp : ∀ x, H.mem x (effCar H (dEval H M v ρ A)) →
      effIsProp H (dEval H M v (x :: ρ) B)
  · have hCarPi : effCar H (dPi H (dEval H M v ρ A) (fun x => dEval H M v (x :: ρ) B)) =
        H.singleton H.empty := by
      unfold dPi; rw [ite_eq_left hp]; exact effCar_dProp H _
    rw [hCarPi] at hmPi
    have hxE : dEval H M v ρ e = H.empty := H.mem_singleton.mp hmPi
    rw [hxE] at hmI
    exact not_mem_empty_effCar H (fun ⟨_, hisP⟩ => hnp hisP) hmI
  · have hCarPi : effCar H (dPi H (dEval H M v ρ A) (fun x => dEval H M v (x :: ρ) B)) =
        H.rawPi (effCar H (dEval H M v ρ A)) (fun x => effCar H (dEval H M v (x :: ρ) B)) := by
      rw [effCar_dPi]; unfold dPi; rw [ite_eq_right hp, dCar_dType]
    rw [hCarPi] at hmPi
    exact hNotPi _ hmI _ _ hmPi

/-- `oc`-general unconditional non-`Prop` sort lower bound for any `DStructDepth0` structure `I`:
if `HasTypeCastB ... (.const I ls) (.sort uTy)`, then `uTy.eval v ≠ 0` (`0` CR, `0` `CtxWf`!)! -/
theorem structDepth0_not_prop_oc {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    {I : VName} (hS : DStructDepth0 H M I) {U Γ ls uTy}
    (hT : HasTypeCastB InBound bud env oc U v Γ (.const I ls) (.sort uTy)) :
    uTy.eval v ≠ 0 := by
  intro hz
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  have hm := (dEval_sound_oc H hcl hM h1c hT hρ).2
  dsimp only [dEval] at hm
  rw [hz, dSort_pos H H.inBound_zero, effCar_dU H 0 H.inBound_zero] at hm
  change H.mem (M I (ls.map (VLevel.eval v))) (dPropSet H) at hm
  obtain ⟨d, hEq⟩ := (mem_dPropSet_iff H).mp hm
  have hnp := (hS (ls.map (VLevel.eval v))).2.1
  rw [hEq] at hnp; exact hnp ((dIsProp_dType H true d _ _).mpr rfl)

/-- `oc`-general unconditional proof that `Nat` is NEVER unit-like whenever `M` separates `0`
from `succ 0` (`0` CR, `0` `CtxWf`!)! -/
theorem nat_not_unitLike_of_dEnvModel_oc {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hNat : StdNatPreludeOk bud env) (hNatNe : env.constants vNameNat ≠ none)
    (hSep : M vNameNatZero [] ≠ dApp H (M vNameNatSucc []) (M vNameNatZero []))
    {U Γ} (hUnit : IsUnitLikeCastB InBound bud env oc U v Γ (.const vNameNat [])) : False := by
  have h0 : HasTypeCastB InBound bud env oc U v Γ vNatZero (.const vNameNat []) :=
    hasTypeCastB_lift_closed0 hcl hcur
      (nat_lit_ty_of_stdNat (InBound := InBound) (oc := oc) hNat hNatNe 0 v) trivial
  have h1 : HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc vNatZero) (.const vNameNat []) :=
    hasTypeCastB_lift_closed0 hcl hcur
      (nat_lit_ty_of_stdNat (InBound := InBound) (oc := oc) hNat hNatNe 1 v) trivial
  have hEq := IsUnitLikeCastB.isDefEq hcl hcur hUnit h0 h1
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  have hVal := (dEval_sound_oc H hcl hM h1c hEq hρ).1
  simp only [dEval, vNatZero, vNatSucc, List.map_nil] at hVal
  exact hSep hVal

/-! ## 2. Covariant `StructProjEtaEnvOk` & General-`oc` `CtxWfCastB`-Guarded CR Core -/

/-- Exact `init_projs_eta` & constant-type metadata invariant for environments containing
arbitrary non-recursive structures with `hasProjections = true` and `hasEta = true` (`String`,
`ByteArray`, `Prod`-style structs) — ZERO `NoMultiFieldStruct`, ZERO `hasEta = false`! -/
structure StructProjEtaEnvOk (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  consts_noLetProj : ∀ nm ci, lkenv.find? nm = some ci → lkExprNoLetProj ci.toConstantVal.type
  consts_ty_sort : ∀ nm ci vc,
    lkenv.find? nm = some ci → env.constants (lkNameToVName nm) = some vc →
    ∀ us : List Nat, us.length = vc.uvars → bud.okConst (lkNameToVName nm) us →
      let v0 := fun i => us.getD i 0
      ∃ uTy, InBound (uTy.eval v0) ∧
        HasTypeCastB InBound bud env oc vc.uvars v0 [] vc.type (.sort uTy)
  hasProj_corr : ∀ {sn iv},
    lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    ∃ (decl : VInductDecl) (it : VInductType) (c : VInductCtor) (cNm : LkName)
      (cv : LkConstructorVal),
      decl.types = [it] ∧ it.ctors = [c] ∧ it.indices = [] ∧
      iv.ctors = [cNm] ∧ iv.numIndices = 0 ∧
      lkenv.find? cNm = some (.ctorInfo cv) ∧
      cv.induct = sn ∧ cv.numParams = iv.numParams ∧
      cv.numFields = c.fields.length ∧
      lkNameToVName sn = it.name ∧ lkNameToVName cNm = c.name ∧
      decl.level.IsNotZero ∧
      (∀ us, bud.okConst it.name us → bud.okConst c.name us) ∧
      (∀ us, bud.okConst it.name us → bud.okConst it.name.mkRec (1 :: us))
  hasEta_corr : ∀ {sn iv},
    lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = true →
    iv.hasProjections = true ∧ iv.isRec = false ∧
    ∃ (decl : VInductDecl) (it : VInductType) (c : VInductCtor) (cNm : LkName)
      (cv : LkConstructorVal),
      decl.types = [it] ∧ it.ctors = [c] ∧ it.indices = [] ∧
      decl.isNonRecStruct = true ∧ decl.largeElim = true ∧
      iv.ctors = [cNm] ∧ lkenv.find? cNm = some (.ctorInfo cv) ∧
      cv.induct = sn ∧ cv.numParams = iv.numParams ∧ cv.numFields = c.fields.length ∧
      cv.numParams + cv.numFields < 2 ^ 64 ∧
      lkExprLevelsReduced cv.toConstantVal.type ∧
      cv.toConstantVal.levelParams.length < 2 ^ 64 ∧
      lkNameToVName sn = it.name ∧ lkNameToVName cNm = c.name
  oneCtor_oc : ∀ {sn iv cNm cv idx},
    lkenv.find? sn = some (.inductInfo iv) → iv.ctors = [cNm] →
    lkenv.find? cNm = some (.ctorInfo cv) → iv.isRec = false → idx < cv.numFields →
    oc (lkNameToVName sn) iv.numParams iv.numIndices cv.numFields 0 idx

/-- `CtxWfCastB`-guarded Pi-domain & Pi-codomain injectivity for 19-rule `IsDefEqCastB`
(immune to BOTH the `Sort 8` ceiling on `λ (_ : Sort 7), Sort 7` AND all ill-formed contexts!). -/
@[expose] def PiInjCastBWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop :=
  ∀ {U Γ A1 B1 A2 B2 u s1 s2},
    CtxWfCastB InBound bud env oc U v Γ →
    InBound (u.eval v) → InBound (s1.eval v) → InBound (s2.eval v) →
    HasTypeCastB InBound bud env oc U v Γ A1 (.sort s1) →
    HasTypeCastB InBound bud env oc U v Γ A2 (.sort s2) →
    IsDefEqCastB InBound bud env oc U v Γ (.forallE A1 B1) (.forallE A2 B2) (.sort u) →
    IsDefEqCastB InBound bud env oc U v Γ A1 A2 (.sort s1) ∧
    (∀ a, HasTypeCastB InBound bud env oc U v Γ a A1 →
      ∀ uB1, InBound (uB1.eval v) →
        HasTypeCastB InBound bud env oc U v (A1 :: Γ) B1 (.sort uB1) →
        IsDefEqCastB InBound bud env oc U v Γ (B1.inst a 0) (B2.inst a 0) (.sort uB1))

/-- `CtxWfCastB`-guarded type-uniqueness / type-transfer for 19-rule `IsDefEqCastB`
(strictly generalizes `PiDomTransferCastBWf`, ZERO unguarded-`Γ` `→ False`!). -/
@[expose] def TypeTransferCastBWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop :=
  ∀ {U Γ x y A B},
    CtxWfCastB InBound bud env oc U v Γ →
    HasTypeCastB InBound bud env oc U v Γ x A →
    HasTypeCastB InBound bud env oc U v Γ x B →
    HasTypeCastB InBound bud env oc U v Γ y A →
    HasTypeCastB InBound bud env oc U v Γ y B

/-- **General-`oc` `CtxWfCastB`-Guarded CR Core (`CrMetaStructEtaWf`)**:
upgrades `CrMetaBaseWf` from `oc = False` to arbitrary `oc` (`DeclOneCtorField`, `String`,
`ByteArray`, `Prod`, ...) + `PiInjCastBWf` + `TypeTransferCastBWf` — ZERO unguarded-`Γ` smuggling!
-/
structure CrMetaStructEtaWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop where
  castB_to_13 : ∀ {U Γ e1 e2 A},
    CtxWfCastB InBound bud env oc U v Γ →
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A →
    env.IsDefEq U Γ e1 e2 A
  pi_dom_transfer : PiDomTransferCastBWf InBound bud env oc v
  pi_inj : PiInjCastBWf InBound bud env oc v
  type_transfer : TypeTransferCastBWf InBound bud env oc v
  head_cr :
    (∀ {U Γ e A B w},
      CtxWfCastB InBound bud env oc U v Γ → w.eval v = 0 →
      HasTypeCastB InBound bud env oc U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env oc U v Γ e (.sort w) →
      ∃ u, InBound (u.eval v) ∧
        IsDefEqCastB InBound bud env oc U v Γ (.forallE A B) (.sort w) (.sort u)) ∧
    (∀ {U Γ e A B I ls args},
      CtxWfCastB InBound bud env oc U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env oc U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env oc U v Γ e (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ u' I ls args},
      CtxWfCastB InBound bud env oc U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env oc U v Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ x u1 u2 α1 α2 r1 r2},
      CtxWfCastB InBound bud env oc U v Γ → QuotInitialized env →
      HasTypeCastB InBound bud env oc U v Γ α1 (.sort u1) →
      HasTypeCastB InBound bud env oc U v Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env oc U v Γ α2 (.sort u2) →
      HasTypeCastB InBound bud env oc U v Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound bud env oc U v Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound bud env oc U v Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero)))) ∧
    (∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      CtxWfCastB InBound bud env oc U v Γ →
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound bud env oc U v Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound bud env oc U v Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound bud env oc U v Γ (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound bud env oc U v Γ (idxs1[j]'hj) (idxs2[j]'(by omega)) T))
  ctx_strengthen :
    (∀ {U Γ A e0 T},
      CtxWfCastB InBound bud env oc U v (A :: Γ) →
      HasTypeCastB InBound bud env oc U v (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound bud env oc U v Γ e0 T0) ∧
    (∀ {U Γ A pre pre' e0 T0},
      CtxWf13 env U (A :: Γ) →
      CtxLift pre.length 1 (pre ++ Γ) (pre' ++ A :: Γ) →
      env.HasType U (pre' ++ A :: Γ) (e0.liftN 1 pre.length) (T0.liftN 1 pre.length) →
      env.HasType U (pre ++ Γ) e0 T0)

theorem CrMetaStructEtaWf.to_castBTypeTo13Wf {InBound bud env oc v}
    (C : CrMetaStructEtaWf InBound bud env oc v) :
    CastBTypeTo13Wf InBound bud env oc v :=
  fun hWf _ h => C.castB_to_13 hWf h

theorem CrMetaStructEtaWf.ctxWfCastB_to_ctxWf13 {InBound bud env oc v}
    (C : CrMetaStructEtaWf InBound bud env oc v) {U : Nat} :
    ∀ {Γ : List VExpr}, CtxWfCastB InBound bud env oc U v Γ → CtxWf13 env U Γ
  | [], .nil => .nil
  | _ :: _, .cons hWf _ hA => .cons (C.ctxWfCastB_to_ctxWf13 hWf) (C.castB_to_13 hWf hA)

theorem CrMetaStructEtaWf.pi_sort_disj_of_dEnvModel_oc {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (h1c : DOneCtorProjSem H M oc)
    (C : CrMetaStructEtaWf InBound bud env oc v) {U Γ e A B w}
    (hWf : CtxWfCastB InBound bud env oc U v Γ)
    (h1 : HasTypeCastB InBound bud env oc U v Γ e (.forallE A B))
    (h2 : HasTypeCastB InBound bud env oc U v Γ e (.sort w)) : False := by
  by_cases hw : w.eval v = 0
  · obtain ⟨u, _, hEq⟩ := C.head_cr.1 hWf hw h1 h2
    exact pi_ne_sort_of_dEnvModel_oc H hcl hM h1c hEq
  · exact pi_sort_disj_pos_of_dEnvModel_oc H hcl hM h1c (Or.inl hw) h1 h2

/-! ## 3. Two NEW Machine-Checked Upstream Unguarded-`Γ` Obstructions (`0` `sorry`!) -/

/-- Shared 19-rule vs 13-rule ill-formed context engine parameterized by ANY closed target type
`I` (`I.ClosedN 0`): proves `HasTypeCastB ... tail (.app (.bvar 0) (.bvar 1)) I`, while
`¬ ∃ T, env.HasType 0 tail (.app (.bvar 0) (.bvar 1)) T` AND `¬ CtxWfCastB ... tail`! -/
theorem structEta_illformed_ctx_gap {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hIB : InBoundWf InBound) (hcl : env.Closed) {I : VExpr} (hClI : I.ClosedN 0) :
    let A1 : VExpr := .sort .zero
    let A2 : VExpr := .sort (.max .zero .zero)
    let tail : List VExpr := [.forallE (.forallE A2 (.bvar 3)) I, .forallE A1 (.bvar 2)]
    HasTypeCastB InBound bud env oc 0 v tail (.app (.bvar 0) (.bvar 1)) I ∧
    (∀ T, ¬ env.HasType 0 tail (.app (.bvar 0) (.bvar 1)) T) ∧
    ¬ CtxWf13 env 0 tail ∧
    ¬ CtxWfCastB InBound bud env oc 0 v tail := by
  intro A1 A2 tail
  have hILift : ∀ n k, I.liftN n k = I := fun n k =>
    VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) hClI)
  have hIInst : ∀ a k, I.inst a k = I := fun a k =>
    VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hClI)
  have hInv : ∀ {U : Nat} {Γ : List VExpr} {e1 e2 T : VExpr}, env.IsDefEq U Γ e1 e2 T →
      ∀ (Δ : List VExpr), PrefixClosedSe Δ 2 → Γ = Δ ++ tail →
        ((e1 = .bvar Δ.length ∨ e2 = .bvar Δ.length) →
          T = .forallE (.forallE A2 (.bvar (Δ.length + 4))) I) ∧
        ((e1 = .bvar (Δ.length + 1) ∨ e2 = .bvar (Δ.length + 1)) →
          T = .forallE A1 (.bvar (Δ.length + 4))) ∧
        (e1 ≠ .app (.bvar Δ.length) (.bvar (Δ.length + 1)) ∧
         e2 ≠ .app (.bvar Δ.length) (.bvar (Δ.length + 1))) := by
    intro U Γ e1 e2 T h; induction h with
    | @bvar Γ0 i T0 hl =>
      intro Δ _ hΓ; subst hΓ
      refine ⟨fun hor => ?_, fun hor => ?_, fun hc => (by cases hc), fun hc => (by cases hc)⟩
      · have hi : i = Δ.length := by rcases hor with h | h <;> exact VExpr.bvar.inj h
        subst hi
        obtain ⟨A, hget, rfl⟩ := vLookup_append_ge_se hl (Nat.le_refl _)
        simp only [Nat.sub_self, tail, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; simp [A2, VExpr.liftN, hILift]; omega
      · have hi : i = Δ.length + 1 := by rcases hor with h | h <;> exact VExpr.bvar.inj h
        subst hi
        obtain ⟨A, hget, rfl⟩ := vLookup_append_ge_se hl (Nat.le_succ _)
        simp only [Nat.add_sub_cancel_left, tail, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        subst hget; simp [A1, VExpr.liftN]; omega
    | symm _ ih =>
      intro Δ hΔ hΓ; obtain ⟨h1, h2, h3, h4⟩ := ih Δ hΔ hΓ
      exact ⟨fun h => h1 h.symm, fun h => h2 h.symm, h4, h3⟩
    | trans _ _ ih1 ih2 =>
      intro Δ hΔ hΓ
      obtain ⟨a1, a2, a3, _⟩ := ih1 Δ hΔ hΓ; obtain ⟨b1, b2, _, b4⟩ := ih2 Δ hΔ hΓ
      exact ⟨fun h => h.elim (fun x => a1 (Or.inl x)) (fun x => b1 (Or.inr x)),
        fun h => h.elim (fun x => a2 (Or.inl x)) (fun x => b2 (Or.inr x)), a3, b4⟩
    | sortDF _ _ _ | constDF _ _ _ _ _ _ | lamDF _ _ _ _ | forallEDF _ _ _ _ =>
      intro _ _ _
      exact ⟨fun h => (by rcases h with h | h <;> cases h),
        fun h => (by rcases h with h | h <;> cases h),
        fun h => (by cases h), fun h => (by cases h)⟩
    | @appDF Γ0 f1 f2 a1 a2 A0 B0 _ _ ihf iha =>
      intro Δ hΔ hΓ
      obtain ⟨hf1, _, _, _⟩ := ihf Δ hΔ hΓ; obtain ⟨_, ha2, _, _⟩ := iha Δ hΔ hΓ
      refine ⟨fun h => (by rcases h with h | h <;> cases h),
        fun h => (by rcases h with h | h <;> cases h), fun hc => ?_, fun hc => ?_⟩
      · injection hc with hfe hae
        have hTf := hf1 (Or.inl hfe); injection hTf with hA _
        have hTa := ha2 (Or.inl hae); rw [hA] at hTa
        injection hTa with hX _; simp [A1, A2] at hX
      · injection hc with hfe hae
        have hTf := hf1 (Or.inr hfe); injection hTf with hA _
        have hTa := ha2 (Or.inr hae); rw [hA] at hTa
        injection hTa with hX _; simp [A1, A2] at hX
    | @defeq Γ0 _ _ A0 _ _ hAB _ _ ih =>
      intro Δ hΔ hΓ; subst hΓ
      obtain ⟨h1, h2, h3, h4⟩ := ih Δ hΔ rfl
      refine ⟨fun hor => ?_, fun hor => ?_, h3, h4⟩
      · have hEq := h1 hor; have hCl := (isDefEq_closedN hcl hAB).1
        rw [hEq] at hCl; simp only [VExpr.ClosedN, List.length_append, tail, List.length_cons,
          List.length_nil] at hCl; omega
      · have hEq := h2 hor; have hCl := (isDefEq_closedN hcl hAB).1
        rw [hEq] at hCl; simp only [VExpr.ClosedN, List.length_append, tail, List.length_cons,
          List.length_nil] at hCl; omega
    | @beta Γ0 A0 b a B0 _ hA _ ha _ ihb iha =>
      intro Δ hΔ hΓ; subst hΓ
      have hAΔ : PrefixClosedSe (A0 :: Δ) 2 :=
        prefixClosedSe_cons hΔ (by simpa [tail] using (isDefEq_closedN hcl hA).1)
      obtain ⟨hb1, hb2, hb3, _⟩ := ihb (A0 :: Δ) hAΔ rfl
      obtain ⟨ha1, ha2, ha3, _⟩ := iha Δ hΔ rfl
      have hNoA0 : A0 ≠ .forallE (.forallE A2 (.bvar (Δ.length + 4))) I ∧
          A0 ≠ .forallE A1 (.bvar (Δ.length + 4)) := by
        have hCl := (isDefEq_closedN hcl hA).1
        exact ⟨fun h => by rw [h] at hCl; simp [VExpr.ClosedN, tail] at hCl; omega,
          fun h => by rw [h] at hCl; simp [VExpr.ClosedN, tail] at hCl; omega⟩
      refine ⟨fun hor => ?_, fun hor => ?_, fun hc => (by cases hc), fun hc => ?_⟩
      · rcases hor with h | h; · cases h
        cases b with
        | bvar j =>
          cases j with
          | zero =>
            simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h
            exact absurd (ha1 (Or.inl h)) hNoA0.1
          | succ k =>
            simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel] at h
            injection h with hk; subst hk
            rw [hb1 (Or.inl rfl)]; simp [A2, VExpr.inst, hIInst]
        | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at h
      · rcases hor with h | h; · cases h
        cases b with
        | bvar j =>
          cases j with
          | zero =>
            simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h
            exact absurd (ha2 (Or.inl h)) hNoA0.2
          | succ k =>
            simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel] at h
            injection h with hk; subst hk
            rw [hb2 (Or.inl rfl)]; simp [A1, VExpr.inst]
        | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at h
      · cases b with
        | bvar j =>
          cases j with
          | zero =>
            simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
            exact ha3 hc
          | succ _ => simp [VExpr.inst] at hc
        | app bf ba =>
          simp only [VExpr.inst] at hc; injection hc with hbf hba
          cases bf with
          | bvar j =>
            cases j with
            | zero =>
              simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hbf
              exact absurd (ha1 (Or.inl hbf)) hNoA0.1
            | succ k =>
              simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel] at hbf
              injection hbf with hk; subst hk
              cases ba with
              | bvar m =>
                cases m with
                | zero =>
                  simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hba
                  exact absurd (ha2 (Or.inl hba)) hNoA0.2
                | succ r =>
                  simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel] at hba
                  injection hba with hr; subst hr; exact hb3 rfl
              | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at hba
          | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at hbf
        | sort _ | const _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at hc
    | eta _ _ ih _ =>
      intro Δ hΔ hΓ; obtain ⟨h1, h2, h3, _⟩ := ih Δ hΔ hΓ
      exact ⟨fun hor => hor.elim (fun h => by cases h) (fun h => h1 (Or.inl h)),
        fun hor => hor.elim (fun h => by cases h) (fun h => h2 (Or.inl h)),
        ⟨(fun h => by cases h), h3⟩⟩
    | @proofIrrel Γ0 p _ _ hp _ _ _ ih1 ih2 =>
      intro Δ hΔ hΓ; subst hΓ
      obtain ⟨a1, a2, a3, _⟩ := ih1 Δ hΔ rfl; obtain ⟨b1, b2, b3, _⟩ := ih2 Δ hΔ rfl
      refine ⟨fun hor => ?_, fun hor => ?_, a3, b3⟩
      · have hEq := hor.elim (fun x => a1 (Or.inl x)) (fun x => b1 (Or.inl x))
        have hCl := (isDefEq_closedN hcl hp).1
        rw [hEq] at hCl; simp only [VExpr.ClosedN, List.length_append, tail, List.length_cons,
          List.length_nil] at hCl; omega
      · have hEq := hor.elim (fun x => a2 (Or.inl x)) (fun x => b2 (Or.inl x))
        have hCl := (isDefEq_closedN hcl hp).1
        rw [hEq] at hCl; simp only [VExpr.ClosedN, List.length_append, tail, List.length_cons,
          List.length_nil] at hCl; omega
    | @extra Γ0 df ls hdf _ _ =>
      intro Δ _ hΓ; have hCl := hcl.2 df hdf
      have hClL := VExpr.closedN_instL (ls := ls) hCl.1.2
      have hClR := VExpr.closedN_instL (ls := ls) hCl.2.1.2
      refine ⟨fun hor => ?_, fun hor => ?_, fun hc => ?_, fun hc => ?_⟩
      · rcases hor with h | h
        · rw [h] at hClL; exact absurd hClL (Nat.not_lt_zero _)
        · rw [h] at hClR; exact absurd hClR (Nat.not_lt_zero _)
      · rcases hor with h | h
        · rw [h] at hClL; exact absurd hClL (Nat.not_lt_zero _)
        · rw [h] at hClR; exact absurd hClR (Nat.not_lt_zero _)
      · rw [hc] at hClL; exact absurd hClL.1 (Nat.not_lt_zero _)
      · rw [hc] at hClR; exact absurd hClR.1 (Nat.not_lt_zero _)
  -- Construct 19-rule `HasTypeCastB ... tail (.app (.bvar 0) (.bvar 1)) I`:
  have hB1 : InBound (VLevel.eval v (.succ .zero)) := hIB.2.1
  have h0 : HasTypeCastB InBound bud env oc 0 v tail (.bvar 0)
      (.forallE (.forallE A2 (.bvar 4)) I) := by
    have hl : VLookup tail 0 ((VExpr.forallE (.forallE A2 (.bvar 3)) I).liftN 1 0) := .zero
    simpa [HasTypeCastB, A2, VExpr.liftN, hILift] using
      IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
        (U := 0) (v := v) hl
  have h1 : HasTypeCastB InBound bud env oc 0 v tail (.bvar 1) (.forallE A1 (.bvar 4)) := by
    have hl : VLookup tail 1 ((VExpr.forallE A1 (.bvar 2)).liftN 2 0) := .succ .zero
    simpa [HasTypeCastB, A1, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
        (U := 0) (v := v) hl
  have hA1S : HasTypeCastB InBound bud env oc 0 v tail A1 (.sort (.succ .zero)) :=
    .sortDF trivial trivial (VLevel.equiv_refl _) hB1
  have hA21 : IsDefEqCastB InBound bud env oc 0 v tail A2 A1 (.sort (.succ .zero)) :=
    .symm (.sortDF trivial ⟨trivial, trivial⟩ (fun _ => by simp [VLevel.eval]) hB1)
  have hA21' : IsDefEqCastB InBound bud env oc 0 v (A2 :: tail) A2 A1 (.sort (.succ .zero)) :=
    .symm (.sortDF trivial ⟨trivial, trivial⟩ (fun _ => by simp [VLevel.eval]) hB1)
  have hEta : IsDefEqCastB InBound bud env oc 0 v tail
      (.lam A1 (.app (.bvar 2) (.bvar 0))) (.bvar 1) (.forallE A1 (.bvar 4)) := .eta hB1 h1 hA1S
  have hB2 : HasTypeCastB InBound bud env oc 0 v (A2 :: tail) (.bvar 2)
      (.forallE A1 (.bvar 5)) := by
    have hl : VLookup (A2 :: tail) 2 ((VExpr.forallE A1 (.bvar 2)).liftN 3 0) := .succ (.succ .zero)
    simpa [HasTypeCastB, A1, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
        (U := 0) (v := v) hl
  have hBody2 : HasTypeCastB InBound bud env oc 0 v (A2 :: tail) (.app (.bvar 2) (.bvar 0))
      (.bvar 4) := by
    have ha : HasTypeCastB InBound bud env oc 0 v (A2 :: tail) (.bvar 0) A1 :=
      .defeq hB1 hA21' (.bvar .zero)
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hB2 ha
  have hLam2 : HasTypeCastB InBound bud env oc 0 v tail
      (.lam A1 (.app (.bvar 2) (.bvar 0))) (.forallE A2 (.bvar 4)) := by
    have hL := IsDefEqCastB.lamDF hB1 hA21 hBody2
    exact .trans (.symm hL) hL
  have h1A2 : HasTypeCastB InBound bud env oc 0 v tail (.bvar 1) (.forallE A2 (.bvar 4)) := by
    have hc := IsDefEqCastB.defeq_cast hEta hLam2
    exact .trans (.symm hc) hc
  have hApp19 : HasTypeCastB InBound bud env oc 0 v tail (.app (.bvar 0) (.bvar 1)) I := by
    simpa [HasTypeCastB, hIInst] using IsDefEqCastB.appDF h0 h1A2
  refine ⟨hApp19, fun T hT => (hInv hT [] (prefixClosedSe_nil 2) rfl).2.2.1 rfl, fun hW => ?_,
    fun hW => ?_⟩
  · have hcl1 := ctxWf13_closedN hcl hW 1 (by simp [tail])
    simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, List.length_cons,
      List.length_nil, VExpr.ClosedN] at hcl1; omega
  · have hcl1 := ctxWfCastB_closedN hcl hW 1 (by simp [tail])
    simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, List.length_cons,
      List.length_nil, VExpr.ClosedN] at hcl1; omega

/-- **NEW Wave-E6 Machine-Checked Obstruction 1 (`obstruct_structEtaProjTyped_unguarded_false`):**
For EVERY closed environment `(env, lkenv)` containing ANY `hasEta = true` 0-param structure `indNm`
with `cv.numFields ≥ 1` and an inhabited closed constructor application `ownS`, **upstream unguarded
`TcDefEqStructCastBMetaCore.struct_eta_proj_typed` (hence `TcDefEqStructCastBMetaCore` itself!) is
PROVABLY `False`!** Proves `CtxWfCastB` (or 19-rule `TrExprCastB`) is mathematically necessary! -/
theorem obstruct_structEtaProjTyped_unguarded_false {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {indNm ctorNm : LkName} {iv : LkInductiveVal} {cv : LkConstructorVal}
    {fields : List LkExpr} {ownS' : VExpr}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hFindI : lkenv.find? indNm = some (.inductInfo iv)) (hEta : iv.hasEta = true)
    (hFindC : lkenv.find? ctorNm = some (.ctorInfo cv)) (hInd : cv.induct = indNm)
    (hNp : cv.numParams = 0) (hNfPos : 0 < cv.numFields) (hFLen : fields.length = cv.numFields)
    (hNoLP : lkExprNoLetProj (fields.foldl .app (.const ctorNm [])))
    (hTrS0 : TrExprS env lkenv [] .empty (fields.foldl .app (.const ctorNm [])) ownS')
    (hST0 : HasTypeCastB InBound bud env oc 0 v [] ownS' (.const (lkNameToVName indNm) [])) :
    ¬ TcDefEqStructCastBMetaCore InBound bud env oc lkenv v := by
  intro hm
  let I : VExpr := .const (lkNameToVName indNm) []
  let A1 : VExpr := .sort .zero
  let A2 : VExpr := .sort (.max .zero .zero)
  let tail : List VExpr := [.forallE (.forallE A2 (.bvar 3)) I, .forallE A1 (.bvar 2)]
  let Δ : VLCtx := ⟨[(none, .vlam (.forallE (.forallE A2 (.bvar 3)) I)),
                     (none, .vlam (.forallE A1 (.bvar 2)))]⟩
  obtain ⟨hApp19, hNo13, _, _⟩ := structEta_illformed_ctx_gap (InBound := InBound) (bud := bud)
    (oc := oc) (v := v) hIB hcl (I := I) trivial
  have hTrT : TrExprS env lkenv [] Δ (.app (.bvar 0) (.bvar 1)) (.app (.bvar 0) (.bvar 1)) :=
    .app (.bvar rfl) (.bvar rfl)
  have hTrS : TrExprS env lkenv [] Δ (fields.foldl .app (.const ctorNm [])) ownS' := by
    have hweaken : ∀ {Δ1 Δ2 : VLCtx} {e : LkExpr} {e' : VExpr},
        lkExprNoLetProj e →
        (∀ i v, Δ1.lookupBVar i = some v → Δ2.lookupBVar i = some v) →
        (∀ id v, Δ1.lookupFVar id = some v → Δ2.lookupFVar id = some v) →
        TrExprS env lkenv [] Δ1 e e' → TrExprS env lkenv [] Δ2 e e' := by
      intro Δ1 Δ2 e e' hnp hbv hfv htr
      induction htr generalizing Δ2 with
      | bvar hl => exact .bvar (hbv _ _ hl)
      | fvar hl => exact .fvar (hfv _ _ hl)
      | sort h => exact .sort h
      | const h => exact .const h
      | app _ _ ih1 ih2 => exact .app (ih1 hnp.1 hbv hfv) (ih2 hnp.2 hbv hfv)
      | lam _ _ ih1 ih2 =>
        refine .lam (ih1 hnp.1 hbv hfv) (ih2 hnp.2 ?_ ?_)
        · intro i v0 hl; cases i with
          | zero => exact hl
          | succ j =>
            simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar, Option.map_eq_some_iff]
              at hl ⊢
            obtain ⟨w, hw, rfl⟩ := hl
            exact ⟨w, hbv j w hw, rfl⟩
        · intro id v0 hl
          simp only [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar, Option.map_eq_some_iff]
            at hl ⊢
          obtain ⟨w, hw, rfl⟩ := hl
          exact ⟨w, hfv id w hw, rfl⟩
      | forallE _ _ ih1 ih2 =>
        refine .forallE (ih1 hnp.1 hbv hfv) (ih2 hnp.2 ?_ ?_)
        · intro i v0 hl; cases i with
          | zero => exact hl
          | succ j =>
            simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar, Option.map_eq_some_iff]
              at hl ⊢
            obtain ⟨w, hw, rfl⟩ := hl
            exact ⟨w, hbv j w hw, rfl⟩
        · intro id v0 hl
          simp only [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar, Option.map_eq_some_iff]
            at hl ⊢
          obtain ⟨w, hw, rfl⟩ := hl
          exact ⟨w, hfv id w hw, rfl⟩
      | letE _ _ _ _ _ => exact False.elim hnp
      | lit => exact .lit
      | mdata _ ih => exact .mdata (ih hnp hbv hfv)
      | proj _ _ _ => exact False.elim hnp
    exact hweaken hNoLP (fun _ _ h => by simp [VLCtx.empty, VLCtx.lookupBVar, vLCtxLookupBVar] at h)
      (fun _ _ h => by simp [VLCtx.empty, VLCtx.lookupFVar, vLCtxLookupFVar] at h) hTrS0
  have hClS : ownS'.ClosedN 0 := (hST0.closedN hcl).1
  have hST : HasTypeCastB InBound bud env oc 0 v Δ.toVCtx ownS' I := by
    have hL := IsDefEqCastB.liftN hcl hcur (CtxLift.zero (Δ := Δ.toVCtx) rfl) hST0
    simpa [HasTypeCastB, List.append_nil, VExpr.liftN_closed hClS, I, VExpr.liftN] using hL
  have hΔv : Δ.toVCtx = tail := rfl
  obtain ⟨pr', _, hTrP, _⟩ := hm.struct_eta_proj_typed (params := []) (fields := fields)
    hFindC hInd ⟨iv, hFindI, hEta⟩ hTrT hTrS rfl hNp.symm hFLen (hΔv ▸ hApp19) hST 0 (by omega)
  cases hTrP with
  | proj hte hT13 _ =>
    cases hte with
    | app hf ha =>
      cases hf with | bvar hbf =>
      cases ha with | bvar hba =>
      simp [VLCtx.lookupBVar, Δ, vLCtxLookupBVar] at hbf hba
      subst hbf; subst hba
      exact hNo13 _ hT13

/-- **NEW Wave-E6 Machine-Checked Obstruction 2 (`obstruct_etaStructRule_unguarded_false`):**
For EVERY closed environment `(env, lkenv)` containing ANY `hasEta = true` 0-param structure `indNm`
with `structEtaDefEq? = some df` and `cv.numFields ≥ 1`, **upstream unguarded
`WhnfRecCicRulesCastBLinked.eta_struct_rule` (hence `WhnfRecCicRulesCastBLinked` itself!) is
PROVABLY `False`!** Proves `CtxWfCastB` is mathematically necessary for `eta_struct_rule` too! -/
theorem obstruct_etaStructRule_unguarded_false {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {indNm cNm0 : LkName} {iv : LkInductiveVal} {cv0 : LkConstructorVal}
    {decl : VInductDecl} {it : VInductType} {df : VDefEq} {w : VLevel}
    (hIB : InBoundWf InBound) (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hFindI : lkenv.find? indNm = some (.inductInfo iv)) (hIvNm : iv.toConstantVal.name = indNm)
    (hCtors0 : iv.ctors = [cNm0]) (hFindC0 : lkenv.find? cNm0 = some (.ctorInfo cv0))
    (hNfPos : 0 < cv0.numFields)
    (hTs : decl.types = [it]) (hItNm : it.name = lkNameToVName indNm)
    (hAllDF : ∀ d ∈ decl.allDefEqs, env.defeqs d) (hEta : decl.structEtaDefEq? = some df)
    (hBw : InBound (w.eval v))
    (hITy0 : HasTypeCastB InBound bud env oc 0 v [] (.const (lkNameToVName indNm) []) (.sort w)) :
    ¬ WhnfRecCicRulesCastBLinked InBound bud env oc lkenv v := by
  intro hr
  let I : VExpr := .const (lkNameToVName indNm) []
  let A1 : VExpr := .sort .zero
  let A2 : VExpr := .sort (.max .zero .zero)
  let tail : List VExpr := [.forallE (.forallE A2 (.bvar 3)) I, .forallE A1 (.bvar 2)]
  let Δ : VLCtx := ⟨[(none, .vlam (.forallE (.forallE A2 (.bvar 3)) I)),
                     (none, .vlam (.forallE A1 (.bvar 2)))]⟩
  obtain ⟨hApp19, hNo13, _, _⟩ := structEta_illformed_ctx_gap (InBound := InBound) (bud := bud)
    (oc := oc) (v := v) hIB hcl (I := I) trivial
  obtain ⟨ctorNm, cv, hCtors, hFindC, _, _, _, hRule⟩ :=
    hr.eta_struct_rule (hIvNm ▸ hFindI) ⟨it, hTs, hIvNm ▸ hItNm⟩ hAllDF hEta
  rw [hCtors0] at hCtors; injection hCtors with hCNmEq; subst hCNmEq
  rw [hFindC0] at hFindC; injection hFindC with hInfo; injection hInfo with hCvEq; subst hCvEq
  have hITy : HasTypeCastB InBound bud env oc 0 v Δ.toVCtx I (.sort w) := by
    have hL := IsDefEqCastB.liftN hcl hcur (CtxLift.zero (Δ := Δ.toVCtx) rfl) hITy0
    simpa [HasTypeCastB, List.append_nil, I, VExpr.liftN] using hL
  have hTrT : TrExprS env lkenv [] Δ (.app (.bvar 0) (.bvar 1)) (.app (.bvar 0) (.bvar 1)) :=
    .app (.bvar rfl) (.bvar rfl)
  have hCoh : TrExprCohSub InBound bud env oc lkenv [] v Δ (.app (.bvar 0) (.bvar 1)) :=
    ⟨fun _ _ h1 h2 => trExprSCohB_of_noProj (lkExprNoProj_of_noProjNoLet ⟨trivial, trivial⟩) h1 h2,
     ⟨fun _ _ _ _ => TrExprSCohB.bvar, trivial⟩, ⟨fun _ _ _ _ => TrExprSCohB.bvar, trivial⟩⟩
  have hΔv : Δ.toVCtx = tail := rfl
  obtain ⟨_, fieldVs, hlenF, hFlds, _⟩ := hRule (lps := []) (Δ := Δ) (us := []) (us' := [])
    (argVs := []) (eE := .app (.bvar 0) (.bvar 1)) (e' := .app (.bvar 0) (.bvar 1))
    rfl hCoh hTrT ⟨w, hBw, by simpa [VExpr.apps, hIvNm, I] using hITy⟩
    (by rw [hΔv]; simpa [VExpr.apps, hIvNm, I] using hApp19)
  have hTrP := (hFlds 0 hNfPos).1
  cases hTrP with
  | proj hte hT13 _ =>
    cases hte with
    | app hf ha =>
      cases hf with | bvar hbf =>
      cases ha with | bvar hba =>
      simp [VLCtx.lookupBVar, Δ, vLCtxLookupBVar] at hbf hba
      subst hbf; subst hba
      exact hNo13 _ hT13

/-! ## 4. Full 11-Constructor `TrExprS` Head Context Conversion INCLUDING `.proj`! -/

/-- Prefix context conversion for 13-rule `TrProjPeelParams` (`0` `CtxWF`,
`0` `NoMultiFieldStruct`)! -/
theorem trProjPeelParams_ctxConv_prefix_noWf {env : Spec.VEnv} (hcl : env.Closed)
    {U : Nat} {Γ : List VExpr} {A1 A2 : VExpr} {u : VLevel}
    (hdom : env.IsDefEq U Γ A1 A2 (.sort u)) {pre : List VExpr} {r rOut : VExpr} {ps : List VExpr}
    (h : TrProjPeelParams env U (pre ++ A1 :: Γ) r ps rOut) :
    TrProjPeelParams env U (pre ++ A2 :: Γ) r ps rOut := by
  induction h with
  | nil => exact .nil
  | cons hEq hp _ ih =>
    exact .cons (isDefEq_ctxConv_prefix_noWf hcl hdom hEq)
      (isDefEq_ctxConv_prefix_noWf hcl hdom hp) ih

/-- Prefix context conversion for 13-rule `IsRecProjApp` (`0` `CtxWF`, `0` `NoMultiFieldStruct`)! -/
theorem isRecProjApp_ctxConv_prefix_noWf {env : Spec.VEnv} (hcl : env.Closed)
    {U : Nat} {Γ : List VExpr} {A1 A2 : VExpr} {u : VLevel}
    (hdom : env.IsDefEq U Γ A1 A2 (.sort u)) {pre : List VExpr}
    {I ls params idxs e' isRec nfields curIdx s projE projTy}
    (h : IsRecProjApp env U (pre ++ A1 :: Γ) I ls params idxs e' isRec nfields curIdx s projE
      projTy) :
    IsRecProjApp env U (pre ++ A2 :: Γ) I ls params idxs e' isRec nfields curIdx s
      projE projTy := by
  obtain ⟨rci, recLs, motive, minor, mDom, mBody, fT, ihT,
    hrc, hrl, hlen, hwfR, hmLen, hmEq, hmDef, hlt, hfLen, hnr, hminEq, hpEq, hpT⟩ := h
  exact ⟨rci, recLs, motive, minor, mDom, mBody, fT, ihT,
    hrc, hrl, hlen, hwfR, hmLen, hmEq, isDefEq_ctxConv_prefix_noWf hcl hdom hmDef,
    hlt, hfLen, hnr, hminEq, hpEq, isDefEq_ctxConv_prefix_noWf hcl hdom hpT⟩

/-- Prefix context conversion for 13-rule `TrProjFields` (`0` `CtxWF`, `0` `NoMultiFieldStruct`)! -/
theorem trProjFields_ctxConv_prefix_noWf {env : Spec.VEnv} (hcl : env.Closed)
    {U : Nat} {Γ : List VExpr} {A1 A2 : VExpr} {u : VLevel}
    (hdom : env.IsDefEq U Γ A1 A2 (.sort u)) {pre : List VExpr}
    {I ls params idxs e' isRec nfields P r curIdx rem projE projTy}
    (h : TrProjFields env U (pre ++ A1 :: Γ) I ls params idxs e' isRec nfields P r curIdx rem
      projE projTy) :
    TrProjFields env U (pre ++ A2 :: Γ) I ls params idxs e' isRec nfields P r curIdx rem
      projE projTy := by
  induction h with
  | done hEq hDom hProp hRec =>
    exact .done (isDefEq_ctxConv_prefix_noWf hcl hdom hEq)
      (isDefEq_ctxConv_prefix_noWf hcl hdom hDom)
      (fun hp => isDefEq_ctxConv_prefix_noWf hcl hdom (hProp hp))
      (isRecProjApp_ctxConv_prefix_noWf hcl hdom hRec)
  | stepNonDep hEq hnb _ ih =>
    exact .stepNonDep (isDefEq_ctxConv_prefix_noWf hcl hdom hEq) hnb ih
  | stepDep hEq hhb hDom hProp hRec _ ih =>
    exact .stepDep (isDefEq_ctxConv_prefix_noWf hcl hdom hEq) hhb
      (isDefEq_ctxConv_prefix_noWf hcl hdom hDom)
      (fun hp => isDefEq_ctxConv_prefix_noWf hcl hdom (hProp hp))
      (isRecProjApp_ctxConv_prefix_noWf hcl hdom hRec) ih

/-- Prefix context conversion for 13-rule `TrProj` (`0` `CtxWF`, `0` `NoMultiFieldStruct`)! -/
theorem trProj_ctxConv_prefix_noWf {env : Spec.VEnv} (hcl : env.Closed)
    {lkenv : LkEnv} {U : Nat} {Γ : List VExpr} {A1 A2 : VExpr} {u : VLevel}
    (hdom : env.IsDefEq U Γ A1 A2 (.sort u)) {pre : List VExpr}
    {sn idx e' eTy projE projTy}
    (h : TrProj env lkenv U (pre ++ A1 :: Γ) sn idx e' eTy projE projTy) :
    TrProj env lkenv U (pre ++ A2 :: Γ) sn idx e' eTy projE projTy := by
  obtain ⟨iv, cNm, cv, cci, ls, ps, idxs, uTy, rF,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hEqTy, hPeel, hFlds⟩ := h
  exact ⟨iv, cNm, cv, cci, ls, ps, idxs, uTy, rF,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    isDefEq_ctxConv_prefix_noWf hcl hdom hEqTy,
    trProjPeelParams_ctxConv_prefix_noWf hcl hdom hPeel,
    trProjFields_ctxConv_prefix_noWf hcl hdom hFlds⟩

/-- **Full 11-Constructor `TrExprS` Head Context Conversion (INCLUDING `.letE` AND `.proj`!)**:
completely drops `NoMultiFieldStruct` and `lkExprNoProj`! -/
theorem trExprS_ctxConv_head_all {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hcl : env.Closed)
    {lps : List LkName} {Δ : VLCtx} {fid : LkName} {A1 A2 : VExpr} {u : VLevel}
    {e : LkExpr} {e' T : VExpr}
    (hBu : InBound (u.eval v))
    (hdom : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u))
    (hdom13 : env.IsDefEq lps.length Δ.toVCtx A1 A2 (.sort u))
    (htr : TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T) :
    ∃ e2', TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e2' ∧
      IsDefEqCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' e2' T := by
  have haux : ∀ {Δ1 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprS env lkenv lps Δ1 x x' →
      ∀ pre : List (Option LkName × VLocalDecl),
        Δ1 = ⟨pre ++ (some fid, .vlam A1) :: Δ.entries⟩ →
        TrExprS env lkenv lps ⟨pre ++ (some fid, .vlam A2) :: Δ.entries⟩ x x' := by
    intro Δ1 x x' hx; induction hx with
    | bvar hl =>
      intro pre hEq; subst hEq
      exact .bvar (by
        rw [VLCtx.lookupBVar, ← vLCtxLookupBVar_lam_ty_indep_se pre (some fid) A1 A2 Δ.entries]
        exact hl)
    | fvar hl =>
      intro pre hEq; subst hEq
      exact .fvar (by
        rw [VLCtx.lookupFVar, ← vLCtxLookupFVar_lam_ty_indep_se pre (some fid) A1 A2 Δ.entries]
        exact hl)
    | sort hu => intro _ _; exact .sort hu
    | const hus => intro _ _; exact .const hus
    | app _ _ ihf iha => intro pre hEq; exact .app (ihf pre hEq) (iha pre hEq)
    | @lam _ _ _ _ _ ty' _ _ _ iht ihb =>
      intro pre hEq
      exact .lam (iht pre hEq) (ihb ((none, .vlam ty') :: pre) (by rw [hEq]; rfl))
    | @forallE _ _ _ _ _ ty' _ _ _ iht ihb =>
      intro pre hEq
      exact .forallE (iht pre hEq) (ihb ((none, .vlam ty') :: pre) (by rw [hEq]; rfl))
    | letE _ _ hTy hVal _ iht ihv ihb =>
      rename_i ty' val' _ u' _ _ _
      intro pre hEq; subst hEq
      have hTy' : env.HasType lps.length (vLCtxToVCtx (pre ++ (some fid, .vlam A2) :: Δ.entries))
          ty' (.sort u') := by
        rw [vLCtxToVCtx_append_se]; dsimp only [vLCtxToVCtx]
        rw [VLCtx.toVCtx, vLCtxToVCtx_append_se] at hTy; dsimp only [vLCtxToVCtx] at hTy
        exact isDefEq_ctxConv_prefix_noWf hcl hdom13 hTy
      have hVal' : env.HasType lps.length (vLCtxToVCtx (pre ++ (some fid, .vlam A2) :: Δ.entries))
          val' ty' := by
        rw [vLCtxToVCtx_append_se]; dsimp only [vLCtxToVCtx]
        rw [VLCtx.toVCtx, vLCtxToVCtx_append_se] at hVal; dsimp only [vLCtxToVCtx] at hVal
        exact isDefEq_ctxConv_prefix_noWf hcl hdom13 hVal
      exact .letE (iht pre rfl) (ihv pre rfl) hTy' hVal' (ihb ((none, .vlet ty' val') :: pre) rfl)
    | lit => intro _ _; exact .lit
    | mdata _ ih => intro pre hEq; exact .mdata (ih pre hEq)
    | @proj _ sn0 idx0 _ e0' eTy0 projE0 projTy0 _ hTe hPr ih =>
      intro pre hEq; subst hEq
      have hTe' : env.HasType lps.length (vLCtxToVCtx (pre ++ (some fid, .vlam A2) :: Δ.entries))
          e0' eTy0 := by
        rw [vLCtxToVCtx_append_se]; dsimp only [vLCtxToVCtx]
        rw [VLCtx.toVCtx, vLCtxToVCtx_append_se] at hTe; dsimp only [vLCtxToVCtx] at hTe
        exact isDefEq_ctxConv_prefix_noWf hcl hdom13 hTe
      have hPr' : TrProj env lkenv lps.length
          (vLCtxToVCtx (pre ++ (some fid, .vlam A2) :: Δ.entries)) sn0 idx0 e0' eTy0 projE0
          projTy0 := by
        rw [vLCtxToVCtx_append_se]; dsimp only [vLCtxToVCtx]
        rw [VLCtx.toVCtx, vLCtxToVCtx_append_se] at hPr; dsimp only [vLCtxToVCtx] at hPr
        exact trProj_ctxConv_prefix_noWf hcl hdom13 hPr
      exact .proj (ih pre rfl) hTe' hPr'
  exact ⟨e', haux htr [] rfl, isDefEqCastB_ctxConv (.consConv (.refl _) hBu hdom) hT⟩

/-- **`CtxWfCastB`-Guarded Full 11-Constructor `TrExprS` Head Context Conversion (incl. `.proj`!)**
from `CastBTypeTo13Wf` (ZERO `NoMultiFieldStruct`, ZERO unguarded-`Γ` `→ False`!). -/
theorem trExprS_ctxConv_head_wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hcl : env.Closed) (h13 : CastBTypeTo13Wf InBound bud env oc v)
    {lps : List LkName} {Δ : VLCtx} {fid : LkName} {A1 A2 : VExpr} {u : VLevel}
    {e : LkExpr} {e' T : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hBu : InBound (u.eval v))
    (hdom : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u))
    (htr : TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T) :
    ∃ e2', TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e2' ∧
      IsDefEqCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' e2' T :=
  trExprS_ctxConv_head_all hcl hBu hdom (h13 hWf hBu hdom) htr hT

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 DStructDepth0
#assert_std3 dStructDepth0_mono_M
#assert_std3 pi_ne_sort_of_dEnvModel_oc
#assert_std3 pi_sort_disj_pos_of_dEnvModel_oc
#assert_std3 pi_ne_structDepth0_oc
#assert_std3 structDepth0_inhab_not_pi_oc
#assert_std3 structDepth0_not_prop_oc
#assert_std3 nat_not_unitLike_of_dEnvModel_oc
#assert_std3 StructProjEtaEnvOk
#assert_std3 PiInjCastBWf
#assert_std3 TypeTransferCastBWf
#assert_std3 CrMetaStructEtaWf
#assert_std3 CrMetaStructEtaWf.to_castBTypeTo13Wf
#assert_std3 CrMetaStructEtaWf.ctxWfCastB_to_ctxWf13
#assert_std3 CrMetaStructEtaWf.pi_sort_disj_of_dEnvModel_oc
#assert_std3 structEta_illformed_ctx_gap
#assert_std3 obstruct_structEtaProjTyped_unguarded_false
#assert_std3 obstruct_etaStructRule_unguarded_false
#assert_std3 trProjPeelParams_ctxConv_prefix_noWf
#assert_std3 isRecProjApp_ctxConv_prefix_noWf
#assert_std3 trProjFields_ctxConv_prefix_noWf
#assert_std3 trProj_ctxConv_prefix_noWf
#assert_std3 trExprS_ctxConv_head_all
#assert_std3 trExprS_ctxConv_head_wf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
