/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Quot/Induct Step Preservation & Master Projections (`SingleFile/UnivMetaIndPreserveStep`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) continuation of
`UnivMetaIndPreserveStepCore`:

1. **`quot` Step Preservation**: `sfMetaIndCore_step_quot`, `sfMetaIndState_step_quot_top`
   (Regime B, `0` `Sort 8` ceiling), and `sfMetaIndState7_step_quot` (Regime A, headroom-7
   `Sort 0..8`, `<= std3`).
2. **Phase-1 `induct` Step Preservation**: `sfMetaIndCore_step_induct`,
   `sfMetaIndState_step_induct`, and `sfMetaIndState7_step_induct`.
3. **Master Projections**: `sfMetaIndState_to_castMeta` (unconditional `TcCastMeta`),
   `sfMetaIndState_to_whnfRecSpineWf` (`CtxWfCastB`-guarded `WhnfRecSpineMetaCastBWf`), and
   `sfMetaIndState_to_wfMetaBundle` (`CtxWfCastB`-guarded `SfMetaIndWfMetaBundle`, with
   unconditional `to_deltaMeta` / `to_structMetaCore` and ZERO vacuous unguarded-`Γ` projections)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep

open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (envOr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaIndPreserveStep leaked arch imports: {arch.toList}"

public section

/-! ### 4C. Quotient Step (`quot`) — Headroom-7 Regime A & Unbounded Regime B -/

/-- **General `quot` Step on `SfMetaIndCore`**: preserves ALL invariants (including
`DefEqsLamInvCastB`, `DefEqsLamInv13`, `BudQuotSynced`, AND `DEnvModel` via `dEnvModel_addQuot`)!
-/
theorem sfMetaIndCore_step_quot {InBound : Nat → Prop} {Hsem : SemHierarchy InBound}
    {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → Hsem.Val}
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem)
    (hp : QuotPrecond env)
    (_hqi : lkenv.quotInit = false)
    (hLkEq : lkenv' = LkEnv.mk
      ((lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
       (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
       (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
       (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants)
      true lkenv.trustLevel)
    (hLkFresh : lkenv.find? (lkStrName1 "Quot") = none ∧
      lkenv.find? (lkStrName2 "Quot" "mk") = none ∧
      lkenv.find? (lkStrName2 "Quot" "lift") = none ∧
      lkenv.find? (lkStrName2 "Quot" "ind") = none)
    (hSubC' : budSub'.okConst = bud'.okConst)
    (hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
      bud'.okConst c us → bud.okConst c us)
    (hBackD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hOkQL : ∀ u w, bud'.okDefEq vQuotLiftDefEq [u, w] →
      InBound (u + 1) ∧ InBound (w + 1) ∧ bud'.okConst vNameEq [w] ∧
        bud'.okConst vNameQuotMk [u] ∧ bud'.okConst vNameQuotLift [u, w])
    (hOkQI : ∀ u, bud'.okDefEq vQuotIndDefEq [u] →
      InBound (u + 1) ∧ bud'.okConst vNameQuot [u] ∧
        bud'.okConst vNameQuotMk [u] ∧ bud'.okConst vNameQuotInd [u])
    (hQSync' : (∀ u w, bud'.okConst vNameQuotLift [u, w] → bud'.okDefEq vQuotLiftDefEq [u, w]) ∧
      (∀ u, bud'.okConst vNameQuotInd [u] → bud'.okDefEq vQuotIndDefEq [u]))
    (hQModel : ∀ u, bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
      bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u] → InBound u)
    (hLModel : ∀ u w, bud'.okConst vNameQuotLift [u, w] ∨ bud'.okDefEq vQuotLiftDefEq [u, w] →
      InBound u ∧ InBound w)
    (hNatOps' : NatOpsEnvSoundCastB InBound bud' env.addQuot oc)
    (hLit' : StdLitPreludeOk bud' env.addQuot) :
    ∃ Msem',
      SfMetaIndCore InBound Hsem budSub' bud' env.addQuot oc lkenv' Msem' ∧
      (∀ c us, (env.constants c).isNone = false → Msem' c us = Msem c us) := by
  have hAddV : Spec.VEnv.AddDecl env .quot env.addQuot := .quot hp
  have hle : env.LE env.addQuot := hAddV.le
  have hQI : QuotInitialized env.addQuot := Spec.VEnv.quotInitialized_addQuot env
  have hPresLk : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci := fun nm ci hf => by
    rw [hLkEq]
    have hne : ∀ s, lkenv.find? s = none → (s == nm) = false := fun s hs =>
      beq_eq_false_iff_ne.mpr fun h => by subst h; rw [hs] at hf; cases hf
    unfold LkEnv.find? at hf ⊢
    simp only [List.find?_cons, hne _ hLkFresh.2.2.2, hne _ hLkFresh.2.2.1, hne _ hLkFresh.2.1,
      hne _ hLkFresh.1]
    exact hf
  have hNotQName : ∀ nm ci, lkenv'.find? nm = some ci →
      (∀ qv, ci ≠ .quotInfo qv) → lkenv.find? nm = some ci := fun nm ci hf hnq => by
    rw [hLkEq] at hf; unfold LkEnv.find? at hf ⊢
    by_cases c1 : lkStrName2 "Quot" "ind" = nm
    · subst c1; simp at hf; exact False.elim (hnq _ hf.symm)
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkStrName2 "Quot" "lift" = nm
    · subst c2; simp at hf; exact False.elim (hnq _ hf.symm)
    simp only [beq_eq_false_iff_ne.mpr c2] at hf
    by_cases c3 : lkStrName2 "Quot" "mk" = nm
    · subst c3; simp at hf; exact False.elim (hnq _ hf.symm)
    simp only [beq_eq_false_iff_ne.mpr c3] at hf
    by_cases c4 : lkStrName1 "Quot" = nm
    · subst c4; simp at hf; exact False.elim (hnq _ hf.symm)
    simp only [beq_eq_false_iff_ne.mpr c4] at hf; exact hf
  have hBackCOld : ∀ c us, env.constants c ≠ none → bud'.okConst c us → bud.okConst c us :=
    fun c us hne hok => hBackC c us (fun h => hne (h ▸ hp.2.2.1)) (fun h => hne (h ▸ hp.2.2.2.1))
      (fun h => hne (h ▸ hp.2.2.2.2.1)) (fun h => hne (h ▸ hp.2.2.2.2.2)) hok
  have hNd1 : ([lkStrName1 "u"] : List LkName).Nodup := by simp [List.Nodup]
  have hNd2 : ([lkStrName1 "u", lkStrName1 "v"] : List LkName).Nodup := by
    simp only [List.Nodup, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true]
    exact ⟨fun h => VName.mkStr1_ne_of_ne (by decide : "u" ≠ "v")
      (by simpa [lkNameToVName_lkStrName1] using congrArg lkNameToVName h), fun _ h => h.elim⟩
  have hEqIn' : env.addQuot.constants vNameEq = some ⟨1, vEqType⟩ := hle.1 _ _ hp.1
  obtain ⟨hQInvL, hQInvI⟩ := vQuotDefEqs_allInv_castB S.hIB hQI hEqIn' hOkQL hOkQI
  obtain ⟨hQL13, hQI13⟩ := vQuotDefEqs_lamInv13 hQI hEqIn'
  have hInv : ∀ df us, env.addQuot.defeqs df → us.length = df.uvars → bud'.okDefEq df us →
      SingleDefEqAllInvCastB InBound bud' env.addQuot oc df us := fun df us hd hl hok => by
    rcases hd with hdOld | hqMem
    · change env.defeqs df at hdOld
      have hne1 : df ≠ vQuotLiftDefEq := fun h => by
        subst h; have hu := (S.hUses.2 _ hdOld).1
        simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
          VExpr.hasConst, hp.2.2.2.1, hp.2.2.2.2.1] at hu
      have hne2 : df ≠ vQuotIndDefEq := fun h => by
        subst h; have hu := (S.hUses.2 _ hdOld).1
        simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps, VExpr.hasConst,
          hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2] at hu
      exact defEqs_inv_lift_old_st hle hOldC hOldD (fun h => h) S.hPi S.hApp S.hConst S.hSort
        S.hLam hdOld hl (hBackD df us hne1 hne2 hok)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqMem
      rcases hqMem with rfl | rfl
      · exact hQInvL us hl hok
      · exact hQInvI us hl hok
  obtain ⟨Msem', hDM', hAgM'⟩ :=
    dEnvModel_addQuot Hsem S.hUses S.hDModel hp hBackC hBackD hQModel hLModel
  refine ⟨Msem', ?_, hAgM'⟩
  refine
    { hIB := S.hIB
    , hSubC := hSubC'
    , hSubD := hSubD'
    , hCl := Spec.VEnv.closed_addQuot S.hCl
    , hUses := envUsesOnlyDeclared_addQuot hp S.hUses
    , hCur := S.hCur
    , h1cDecl := fun hoc =>
        let ⟨h1, h2⟩ := S.h1cDecl hoc
        ⟨(by
            cases hc : env.constants _ with
            | none => exact False.elim (h1 hc)
            | some c0 => rw [hle.1 _ c0 hc]; simp),
         (by
            cases hc : env.constants _ with
            | none => exact False.elim (h2 hc)
            | some c0 => rw [hle.1 _ c0 hc]; simp)⟩
    , hConstsTr := fun nm ci hf => by
        rw [hLkEq] at hf; unfold LkEnv.find? at hf
        by_cases c1 : lkStrName2 "Quot" "ind" = nm
        · subst c1; simp at hf; subst hf
          exact ⟨⟨1, vQuotIndType⟩, hQI.2.2.2.1, hNd1, rfl, trExprS_lkQuotIndType _ _⟩
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
        by_cases c2 : lkStrName2 "Quot" "lift" = nm
        · subst c2; simp at hf; subst hf
          exact ⟨⟨2, vQuotLiftType⟩, hQI.2.2.1, hNd2, rfl, trExprS_lkQuotLiftType _ _⟩
        simp only [beq_eq_false_iff_ne.mpr c2] at hf
        by_cases c3 : lkStrName2 "Quot" "mk" = nm
        · subst c3; simp at hf; subst hf
          exact ⟨⟨1, vQuotMkType⟩, hQI.2.1, hNd1, rfl, trExprS_lkQuotMkType _ _⟩
        simp only [beq_eq_false_iff_ne.mpr c3] at hf
        by_cases c4 : lkStrName1 "Quot" = nm
        · subst c4; simp at hf; subst hf
          exact ⟨⟨1, vQuotType⟩, hQI.1, hNd1, rfl, trExprS_lkQuotType _ _⟩
        simp only [beq_eq_false_iff_ne.mpr c4] at hf
        obtain ⟨vc, hvc, hnd0, huv0, htr0⟩ := S.hConstsTr nm ci hf
        exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPresLk htr0⟩
    , hQuotTr := fun _ => hQI
    , hDefnsTr := fun nm dv hfd hs => by
        have hfind : lkenv'.find? nm = some (.defnInfo dv) := by
          unfold LkEnv.findDefn? at hfd
          cases hf : lkenv'.find? nm with
          | none => simp [hf] at hfd
          | some c0 => cases c0 <;> simp [hf] at hfd; subst hfd; rfl
        have hfind0 := hNotQName nm (.defnInfo dv) hfind (fun _ h => by cases h)
        have hfd0 : lkenv.findDefn? nm = some dv := by simp [LkEnv.findDefn?, hfind0]
        obtain ⟨vc, val', hvc, htrV, hdf0⟩ := S.hDefnsTr nm dv hfd0 hs
        exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hPresLk htrV, hle.2 _ hdf0⟩
    , hTrEnv' := ⟨.decl S.hTrEnv'.env_wf hAddV, fun nm ci hf => by
        rw [hLkEq] at hf; unfold LkEnv.find? at hf
        by_cases c1 : lkStrName2 "Quot" "ind" = nm
        · subst c1; simp at hf; subst hf
          exact ⟨⟨1, vQuotIndType⟩, hQI.2.2.2.1, hNd1, rfl, trExprS_lkQuotIndType _ _,
            vQuotIndType_isType hQI.1 hQI.2.1⟩
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
        by_cases c2 : lkStrName2 "Quot" "lift" = nm
        · subst c2; simp at hf; subst hf
          exact ⟨⟨2, vQuotLiftType⟩, hQI.2.2.1, hNd2, rfl, trExprS_lkQuotLiftType _ _,
            vQuotLiftType_isType hEqIn' hQI.1⟩
        simp only [beq_eq_false_iff_ne.mpr c2] at hf
        by_cases c3 : lkStrName2 "Quot" "mk" = nm
        · subst c3; simp at hf; subst hf
          exact ⟨⟨1, vQuotMkType⟩, hQI.2.1, hNd1, rfl, trExprS_lkQuotMkType _ _,
            vQuotMkType_isType hQI.1⟩
        simp only [beq_eq_false_iff_ne.mpr c3] at hf
        by_cases c4 : lkStrName1 "Quot" = nm
        · subst c4; simp at hf; subst hf
          exact ⟨⟨1, vQuotType⟩, hQI.1, hNd1, rfl, trExprS_lkQuotType _ _, vQuotType_isType _⟩
        simp only [beq_eq_false_iff_ne.mpr c4] at hf
        obtain ⟨vc, hvc, hnd0, huv0, htr0, ⟨u, hu⟩⟩ := S.hTrEnv'.consts_tr nm ci hf
        exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPresLk htr0,
          ⟨u, hu.mono_env hle⟩⟩,
        fun _ => hQI, fun nm dv hfd hs => by
          have hfind : lkenv'.find? nm = some (.defnInfo dv) := by
            unfold LkEnv.findDefn? at hfd
            cases hf : lkenv'.find? nm with
            | none => simp [hf] at hfd
            | some c0 => cases c0 <;> simp [hf] at hfd; subst hfd; rfl
          have hfind0 := hNotQName nm (.defnInfo dv) hfind (fun _ h => by cases h)
          have hfd0 : lkenv.findDefn? nm = some dv := by simp [LkEnv.findDefn?, hfind0]
          obtain ⟨vc, val', hvc, htrV, hdeq⟩ := S.hTrEnv'.defns_tr nm dv hfd0 hs
          exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hPresLk htrV, hdeq.mono_env hle⟩⟩
    , hPi := fun df us hd hl hok => (hInv df us hd hl hok).1
    , hApp := fun df us hd hl hok => (hInv df us hd hl hok).2.1
    , hConst := fun df us hd hl hok => (hInv df us hd hl hok).2.2.1
    , hSort := fun df us hd hl hok => (hInv df us hd hl hok).2.2.2.1
    , hLam := fun df us hd hl hok => (hInv df us hd hl hok).2.2.2.2
    , hLam13 := fun df hd => by
        rcases hd with hdOld | hqMem
        · change env.defeqs df at hdOld
          obtain ⟨hL, hR⟩ := S.hLam13 df hdOld
          exact ⟨fun A b h => let ⟨B, hB⟩ := hL A b h; ⟨B, hB.mono_env hle⟩,
                 fun A b h => let ⟨B, hB⟩ := hR A b h; ⟨B, hB.mono_env hle⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqMem
          rcases hqMem with rfl | rfl
          · exact hQL13
          · exact hQI13
    , hDefnBud := fun nm u0 val0 ty0 us hdf hokC => by
        rcases hdf with hdOld | hqMem
        · change env.defeqs _ at hdOld
          have hne1 : nm ≠ vNameQuot := fun h => by
            subst h; have hu := (S.hUses.2 _ hdOld).1; simp [VExpr.hasConst, hp.2.2.1] at hu
          have hne2 : nm ≠ vNameQuotMk := fun h => by
            subst h; have hu := (S.hUses.2 _ hdOld).1; simp [VExpr.hasConst, hp.2.2.2.1] at hu
          have hne3 : nm ≠ vNameQuotLift := fun h => by
            subst h; have hu := (S.hUses.2 _ hdOld).1; simp [VExpr.hasConst, hp.2.2.2.2.1] at hu
          have hne4 : nm ≠ vNameQuotInd := fun h => by
            subst h; have hu := (S.hUses.2 _ hdOld).1; simp [VExpr.hasConst, hp.2.2.2.2.2] at hu
          exact hOldD _ us hdOld
            (S.hDefnBud nm u0 val0 ty0 us hdOld (hBackC nm us hne1 hne2 hne3 hne4 hokC))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqMem
          rcases hqMem with hEqL | hEqI
          · exfalso; have h1 := congrArg VDefEq.lhs hEqL; exact VExpr.noConfusion h1
          · exfalso; have h1 := congrArg VDefEq.lhs hEqI; exact VExpr.noConfusion h1
    , hQSync := fun _ => hQSync'
    , hEtaBud := by
        intro decl it df us hts heta hdf' hokC'
        rcases hdf' with hdOld | hqMem
        · change env.defeqs df at hdOld
          exact budEtaSynced_mono_noNewDefEq_st hOldD hBackCOld (fun _ h => h) S.hUses S.hEtaBud
            decl it df us hts heta hdOld hokC'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqMem
          rcases hqMem with rfl | rfl
          · exfalso; exact (quotDefEq_not_in_allDefEqs_st decl).1
              (by simp [VInductDecl.allDefEqs, heta])
          · exfalso; exact (quotDefEq_not_in_allDefEqs_st decl).2
              (by simp [VInductDecl.allDefEqs, heta])
    , hNatOps := hNatOps'
    , hRecWf := lkEnvRecWfStrong_mono_noNewInd hle hPresLk hOldC hOldD hBackCOld
        (fun nm iv hf => hNotQName nm (.inductInfo iv) hf (fun _ h => by cases h))
        (fun nm cv hf => hNotQName nm (.ctorInfo cv) hf (fun _ h => by cases h))
        (fun nm rv hf => hNotQName nm (.recInfo rv) hf (fun _ h => by cases h))
        S.hRecWf
    , hOneCtorNM := oneCtorNonMutNonRec_mono_noNewInd hle
        (fun nm iv hf => hNotQName nm (.inductInfo iv) hf (fun _ h => by cases h))
        (fun nm cv hf => hNotQName nm (.ctorInfo cv) hf (fun _ h => by cases h))
        (fun nm iv hf => by
          obtain ⟨decl, d, hd, _, hnm, _, _, _, _, _, _, _, _, _, hR, _, _⟩ :=
            S.hRecWf.induct_corr hf
          rw [hnm, hR]; simp) S.hOneCtorNM
    , hLit := hLit'
    , hSafe := fun nm dv hfd => by
        have hfind : lkenv'.find? nm = some (.defnInfo dv) := by
          unfold LkEnv.findDefn? at hfd
          cases hf : lkenv'.find? nm with
          | none => simp [hf] at hfd
          | some c0 => cases c0 <;> simp [hf] at hfd; subst hfd; rfl
        have hfind0 := hNotQName nm (.defnInfo dv) hfind (fun _ h => by cases h)
        exact S.hSafe nm dv (by simp [LkEnv.findDefn?, hfind0])
    , hNoLP := fun nm dv hf =>
        S.hNoLP nm dv (hNotQName nm (.defnInfo dv) hf (fun _ h => by cases h))
    , hDModel := hDM'
    , hD1c := by
        refine dOneCtorProjSem_mono_M Hsem S.hD1c (fun {I1 _ _ _ _ _} hoc => ?_)
        obtain ⟨h1, h2⟩ := S.h1cDecl hoc
        exact ⟨fun us0 => hAgM' I1 us0
            (Option.isNone_eq_false_iff.mpr (Option.isSome_iff_ne_none.mpr h1)),
          fun us0 => hAgM' I1.mkRec us0
            (Option.isNone_eq_false_iff.mpr (Option.isSome_iff_ne_none.mpr h2))⟩ }

/-- **Regime B (`VBudget.top`, `0` `Sort 8` ceiling) `quot` Step** on `SfMetaIndState`. -/
theorem sfMetaIndState_step_quot_top {Hsem : SemHierarchy (fun _ => True)} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → Hsem.Val}
    (S : SfMetaIndState (fun _ => True) Hsem VBudget.top VBudget.top env oc lkenv Msem)
    (hp : QuotPrecond env) (hqi : lkenv.quotInit = false)
    (hLkEq : lkenv' = LkEnv.mk
      ((lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
       (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
       (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
       (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants)
      true lkenv.trustLevel)
    (hLkFresh : lkenv.find? (lkStrName1 "Quot") = none ∧
      lkenv.find? (lkStrName2 "Quot" "mk") = none ∧
      lkenv.find? (lkStrName2 "Quot" "lift") = none ∧
      lkenv.find? (lkStrName2 "Quot" "ind") = none)
    (hNatOps' : NatOpsEnvSoundCastB (fun _ => True) VBudget.top env.addQuot oc)
    (hLit' : StdLitPreludeOk VBudget.top env.addQuot) :
    ∃ Msem',
      SfMetaIndState (fun _ => True) Hsem VBudget.top VBudget.top env.addQuot oc lkenv' Msem' := by
  obtain ⟨Msem', hCore', _⟩ := sfMetaIndCore_step_quot S.toSfMetaIndCore hp hqi hLkEq hLkFresh
    rfl (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩)
    (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩)
    ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩ (fun _ _ => trivial)
    (fun _ _ _ => ⟨trivial, trivial⟩) hNatOps' hLit'
  have hstep : AddDeclCastB (fun _ => True) VBudget.top VBudget.top env oc .quot
      VBudget.top VBudget.top env.addQuot :=
    .quot hp rfl (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ => ⟨trivial, trivial⟩)
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField .quot I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact ⟨Msem', ⟨hCore', hocEq ▸ .decl S.wf_cast hstep⟩⟩

/-- **Regime A (`WFStd3CastB7`, `Sort 0..8`, `<= std3`) `quot` Step** using `budQuotBound P`
(with `∀ u, P u → InBound7 u ∧ bud.okConst vNameEq [u]`, e.g., `P u := u ≤ 5`!). -/
theorem sfMetaIndState7_step_quot {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val} {P : Nat → Prop}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hp : QuotPrecond env) (hqi : lkenv.quotInit = false)
    (hLkEq : lkenv' = LkEnv.mk
      ((lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
       (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
       (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
       (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants)
      true lkenv.trustLevel)
    (hLkFresh : lkenv.find? (lkStrName1 "Quot") = none ∧
      lkenv.find? (lkStrName2 "Quot" "mk") = none ∧
      lkenv.find? (lkStrName2 "Quot" "lift") = none ∧
      lkenv.find? (lkStrName2 "Quot" "ind") = none)
    (hP7 : ∀ u, P u → InBound7 u ∧ bud.okConst vNameEq [u])
    (hNatOps' : NatOpsEnvSoundCastB InBound8 (budQuotBound P bud) env.addQuot oc)
    (hLit' : StdLitPreludeOk (budQuotBound P bud) env.addQuot) :
    ∃ Msem',
      SfMetaIndState7 (budQuotBound P budSub) (budQuotBound P bud) env.addQuot oc lkenv' Msem' := by
  have hLneQ : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
  have hLneMk : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
  have hLneInd : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have hDfNe : vQuotLiftDefEq ≠ vQuotIndDefEq := fun h => by injection h with hu; cases hu
  have hEqNeQ : vNameEq ≠ vNameQuot := VName.mkStr1_ne_of_ne (by decide)
  have hEqNeMk : vNameEq ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk"
  have hEqNeL : vNameEq ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift"
  have hEqNeI : vNameEq ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind"
  have hSubC' : (budQuotBound P budSub).okConst = (budQuotBound P bud).okConst := by
    funext c us; simp only [budQuotBound, S.hSubC]
  have hSubD' : ∀ df us, (budQuotBound P budSub).okDefEq df us →
      (budQuotBound P bud).okDefEq df us := fun df us h => by
    dsimp only [budQuotBound] at h ⊢
    by_cases h1 : df = vQuotIndDefEq
    · simpa [h1] using h
    · by_cases h2 : df = vQuotLiftDefEq
      · simpa [h1, h2] using h
      · rw [ite_eq_right h1, ite_eq_right h2] at h ⊢; exact S.hSubD df us h
  have hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us →
      (budQuotBound P bud).okConst c us := fun c us hne hok => by
    have h1 : ¬ (c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) := fun hx => by
      rcases hx with rfl | rfl | rfl
      · exact hne hp.2.2.1
      · exact hne hp.2.2.2.1
      · exact hne hp.2.2.2.2.2
    have h2 : c ≠ vNameQuotLift := fun h => hne (h ▸ hp.2.2.2.2.1)
    dsimp only [budQuotBound]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok
  have hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us →
      (budQuotBound P bud).okDefEq df us := fun df us hd hok => by
    have h1 : df ≠ vQuotIndDefEq := fun h => by
      subst h; have hu := (S.hUses.2 _ hd).1
      simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps, VExpr.hasConst,
        hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2] at hu
    have h2 : df ≠ vQuotLiftDefEq := fun h => by
      subst h; have hu := (S.hUses.2 _ hd).1
      simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps, VExpr.hasConst,
        hp.2.2.2.1, hp.2.2.2.2.1] at hu
    dsimp only [budQuotBound]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok
  have hBackC : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
      (budQuotBound P bud).okConst c us → bud.okConst c us := fun c us h1 h2 h3 h4 hok => by
    have h124 : ¬ (c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) := fun hx => by
      rcases hx with rfl | rfl | rfl <;> contradiction
    dsimp only [budQuotBound] at hok; rw [ite_eq_right h124, ite_eq_right h3] at hok; exact hok
  have hBackD : ∀ {b : VBudget} (df : VDefEq) (us : List Nat),
      df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      (budQuotBound P b).okDefEq df us → b.okDefEq df us := fun df us h1 h2 hok => by
    dsimp only [budQuotBound] at hok; rw [ite_eq_right h2, ite_eq_right h1] at hok; exact hok
  have hLnot3 : ¬ (vNameQuotLift = vNameQuot ∨ vNameQuotLift = vNameQuotMk ∨
      vNameQuotLift = vNameQuotInd) := fun hx => by
    rcases hx with h | h | h; exact hLneQ h; exact hLneMk h; exact hLneInd h
  have hEqNot3 : ¬ (vNameEq = vNameQuot ∨ vNameEq = vNameQuotMk ∨ vNameEq = vNameQuotInd) :=
    fun hx => by rcases hx with h | h | h; exact hEqNeQ h; exact hEqNeMk h; exact hEqNeI h
  have hOkQL7 : ∀ u w, (budQuotBound P bud).okDefEq vQuotLiftDefEq [u, w] →
      InBound8 (u + 1) ∧ InBound8 (w + 1) ∧ (budQuotBound P bud).okConst vNameEq [w] ∧
        (budQuotBound P bud).okConst vNameQuotMk [u] ∧
        (budQuotBound P bud).okConst vNameQuotLift [u, w] := fun u w hok => by
    dsimp only [budQuotBound] at hok
    rw [ite_eq_right hDfNe, ite_eq_left rfl] at hok
    obtain ⟨u', w', hEq, hPu, hPw⟩ := hok
    injection hEq with hu h1; injection h1 with hw _; subst hu; subst hw
    have hu7 := (hP7 u hPu).1; have hw7 := (hP7 w hPw).1
    refine ⟨inBound7_succ_le8 hu7, inBound7_succ_le8 hw7, ?_, ?_, ?_⟩
    · dsimp only [budQuotBound]; rw [ite_eq_right hEqNot3, ite_eq_right hEqNeL]
      exact (hP7 w hPw).2
    · dsimp only [budQuotBound]; rw [ite_eq_left (Or.inr (Or.inl rfl))]; exact ⟨u, rfl, hPu⟩
    · dsimp only [budQuotBound]; rw [ite_eq_right hLnot3, ite_eq_left rfl]
      exact ⟨u, w, rfl, hPu, hPw⟩
  have hOkQI7 : ∀ u, (budQuotBound P bud).okDefEq vQuotIndDefEq [u] →
      InBound8 (u + 1) ∧ (budQuotBound P bud).okConst vNameQuot [u] ∧
        (budQuotBound P bud).okConst vNameQuotMk [u] ∧
        (budQuotBound P bud).okConst vNameQuotInd [u] := fun u hok => by
    dsimp only [budQuotBound] at hok; rw [ite_eq_left rfl] at hok
    obtain ⟨u', hEq, hPu⟩ := hok; injection hEq with hu _; subst hu
    refine ⟨inBound7_succ_le8 (hP7 u hPu).1, ?_, ?_, ?_⟩
    · dsimp only [budQuotBound]; rw [ite_eq_left (Or.inl rfl)]; exact ⟨u, rfl, hPu⟩
    · dsimp only [budQuotBound]; rw [ite_eq_left (Or.inr (Or.inl rfl))]; exact ⟨u, rfl, hPu⟩
    · dsimp only [budQuotBound]; rw [ite_eq_left (Or.inr (Or.inr rfl))]; exact ⟨u, rfl, hPu⟩
  have hInQ7 : ∀ u, (budQuotBound P bud).okConst vNameQuot [u] ∨
      (budQuotBound P bud).okConst vNameQuotMk [u] ∨
      (budQuotBound P bud).okConst vNameQuotInd [u] ∨
      (budQuotBound P bud).okDefEq vQuotIndDefEq [u] → InBound7 u := fun u hor => by
    rcases hor with h | h | h | h
    · dsimp only [budQuotBound] at h; rw [ite_eq_left (Or.inl rfl)] at h
      obtain ⟨u', hEq, hPu⟩ := h; injection hEq with hu _; subst hu; exact (hP7 u hPu).1
    · dsimp only [budQuotBound] at h; rw [ite_eq_left (Or.inr (Or.inl rfl))] at h
      obtain ⟨u', hEq, hPu⟩ := h; injection hEq with hu _; subst hu; exact (hP7 u hPu).1
    · dsimp only [budQuotBound] at h; rw [ite_eq_left (Or.inr (Or.inr rfl))] at h
      obtain ⟨u', hEq, hPu⟩ := h; injection hEq with hu _; subst hu; exact (hP7 u hPu).1
    · dsimp only [budQuotBound] at h; rw [ite_eq_left rfl] at h
      obtain ⟨u', hEq, hPu⟩ := h; injection hEq with hu _; subst hu; exact (hP7 u hPu).1
  have hInL7 : ∀ u w, (budQuotBound P bud).okConst vNameQuotLift [u, w] ∨
      (budQuotBound P bud).okDefEq vQuotLiftDefEq [u, w] → InBound7 u ∧ InBound7 w :=
    fun u w hor => by
      rcases hor with h | h
      · dsimp only [budQuotBound] at h; rw [ite_eq_right hLnot3, ite_eq_left rfl] at h
        obtain ⟨u', w', hEq, hPu, hPw⟩ := h; injection hEq with hu h1; injection h1 with hw _
        subst hu; subst hw; exact ⟨(hP7 u hPu).1, (hP7 w hPw).1⟩
      · dsimp only [budQuotBound] at h; rw [ite_eq_right hDfNe, ite_eq_left rfl] at h
        obtain ⟨u', w', hEq, hPu, hPw⟩ := h; injection hEq with hu h1; injection h1 with hw _
        subst hu; subst hw; exact ⟨(hP7 u hPu).1, (hP7 w hPw).1⟩
  obtain ⟨Msem', hCore', _⟩ := sfMetaIndCore_step_quot S.toSfMetaIndCore hp hqi hLkEq hLkFresh
    hSubC' hSubD' hOldC hOldD hBackC (hBackD (b := bud)) hOkQL7 hOkQI7
    ⟨fun u w hok => by
      dsimp only [budQuotBound] at hok ⊢
      rw [ite_eq_right hLnot3, ite_eq_left rfl] at hok
      rw [ite_eq_right hDfNe, ite_eq_left rfl]; exact hok,
     fun u hok => by
      dsimp only [budQuotBound] at hok ⊢
      rw [ite_eq_left (Or.inr (Or.inr rfl))] at hok
      rw [ite_eq_left rfl]; exact hok⟩
    (fun u h => inBound7_to_inBound8 (hInQ7 u h))
    (fun u w h => let ⟨h1, h2⟩ := hInL7 u w h; ⟨inBound7_to_inBound8 h1, inBound7_to_inBound8 h2⟩)
    hNatOps' hLit'
  have hstep7 : AddDeclCastB7 budSub bud env oc .quot
      (budQuotBound P budSub) (budQuotBound P bud) env.addQuot :=
    .quot hp hSubC' hSubD' hBackC (hBackD (b := bud)) (hBackD (b := budSub)) hInQ7 hInL7
      (fun u w hok => let ⟨_, _, h1, h2, h3⟩ := hOkQL7 u w hok; ⟨h1, h2, h3⟩)
      (fun u hok => let ⟨_, h1, h2, h3⟩ := hOkQI7 u hok; ⟨h1, h2, h3⟩)
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField .quot I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact ⟨Msem', ⟨hCore', hocEq ▸ .decl S.wf7 hstep7⟩⟩

/-! ### 4D. Phase-1 Inductive Step (`induct`) — General `SfMetaIndCore` + Regime A & B -/

private theorem addInduct_defn_not_mem_st {decl : VInductDecl}
    {nm : VName} {u0 : Nat} {val0 ty0 : VExpr}
    (hmem : ⟨u0, .const nm (VLevel.params u0), val0, ty0⟩ ∈ decl.allDefEqs) : False := by
  simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hmem
  rcases hmem with (((hiota | hk) | heta) | hpr) | hunit
  · have hgo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)),
        ⟨u0, .const nm (VLevel.params u0), val0, ty0⟩ ∈
          VInductDecl.iotaDefEqs.go decl mi cs → False := by
      intro mi cs; induction cs generalizing mi with
      | nil => intro h; cases h
      | cons p rs ih =>
        intro h; rcases p with ⟨d, c⟩; simp only [VInductDecl.iotaDefEqs.go] at h
        split at h
        · rename_i it hget
          rcases List.mem_cons.mp h with heq | htl
          · have h1 := congrArg VDefEq.lhs heq
            simp only [VInductDecl.mkIotaDefEq] at h1
            have hne : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
                c.fields.mapIdx (fun k f => (decl.shiftRec f).liftN
                  (decl.types.length + decl.allCtors.length) k)).length > 0 := by
              have hml : decl.motiveTele.length = decl.types.length := by
                simp [VInductDecl.motiveTele]
              have hpos : 0 < decl.types.length :=
                Nat.lt_of_le_of_lt (Nat.zero_le d) (List.getElem?_eq_some_iff.mp hget).1
              simp only [List.length_append, hml]; omega
            cases ht : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
                c.fields.mapIdx (fun k f => (decl.shiftRec f).liftN
                  (decl.types.length + decl.allCtors.length) k)) with
            | nil => rw [ht] at hne; cases hne
            | cons _ _ => rw [ht] at h1; cases h1
          · exact ih (mi + 1) htl
        · exact ih (mi + 1) h
    exact hgo 0 decl.allCtors hiota
  · unfold VInductDecl.kDefEq? at hk
    cases hK : decl.isK with
    | false => simp [hK] at hk
    | true =>
      simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
      match hts : decl.types with
      | [it] =>
        rw [hts] at hk; dsimp only at hk
        match hcs : it.ctors with
        | [c] =>
          rw [hcs] at hk; injection hk with heq
          have h1 := congrArg VDefEq.lhs heq
          cases hp : decl.params with
          | nil => simp [hp, VExpr.lams] at h1
          | cons _ _ => simp [hp, VExpr.lams] at h1
        | [] | _ :: _ :: _ => rw [hcs] at hk; cases hk
      | [] | _ :: _ :: _ => rw [hts] at hk; cases hk
  · unfold VInductDecl.structEtaDefEq? at heta
    cases hnr : (decl.isNonRecStruct && decl.largeElim) with
    | false => simp [hnr] at heta
    | true =>
      simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta
      match hts : decl.types with
      | [it] =>
        rw [hts] at heta; dsimp only at heta
        match hcs : it.ctors with
        | [c] =>
          rw [hcs] at heta; injection heta with heq
          have h1 := congrArg VDefEq.lhs heq
          cases hp : decl.params with
          | nil => simp [hp, VExpr.lams] at h1
          | cons _ _ => simp [hp, VExpr.lams] at h1
        | [] | _ :: _ :: _ => rw [hcs] at heta; cases heta
      | [] | _ :: _ :: _ => rw [hts] at heta; cases heta
  · unfold VInductDecl.projRedDefEqs at hpr
    cases hnr : (decl.isNonRecStruct && decl.largeElim) with
    | false => simp [hnr] at hpr
    | true =>
      simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpr
      match hts : decl.types with
      | [it] =>
        rw [hts] at hpr; dsimp only at hpr
        match hcs : it.ctors with
        | [c] =>
          rw [hcs] at hpr; simp only [List.mem_map, List.mem_range] at hpr
          obtain ⟨i, hi, heq⟩ := hpr
          have h1 := congrArg VDefEq.lhs heq
          have hcl : c.fields.length > 0 := by omega
          cases hp : decl.params with
          | nil =>
            cases hf : c.fields with
            | nil => rw [hf] at hcl; cases hcl
            | cons _ _ => simp [hp, hf, VExpr.lams] at h1
          | cons _ _ => simp [hp, VExpr.lams] at h1
        | [] | _ :: _ :: _ => rw [hcs] at hpr; cases hpr
      | [] | _ :: _ :: _ => rw [hts] at hpr; cases hpr
  · unfold VInductDecl.unitEqDefEq? at hunit
    cases hu : decl.isUnitStruct with
    | false => simp [hu] at hunit
    | true =>
      simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunit
      match hts : decl.types with
      | [it] =>
        rw [hts] at hunit; injection hunit with heq
        have h1 := congrArg VDefEq.lhs heq
        cases hp : decl.params with
        | nil => simp [hp, VExpr.lams] at h1
        | cons _ _ => simp [hp, VExpr.lams] at h1
      | [] | _ :: _ :: _ => rw [hts] at hunit; cases hunit

private def peelForallsSt : VExpr → VExpr
  | .forallE _ B => peelForallsSt B
  | e => e

private theorem peelForallsSt_foralls (ts : List VExpr) (r : VExpr)
    (hnr : ∀ A B, r ≠ .forallE A B) : peelForallsSt (VExpr.foralls ts r) = r := by
  induction ts with
  | nil => cases r with | forallE A B => exact absurd rfl (hnr A B) | _ => rfl
  | cons _ _ ih => exact ih

private theorem addInduct_eta_mem_identify_st {decl decl0 : VInductDecl} {it0 : VInductType}
    {df : VDefEq} (hts0 : decl0.types = [it0]) (heta0 : decl0.structEtaDefEq? = some df)
    (hmem : df ∈ decl.allDefEqs) :
    decl.structEtaDefEq? = some df ∧ ∃ it1, decl.types = [it1] ∧ it1.name = it0.name := by
  have hEtaBody : ∀ (d1 : VInductDecl) (it1 : VInductType) (df1 : VDefEq),
      d1.types = [it1] → d1.structEtaDefEq? = some df1 →
      peelLamsSt df1.lhs = .bvar 0 ∧
      (peelForallsSt df1.type).getAppFn = .const it1.name d1.indLvls := by
    intro d1 it1 df1 hts1 heta1
    unfold VInductDecl.structEtaDefEq? at heta1
    cases hnr : (d1.isNonRecStruct && d1.largeElim) with
    | false => simp [hnr] at heta1
    | true =>
      simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts1] at heta1
      match hcs : it1.ctors with
      | [c1] =>
        rw [hcs] at heta1; injection heta1 with heq; subst heq
        refine ⟨peelLamsSt_lams _ _ (fun _ _ h => by cases h), ?_⟩
        have hneF : ∀ (f : VExpr) (as : List VExpr) (A B : VExpr),
            (∀ A' B', f ≠ .forallE A' B') → VExpr.apps f as ≠ .forallE A B := by
          intro f as; induction as generalizing f with
          | nil => intro A B h; exact h A B
          | cons a rs ih => intro A B _; exact ih (.app f a) A B (fun _ _ h => by cases h)
        rw [peelForallsSt_foralls _ _ (fun A B => hneF _ _ A B (fun _ _ h => by cases h)),
            apps_getAppFn_st _ _ (fun _ _ h => by cases h)]
      | [] | _ :: _ :: _ => rw [hcs] at heta1; cases heta1
  obtain ⟨hLhs0, hTy0⟩ := hEtaBody decl0 it0 df hts0 heta0
  simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hmem
  rcases hmem with (((hiota | hk) | heta1) | hpr) | hunit
  · exfalso; obtain ⟨_, _, _, hfn⟩ := induct_iota_k_head_uvars_st (Or.inl hiota)
    rw [hLhs0] at hfn; simp [VExpr.getAppFn] at hfn
  · exfalso
    obtain ⟨_, _, _, hfn⟩ := induct_iota_k_head_uvars_st (Or.inr (Option.mem_toList.mpr hk))
    rw [hLhs0] at hfn; simp [VExpr.getAppFn] at hfn
  · have hts1 : ∃ it1, decl.types = [it1] := by
      unfold VInductDecl.structEtaDefEq? at heta1
      cases hnr : (decl.isNonRecStruct && decl.largeElim) with
      | false => simp [hnr] at heta1
      | true =>
        simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta1
        match hts' : decl.types with
        | [it1] => exact ⟨it1, rfl⟩
        | [] | _ :: _ :: _ => rw [hts'] at heta1; cases heta1
    obtain ⟨it1, hts1⟩ := hts1
    obtain ⟨_, hTy1⟩ := hEtaBody decl it1 df hts1 heta1
    rw [hTy0] at hTy1; injection hTy1 with hnmEq _
    exact ⟨heta1, it1, hts1, hnmEq.symm⟩
  · exfalso
    unfold VInductDecl.projRedDefEqs at hpr
    cases hnr : (decl.isNonRecStruct && decl.largeElim) with
    | false => simp [hnr] at hpr
    | true =>
      simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpr
      match hts' : decl.types with
      | [it1] =>
        rw [hts'] at hpr; dsimp only at hpr
        match hcs' : it1.ctors with
        | [c1] =>
          rw [hcs'] at hpr; simp only [List.mem_map] at hpr
          obtain ⟨_, _, rfl⟩ := hpr
          simp only [mkStructProj] at hLhs0
          rw [peelLamsSt_lams _ _ (fun A B => apps_ne_lam_st _ _ A B
            (fun _ _ h => by cases h))] at hLhs0
          have hfn := congrArg VExpr.getAppFn hLhs0
          rw [apps_getAppFn_st _ _ (fun _ _ h => by cases h)] at hfn
          simp [VExpr.getAppFn] at hfn
        | [] | _ :: _ :: _ => rw [hcs'] at hpr; cases hpr
      | [] | _ :: _ :: _ => rw [hts'] at hpr; cases hpr
  · exfalso
    unfold VInductDecl.unitEqDefEq? at hunit
    cases hu : decl.isUnitStruct with
    | false => simp [hu] at hunit
    | true =>
      simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunit
      match hts' : decl.types with
      | [it1] =>
        rw [hts'] at hunit; injection hunit with heq; subst heq
        rw [peelLamsSt_lams _ _ (fun _ _ h => by cases h)] at hLhs0; cases hLhs0
      | [] | _ :: _ :: _ => rw [hts'] at hunit; cases hunit

/-- **General Phase-1 Inductive Step on `SfMetaIndCore`**: preserves ALL invariants (including
`LkEnvRecWfStrong` + `IndBudSyncedFor` across ALL old + new inductives, `BudEtaSynced`,
`OneCtorNonMutNonRec`, `DefEqs{Pi,App,Const,Sort,Lam}InvCastB`, `DefEqsLamInv13`, `DEnvModel`,
`DOneCtorProjSem`) for BOTH Regime A (`InBoundInd := InBound7`, `InBound := InBound8`) AND
Regime B (`InBoundInd := fun _ => True`, `InBound := fun _ => True`)! -/
theorem sfMetaIndCore_step_induct {InBoundInd InBound : Nat → Prop} {Hsem : SemHierarchy InBound}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem Msem' : VName → List Nat → Hsem.Val}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem)
    (hIBsub : ∀ k, InBoundInd k → InBound k)
    (hadd : AddInduct lkenv env lps nparams types false lkenv' (decl.addInduct env))
    (hdom : AddInductDomainClosed lkenv lkenv' types)
    (hwfb : InductWFB InBoundInd budSub env decl okInd)
    (hAllInv : InductDefEqAllInv InBound
      (addInductBudget (InBound := InBoundInd) bud decl okInd) (decl.addInduct env)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx)
      decl)
    (hDModel' : DEnvModel Hsem (addInductBudget (InBound := InBoundInd) bud decl okInd)
      (decl.addInduct env) Msem')
    (hD1c' : DOneCtorProjSem Hsem Msem' (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx))
    (hNewRecWf : LkEnvRecWfStrong InBound
      (addInductBudget (InBound := InBoundInd) bud decl okInd) (decl.addInduct env) lkenv')
    (hNewOneCtor : OneCtorNonMutNonRec (decl.addInduct env) lkenv')
    (hNatOps' : NatOpsEnvSoundCastB InBound
      (addInductBudget (InBound := InBoundInd) bud decl okInd) (decl.addInduct env)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx))
    (hLit' : StdLitPreludeOk (addInductBudget (InBound := InBoundInd) bud decl okInd)
      (decl.addInduct env)) :
    let budSub' := addInductBudget (InBound := InBoundInd) budSub decl okInd
    let bud' := addInductBudget (InBound := InBoundInd) bud decl okInd
    let env' := decl.addInduct env
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx
    SfMetaIndCore InBound Hsem budSub' bud' env' oc' lkenv' Msem' := by
  intro budSub' bud' env' oc'
  have hwf := hwfb.wf
  have hle : env.LE env' := VInductDecl.le_addInduct hwf
  obtain ⟨_, _, vd', _, _, hlen, hdecl, hqi, _, hpresLk, htypes⟩ := hadd
  have hSubC' : budSub'.okConst = bud'.okConst := by
    funext c us; simp only [budSub', bud', addInductBudget, S.hSubC]
  have hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us := fun df us h => by
    dsimp only [budSub', bud', addInductBudget] at h ⊢
    by_cases h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList
    · rw [ite_eq_left h1] at h ⊢; exact h
    · by_cases h2 : df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
          df ∈ decl.unitEqDefEq?.toList
      · rw [ite_eq_right h1, ite_eq_left h2] at h ⊢; exact h
      · rw [ite_eq_right h1, ite_eq_right h2] at h ⊢; exact S.hSubD df us h
  have hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us :=
    fun c us hne hok => by
      have hnm : c ∉ decl.allDeclaredNames := fun hm => hne (hwf.names_fresh c hm)
      have c1 : decl.indNames.contains c = false := by
        cases h : decl.indNames.contains c
        · rfl
        · exact False.elim
            (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
      have c2 : (decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains c =
          false := by
        cases h : (decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains c
        · rfl
        · exact False.elim
            (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
      have c3 : (decl.types.map fun it' => it'.name.mkRec).contains c = false := by
        cases h : (decl.types.map fun it' => it'.name.mkRec).contains c
        · rfl
        · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
      dsimp only [bud', addInductBudget]; rw [c1, c2, c3]; exact hok
  have hBackCOld : ∀ c us, env.constants c ≠ none → bud'.okConst c us → bud.okConst c us :=
    fun c us hne hok => addInductBudget_okConst_old (fun hm => hne (hwf.names_fresh c hm)) hok
  have hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us :=
    fun df us hdf hok => by
      obtain ⟨_, hn1, hn2⟩ := dAddInduct_old_defeq_not_mem S.hUses hwf hdf
      dsimp only [bud', addInductBudget]; rw [ite_eq_right hn1, ite_eq_right hn2]; exact hok
  have hBackDOld : ∀ df us, env.defeqs df → bud'.okDefEq df us → bud.okDefEq df us :=
    fun df us hdf hok => by
      obtain ⟨_, hn1, hn2⟩ := dAddInduct_old_defeq_not_mem S.hUses hwf hdf
      dsimp only [bud', addInductBudget] at hok
      rw [ite_eq_right hn1, ite_eq_right hn2] at hok; exact hok
  have hInv : ∀ df us, env'.defeqs df → us.length = df.uvars → bud'.okDefEq df us →
      SingleDefEqAllInvCastB InBound bud' env' oc' df us := fun df us hd hl hok => by
    rcases hd with hdOld | hmem
    · have hdOld0 : env.defeqs df := by rw [addInduct_prefix_defeqs] at hdOld; exact hdOld
      exact defEqs_inv_lift_old_st hle hOldC hOldD (fun h => Or.inl h) S.hPi S.hApp S.hConst
        S.hSort S.hLam hdOld0 hl (hBackDOld df us hdOld0 hok)
    · exact hAllInv.1 df us hmem hl hok
  have hAddIndV : Spec.VEnv.AddDecl env (.induct decl) env' := .induct hwf
  have hTrConsts : ∀ (nm : LkName) (ci : LkConstInfo), lkenv'.find? nm = some ci →
      ∃ vc : VConstant, env'.constants (lkNameToVName nm) = some vc ∧
        TrConstVal env' lkenv' ci.toConstantVal vc := by
    intro nm ci hfind
    rcases hdom nm ci hfind with hold | ⟨d, lkIt, hlkIt, hnew⟩
    · obtain ⟨vc, hvc, hnd0, huv0, htr0, ⟨u, hu⟩⟩ := S.hTrEnv'.consts_tr nm ci hold
      exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hpresLk htr0,
        ⟨u, hu.mono_env hle⟩⟩
    · generalize hEnvEq : decl.addInduct env = env'' at hdecl htypes
      cases hdecl with
      | induct hdwf' =>
        have hdLt : d < vd'.types.length := by
          rw [hlen]; exact (List.getElem?_eq_some_iff.mp hlkIt).1
        obtain ⟨vIt, hvIt⟩ : ∃ vIt, vd'.types[d]? = some vIt :=
          ⟨vd'.types[d], List.getElem?_eq_getElem hdLt⟩
        obtain ⟨hnmEq, hctLen, _, ⟨iv, hivFind, _, _, _, _, _, _, _, _, _, _, hivTr⟩,
          hctors, ⟨rv, hrvFind, _, _, _, _, _, _, _, _, _, hrvTr⟩⟩ :=
          htypes d lkIt vIt hlkIt hvIt
        rcases hnew with ⟨rfl, iv0, rfl⟩ | ⟨cidx, lkC, hlkC, rfl, cv0, rfl⟩ | ⟨rfl, rv0, rfl⟩
        · rw [hivFind] at hfind; injection hfind with heq; injection heq with heq'; subst heq'
          have hInEnv : (vd'.addInduct env).constants vIt.name =
              some ⟨vd'.uvars, vd'.indTypeExpr vIt⟩ := by
            have h0 := (addInduct_const_lookup hdwf').1 d hdLt
            have hvEq : vd'.types[d] = vIt := by
              rw [List.getElem?_eq_getElem hdLt] at hvIt; exact Option.some.inj hvIt
            simpa only [hvEq] using h0
          rw [← hnmEq] at hInEnv
          exact ⟨⟨vd'.uvars, vd'.indTypeExpr vIt⟩,
            by dsimp only [env']; rwa [hEnvEq], by dsimp only [env']; rwa [hEnvEq]⟩
        · have hcLt : cidx < vIt.ctors.length := by
            rw [← hctLen]; exact (List.getElem?_eq_some_iff.mp hlkC).1
          obtain ⟨vC, hvC⟩ : ∃ vC, vIt.ctors[cidx]? = some vC :=
            ⟨vIt.ctors[cidx], List.getElem?_eq_getElem hcLt⟩
          obtain ⟨hcNmEq, _, ⟨cv, hcvFind, _, _, _, _, _, _, _, hcvTr⟩⟩ :=
            hctors cidx lkC vC hlkC hvC
          rw [hcvFind] at hfind; injection hfind with heq; injection heq with heq'; subst heq'
          have hInEnv : (vd'.addInduct env).constants vC.name =
              some ⟨vd'.uvars, vd'.ctorTypeExpr vIt vC⟩ := by
            have hvEq : vd'.types[d] = vIt := by
              rw [List.getElem?_eq_getElem hdLt] at hvIt; exact Option.some.inj hvIt
            have hcLt' : cidx < (vd'.types[d]'hdLt).ctors.length := by rw [hvEq]; exact hcLt
            have h0 := (addInduct_const_lookup hdwf').2.1 d hdLt cidx hcLt'
            have hcEq : (vd'.types[d]'hdLt).ctors[cidx]'hcLt' = vC := by
              have h1 : (vd'.types[d]'hdLt).ctors[cidx]? = some vC := by rw [hvEq]; exact hvC
              rw [List.getElem?_eq_getElem hcLt'] at h1; exact Option.some.inj h1
            have h0' : (vd'.addInduct env).constants ((vd'.types[d]'hdLt).ctors[cidx]'hcLt').name =
                some ⟨vd'.uvars, vd'.ctorTypeExpr vIt ((vd'.types[d]'hdLt).ctors[cidx]'hcLt')⟩ := by
              simpa only [hvEq] using h0
            rwa [hcEq] at h0'
          rw [← hcNmEq] at hInEnv
          exact ⟨⟨vd'.uvars, vd'.ctorTypeExpr vIt vC⟩,
            by dsimp only [env']; rwa [hEnvEq], by dsimp only [env']; rwa [hEnvEq]⟩
        · rw [hnmEq] at hfind; rw [hrvFind] at hfind
          injection hfind with heq; injection heq with heq'; subst heq'
          have hInEnv : (vd'.addInduct env).constants vIt.name.mkRec =
              some ⟨vd'.recUvars, vd'.recTypeExpr d vIt⟩ := by
            have hvEq : vd'.types[d] = vIt := by
              rw [List.getElem?_eq_getElem hdLt] at hvIt; exact Option.some.inj hvIt
            simpa only [hvEq] using (addInduct_const_lookup hdwf').2.2 d hdLt
          rw [lkNameToVName_vNameToLkName, hnmEq]
          exact ⟨⟨vd'.recUvars, vd'.recTypeExpr d vIt⟩,
            by dsimp only [env']; rwa [hEnvEq], by dsimp only [env']; rwa [hEnvEq]⟩
  have hDefnOldOnly : ∀ nm dv, lkenv'.find? nm = some (.defnInfo dv) →
      lkenv.find? nm = some (.defnInfo dv) := fun nm dv hf => by
    rcases hdom nm (.defnInfo dv) hf with hold | ⟨_, _, _, hnew⟩
    · exact hold
    · rcases hnew with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  refine
    { hIB := S.hIB
    , hSubC := hSubC'
    , hSubD := hSubD'
    , hCl := VInductDecl.closed_addInduct S.hCl hwf
    , hUses := envUsesOnlyDeclared_addInduct S.hUses hwf
    , hCur := fun {I np ni nf nrecs curIdx} hoc => by
        rcases hoc with hoc0 | hoc1
        · exact S.hCur hoc0
        · obtain ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, hlt, _, _⟩ := hoc1; exact hlt
    , h1cDecl := fun {I np ni nf nrecs curIdx} hoc => by
        rcases hoc with hoc0 | hoc1
        · obtain ⟨h1, h2⟩ := S.h1cDecl hoc0
          exact ⟨(by
                    cases hc : env.constants I with
                    | none => exact False.elim (h1 hc)
                    | some c0 => rw [hle.1 _ c0 hc]; simp),
                 (by
                    cases hc : env.constants I.mkRec with
                    | none => exact False.elim (h2 hc)
                    | some c0 => rw [hle.1 _ c0 hc]; simp)⟩
        · obtain ⟨it, c, hts, _, rfl, _, _, _, _, _, _, _⟩ := hoc1
          have hlk := addInduct_const_lookup hwf
          have hd0 : 0 < decl.types.length := by simp [hts]
          have hit0 : decl.types[0]'hd0 = it := by simp [hts]
          have h1 := hlk.1 0 hd0; rw [hit0] at h1
          have h2 := hlk.2.2 0 hd0; rw [hit0] at h2
          exact ⟨by simp [env', h1], by simp [env', h2]⟩
    , hConstsTr := fun nm ci hf =>
        let ⟨vc, hvc, hnd0, huv0, htr0, _⟩ := hTrConsts nm ci hf
        ⟨vc, hvc, hnd0, huv0, htr0⟩
    , hQuotTr := fun hq => by
        have hq0 := S.hQuotTr (hqi ▸ hq)
        exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
          hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
    , hDefnsTr := fun nm dv hfd hs => by
        have hf : lkenv'.find? nm = some (.defnInfo dv) := by
          unfold LkEnv.findDefn? at hfd
          cases h1 : lkenv'.find? nm with
          | none => simp [h1] at hfd
          | some c0 => cases c0 <;> simp [h1] at hfd; subst hfd; rfl
        have hf0 := hDefnOldOnly nm dv hf
        obtain ⟨vc, val', hvc, htrV, hdf0⟩ := S.hDefnsTr nm dv (by simp [LkEnv.findDefn?, hf0]) hs
        exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hpresLk htrV, hle.2 _ hdf0⟩
    , hTrEnv' := ⟨.decl S.hTrEnv'.env_wf hAddIndV, hTrConsts,
        fun hq => by
          have hq0 := S.hTrEnv'.quot_tr (hqi ▸ hq)
          exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
            hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩,
        fun nm dv hfd hs => by
          have hf : lkenv'.find? nm = some (.defnInfo dv) := by
            unfold LkEnv.findDefn? at hfd
            cases h1 : lkenv'.find? nm with
            | none => simp [h1] at hfd
            | some c0 => cases c0 <;> simp [h1] at hfd; subst hfd; rfl
          have hf0 := hDefnOldOnly nm dv hf
          obtain ⟨vc, val', hvc, htrV, hdeq⟩ :=
            S.hTrEnv'.defns_tr nm dv (by simp [LkEnv.findDefn?, hf0]) hs
          exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hpresLk htrV, hdeq.mono_env hle⟩⟩
    , hPi := fun df us hd hl hok => (hInv df us hd hl hok).1
    , hApp := fun df us hd hl hok => (hInv df us hd hl hok).2.1
    , hConst := fun df us hd hl hok => (hInv df us hd hl hok).2.2.1
    , hSort := fun df us hd hl hok => (hInv df us hd hl hok).2.2.2.1
    , hLam := fun df us hd hl hok => (hInv df us hd hl hok).2.2.2.2
    , hLam13 := fun df hd => by
        rcases hd with hdOld | hmem
        · have hdOld0 : env.defeqs df := by rw [addInduct_prefix_defeqs] at hdOld; exact hdOld
          obtain ⟨hL, hR⟩ := S.hLam13 df hdOld0
          exact ⟨fun A b h => let ⟨B, hB⟩ := hL A b h; ⟨B, hB.mono_env hle⟩,
                 fun A b h => let ⟨B, hB⟩ := hR A b h; ⟨B, hB.mono_env hle⟩⟩
        · exact hAllInv.2 df hmem
    , hDefnBud := fun nm u0 val0 ty0 us hdf hokC => by
        rcases hdf with hdOld | hmem
        · have hdOld0 : env.defeqs ⟨u0, .const nm (VLevel.params u0), val0, ty0⟩ := by
            rw [addInduct_prefix_defeqs] at hdOld; exact hdOld
          have hInEnv : env.constants nm ≠ none := fun hn => by
            have hu := (S.hUses.2 _ hdOld0).1; simp [VExpr.hasConst, hn] at hu
          exact hOldD _ us hdOld0
            (S.hDefnBud nm u0 val0 ty0 us hdOld0 (hBackCOld nm us hInEnv hokC))
        · exact False.elim (addInduct_defn_not_mem_st hmem)
    , hQSync := fun hqi' => by
        obtain ⟨hnQL, hnQI⟩ := quotDefEq_not_in_allDefEqs_st decl
        have hL0 : env.defeqs vQuotLiftDefEq := by
          rcases hqi'.2.2.2.2.1 with h | h
          · rw [addInduct_prefix_defeqs] at h; exact h
          · exact False.elim (hnQL h)
        have hI0 : env.defeqs vQuotIndDefEq := by
          rcases hqi'.2.2.2.2.2 with h | h
          · rw [addInduct_prefix_defeqs] at h; exact h
          · exact False.elim (hnQI h)
        have hQIn : env.constants vNameQuot ≠ none := fun hn => by
          have hu := (S.hUses.2 _ hI0).2.2
          simp [vQuotIndDefEq, vQuotRelTy, VExpr.foralls, VExpr.apps, VExpr.hasConst, hn] at hu
        have hMkIn : env.constants vNameQuotMk ≠ none := fun hn => by
          have hu := (S.hUses.2 _ hL0).1
          simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
            VExpr.hasConst, hn] at hu
        have hLiftIn : env.constants vNameQuotLift ≠ none := fun hn => by
          have hu := (S.hUses.2 _ hL0).1
          simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
            VExpr.hasConst, hn] at hu
        have hIndIn : env.constants vNameQuotInd ≠ none := fun hn => by
          have hu := (S.hUses.2 _ hI0).1
          simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps, VExpr.hasConst, hn] at hu
        have hConstBack : ∀ c ci, env.constants c ≠ none → env'.constants c = some ci →
            env.constants c = some ci := fun c ci hne hc' => by
          cases hc : env.constants c with
          | none => exact False.elim (hne hc)
          | some ci0 => have h1 := hle.1 c ci0 hc; rw [hc'] at h1; exact h1.symm
        have hqi0 : QuotInitialized env :=
          ⟨hConstBack _ _ hQIn hqi'.1, hConstBack _ _ hMkIn hqi'.2.1,
           hConstBack _ _ hLiftIn hqi'.2.2.1, hConstBack _ _ hIndIn hqi'.2.2.2.1, hL0, hI0⟩
        obtain ⟨hLs, hIs⟩ := S.hQSync hqi0
        exact ⟨fun u w h => hOldD _ _ hL0 (hLs u w (hBackCOld _ _ hLiftIn h)),
               fun u h => hOldD _ _ hI0 (hIs u (hBackCOld _ _ hIndIn h))⟩
    , hEtaBud := fun decl0 it0 df us hts0 heta0 hdf' hokC' => by
        rcases hdf' with hdOld | hmem
        · have hdOld0 : env.defeqs df := by rw [addInduct_prefix_defeqs] at hdOld; exact hdOld
          exact budEtaSynced_mono_noNewDefEq_st hOldD hBackCOld (fun _ h => h) S.hUses S.hEtaBud
            decl0 it0 df us hts0 heta0 hdOld0 hokC'
        · have hSyncNew := indBudSyncedFor_addInductBudget hIBsub S.hUses S.hSubC S.hSubD hwfb
          obtain ⟨hEta1, it1, hts1, hnmEq⟩ := addInduct_eta_mem_identify_st hts0 heta0 hmem
          exact hSyncNew.2.1 it1 (by simp [hts1]) df (by simp [hEta1]) us (hnmEq ▸ hokC')
    , hNatOps := hNatOps'
    , hRecWf := hNewRecWf
    , hOneCtorNM := hNewOneCtor
    , hLit := hLit'
    , hSafe := fun nm dv hfd => by
        have hf : lkenv'.find? nm = some (.defnInfo dv) := by
          unfold LkEnv.findDefn? at hfd
          cases h1 : lkenv'.find? nm with
          | none => simp [h1] at hfd
          | some c0 => cases c0 <;> simp [h1] at hfd; subst hfd; rfl
        exact S.hSafe nm dv (by simp [LkEnv.findDefn?, hDefnOldOnly nm dv hf])
    , hNoLP := fun nm dv hf => S.hNoLP nm dv (hDefnOldOnly nm dv hf)
    , hDModel := hDModel'
    , hD1c := hD1c' }

/-- Verbatim `SfMetaIndState` Phase-1 inductive step (Regime B / general `InBound`). -/
theorem sfMetaIndState_step_induct {InBound : Nat → Prop} {Hsem : SemHierarchy InBound}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem Msem' : VName → List Nat → Hsem.Val}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (S : SfMetaIndState InBound Hsem budSub bud env oc lkenv Msem)
    (hadd : AddInduct lkenv env lps nparams types false lkenv' (decl.addInduct env))
    (hdom : AddInductDomainClosed lkenv lkenv' types)
    (hwfb : InductWFB InBound budSub env decl okInd)
    (hstd : RespectsStdHooks (.induct decl))
    (hAllInv : InductDefEqAllInv InBound
      (addInductBudget (InBound := InBound) bud decl okInd) (decl.addInduct env)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx)
      decl)
    (hDModel' : DEnvModel Hsem (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) Msem')
    (hD1c' : DOneCtorProjSem Hsem Msem' (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx))
    (hNewRecWf : LkEnvRecWfStrong InBound
      (addInductBudget (InBound := InBound) bud decl okInd) (decl.addInduct env) lkenv')
    (hNewOneCtor : OneCtorNonMutNonRec (decl.addInduct env) lkenv')
    (hNatOps' : NatOpsEnvSoundCastB InBound
      (addInductBudget (InBound := InBound) bud decl okInd) (decl.addInduct env)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx))
    (hLit' : StdLitPreludeOk (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env)) :
    SfMetaIndState InBound Hsem
      (addInductBudget (InBound := InBound) budSub decl okInd)
      (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx)
      lkenv' Msem' :=
  ⟨sfMetaIndCore_step_induct S.toSfMetaIndCore (fun _ h => h) hadd hdom hwfb hAllInv hDModel'
    hD1c' hNewRecWf hNewOneCtor hNatOps' hLit',
   .decl S.wf_cast (.induct hwfb hstd)⟩

/-- **Regime A (`WFStd3CastB7`, `Sort 0..8`, `<= std3`) Phase-1 Inductive Step**! -/
theorem sfMetaIndState7_step_induct {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem Msem' : VName → List Nat → boundedHierarchy8.Val}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hadd : AddInduct lkenv env lps nparams types false lkenv' (decl.addInduct env))
    (hdom : AddInductDomainClosed lkenv lkenv' types)
    (hwfb : InductWFB InBound7 budSub env decl okInd)
    (hstd : RespectsStdHooks (.induct decl))
    (hAllInv : InductDefEqAllInv InBound8
      (addInductBudget (InBound := InBound7) bud decl okInd) (decl.addInduct env)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx)
      decl)
    (hDModel' : DEnvModel boundedHierarchy8
      (addInductBudget (InBound := InBound7) bud decl okInd) (decl.addInduct env) Msem')
    (hD1c' : DOneCtorProjSem boundedHierarchy8 Msem' (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx))
    (hNewRecWf : LkEnvRecWfStrong InBound8
      (addInductBudget (InBound := InBound7) bud decl okInd) (decl.addInduct env) lkenv')
    (hNewOneCtor : OneCtorNonMutNonRec (decl.addInduct env) lkenv')
    (hNatOps' : NatOpsEnvSoundCastB InBound8
      (addInductBudget (InBound := InBound7) bud decl okInd) (decl.addInduct env)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx))
    (hLit' : StdLitPreludeOk (addInductBudget (InBound := InBound7) bud decl okInd)
      (decl.addInduct env)) :
    SfMetaIndState7
      (addInductBudget (InBound := InBound7) budSub decl okInd)
      (addInductBudget (InBound := InBound7) bud decl okInd)
      (decl.addInduct env)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx)
      lkenv' Msem' :=
  ⟨sfMetaIndCore_step_induct S.toSfMetaIndCore (fun _ => inBound7_to_inBound8) hadd hdom hwfb
    hAllInv hDModel' hD1c' hNewRecWf hNewOneCtor hNatOps' hLit',
   .decl S.wf7 (.induct hwfb hstd)⟩

/-! ## 5. Master Projections (`WhnfRecCicRulesCastBLinked`, `SfZeroAlgMetaInput`, `TcSoundOpsBCast`)
-/

theorem sfMetaIndState_to_castMeta {InBound Hsem budSub bud env oc lkenv Msem}
    (S : SfMetaIndState InBound Hsem budSub bud env oc lkenv Msem) :
    TcCastMeta InBound bud env oc lkenv :=
  ⟨S.hIB, tcEnvMetaCastB_of_wfStd3CastB_exact S.wf_cast S.hPi S.hApp S.hConst,
   S.wf_cast.curIdx_lt, fun h => isDefEqCastB_sort_inv S.hSort h⟩

/-- Discharge ALL `8/8` `CtxWfCastB`-guarded fields of `WhnfRecSpineMetaCastBWf` directly from
`SfMetaIndState` + minimal 4-field `CrMetaBaseWf` + `NoZeroIndexOneCtor`! -/
theorem sfMetaIndState_to_whnfRecSpineWf {InBound Hsem budSub bud env lkenv Msem v}
    (S : SfMetaIndState InBound Hsem budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hNZI : NoZeroIndexOneCtor lkenv)
    (C : CrMetaBaseWf InBound bud env v) :
    WhnfRecSpineMetaCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
  C.to_whnfRecSpineWf Hsem S.hCl S.hApp S.hConst S.hLam S.hDModel
    S.hRecWf.to_lkEnvRecWf hNZI

/-- **`CtxWfCastB`-Guarded Meta-Theory Bundle (`SfMetaIndWfMetaBundle`):**
Holds ALL non-CR pure CIC invariants verbatim (including `TcDeltaCastMeta`,
`TcDefEqStructCastBMetaCore`, `LkEnvRecWf`, `DEnvModel`, `StdLitPreludeOk`, `NatOpsEnvSoundCastB`,
`BudQuotSynced`, `NoMultiFieldStruct`, `hKLink`, `hNoEtaEnv`) alongside the **non-vacuous
`CtxWfCastB`-guarded** CR interfaces (`WhnfRecSpineMetaCastBWf`, `BetaOneSoundCastBWf`,
`hSuccArgWf`, `CastBTypeTo13Wf`, `StrengthenLcUninhWf`) — ZERO unguarded-`Γ` hypotheses! -/
structure SfMetaIndWfMetaBundle (InBound : Nat → Prop) (budSub bud : VBudget)
    (env : Spec.VEnv) (lkenv : LkEnv) (v : Nat → Nat)
    (Hsem : SemHierarchy InBound) (Msem : VName → List Nat → Hsem.Val) : Prop where
  hIB : InBoundWf InBound
  htrEnv : TrEnvCastB InBound budSub bud env (fun _ _ _ _ _ _ => False) lkenv
  hPi : DefEqsPiInvCastB InBound bud env (fun _ _ _ _ _ _ => False)
  hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False)
  hConst : DefEqsConstInvB bud env
  hSort : DefEqsSortInvCastB InBound bud env
  hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False)
  hLam13 : DefEqsLamInv13 env
  hDefnBud : DefnConstImpliesDefEqB bud env
  hTrEnv' : TrEnv' lkenv env
  hSafe : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  hLit : StdLitPreludeOk bud env
  hNoLP : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → lkExprNoLetProj dv.value
  hnm : NoMultiFieldStruct lkenv
  hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false
  hQSync : BudQuotSynced bud env
  hEtaBud : BudEtaSynced bud env
  hNatOps : NatOpsEnvSoundCastB InBound bud env (fun _ _ _ _ _ _ => False)
  hRecWf : LkEnvRecWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv
  hProjAr : ProjArityOk env lkenv
  hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
    lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
    decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
    decl.kDefEq? = some df →
    ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name
  hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
    (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False
  hDModel : DEnvModel Hsem bud env Msem
  hSpineWf : WhnfRecSpineMetaCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v
  hBetaOneWf : BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v
  hSuccArgWf : ∀ {U v0 Γ a A},
    CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ (.app vNatSucc a) A →
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ a (.const vNameNat [])
  h13Wf : CastBTypeTo13Wf InBound bud env (fun _ _ _ _ _ _ => False) v
  hUninhWf : StrengthenLcUninhWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v

theorem SfMetaIndWfMetaBundle.to_structMetaCore {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem) :
    TcDefEqStructCastBMetaCore InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
  tcDefEqStructCastBMetaCore_of_noEta_exact B.hIB B.htrEnv.wf_cast B.hPi B.hApp
    B.hConst B.hSort B.hLam B.hnm B.hnoEta

/-- **Master Discharge of `SfMetaIndWfMetaBundle`** from inductively-preserved `SfMetaIndState`
+ minimal 4-field `CtxWfCastB`-guarded `CrMetaBaseWf` + stream-level structural guards! -/
theorem sfMetaIndState_to_wfMetaBundle {InBound Hsem budSub bud env lkenv Msem v}
    (S : SfMetaIndState InBound Hsem budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hnm : NoMultiFieldStruct lkenv)
    (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False)
    (hCr : ∀ v0, CrMetaBaseWf InBound bud env v0) :
    SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem where
  hIB := S.hIB
  htrEnv := S.to_trEnvCastB
  hPi := S.hPi
  hApp := S.hApp
  hConst := S.hConst
  hSort := S.hSort
  hLam := S.hLam
  hLam13 := S.hLam13
  hDefnBud := S.hDefnBud
  hTrEnv' := S.hTrEnv'
  hSafe := S.hSafe
  hLit := S.hLit
  hNoLP := S.hNoLP
  hnm := hnm
  hnoEta := hnoEta
  hQSync := S.hQSync
  hEtaBud := S.hEtaBud
  hNatOps := S.hNatOps
  hRecWf := S.hRecWf.to_lkEnvRecWf
  hProjAr := S.to_projArityOk
  hKLink := hKLink
  hNoEtaEnv := hNoEtaEnv
  hDModel := S.hDModel
  hSpineWf := sfMetaIndState_to_whnfRecSpineWf S hNZI (hCr v)
  hBetaOneWf := (hCr v).to_betaOneWf S.hCl S.hApp S.hLam
  hSuccArgWf := fun {_ v0 _ _ _} hWf h =>
    (hCr v0).to_succArgWf S.hCl S.hApp S.hConst S.hLit.1 hWf h
  h13Wf := (hCr v).to_castBTypeTo13Wf
  hUninhWf := (hCr v).to_strengthenLcUninhWf hnm

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 sfMetaIndCore_step_quot
#assert_std3 sfMetaIndState_step_quot_top
#assert_std3 sfMetaIndState7_step_quot
#assert_std3 sfMetaIndCore_step_induct
#assert_std3 sfMetaIndState_step_induct
#assert_std3 sfMetaIndState7_step_induct
#assert_std3 sfMetaIndState_to_castMeta
#assert_std3 sfMetaIndState_to_whnfRecSpineWf
#assert_std3 SfMetaIndWfMetaBundle
#assert_std3 SfMetaIndWfMetaBundle.to_structMetaCore
#assert_std3 sfMetaIndState_to_wfMetaBundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
