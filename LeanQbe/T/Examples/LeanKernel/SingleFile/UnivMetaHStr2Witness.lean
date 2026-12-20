/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Zero-Hypothesis Concrete `hStr2` & `CrMetaBaseWfB` Witnesses (`Sort 0..8` & Regime B)
(`SingleFile/UnivMetaHStr2Witness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) **`0`-hypothesis** (`!ty.isForall`,
compile-time `#eval`-verified!) concrete witnesses unconditionally discharging `CrMetaBaseWfB`
(ZERO `hStr2` residual!) and full `.letE`-inclusive `StrengthenLcUninhWfB` on concrete
environments at finite `Sort 0..8` (`boundedHierarchy8`, `0` `OmegaInaccessible`!), alongside the
sharpness obstructions and Regime B unbounded completion:

1. **`wit_hStr2_empty_bounded8_zero_hyp`** (`VEnv.empty`, `VBudget.empty`, `Sort 0..8`):
   - Full **`CrMetaBaseWfB`** (`0` `hStr2` residual!), full **`StrengthenLcUninhWfB`** (ALL 10
     non-`.proj` constructors including `.letE`!), full `ctx_strengthen_hasTypeCastB_to_13_wf`,
     PLUS live positive `.letE` binder-dropping and `Sort 8` ceiling strengthening derivations
     across uninhabited `vFalseH := ∀ P : Prop, P`!
2. **`wit_hStr2_myIdOnly_bounded8_zero_hyp`** (`envMyIdOnly`, `budMyIdOnly`, `Sort 0..8`):
   - Full **`CrMetaBaseWfB`** (`0` `hStr2` residual!), full **`StrengthenLcUninhWfB`** (including
     `.letE`!), full `ctx_strengthen_hasTypeCastB_to_13_wf`, PLUS live positive `myId.{6}`
     strengthening across uninhabited `vFalseH` into 13-rule `envMyIdOnly.HasType`!
3. **`wit_hStr2_boolId_bounded8_zero_hyp`** (`envBoolId`, `budBoolId`, `Sort 0..8` — inductive
   `Bool`, dependent `Bool.rec.{u}` with BOTH iota rules, AND `myId.{u}`!):
   - Full **`CrMetaBaseWfB`** (`0` `hStr2` residual!), full **`StrengthenLcUninhWfB`** (including
     `.letE`!), full `ctx_strengthen_hasTypeCastB_to_13_wf`, PLUS live positive `Bool.true`
     strengthening across uninhabited `vFalseH` into 13-rule `envBoolId.HasType`!
4. **`wit_hStr2_sharpness_and_kissat_zero_hyp`** (`0` hypotheses, `<= std3`):
   - Jointly certifies Obstruction 1 (`obstruct_hStr2_arbitrary_closed_bounded8`), Obstruction 2
     (`obstruct_unbounded13_not_in_bounded8`), Avenue A inhabited-binder strengthening LIVE at
     `Sort 9` (outside `InBound8`!) with ill-formed `pre = [.bvar 42]`, AND the live `bs_kissat`
     audit (`maxConcreteLevel = 1 ≤ 7`, `maxEvalAtCap5 = 5 ≤ 7`) showing `InBound8` suffices for
     100% of `bs_kissat` and `WFStd3CastB7`!
5. **`wit_hStr2_regimeB_unbounded`** (Regime B on `envBoolId` over ANY
   `H : SemHierarchy (fun _ => True)` at `VBudget.top`, NO `Sort 8` ceiling!):
   - Full `CrMetaBaseWfB (fun _ => True) VBudget.top envBoolId (fun _ => 1)`, full
     `StrengthenLcUninhWfB` (equivalent to verbatim `TrExprS` via `trExprS_to_trExprSB_unbounded`),
     unbounded 13-rule `envBoolId.HasType` strengthening on `CtxWf13`, AND Regime B Obstruction 1!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Witness

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitnessPrelude
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds

open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaHStr2Witness leaked arch imports: {arch.toList}"

public section

private theorem vEnv_empty_closed_h : Spec.VEnv.empty.Closed :=
  ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem envMyIdOnly_closed_h : envMyIdOnly.Closed := by
  refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
  · simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hc
    split at hc
    · injection hc with h; subst h
      exact ⟨by simp [vMyIdTy, VExpr.LevelWF, VLevel.WF], by simp [vMyIdTy, VExpr.ClosedN]⟩
    · cases hc
  · simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
    rcases hd with h | rfl
    · cases h
    · exact ⟨⟨by simp [vMyIdDf, VExpr.LevelWF, VLevel.WF], by simp [vMyIdDf, VExpr.ClosedN]⟩,
             ⟨by simp [vMyIdDf, vMyIdVal, VExpr.LevelWF, VLevel.WF],
              by simp [vMyIdDf, vMyIdVal, VExpr.ClosedN]⟩,
             ⟨by simp [vMyIdDf, vMyIdTy, VExpr.LevelWF, VLevel.WF],
              by simp [vMyIdDf, vMyIdTy, VExpr.ClosedN]⟩⟩

private theorem envMyIdOnly_no_ind_h {I : VName} {decl : VInductDecl} {d : Nat}
    {hd : d < decl.types.length}
    (hc : envMyIdOnly.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) :
    False := by
  simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hc
  split at hc
  · injection hc with h1
    have hTy : VExpr.foralls (decl.params ++ (decl.types[d]'hd).indices) (.sort decl.level) =
        vMyIdTy := (VConstant.mk.inj h1).2.symm
    cases hL : decl.params ++ (decl.types[d]'hd).indices with
    | nil => rw [hL] at hTy; simp [VExpr.foralls, vMyIdTy] at hTy
    | cons _ r1 =>
      cases r1 with
      | nil => rw [hL] at hTy; simp [VExpr.foralls, vMyIdTy] at hTy
      | cons _ r2 =>
        cases r2 with
        | nil => rw [hL] at hTy; simp [VExpr.foralls, vMyIdTy] at hTy
        | cons _ _ => rw [hL] at hTy; simp [VExpr.foralls, vMyIdTy] at hTy
  · cases hc

private theorem envMyIdOnly_no_quot_h (hQ : QuotInitialized envMyIdOnly) : False := by
  have hne : vNameQuot ≠ vNameMyId := fun h => by
    injection h with _ h'; exact (by decide : "Quot" ≠ "myId") (String.toUTF8_toList_inj h')
  have hNone : envMyIdOnly.constants vNameQuot = none := by
    simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hne]
  have hSome := hQ.1
  rw [hNone] at hSome; cases hSome

private theorem ctxWfCastB_vFalseH {bud : VBudget} {env : Spec.VEnv} :
    CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) [vFalseH] := by
  have h0 : InBound8 (VLevel.eval (fun _ => 1) .zero) := by simp [InBound8, VLevel.eval]
  have h1 : InBound8 (VLevel.eval (fun _ => 1) (.succ .zero)) := by simp [InBound8, VLevel.eval]
  have hTy : HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) [] vFalseH
      (.sort (.imax (.succ .zero) .zero)) :=
    .forallEDF h1 h0 (.sortDF trivial trivial (VLevel.equiv_refl _) h1) (.bvar .zero)
  exact .cons .nil (by simp [InBound8, VLevel.eval]) hTy

/-! ## 1. Witness 1 (`0` Hypotheses, `Sort 0..8`): `VEnv.empty` -/

/-- **Zero-Hypothesis Concrete `hStr2` & `CrMetaBaseWfB` Witness 1 (`VEnv.empty`, `Sort 0..8`):**
discharges `CrMetaBaseWfB` with **ZERO `hStr2` residual**, discharges `.letE`-inclusive
`StrengthenLcUninhWfB` across all 10 non-`.proj` constructors, discharges
`SfMetaIndWfMetaBundleB` directly via `sfMetaIndState_to_wfMetaBundleB_of_crMetaBaseWfB` +
`crMetaBaseWfB_of_gEnvModel`, discharges `ctx_strengthen_hasTypeCastB_to_13_wf`, AND runs live
`.letE` binder-dropping + `Sort 8` ceiling strengthening across uninhabited
`vFalseH := ∀ P : Prop, P`! -/
theorem wit_hStr2_empty_bounded8_zero_hyp :
    CrMetaBaseWfB InBound8 VBudget.empty Spec.VEnv.empty (fun _ => 1) ∧
    StrengthenLcUninhWfB InBound8 VBudget.empty Spec.VEnv.empty ({ constants := [] } : LkEnv)
      (fun _ => 1) ∧
    SfMetaIndWfMetaBundleB InBound8 VBudget.empty VBudget.empty Spec.VEnv.empty
      ({ constants := [] } : LkEnv) (fun _ => 1) boundedHierarchy8
      (fun _ _ => dDefault boundedHierarchy8) ∧
    (∀ {U k n Γ Γ' e0 T0},
      CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ →
      CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ' →
      CtxLift k n Γ Γ' →
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ' (e0.liftN n k) (T0.liftN n k) →
      Spec.VEnv.empty.HasType U Γ e0 T0) ∧
    -- Live positive `.letE` strengthening under uninhabited `vFalseH` AND `Sort 8` ceiling!
    (let lkLet : LkExpr :=
        .letE .anonymous (.sort .zero)
          (.forallE .anonymous (.sort .zero) (.bvar 0) .default) (.bvar 0) false
     let l7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
     (∃ e0' T0,
       TrExprSB InBound8 VBudget.empty Spec.VEnv.empty ({ constants := [] } : LkEnv) []
         (fun _ => 1) VLCtx.empty lkLet e0' ∧
       TrExprS Spec.VEnv.empty ({ constants := [] } : LkEnv) [] VLCtx.empty lkLet e0' ∧
       HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
         0 (fun _ => 1) [] e0' T0) ∧
     Spec.VEnv.empty.HasType 0 [] (.lam (.sort l7) (.sort l7))
       (.forallE (.sort l7) (.sort (.succ l7)))) := by
  have hH := boundedHierarchy8
  have hcl := vEnv_empty_closed_h
  have hM : ∀ U, ∃ M, GEnvModel hH VBudget.empty Spec.VEnv.empty U (fun _ => 1) M := fun U =>
    ⟨_, gEnvModel_empty hH VBudget.empty U (fun _ => 1)⟩
  have hSyn := defEqsSynInvB_empty InBound8 VBudget.empty
  have hCrBAll : ∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound8 VBudget.empty Spec.VEnv.empty v0 :=
    fun v0 hvPos0 =>
      crMetaBaseWfB_of_gEnvModel hH hcl hvPos0
        (fun U => ⟨_, gEnvModel_empty hH VBudget.empty U v0⟩) hSyn
        (fun _ ⟨_, _, _, _, hc⟩ => by cases hc)
        (fun _ ⟨_, _, _, _, hc⟩ => by cases hc)
        (fun _ hQ => by have h := hQ.1; cases h)
        (fun _ _ hc => by cases hc)
  have hCrB : CrMetaBaseWfB InBound8 VBudget.empty Spec.VEnv.empty (fun _ => 1) :=
    hCrBAll (fun _ => 1) (fun _ => Nat.le_refl 1)
  have hBundleB : SfMetaIndWfMetaBundleB InBound8 VBudget.empty VBudget.empty Spec.VEnv.empty
      ({ constants := [] } : LkEnv) (fun _ => 1) boundedHierarchy8
      (fun _ _ => dDefault boundedHierarchy8) :=
    sfMetaIndState_to_wfMetaBundleB_of_crMetaBaseWfB
      (sfMetaIndState_empty boundedHierarchy8 inBoundWf_le8 rfl (fun _ _ h => h))
      (fun _ => Nat.le_refl 1)
      (fun U => ⟨_, gEnvModel_empty boundedHierarchy8 VBudget.empty U (fun _ => 1)⟩) hSyn
      (fun _ _ _ _ h => by simp [LkEnv.find?] at h)
      (fun _ _ _ h => by simp [LkEnv.find?] at h)
      (fun _ _ h => by simp [LkEnv.find?] at h)
      (fun h => by simp [LkEnv.find?] at h)
      (fun {_ df} hAll hSome => hAll df (by simp [VInductDecl.allDefEqs, hSome]))
      hCrBAll
  have hUninh : StrengthenLcUninhWfB InBound8 VBudget.empty Spec.VEnv.empty
      ({ constants := [] } : LkEnv) (fun _ => 1) :=
    fun hwf hnp hlc htr hT =>
      strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn
        hwf hnp hlc htr hT
  have hCast13 : ∀ {U k n Γ Γ' e0 T0},
      CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ →
      CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ' →
      CtxLift k n Γ Γ' →
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ' (e0.liftN n k) (T0.liftN n k) →
      Spec.VEnv.empty.HasType U Γ e0 T0 := fun {U _ _ _ _ _ _} hwf hwf' hl h =>
    ctx_strengthen_hasTypeCastB_to_13_wf hH VBudget.empty Spec.VEnv.empty U (fun _ => 1)
      hcl (fun _ _ => Nat.le_refl 1) (gEnvModel_empty hH VBudget.empty U (fun _ => 1)) hSyn
      hwf hwf' hl h
  -- Live `.letE` strengthening across uninhabited `[vFalseH]`:
  let lkLet : LkExpr :=
    .letE .anonymous (.sort .zero)
      (.forallE .anonymous (.sort .zero) (.bvar 0) .default) (.bvar 0) false
  have hWfF : CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [vFalseH] := ctxWfCastB_vFalseH
  have h0 : InBound8 (VLevel.eval (fun _ => 1) .zero) := by simp [InBound8, VLevel.eval]
  have h1 : InBound8 (VLevel.eval (fun _ => 1) (.succ .zero)) := by simp [InBound8, VLevel.eval]
  have hSort0B : HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) [vFalseH]
      (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial (VLevel.equiv_refl _) h1
  have hFalseB : HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) [vFalseH]
      vFalseH (.sort .zero) := by
    have hIm : HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) [vFalseH]
        vFalseH (.sort (.imax (.succ .zero) .zero)) :=
      .forallEDF h1 h0 hSort0B (.bvar .zero)
    have hEq : IsDefEqB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) [vFalseH]
        (.sort (.imax (.succ .zero) .zero)) (.sort .zero)
        (.sort (.succ (.imax (.succ .zero) .zero))) :=
      .sortDF ⟨trivial, trivial⟩ trivial (fun _ => by simp [VLevel.eval])
        (by simp [InBound8, VLevel.eval])
    exact .defeq (u := .succ (.imax (.succ .zero) .zero)) (by simp [InBound8, VLevel.eval]) hEq hIm
  have hTrLet : TrExprSB InBound8 VBudget.empty Spec.VEnv.empty ({ constants := [] } : LkEnv) []
      (fun _ => 1) (VLCtx.empty.pushLam none vFalseH) lkLet vFalseH := by
    refine .letE (.sort rfl) (.forallE (.sort rfl) (.bvar rfl)) h1 hSort0B hFalseB (.bvar rfl)
  obtain ⟨e0', T0, hTrB0, hTrS0, hT0, _⟩ := hUninh (lps := []) (Δ := VLCtx.empty) hWfF
    (by simp [lkLet, lkExprNoProj]) (by simp [lkLet, lkExprLC, LkExpr.structLooseBVarRange])
    hTrLet (isDefEqB_to_isDefEqCastB hFalseB)
  -- Live `Sort 8` ceiling strengthening from `[vFalseH]` to `[]` into 13-rule `VEnv.empty.HasType`!
  let l7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  have h8 : InBound8 (VLevel.eval (fun _ => 1) (.succ l7)) := by simp [InBound8, l7, VLevel.eval]
  have hLam7Ext : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [vFalseH]
      ((VExpr.lam (.sort l7) (.sort l7)).liftN 1 0)
      ((VExpr.forallE (.sort l7) (.sort (.succ l7))).liftN 1 0) :=
    .lamDF h8
      (.sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF]) (VLevel.equiv_refl _) h8)
      (.sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF]) (VLevel.equiv_refl _) h8)
  have hLam7_13 : Spec.VEnv.empty.HasType 0 [] (.lam (.sort l7) (.sort l7))
      (.forallE (.sort l7) (.sort (.succ l7))) :=
    hCast13 .nil hWfF (CtxLift.zero (Δ := [vFalseH]) rfl) hLam7Ext
  exact ⟨hCrB, hUninh, hBundleB, @hCast13, ⟨⟨e0', T0, hTrB0, hTrS0, hT0⟩, hLam7_13⟩⟩

/-! ## 2. Witness 2 (`0` Hypotheses, `Sort 0..8`): `envMyIdOnly` (`budMyIdOnly`) -/

/-- **Zero-Hypothesis Concrete `hStr2` & `CrMetaBaseWfB` Witness 2 (`envMyIdOnly`, `Sort 0..8`):**
discharges `CrMetaBaseWfB` with **ZERO `hStr2` residual**, full `.letE`-inclusive
`StrengthenLcUninhWfB`, `ctx_strengthen_hasTypeCastB_to_13_wf`, PLUS live strengthening of
`myId.{6}` across uninhabited `vFalseH` directly into 13-rule `envMyIdOnly.HasType`! -/
theorem wit_hStr2_myIdOnly_bounded8_zero_hyp :
    CrMetaBaseWfB InBound8 budMyIdOnly envMyIdOnly (fun _ => 1) ∧
    StrengthenLcUninhWfB InBound8 budMyIdOnly envMyIdOnly lkenvMyIdOnly (fun _ => 1) ∧
    (∀ {U k n Γ Γ' e0 T0},
      CtxWfCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ →
      CtxWfCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ' →
      CtxLift k n Γ Γ' →
      HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ' (e0.liftN n k) (T0.liftN n k) →
      envMyIdOnly.HasType U Γ e0 T0) ∧
    (let l6 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ .zero)))))
     envMyIdOnly.HasType 0 [] (.const vNameMyId [l6]) (vMyIdTy.instL [l6])) := by
  have hH := boundedHierarchy8
  have hcl := envMyIdOnly_closed_h
  have hBConst : ∀ k, budMyIdOnly.okConst vNameMyId [k] →
      InBound8 (k + 1) ∧ budMyIdOnly.okDefEq vMyIdDf [k] := fun k h => by
    simp only [budMyIdOnly, List.getD_cons_zero, true_and] at h ⊢
    exact ⟨by simp [InBound8]; omega, h⟩
  have hBDefEq : ∀ k, budMyIdOnly.okDefEq vMyIdDf [k] →
      InBound8 (k + 1) ∧ budMyIdOnly.okConst vNameMyId [k] := fun k h => by
    simp only [budMyIdOnly, List.getD_cons_zero, true_and] at h ⊢
    exact ⟨by simp [InBound8]; omega, h⟩
  have hM : ∀ U, ∃ M, GEnvModel hH budMyIdOnly envMyIdOnly U (fun _ => 1) M := fun U =>
    ⟨_, gEnvModel_myIdOnly hH (fun _ _ => Nat.le_refl 1) hBConst hBDefEq⟩
  have hSyn := defEqsSynInvB_myIdOnly hH (fun k h => (hBConst k h).1) (fun k h => (hBDefEq k h).1)
  have hCrB : CrMetaBaseWfB InBound8 budMyIdOnly envMyIdOnly (fun _ => 1) :=
    crMetaBaseWfB_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn
      (fun _ ⟨_, _, _, _, hc⟩ => False.elim (envMyIdOnly_no_ind_h hc))
      (fun _ ⟨_, _, _, _, hc⟩ => False.elim (envMyIdOnly_no_ind_h hc))
      (fun _ hQ => False.elim (envMyIdOnly_no_quot_h hQ))
      (fun _ _ hc => False.elim (envMyIdOnly_no_ind_h hc))
  have hUninh : StrengthenLcUninhWfB InBound8 budMyIdOnly envMyIdOnly lkenvMyIdOnly (fun _ => 1) :=
    fun hwf hnp hlc htr hT =>
      strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn
        hwf hnp hlc htr hT
  have hCast13 : ∀ {U k n Γ Γ' e0 T0},
      CtxWfCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ →
      CtxWfCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ' →
      CtxLift k n Γ Γ' →
      HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ' (e0.liftN n k) (T0.liftN n k) →
      envMyIdOnly.HasType U Γ e0 T0 := fun {U _ _ _ _ _ _} hwf hwf' hl h =>
    ctx_strengthen_hasTypeCastB_to_13_wf hH budMyIdOnly envMyIdOnly U (fun _ => 1)
      hcl (fun _ _ => Nat.le_refl 1)
      (gEnvModel_myIdOnly hH (fun _ _ => Nat.le_refl 1) hBConst hBDefEq) hSyn hwf hwf' hl h
  let l6 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ .zero)))))
  have hcId : envMyIdOnly.constants vNameMyId = some ⟨1, vMyIdTy⟩ := by
    simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hId6Ext : HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [vFalseH]
      ((VExpr.const vNameMyId [l6]).liftN 1 0) ((vMyIdTy.instL [l6]).liftN 1 0) := by
    have hId6C : HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
        0 (fun _ => 1) [vFalseH] (.const vNameMyId [l6]) (vMyIdTy.instL [l6]) :=
      .constDF hcId rfl rfl (fun l hl => by simp at hl; subst hl; simp [l6, VLevel.WF])
        (fun l hl => by simp at hl; subst hl; simp [l6, VLevel.WF])
        (.cons (VLevel.equiv_refl _) .nil) (by simp [budMyIdOnly, l6, VLevel.eval])
    simpa [vMyIdTy, VExpr.instL, VExpr.liftN] using hId6C
  have hId6_13 : envMyIdOnly.HasType 0 [] (.const vNameMyId [l6]) (vMyIdTy.instL [l6]) :=
    hCast13 .nil ctxWfCastB_vFalseH (CtxLift.zero (Δ := [vFalseH]) rfl) hId6Ext
  exact ⟨hCrB, hUninh, @hCast13, hId6_13⟩

/-! ## 3. Witness 3 (`0` Hypotheses, `Sort 0..8`): `envBoolId` (`budBoolId`) -/

/-- **Zero-Hypothesis Concrete `hStr2` & `CrMetaBaseWfB` Witness 3 (`envBoolId`, `Sort 0..8` —
inductive `Bool`, dependent `Bool.rec.{u}` with BOTH iota rules, AND `myId.{u}`!):**
discharges `CrMetaBaseWfB` with **ZERO `hStr2` residual**, full `.letE`-inclusive
`StrengthenLcUninhWfB`, `ctx_strengthen_hasTypeCastB_to_13_wf`, PLUS live strengthening of
`Bool.true : Bool` across uninhabited `vFalseH` directly into 13-rule `envBoolId.HasType`! -/
theorem wit_hStr2_boolId_bounded8_zero_hyp :
    CrMetaBaseWfB InBound8 budBoolId envBoolId (fun _ => 1) ∧
    StrengthenLcUninhWfB InBound8 budBoolId envBoolId lkenvBoolId (fun _ => 1) ∧
    (∀ {U k n Γ Γ' e0 T0},
      CtxWfCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ →
      CtxWfCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ' →
      CtxLift k n Γ Γ' →
      HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ' (e0.liftN n k) (T0.liftN n k) →
      envBoolId.HasType U Γ e0 T0) ∧
    envBoolId.HasType 0 [] (.const vNameBoolTrue []) (.const vNameBool []) := by
  have hH := boundedHierarchy8
  have hcl := envBoolId_closed
  have hIotaEq : vBoolDecl.iotaDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
  have hB2 : InBound8 2 := by simp [InBound8]
  have hokB : budBoolId.okConst vNameBool [] := Or.inl rfl
  have hokF : budBoolId.okConst vNameBoolFalse [] := Or.inr (Or.inl rfl)
  have hokT : budBoolId.okConst vNameBoolTrue [] := Or.inr (Or.inr (Or.inl rfl))
  have hneIdR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hneR_B : vNameBool.mkRec ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
  have hneR_F : vNameBool.mkRec ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneR_T : vNameBool.mkRec ≠ vNameBoolTrue := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneId_B : vNameMyId ≠ vNameBool := fun h => by
    injection h with _ h'; exact (by decide : "myId" ≠ "Bool") (String.toUTF8_toList_inj h')
  have hneId_F : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneId_T : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIotaF_Id : boolIotaFalseDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hneIotaT_Id : boolIotaTrueDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hBRec : ∀ k, budBoolId.okConst vNameBool.mkRec [k] →
      InBound8 (k + 1) ∧ budBoolId.okDefEq boolIotaFalseDfB [k] ∧
      budBoolId.okDefEq boolIotaTrueDfB [k] := fun k h => by
    simp only [budBoolId, hneR_B, hneR_F, hneR_T, hneIdR.symm, false_or, false_and, or_false,
      true_and, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega,
      Or.inl ⟨by rw [hIotaEq]; exact List.mem_cons_self .., h⟩,
      Or.inl ⟨by rw [hIotaEq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩⟩
  have hBIdC : ∀ k, budBoolId.okConst vNameMyId [k] →
      InBound8 (k + 1) ∧ budBoolId.okDefEq vMyIdDf [k] := fun k h => by
    simp only [budBoolId, hneId_B, hneId_F, hneId_T, hneIdR, false_or, false_and, true_and,
      List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr h⟩
  have hBIdD : ∀ k, budBoolId.okDefEq vMyIdDf [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameMyId [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false,
      hneIotaF_Id.symm, hneIotaT_Id.symm, false_and, false_or, true_and,
      List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  have hBIotaF : ∀ k, budBoolId.okDefEq boolIotaFalseDfB [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameBool.mkRec [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false, hneIotaF_Id,
      true_or, true_and, false_and, or_false, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  have hBIotaT : ∀ k, budBoolId.okDefEq boolIotaTrueDfB [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameBool.mkRec [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false, hneIotaT_Id,
      or_true, true_and, false_and, or_false, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  have hMU : ∀ U,
      GEnvModel hH budBoolId envBoolId U (fun _ => 1) (gBoolIdM hH budBoolId U (fun _ => 1)) :=
    fun U => gEnvModel_boolId hH (fun _ _ => Nat.le_refl 1) hB2 hokB hokF hokT
      hBRec hBIdC hBIdD (fun k h => (hBIotaF k h).1) (fun k h => (hBIotaT k h).1)
  have hM : ∀ U, ∃ M, GEnvModel hH budBoolId envBoolId U (fun _ => 1) M := fun U => ⟨_, hMU U⟩
  have hSyn := defEqsSynInvB_boolId hH hB2 hokB hokF hokT (fun k h => (hBRec k h).1)
    (fun k h => (hBIdC k h).1) (fun k h => (hBIdD k h).1) hBIotaF hBIotaT
  have hCrB : CrMetaBaseWfB InBound8 budBoolId envBoolId (fun _ => 1) :=
    crMetaBaseWfB_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn
      (fun {U _ _ _ _ _ _ _} hwf hInd hPi hI =>
        pi_ind_disj_boolId hH (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hPi hI)
      (fun {U _ _ _ _ _} hwf hInd hI =>
        sort_ind_disj_boolId hH (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hI)
      (fun _ hQ _ _ _ _ _ _ => quot_inj_boolId (_x := .sort .zero) hQ)
      (fun {U _ _ _ _ _ _ _ _ _ _ _} hwf _ hc hP1 hI1 hP2 hI2 _ _ hx1 hx2 =>
        ind_inj_boolId hH (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hc hP1 hI1 hP2 hI2 hx1 hx2)
  have hUninh : StrengthenLcUninhWfB InBound8 budBoolId envBoolId lkenvBoolId (fun _ => 1) :=
    fun hwf hnp hlc htr hT =>
      strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn
        hwf hnp hlc htr hT
  have hCast13 : ∀ {U k n Γ Γ' e0 T0},
      CtxWfCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ →
      CtxWfCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ' →
      CtxLift k n Γ Γ' →
      HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ' (e0.liftN n k) (T0.liftN n k) →
      envBoolId.HasType U Γ e0 T0 := fun {U _ _ _ _ _ _} hwf hwf' hl h =>
    ctx_strengthen_hasTypeCastB_to_13_wf hH budBoolId envBoolId U (fun _ => 1)
      hcl (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hwf' hl h
  have hcT : envBoolId.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    have hConstEq : ∀ c, envBoolId.constants c =
        if c = vNameMyId then some ⟨1, vMyIdTy⟩
        else if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
        else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
        else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
        else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
        else none := fun _ => rfl
    rw [hConstEq]; simp [hneId_T.symm, hneR_T.symm]
  have hTrueExt : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [vFalseH]
      ((VExpr.const vNameBoolTrue []).liftN 1 0) ((VExpr.const vNameBool []).liftN 1 0) :=
    .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
  have hTrue13 : envBoolId.HasType 0 [] (.const vNameBoolTrue []) (.const vNameBool []) :=
    hCast13 .nil ctxWfCastB_vFalseH (CtxLift.zero (Δ := [vFalseH]) rfl) hTrueExt
  exact ⟨hCrB, hUninh, @hCast13, hTrue13⟩

/-! ## 4. Witness 4 (`0` Hypotheses, `<= std3`): Sharpness, Obstructions, & `bs_kissat` -/

/-- **Zero-Hypothesis Sharpness, Obstructions, Avenue A `Sort 9` Live Witness, & `bs_kissat`
Sufficiency (`0` hypotheses, `<= std3`!):**
1. Obstruction 1: `envBadHStr2` refutes arbitrary-`env.Closed` strengthening at `Sort 0..1` even
   with `EnvModel boundedHierarchy8`,
2. Obstruction 2: `Sort 9` separates unrestricted 13-rule `VEnv.HasType` from `InBound8`,
3. Avenue A live witness: `ctx_strengthen_13_inhabited` strengthens `Sort 9 : Sort 10` across
   inhabited `[Prop]` EVEN WITH ill-formed `pre = [.bvar 42]`,
4. `bs_kissat` sufficiency: concrete `sfDecodeFilePure bs_kissat` audit confirms
   `maxConcreteLevel = 1 ≤ 7` and `maxEvalAtCap5 = 5 ≤ 7` (100% within `InBound8`!). -/
theorem wit_hStr2_sharpness_and_kissat_zero_hyp :
    (envBadHStr2.Closed ∧
     EnvModel boundedHierarchy8 VBudget.top envBadHStr2 ⟨fun _ _ => boundedHierarchy8.propFalse⟩ ∧
     CtxWfB InBound8 VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []] ∧
     HasTypeB InBound8 VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
       (vBadTrueProof.liftN 1 0) ((VExpr.const vNameBadA []).liftN 1 0) ∧
     ¬ HasTypeB InBound8 VBudget.top envBadHStr2 0 (fun _ => 1) []
       vBadTrueProof (.const vNameBadA [])) ∧
    (CtxWf13 Spec.VEnv.empty 0 [vFalseH] ∧
     CtxWf13 Spec.VEnv.empty 0 [.sort vLevel9] ∧
     Spec.VEnv.empty.HasType 0 [vFalseH]
       ((VExpr.sort vLevel9).liftN 1 0) ((VExpr.sort (.succ vLevel9)).liftN 1 0) ∧
     (¬ ∃ T, HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) []
         (.sort vLevel9) T) ∧
     ¬ CtxWfB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) [.sort vLevel9]) ∧
    -- Avenue A live witness at `Sort 9` with ill-formed `pre = [.bvar 42]` across inhabited `Prop`:
    Spec.VEnv.empty.HasType 0 [.bvar 42] (.sort vLevel9) (.sort (.succ vLevel9)) ∧
    -- `bs_kissat` sufficiency (`maxConcreteLevel = 1 ≤ 7`, `maxEvalAtCap5 = 5 ≤ 7`):
    (∃ ds, sfDecodeFilePure bs_kissat = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary ∧
      expectedNativeBinAuditSummary.maxConcreteLevel ≤ 7 ∧
      expectedNativeBinAuditSummary.maxEvalAtCap5 ≤ 7) := by
  have hwf9 : vLevel9.WF 0 := by simp [vLevel9, VLevel.WF]
  have hPropInh : Spec.VEnv.empty.HasType 0 [] vFalseH (.sort .zero) := by
    have hIm : Spec.VEnv.empty.HasType 0 [] vFalseH (.sort (.imax (.succ .zero) .zero)) :=
      .forallEDF (.sortDF trivial trivial (VLevel.equiv_refl _)) (.bvar .zero)
    exact .defeq (.sortDF (l1 := .imax (.succ .zero) .zero) (l2 := .zero)
      ⟨trivial, trivial⟩ trivial (fun _ => by simp [VLevel.eval])) hIm
  have hLift42 : CtxLift ([VExpr.bvar 42]).length 1 ([.bvar 42] ++ [])
      ([.bvar 43] ++ [.sort .zero]) := by
    simpa [VExpr.liftN] using CtxLift.succ (A := .bvar 42)
      (CtxLift.zero (Δ := [.sort .zero]) (Γ := []) rfl)
  have hSort9Pre : Spec.VEnv.empty.HasType 0 ([.bvar 43] ++ [.sort .zero])
      ((VExpr.sort vLevel9).liftN 1 ([VExpr.bvar 42]).length)
      ((VExpr.sort (.succ vLevel9)).liftN 1 ([VExpr.bvar 42]).length) :=
    .sortDF hwf9 hwf9 (VLevel.equiv_refl _)
  have hAvenueA := ctx_strengthen_13_inhabited vEnv_empty_closed_h hPropInh hLift42 hSort9Pre
  obtain ⟨ds, hDec, hSum, _⟩ := nv_indPreserve_bs_kissat_audit_and_chain_zero_hyp.{0}.1
  exact ⟨obstruct_hStr2_arbitrary_closed_bounded8,
    obstruct_unbounded13_not_in_bounded8,
    hAvenueA,
    ⟨ds, hDec, hSum, by decide, by decide⟩⟩

/-! ## 5. Witness 5 (Regime B Unbounded): `SemHierarchy (fun _ => True)` at `VBudget.top` -/

/-- **Regime B Unbounded `hStr2` & `CrMetaBaseWfB` Witness (`envBoolId`, `VBudget.top`, NO
`Sort 8` ceiling!):** over ANY `H : SemHierarchy (fun _ => True)`, discharges `CrMetaBaseWfB`,
`.letE`-inclusive `StrengthenLcUninhWfB` (equivalent to verbatim `TrExprS`!), unbounded 13-rule
`envBoolId.HasType` strengthening on `CtxWf13`, AND Regime B Obstruction 1! -/
theorem wit_hStr2_regimeB_unbounded (H : SemHierarchy (fun _ => True)) :
    CrMetaBaseWfB (fun _ => True) VBudget.top envBoolId (fun _ => 1) ∧
    StrengthenLcUninhWfB (fun _ => True) VBudget.top envBoolId lkenvBoolId (fun _ => 1) ∧
    SfMetaIndWfMetaBundleB (fun _ => True) VBudget.top VBudget.top Spec.VEnv.empty
      ({ constants := [] } : LkEnv) (fun _ => 1) H (fun _ _ => dDefault H) ∧
    (∀ {U k n Γ Γ' e0 T0},
      CtxWf13 envBoolId U Γ → CtxWf13 envBoolId U Γ' → CtxLift k n Γ Γ' →
      envBoolId.HasType U Γ' (e0.liftN n k) (T0.liftN n k) →
      envBoolId.HasType U Γ e0 T0) ∧
    (envBadHStr2.Closed ∧ CtxWf13 envBadHStr2 0 [.const vNameBadA []] ∧
     envBadHStr2.HasType 0 [.const vNameBadA []]
       (vBadTrueProof.liftN 1 0) ((VExpr.const vNameBadA []).liftN 1 0) ∧
     ¬ envBadHStr2.HasType 0 [] vBadTrueProof (.const vNameBadA [])) := by
  have hcl := envBoolId_closed
  have hMU : ∀ U, GEnvModel H VBudget.top envBoolId U (fun _ => 1)
      (gBoolIdM H VBudget.top U (fun _ => 1)) := fun U =>
    gEnvModel_boolId H (fun _ _ => Nat.le_refl 1) trivial trivial trivial trivial
      (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial) (fun _ _ => trivial)
  have hM : ∀ U, ∃ M, GEnvModel H VBudget.top envBoolId U (fun _ => 1) M := fun U => ⟨_, hMU U⟩
  have hSyn := defEqsSynInvB_boolId H (bud := VBudget.top) trivial trivial trivial trivial
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
  have hBundleTop : SfMetaIndWfMetaBundleB (fun _ => True) VBudget.top VBudget.top Spec.VEnv.empty
      ({ constants := [] } : LkEnv) (fun _ => 1) H (fun _ _ => dDefault H) :=
    sfMetaIndState_to_wfMetaBundleB_of_crMetaBaseWfB
      (sfMetaIndState_empty_top H)
      (fun _ => Nat.le_refl 1)
      (fun U => ⟨_, gEnvModel_empty H VBudget.top U (fun _ => 1)⟩)
      (defEqsSynInvB_empty (fun _ => True) VBudget.top)
      (fun _ _ _ _ h => by simp [LkEnv.find?] at h)
      (fun _ _ _ h => by simp [LkEnv.find?] at h)
      (fun _ _ h => by simp [LkEnv.find?] at h)
      (fun h => by simp [LkEnv.find?] at h)
      (fun {_ df} hAll hSome => hAll df (by simp [VInductDecl.allDefEqs, hSome]))
      (fun v0 hvPos0 =>
        crMetaBaseWfB_of_gEnvModel H vEnv_empty_closed_h hvPos0
          (fun U => ⟨_, gEnvModel_empty H VBudget.top U v0⟩)
          (defEqsSynInvB_empty (fun _ => True) VBudget.top)
          (fun _ ⟨_, _, _, _, hc⟩ => by cases hc)
          (fun _ ⟨_, _, _, _, hc⟩ => by cases hc)
          (fun _ hQ => by have h := hQ.1; cases h)
          (fun _ _ hc => by cases hc))
  refine ⟨crMetaBaseWfB_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn
      (fun {U _ _ _ _ _ _ _} hwf hInd hPi hI =>
        pi_ind_disj_boolId H (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hPi hI)
      (fun {U _ _ _ _ _} hwf hInd hI =>
        sort_ind_disj_boolId H (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hI)
      (fun _ hQ _ _ _ _ _ _ => quot_inj_boolId (_x := .sort .zero) hQ)
      (fun {U _ _ _ _ _ _ _ _ _ _ _} hwf _ hc hP1 hI1 hP2 hI2 _ _ hx1 hx2 =>
        ind_inj_boolId H (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hc hP1 hI1 hP2 hI2 hx1 hx2),
    fun hwf hnp hlc htr hT =>
      strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn
        hwf hnp hlc htr hT,
    hBundleTop,
    fun {U _ _ _ _ _ _} hwf hwf' hl h =>
      ctx_strengthen_env_hasType_unbounded_of_gEnvModel H hcl (fun _ _ => Nat.le_refl 1)
        (hMU U) hSyn hwf hwf' hl h,
    obstruct_hStr2_arbitrary_closed_unbounded13 H⟩

end

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) Verification Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nms := [
    ``wit_hStr2_empty_bounded8_zero_hyp,
    ``wit_hStr2_myIdOnly_bounded8_zero_hyp,
    ``wit_hStr2_boolId_bounded8_zero_hyp,
    ``wit_hStr2_sharpness_and_kissat_zero_hyp
  ]
  for nm in nms do
    let some ci := env.find? nm
      | throwError "missing witness declaration {nm}"
    if ci.type.isForall then
      throwError "witness {nm} MUST have 0 hypotheses (`isForall = false`), got: {ci.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 wit_hStr2_empty_bounded8_zero_hyp
#assert_std3 wit_hStr2_myIdOnly_bounded8_zero_hyp
#assert_std3 wit_hStr2_boolId_bounded8_zero_hyp
#assert_std3 wit_hStr2_sharpness_and_kissat_zero_hyp
#assert_std3 wit_hStr2_regimeB_unbounded

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Witness
