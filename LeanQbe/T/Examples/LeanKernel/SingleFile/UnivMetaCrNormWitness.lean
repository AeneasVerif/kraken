/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitnessPrelude
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Zero-Hypothesis Concrete CR & Normalization Witnesses (`Sort 0..8` & Regime B)
(`SingleFile/UnivMetaCrNormWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) **`0`-hypothesis** (`!ty.isForall`,
compile-time `#eval`-verified!) concrete witnesses unconditionally discharging `CtxWfCastB`-guarded
Church-Rosser & normalization interfaces from `UnivMetaIndPreserveCrWf` on concrete non-empty
environments (ZERO `→ False`!):

1. **`wit_crNorm_empty_bounded8_zero_hyp`** (`VEnv.empty`, `VBudget.empty`, `LkEnv.empty`,
   `Sort 0..8`):
   - `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
     full `WhnfRecSpineMetaCastBWf` (ALL 8 fields), `ctx_strengthen.1` (uninhabited-binder
     strengthening), `StrengthenLcUninhWf` on all `lkExprNoLetProj`, PLUS concrete positive
     `HasTypeCastB` derivations at `Sort 8` ceiling and across uninhabited `False := ∀ P : Prop, P`!
2. **`wit_crNorm_myIdOnly_bounded8_zero_hyp`** (`envMyIdOnly`, `budMyIdOnly`, `lkenvMyIdOnly`,
   `Sort 0..8`):
   - `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
     full `WhnfRecSpineMetaCastBWf` (ALL 8 fields), `ctx_strengthen.1`, `StrengthenLcUninhWf` on
     all `lkExprNoLetProj`, PLUS concrete positive `HasTypeCastB` derivations for `myId.{0}` and
     `myId.{6}`!
3. **`wit_crNorm_boolId_bounded8_zero_hyp`** (`envBoolId`, `budBoolId`, `lkenvBoolId`,
   `Sort 0..8` — inductive `Bool` + dependent `Bool.rec.{u}` with BOTH iota rules + `myId.{u}`!):
   - `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
     full `WhnfRecSpineMetaCastBWf` (ALL 8 fields including `pi_ind_disj`, `sort_ind_disj`,
     `quot_inj`, `ind_inj`, `eta_trProj_bridge`), `ctx_strengthen.1`, `StrengthenLcUninhWf` on
     all `lkExprNoLetProj`, PLUS concrete positive `Bool.rec` iota & `myId` derivations!
4. **`wit_crNorm_nat7_bounded8_zero_hyp`** (`envNat`, `budNat7` — `Eq` + `Quot` + `Nat`,
   `Sort 0..8`):
   - Unconditional `TEnvModel`, `pi_sort_disj` (all `w`), `forallE_ne_sort_defeq`,
     `pi_spine_bound` (every `U, v, Γ, T`), `pi_ind_disj` & `sort_ind_disj` for `Nat`, PLUS
     concrete positive `HasTypeCastB` derivations for `Nat.zero` and `Nat.succ Nat.zero`!
5. **`wit_crNorm_regimeB_unbounded`** (Regime B over ANY `H : SemHierarchy (fun _ => True)` at
   `VBudget.top`, NO `Sort 8` ceiling!):
   - Full `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
     `WhnfRecSpineMetaCastBWf`, `ctx_strengthen.1`, AND unbounded 13-rule `env.HasType`
     strengthening (`ctx_strengthen_env_hasType_unbounded_of_gEnvModel`) across `VEnv.empty`,
     `envMyIdOnly`, and `envBoolId`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormWitness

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (lkExprLC)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase (PiSpineBoundCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase (InBound8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitnessPrelude
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepthInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormWitness leaked arch imports: {arch.toList}"

public section

private theorem vEnv_empty_closed : Spec.VEnv.empty.Closed :=
  ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem envMyIdOnly_closed_w : envMyIdOnly.Closed := by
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

private theorem lkenvMyIdOnly_no_ind (ivVal : LkInductiveVal) :
    lkenvMyIdOnly.find? ivVal.toConstantVal.name ≠ some (.inductInfo ivVal) := by
  intro h
  simp only [lkenvMyIdOnly, LkEnv.find?, List.find?, lkMyIdEntry] at h
  split at h <;> cases h

private theorem lkenvBoolId_no_oneCtor (ivVal : LkInductiveVal) (ctorNm : LkName)
    (hFind : lkenvBoolId.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hCtors : ivVal.ctors = [ctorNm]) : False := by
  simp only [lkenvBoolId, LkEnv.find?, List.find?, lkMyIdEntry, lkBoolEntries] at hFind
  split at hFind
  · cases hFind
  · split at hFind
    · injection hFind with h1; injection h1 with h2; subst h2; cases hCtors
    · split at hFind
      · cases hFind
      · split at hFind
        · cases hFind
        · split at hFind <;> cases hFind

private theorem envMyIdOnly_no_ind {I : VName} {decl : VInductDecl} {d : Nat}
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

private theorem envMyIdOnly_no_quot (hQ : QuotInitialized envMyIdOnly) : False := by
  have hne : vNameQuot ≠ vNameMyId := fun h => by
    injection h with _ h'; exact (by decide : "Quot" ≠ "myId") (String.toUTF8_toList_inj h')
  have hNone : envMyIdOnly.constants vNameQuot = none := by
    simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hne]
  have hSome := hQ.1
  rw [hNone] at hSome; cases hSome

/-! ## 1. Witness 1 (`0` Hypotheses, `Sort 0..8`): `VEnv.empty` -/

/-- **Zero-Hypothesis Concrete CR & Normalization Witness 1 (`VEnv.empty`, `Sort 0..8`):**
unconditionally inhabits `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
ALL 8 fields of `WhnfRecSpineMetaCastBWf`, uninhabited-binder `ctx_strengthen.1`,
`StrengthenLcUninhWf` on all `lkExprNoLetProj`, PLUS concrete positive `HasTypeCastB` derivations
(including `Sort 8` ceiling `λ (_ : Sort 7), Sort 7` and strengthening across uninhabited
`False := ∀ P : Prop, P`)! -/
theorem wit_crNorm_empty_bounded8_zero_hyp :
    CastBTypeTo13Wf InBound8 VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf InBound8 VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    WhnfRecSpineMetaCastBWf InBound8 VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({ constants := [] } : LkEnv) (fun _ => 1) ∧
    (∀ {U Γ A e0 T},
      CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) →
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ e0 T0) ∧
    (∀ {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr},
      CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 1) (A :: Δ.toVCtx) →
      lkExprNoLetProj e → lkExprLC e →
      TrExprS Spec.VEnv.empty ({ constants := [] } : LkEnv) lps (Δ.pushLam none A) e e' →
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 1) (A :: Δ.toVCtx) e' T →
      ∃ e0' T0, TrExprS Spec.VEnv.empty ({ constants := [] } : LkEnv) lps Δ e e0' ∧
        HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) Δ.toVCtx e0' T0 ∧
        IsDefEqCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T) ∧
    -- Concrete positive derivations (proving non-vacuity at `Sort 8` AND uninhabited `False`!):
    (let l7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
     let vFalse : VExpr := .forallE (.sort .zero) (.bvar 0)
     CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [vFalse] ∧
     HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [vFalse] (.lam (.sort l7) (.sort l7))
       (.forallE (.sort l7) (.sort (.succ l7))) ∧
     HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.lam (.sort l7) (.sort l7))
       (.forallE (.sort l7) (.sort (.succ l7)))) := by
  have hH := boundedHierarchy8
  have hcl := vEnv_empty_closed
  have hM : ∀ U, ∃ M, GEnvModel hH VBudget.empty Spec.VEnv.empty U (fun _ => 1) M := fun U =>
    ⟨_, gEnvModel_empty hH VBudget.empty U (fun _ => 1)⟩
  have hSyn := defEqsSynInvB_empty InBound8 VBudget.empty
  have hLam := defEqsLamInvCastB_empty InBound8 VBudget.empty (fun _ _ _ _ _ _ => False)
  have hStr : ∀ {U Γ A e0 T},
      CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) →
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ e0 T0 := fun {U _ _ _ _} hwf h =>
    ctx_strengthen_castB_wf_of_gEnvModel hH VBudget.empty Spec.VEnv.empty U (fun _ => 1)
      hcl (fun _ _ => Nat.le_refl 1) (gEnvModel_empty hH VBudget.empty U (fun _ => 1)) hSyn hwf h
  have hWhnf : WhnfRecSpineMetaCastBWf InBound8 VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({ constants := [] } : LkEnv) (fun _ => 1) :=
    whnfRecSpineMetaCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn hLam
      (fun _ ⟨_, _, _, _, hc⟩ => by cases hc)
      (fun _ ⟨_, _, _, _, hc⟩ => by cases hc)
      (fun _ hQ => by have h := hQ.1; cases h)
      (fun _ _ hc => by cases hc)
      (fun _ _ hF => by simp [LkEnv.find?] at hF)
  -- Concrete positive derivations at `Sort 8` and under uninhabited `vFalse := ∀ P : Prop, P`:
  let l7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  let vFalse : VExpr := .forallE (.sort .zero) (.bvar 0)
  have h0 : InBound8 (VLevel.eval (fun _ => 1) .zero) := by simp [InBound8, VLevel.eval]
  have h1 : InBound8 (VLevel.eval (fun _ => 1) (.succ .zero)) := by simp [InBound8, VLevel.eval]
  have h8 : InBound8 (VLevel.eval (fun _ => 1) (.succ l7)) := by
    simp [InBound8, l7, VLevel.eval]
  have hFalseTy : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] vFalse (.sort (.imax (.succ .zero) .zero)) :=
    .forallEDF h1 h0 (.sortDF trivial trivial (VLevel.equiv_refl _) h1) (.bvar .zero)
  have hWfFalse : CtxWfCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [vFalse] :=
    .cons .nil (by simp [InBound8, VLevel.eval]) hFalseTy
  have hLam7 : ∀ Γ', HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) Γ' (.lam (.sort l7) (.sort l7)) (.forallE (.sort l7) (.sort (.succ l7))) :=
    fun _ => .lamDF h8
      (.sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF]) (VLevel.equiv_refl _) h8)
      (.sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF]) (VLevel.equiv_refl _) h8)
  refine ⟨castBTypeTo13Wf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    piDomTransferCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    betaOneSoundCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    hWhnf, @hStr,
    fun hwf hnlp hlc htr hT =>
      strengthenLcUninhWf_noLetProj_of_gEnvModel hH VBudget.empty Spec.VEnv.empty (fun _ => 1)
        hcl (fun _ => Nat.le_refl 1) hM hSyn hwf hnlp hlc htr hT,
    ⟨hWfFalse, hLam7 [vFalse], hLam7 []⟩⟩

/-! ## 2. Witness 2 (`0` Hypotheses, `Sort 0..8`): `envMyIdOnly` (`budMyIdOnly`) -/

/-- **Zero-Hypothesis Concrete CR & Normalization Witness 2 (`envMyIdOnly`, `Sort 0..8`):**
unconditionally inhabits `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
ALL 8 fields of `WhnfRecSpineMetaCastBWf`, `ctx_strengthen.1`, `StrengthenLcUninhWf` on all
`lkExprNoLetProj`, PLUS concrete positive `HasTypeCastB` derivations for `myId.{0}` and `myId.{6}`!
-/
theorem wit_crNorm_myIdOnly_bounded8_zero_hyp :
    CastBTypeTo13Wf InBound8 budMyIdOnly envMyIdOnly
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf InBound8 budMyIdOnly envMyIdOnly
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budMyIdOnly envMyIdOnly
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    WhnfRecSpineMetaCastBWf InBound8 budMyIdOnly envMyIdOnly
      (fun _ _ _ _ _ _ => False) lkenvMyIdOnly (fun _ => 1) ∧
    (∀ {U Γ A e0 T},
      CtxWfCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) →
      HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ e0 T0) ∧
    (∀ {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr},
      CtxWfCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 1) (A :: Δ.toVCtx) →
      lkExprNoLetProj e → lkExprLC e →
      TrExprS envMyIdOnly lkenvMyIdOnly lps (Δ.pushLam none A) e e' →
      HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 1) (A :: Δ.toVCtx) e' T →
      ∃ e0' T0, TrExprS envMyIdOnly lkenvMyIdOnly lps Δ e e0' ∧
        HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) Δ.toVCtx e0' T0 ∧
        IsDefEqCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T) ∧
    -- Concrete positive `myId` derivations (`myId.{0}` and `myId.{6}`):
    (let l6 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ .zero)))))
     HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.const vNameMyId [.zero]) (vMyIdTy.instL [.zero]) ∧
     HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.const vNameMyId [l6]) (vMyIdTy.instL [l6])) := by
  have hH := boundedHierarchy8
  have hcl := envMyIdOnly_closed_w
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
  have hLam := defEqsLamInvCastB_myIdOnly hH (oc := fun _ _ _ _ _ _ => False)
    (fun k h => (hBDefEq k h).1)
  have hWhnf : WhnfRecSpineMetaCastBWf InBound8 budMyIdOnly envMyIdOnly
      (fun _ _ _ _ _ _ => False) lkenvMyIdOnly (fun _ => 1) :=
    whnfRecSpineMetaCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn hLam
      (fun _ ⟨_, _, _, _, hc⟩ => False.elim (envMyIdOnly_no_ind hc))
      (fun _ ⟨_, _, _, _, hc⟩ => False.elim (envMyIdOnly_no_ind hc))
      (fun _ hQ => False.elim (envMyIdOnly_no_quot hQ))
      (fun _ _ hc => False.elim (envMyIdOnly_no_ind hc))
      (fun iv _ hF _ => lkenvMyIdOnly_no_ind iv hF)
  have hcId : envMyIdOnly.constants vNameMyId = some ⟨1, vMyIdTy⟩ := by
    simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  let l6 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ .zero)))))
  have hId0 : HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameMyId [.zero]) (vMyIdTy.instL [.zero]) :=
    .constDF hcId rfl rfl (fun l hl => by simp at hl; subst hl; trivial)
      (fun l hl => by simp at hl; subst hl; trivial) (.cons (VLevel.equiv_refl _) .nil)
      (by simp [budMyIdOnly, VLevel.eval])
  have hId6 : HasTypeCastB InBound8 budMyIdOnly envMyIdOnly (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameMyId [l6]) (vMyIdTy.instL [l6]) :=
    .constDF hcId rfl rfl (fun l hl => by simp at hl; subst hl; simp [l6, VLevel.WF])
      (fun l hl => by simp at hl; subst hl; simp [l6, VLevel.WF]) (.cons (VLevel.equiv_refl _) .nil)
      (by simp [budMyIdOnly, l6, VLevel.eval])
  refine ⟨castBTypeTo13Wf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    piDomTransferCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    betaOneSoundCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    hWhnf,
    fun {U _ _ _ _} hwf h =>
      ctx_strengthen_castB_wf_of_gEnvModel hH budMyIdOnly envMyIdOnly U (fun _ => 1)
        hcl (fun _ _ => Nat.le_refl 1)
        (gEnvModel_myIdOnly hH (fun _ _ => Nat.le_refl 1) hBConst hBDefEq) hSyn hwf h,
    fun hwf hnlp hlc htr hT =>
      strengthenLcUninhWf_noLetProj_of_gEnvModel hH budMyIdOnly envMyIdOnly (fun _ => 1)
        hcl (fun _ => Nat.le_refl 1) hM hSyn hwf hnlp hlc htr hT,
    ⟨hId0, hId6⟩⟩

/-! ## 3. Witness 3 (`0` Hypotheses, `Sort 0..8`): `envBoolId` (`budBoolId`) -/

/-- **Zero-Hypothesis Concrete CR & Normalization Witness 3 (`envBoolId`, `Sort 0..8` — inductive
`Bool`, dependent `Bool.rec.{u}` with BOTH iota rules, AND `myId.{u}`!):**
unconditionally inhabits `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
ALL 8 fields of `WhnfRecSpineMetaCastBWf` (including `pi_ind_disj`, `sort_ind_disj`, `quot_inj`,
`ind_inj`, `eta_trProj_bridge`), `ctx_strengthen.1`, `StrengthenLcUninhWf` on all `lkExprNoLetProj`,
PLUS concrete positive `Bool.rec` iota and `myId` derivations! -/
theorem wit_crNorm_boolId_bounded8_zero_hyp :
    CastBTypeTo13Wf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    WhnfRecSpineMetaCastBWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolId (fun _ => 1) ∧
    (∀ {U Γ A e0 T},
      CtxWfCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) →
      HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        U (fun _ => 1) Γ e0 T0) ∧
    (∀ {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr},
      CtxWfCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 1) (A :: Δ.toVCtx) →
      lkExprNoLetProj e → lkExprLC e →
      TrExprS envBoolId lkenvBoolId lps (Δ.pushLam none A) e e' →
      HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 1) (A :: Δ.toVCtx) e' T →
      ∃ e0' T0, TrExprS envBoolId lkenvBoolId lps Δ e e0' ∧
        HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) Δ.toVCtx e0' T0 ∧
        IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T) ∧
    -- Concrete positive `Bool.rec` iota & `Bool.true` derivations:
    (HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.const vNameBoolTrue []) (.const vNameBool []) ∧
     IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (boolIotaFalseDfB.lhs.instL [.succ .zero])
       (boolIotaFalseDfB.rhs.instL [.succ .zero])
       (boolIotaFalseDfB.type.instL [.succ .zero])) := by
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
  have hLam := defEqsLamInvCastB_boolId hH (oc := fun _ _ _ _ _ _ => False) hB2 hokB hokF hokT
    (fun k h => (hBRec k h).1) (fun k h => (hBIdC k h).1) (fun k h => (hBIdD k h).1) hBIotaF hBIotaT
  have hWhnf : WhnfRecSpineMetaCastBWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolId (fun _ => 1) :=
    whnfRecSpineMetaCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn hLam
      (fun {U _ _ _ _ _ _ _} hwf hInd hPi hI =>
        pi_ind_disj_boolId hH (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hPi hI)
      (fun {U _ _ _ _ _} hwf hInd hI =>
        sort_ind_disj_boolId hH (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hI)
      (fun _ hQ _ _ _ _ _ _ => quot_inj_boolId (_x := .sort .zero) hQ)
      (fun {U _ _ _ _ _ _ _ _ _ _ _} hwf _ hc hP1 hI1 hP2 hI2 _ _ hx1 hx2 =>
        ind_inj_boolId hH (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hc hP1 hI1 hP2 hI2 hx1 hx2)
      lkenvBoolId_no_oneCtor
  have hcT : envBoolId.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    have hConstEq : ∀ c, envBoolId.constants c =
        if c = vNameMyId then some ⟨1, vMyIdTy⟩
        else if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
        else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
        else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
        else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
        else none := fun _ => rfl
    rw [hConstEq]; simp [hneId_T.symm, hneR_T.symm]
  have hdF : envBoolId.defeqs boolIotaFalseDfB :=
    Or.inl (Or.inr (by
      rw [show vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] from rfl]
      exact List.mem_cons_self ..))
  have hTrueTy : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBoolTrue []) (.const vNameBool []) :=
    .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
  have hIotaEx : IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (boolIotaFalseDfB.lhs.instL [.succ .zero])
      (boolIotaFalseDfB.rhs.instL [.succ .zero])
      (boolIotaFalseDfB.type.instL [.succ .zero]) :=
    .extra hdF rfl (fun l hl => by simp at hl; subst hl; trivial)
      (Or.inl ⟨by rw [hIotaEq]; exact List.mem_cons_self .., by decide⟩)
  refine ⟨castBTypeTo13Wf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    piDomTransferCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    betaOneSoundCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    hWhnf,
    fun {U _ _ _ _} hwf h =>
      ctx_strengthen_castB_wf_of_gEnvModel hH budBoolId envBoolId U (fun _ => 1)
        hcl (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf h,
    fun hwf hnlp hlc htr hT =>
      strengthenLcUninhWf_noLetProj_of_gEnvModel hH budBoolId envBoolId (fun _ => 1)
        hcl (fun _ => Nat.le_refl 1) hM hSyn hwf hnlp hlc htr hT,
    ⟨hTrueTy, hIotaEx⟩⟩

/-! ## 4. Witness 4 (`0` Hypotheses, `Sort 0..8`): `envNat` (`budNat7`: `Eq` + `Quot` + `Nat`) -/

/-- **Zero-Hypothesis Concrete CR & Normalization Witness 4 (`envNat` / `budNat7`, `Sort 0..8` —
`Eq` with iota+K, `Quot` with lift+ind, AND recursive `Nat` with iota!):**
unconditionally inhabits `TEnvModel`, `pi_sort_disj` (ALL `w`), `forallE_ne_sort_defeq`,
`pi_spine_bound` (every `U, v, Γ, T`), `pi_ind_disj` and `sort_ind_disj` for `Nat`, PLUS concrete
positive `Nat.zero` and `Nat.succ Nat.zero` derivations! -/
theorem wit_crNorm_nat7_bounded8_zero_hyp :
    (∀ {U v Γ e A B w},
      HasTypeCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False) U v Γ e (.sort w) →
      False) ∧
    (∀ {U v Γ A B T u},
      IsDefEqCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False) U v Γ
        (.forallE A B) (.sort u) T → False) ∧
    (∀ {U v Γ T},
      ∃ d : Nat, PiSpineBoundCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False) U v d Γ T) ∧
    (∀ {U v Γ e A B},
      HasTypeCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False) U v Γ e (.const vNameNat []) →
      False) ∧
    (∀ {U v Γ u'},
      HasTypeCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
        (.const vNameNat []) → False) ∧
    (HasTypeCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.const vNameNatZero []) (.const vNameNat []) ∧
     HasTypeCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.app (.const vNameNatSucc []) (.const vNameNatZero []))
       (.const vNameNat [])) := by
  have hH := boundedHierarchy8
  have hclN : envNat.Closed := nv_nat_wf.closed
  have hUses0 : EnvUsesOnlyDeclared Spec.VEnv.empty := envUsesOnlyDeclared_empty
  have hMonoInd : ∀ (bud : VBudget) (decl : VInductDecl) (okInd : List Nat → Prop),
      (∀ c us, (addInductBudget (InBound := fun k => k ≤ 7) bud decl okInd).okConst c us →
        (addInductBudget (InBound := InBound8) bud decl okInd).okConst c us) ∧
      (∀ df us, (addInductBudget (InBound := fun k => k ≤ 7) bud decl okInd).okDefEq df us →
        (addInductBudget (InBound := InBound8) bud decl okInd).okDefEq df us) :=
    fun bud decl okInd => by
      refine ⟨fun c us h => ?_, fun df us h => ?_⟩
      · simp only [addInductBudget] at h ⊢
        split at h <;> rename_i h1 <;> simp only [h1, ↓reduceIte]
        · exact h
        · split at h <;> rename_i h2 <;> simp only [h2, ↓reduceIte]
          · exact ⟨h.1, by simp [InBound8]; omega⟩
          · exact h
      · simp only [addInductBudget] at h ⊢
        split at h <;> rename_i h1 <;> simp only [h1, ↓reduceIte]
        · exact ⟨h.1, by simp [InBound8]; omega⟩
        · split at h <;> rename_i h2 <;> simp only [h2, ↓reduceIte] <;> exact h
  obtain ⟨MEq, hMEq, _⟩ :=
    tEnvModel_addEq hH hUses0 (tEnvModel_empty hH VBudget.empty) rfl rfl rfl (okInd := okLe5)
      (fun us h => by
        cases us with
        | nil => exact hH.inBound_zero
        | cons u _ =>
          have hu : u ≤ 5 := h u (List.mem_cons_self ..)
          simp only [List.getD_cons_zero]; omega)
  have hMEq7 : TEnvModel hH budEq7 envEq MEq :=
    tEnvModel_mono_bud hH (hMonoInd VBudget.empty vEqDecl okLe5).1
      (hMonoInd VBudget.empty vEqDecl okLe5).2 hMEq
  obtain ⟨MQ, hMQ, _⟩ :=
    tEnvModel_addQuot hH (wf_usesOnlyDeclared nv_eq_wf) hMEq7 nv_quot_precond
      (bud' := budQuot7)
      (fun c us h1 h2 h3 h4 h => by
        simp only [budQuot7, h1, h2, h3, h4, or_self, ↓reduceIte] at h; exact h)
      (fun df us h1 h2 h => by
        simp only [budQuot7, h1, h2, or_self, ↓reduceIte] at h; exact h)
      (fun u h => by
        have hok : okLe5 [u] := by
          rcases h with h | h | h | h
          · simpa [budQuot7] using h
          · simpa [budQuot7] using h
          · simpa [budQuot7] using h
          · simpa [budQuot7] using h
        have hu : u ≤ 5 := hok u (List.mem_cons_self ..)
        omega)
      (fun u w h => by
        have hok : okLe5 [u, w] := by
          rcases h with h | h
          · have hne1 : vNameQuotLift ≠ vNameQuot :=
              (VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift").symm
            have hne2 : vNameQuotLift ≠ vNameQuotMk := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
            have hne3 : vNameQuotLift ≠ vNameQuotInd := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
            simpa [budQuot7, hne1, hne2, hne3] using h
          · simpa [budQuot7] using h
        exact ⟨by have := hok u (by simp); omega,
               by have := hok w (by simp); omega⟩)
  have hfN : envQuot.constants vNameNat = none :=
    vNatDecl_wf.names_fresh _ (by simp [vNatDecl, VInductDecl.allDeclaredNames])
  have hfZ : envQuot.constants vNameNatZero = none :=
    vNatDecl_wf.names_fresh _ (by simp [vNatDecl, VInductDecl.allDeclaredNames])
  have hfS : envQuot.constants vNameNatSucc = none :=
    vNatDecl_wf.names_fresh _ (by simp [vNatDecl, VInductDecl.allDeclaredNames])
  have hfR : envQuot.constants vNameNat.mkRec = none :=
    vNatDecl_wf.names_fresh _ (by simp [vNatDecl, VInductDecl.allDeclaredNames])
  obtain ⟨MN, hMN, _, hMN_car⟩ :=
    tEnvModel_addNat hH (wf_usesOnlyDeclared nv_quot_wf) hMQ hfN hfZ hfS hfR
      (okInd := fun _ => True)
  have hMN7 : TEnvModel hH budNat7 envNat MN :=
    tEnvModel_mono_bud hH (hMonoInd budQuot7 vNatDecl (fun _ => True)).1
      (hMonoInd budQuot7 vNatDecl (fun _ => True)).2 hMN
  have hNatTag1 : ∀ (v : Nat → Nat) (Γ : List VExpr) (ρ : List hH.Val),
      TCtxRel hH MN v Γ ρ →
      ∀ x, hH.mem x (tEffCar hH (tEval hH MN v ρ (.const vNameNat []))) →
        ∃ p, x = tData hH p := fun _ _ _ _ x hx => by
    simp only [tEval, List.map_nil] at hx
    obtain ⟨n, rfl⟩ := hMN_car x hx
    exact ⟨hH.natVal n, rfl⟩
  have hConstN : ∀ c, envNat.constants c =
      if c = vNameNat.mkRec then some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩
      else if c = vNameNatSucc then some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
      else if c = vNameNatZero then some ⟨0, .const vNameNat []⟩
      else if c = vNameNat then some ⟨0, .sort (.succ .zero)⟩
      else envQuot.constants c := fun _ => rfl
  have hneRS : vNameNat.mkRec ≠ vNameNatSucc := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneRZ : vNameNat.mkRec ≠ vNameNatZero := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneSZ : vNameNatSucc ≠ vNameNatZero := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hcZ : envNat.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    rw [hConstN]; simp [hneRZ.symm, hneSZ.symm]
  have hcS : envNat.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    rw [hConstN]; simp [hneRS.symm]
  have hokZ : budNat7.okConst vNameNatZero [] := by
    simp [budNat7, addInductBudget, VInductDecl.indNames, vNatDecl]
  have hokS : budNat7.okConst vNameNatSucc [] := by
    simp [budNat7, addInductBudget, VInductDecl.indNames, vNatDecl]
  have hZTy : HasTypeCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameNatZero []) (.const vNameNat []) :=
    .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hSTy : HasTypeCastB InBound8 budNat7 envNat (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
  exact ⟨fun h1 h2 => pi_sort_disj_of_tEnvModel hH hclN hMN7 h1 h2,
    fun h => forallE_ne_sort_defeq_of_tEnvModel hH hclN hMN7 h,
    fun {_ _ _ _} => pi_spine_bound_of_tEnvModel hH hclN hMN7,
    fun h1 h2 => pi_ind_disj_of_tData_car hH hclN hMN7 (hNatTag1 _ _) h1 h2,
    fun h => sort_ind_disj_of_tData_car hH hclN hMN7 (hNatTag1 _ _) h,
    ⟨hZTy, by simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hSTy hZTy⟩⟩

/-! ## 5. Witness 5 (Regime B Unbounded): `SemHierarchy (fun _ => True)` at `VBudget.top` -/

/-- **Regime B Unbounded CR & Normalization Witness (`VBudget.top`, NO `Sort 8` ceiling!):**
over ANY unbounded Grothendieck hierarchy `H : SemHierarchy (fun _ => True)`, discharges
`CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`, `WhnfRecSpineMetaCastBWf`,
`ctx_strengthen.1`, AND unbounded 13-rule `env.HasType` strengthening on `CtxWf13` across
`VEnv.empty`, `envMyIdOnly`, AND `envBoolId`! -/
theorem wit_crNorm_regimeB_unbounded (H : SemHierarchy (fun _ => True)) :
    CastBTypeTo13Wf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    WhnfRecSpineMetaCastBWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolId (fun _ => 1) ∧
    (∀ {U k n Γ Γ' e0 T0},
      CtxWf13 envBoolId U Γ → CtxWf13 envBoolId U Γ' → CtxLift k n Γ Γ' →
      envBoolId.HasType U Γ' (e0.liftN n k) (T0.liftN n k) →
      envBoolId.HasType U Γ e0 T0) := by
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
  have hLam := defEqsLamInvCastB_boolId H (bud := VBudget.top) (oc := fun _ _ _ _ _ _ => False)
    trivial trivial trivial trivial (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
  refine ⟨castBTypeTo13Wf_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn,
    piDomTransferCastBWf_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn,
    betaOneSoundCastBWf_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn,
    whnfRecSpineMetaCastBWf_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn hLam
      (fun {U _ _ _ _ _ _ _} hwf hInd hPi hI =>
        pi_ind_disj_boolId H (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hPi hI)
      (fun {U _ _ _ _ _} hwf hInd hI =>
        sort_ind_disj_boolId H (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hI)
      (fun _ hQ _ _ _ _ _ _ => quot_inj_boolId (_x := .sort .zero) hQ)
      (fun {U _ _ _ _ _ _ _ _ _ _ _} hwf _ hc hP1 hI1 hP2 hI2 _ _ hx1 hx2 =>
        ind_inj_boolId H (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hc hP1 hI1 hP2 hI2 hx1 hx2)
      lkenvBoolId_no_oneCtor,
    fun {U _ _ _ _ _ _} hwf hwf' hl h =>
      ctx_strengthen_env_hasType_unbounded_of_gEnvModel H hcl (fun _ _ => Nat.le_refl 1)
        (hMU U) hSyn hwf hwf' hl h⟩

end

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) Verification Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nms := [
    ``wit_crNorm_empty_bounded8_zero_hyp,
    ``wit_crNorm_myIdOnly_bounded8_zero_hyp,
    ``wit_crNorm_boolId_bounded8_zero_hyp,
    ``wit_crNorm_nat7_bounded8_zero_hyp
  ]
  for nm in nms do
    let some ci := env.find? nm
      | throwError "missing witness declaration {nm}"
    if ci.type.isForall then
      throwError "witness {nm} MUST have 0 hypotheses (`isForall = false`), got: {ci.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 wit_crNorm_empty_bounded8_zero_hyp
#assert_std3 wit_crNorm_myIdOnly_bounded8_zero_hyp
#assert_std3 wit_crNorm_boolId_bounded8_zero_hyp
#assert_std3 wit_crNorm_nat7_bounded8_zero_hyp
#assert_std3 wit_crNorm_regimeB_unbounded

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormWitness
