/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Glued `Bool` + Dependent `Bool.rec` Iota Model for `envBoolId`
(`SingleFile/UnivMetaCrNormBool`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) full Kripke-glued `GEnvModel`,
`DefEqsSynInvB`, `DefEqsLamInvCastB`, and inductive/quotient head-CR discharges for the
inductive + delta environment **`envBoolId`** (`Bool`, `Bool.false`, `Bool.true`, dependent
`Bool.rec.{u}` with BOTH iota defeqs, plus universe-polymorphic `myId.{u}`):

1. **Glued `Bool` (`gBoolType`, `gBoolFalse`, `gBoolTrue`)**:
   - Lives in `gSortCar (.succ .zero)` inside `H.U 1` for ANY `SemHierarchy InBound`,
   - Carrier contains distinct `gBoolFalse`, `gBoolTrue`, AND all Kripke-valid neutral `Bool` terms.
2. **Glued Dependent Eliminator `gBoolRecVal`**:
   - Reduces `gBoolFalse ↦ cf`, `gBoolTrue ↦ ct` literally (verifying BOTH iota defeqs of
     `vBoolDecl`!) and reflects neutral `Bool` terms into `gApp mot b` via `gEffRefl`!
3. **`envBoolId` (`budBoolId` at `Sort 0..8` AND `VBudget.top` in Regime B)**:
   - `gEnvModel_boolId`, `defEqsSynInvB_boolId`, `defEqsLamInvCastB_boolId` (in companion
     `UnivMetaCrNormBoolId`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepthInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormBool leaked arch imports: {arch.toList}"

public section

@[expose] def boolRecTyB : VExpr :=
  .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
      (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
        (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))

@[expose] def boolIotaFalseDfB : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameBoolFalse [])))),
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 1))),
    .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const vNameBoolFalse []))))⟩

@[expose] def boolIotaTrueDfB : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameBoolTrue [])))),
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 0))),
    .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const vNameBoolTrue []))))⟩

/-! ## 1. Glued `Bool` Type (`gBoolFalse`, `gBoolTrue`, `gBoolType`) -/

section GBoolTypeSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Glued semantic `Bool.false` (tag 3, payload 0 — disjoint from `H.empty`, `gType`, `gData`). -/
@[expose] def gBoolFalse : H.Val := H.pair H.empty (H.pair (H.natVal 3) (H.natVal 0))

/-- Glued semantic `Bool.true` (tag 3, payload 1 — disjoint from `H.empty`, `gType`, `gData`). -/
@[expose] def gBoolTrue : H.Val := H.pair H.empty (H.pair (H.natVal 3) (H.natVal 1))

theorem gBoolFalse_ne_empty : gBoolFalse H ≠ H.empty := H.pair_ne_empty _ _
theorem gBoolTrue_ne_empty : gBoolTrue H ≠ H.empty := H.pair_ne_empty _ _

theorem gBoolFalse_ne_gBoolTrue : gBoolFalse H ≠ gBoolTrue H := fun h => by
  have h1 := (H.pair_inj h).2
  have h2 := (H.pair_inj h1).2
  exact Nat.zero_ne_one (H.natVal_inj h2)

theorem gBoolFalse_ne_gData (φ : H.Val) : gBoolFalse H ≠ gData H φ := fun h => by
  have h1 := (H.pair_inj h).2
  have h2 := (H.pair_inj h1).1
  exact (by decide : (3 : Nat) ≠ 1) (H.natVal_inj h2)

theorem gBoolTrue_ne_gData (φ : H.Val) : gBoolTrue H ≠ gData H φ := fun h => by
  have h1 := (H.pair_inj h).2
  have h2 := (H.pair_inj h1).1
  exact (by decide : (3 : Nat) ≠ 1) (H.natVal_inj h2)

theorem gBoolFalse_mem_U1 : H.mem (gBoolFalse H) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  exact hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 3) (hG1.natVal_mem 0))

theorem gBoolTrue_mem_U1 : H.mem (gBoolTrue H) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  exact hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 3) (hG1.natVal_mem 1))

@[expose] noncomputable def gBoolSyn : H.Val :=
  encKSet H fun Δ T => TyEqGen InBound bud env U v (.succ .zero) Δ T (.const vNameBool [])

@[expose] noncomputable def gBoolNeutCar : H.Val :=
  H.sep (fun x => ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧
    IsTmSyn InBound bud env U v (decKSet H (gBoolSyn H bud env U v)) (decKSet H φ) ∧
    x = gData H φ) (gFallbackCar H)

@[expose] noncomputable def gBoolCar : H.Val :=
  gUnion H (H.singleton (gBoolFalse H))
    (gUnion H (H.singleton (gBoolTrue H)) (gBoolNeutCar H bud env U v))

@[expose] noncomputable def gBoolFalseSyn : H.Val :=
  encKSet H fun Δ e =>
    IsDefEqB InBound bud env U v Δ e (.const vNameBoolFalse []) (.const vNameBool [])

@[expose] noncomputable def gBoolTrueSyn : H.Val :=
  encKSet H fun Δ e =>
    IsDefEqB InBound bud env U v Δ e (.const vNameBoolTrue []) (.const vNameBool [])

@[expose] noncomputable def gBoolRel : H.Val :=
  H.rawLam (gBoolCar H bud env U v) fun x =>
    @ite _ (x = gBoolFalse H) (Classical.propDecidable _) (gBoolFalseSyn H bud env U v)
      (@ite _ (x = gBoolTrue H) (Classical.propDecidable _) (gBoolTrueSyn H bud env U v)
        (@dite _ (∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ x = gData H φ)
          (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => H.empty)))

@[expose] noncomputable def gBoolRefl : H.Val :=
  H.rawLam (H.powerset (encBaseW H)) fun φ =>
    @ite _ (IsTmSyn InBound bud env U v (decKSet H (gBoolSyn H bud env U v)) (decKSet H φ))
      (Classical.propDecidable _) (gData H φ) (gBoolFalse H)

/-- Glued semantic `Bool` type in `gSortCar (.succ .zero)` (inside `H.U 1`). -/
@[expose] noncomputable def gBoolType : H.Val :=
  gType H false (H.pair (H.natVal 3) H.empty)
    (encLvlSet H fun l' => (VLevel.succ .zero).Equiv l')
    (gBoolSyn H bud env U v) (gBoolCar H bud env U v)
    (gBoolRel H bud env U v) (gBoolRefl H bud env U v) (gBoolFalse H)

theorem mem_gBoolCar_iff {x : H.Val} :
    H.mem x (gBoolCar H bud env U v) ↔
      x = gBoolFalse H ∨ x = gBoolTrue H ∨
      (∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧
        IsTmSyn InBound bud env U v (decKSet H (gBoolSyn H bud env U v)) (decKSet H φ) ∧
        x = gData H φ) := by
  unfold gBoolCar gBoolNeutCar
  rw [mem_gUnion_iff, H.mem_singleton, mem_gUnion_iff, H.mem_singleton, H.mem_sep]
  constructor
  · rintro (rfl | rfl | ⟨_, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | ⟨φ, hφ, hTm, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨(mem_gFallbackCar_iff H).mpr ⟨φ, hφ, rfl⟩, φ, hφ, hTm, rfl⟩)

theorem gBoolSyn_isTySyn (hcl : env.Closed) :
    IsTySyn InBound bud env U v (.succ .zero) (decKSet H (gBoolSyn H bud env U v)) := by
  have hiff : ∀ Δ T, decKSet H (gBoolSyn H bud env U v) Δ T ↔
      TyEqGen InBound bud env U v (.succ .zero) Δ T (.const vNameBool []) := fun Δ T =>
    decKSet_encKSet H _ Δ T
  refine ⟨fun Δ T h => ((hiff Δ T).mp h).refl_l,
    fun Δ pre T h => (hiff _ _).mpr (by simpa [VExpr.liftN] using ((hiff Δ T).mp h).weakenN hcl),
    fun Δ1 Δ2 T hcc h => (hiff _ _).mpr (((hiff Δ1 T).mp h).ctxConvB hcl hcc),
    fun Δ T1 T2 h1 h2 => .trans ((hiff Δ T1).mp h1) (((hiff Δ T2).mp h2).symm),
    fun Δ T1 T2 h1 h12 => (hiff Δ T2).mpr (.trans h12.symm ((hiff Δ T1).mp h1))⟩

theorem gBoolSyn_self (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hokB : bud.okConst vNameBool []) (Δ : List VExpr) :
    decKSet H (gBoolSyn H bud env U v) Δ (.const vNameBool []) := by
  unfold gBoolSyn; rw [decKSet_encKSet]
  exact .base ⟨.succ .zero, trivial, VLevel.equiv_refl _,
    .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB⟩

private theorem gBoolCtorSyn_isTmSyn (hcl : env.Closed)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hokB : bud.okConst vNameBool []) (ctor : VName) :
    IsTmSyn InBound bud env U v (decKSet H (gBoolSyn H bud env U v))
      (fun Δ e => IsDefEqB InBound bud env U v Δ e (.const ctor []) (.const vNameBool [])) := by
  have hTy := gBoolSyn_isTySyn H bud env U v hcl
  refine ⟨fun Δ e h => ⟨.const vNameBool [], gBoolSyn_self H bud env U v hcB hokB Δ,
      IsDefEqB.refl_l h⟩,
    fun Δ pre e h => by simpa [VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl h,
    fun Δ1 Δ2 e hcc h => isDefEqB_ctxConvB hcl hcc h,
    fun Δ e1 e2 h1 h2 A hA => by
      have h12 : IsDefEqB InBound bud env U v Δ e1 e2 (.const vNameBool []) := .trans h1 (.symm h2)
      have hAB : TyEqGen InBound bud env U v (.succ .zero) Δ (.const vNameBool []) A :=
        hTy.2.2.2.1 Δ _ A (gBoolSyn_self H bud env U v hcB hokB Δ) hA
      exact hAB.transfer_isDefEqB (l := .succ .zero) H.inBound_one h12,
    fun Δ e1 e2 h1 ⟨A, hA, h12⟩ => by
      have hAB : TyEqGen InBound bud env U v (.succ .zero) Δ A (.const vNameBool []) :=
        (decKSet_encKSet H _ Δ A).mp hA
      exact .trans (.symm (hAB.transfer_isDefEqB (l := .succ .zero) H.inBound_one h12)) h1⟩

theorem gBoolType_mem_gSortCar (hcl : env.Closed)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hokB : bud.okConst vNameBool []) :
    IsGTypeAt H bud env U v (.succ .zero) (gBoolType H bud env U v) ∧
    H.mem (gBoolType H bud env U v) (gSortCar H bud env U v (.succ .zero)) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP1 := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have htagU1 : H.mem (H.pair (H.natVal 3) H.empty) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem (hG1.natVal_mem 3) hG1.2.1
  have hlvlU1 := encLvlSet_mem_U1 H (fun l' => (VLevel.succ .zero).Equiv l')
  have hsynU1 := encKSet_mem_U1 H (fun Δ T =>
    TyEqGen InBound bud env U v (.succ .zero) Δ T (.const vNameBool []))
  have hNeutU1 : H.mem (gBoolNeutCar H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.2.2.2.2.2.1 _ _ (gFallbackCar_mem_U1 H)
  have hF_U1 := gBoolFalse_mem_U1 H
  have hT_U1 := gBoolTrue_mem_U1 H
  have hcarU1 : H.mem (gBoolCar H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    gUnion_mem_U H (hG1.singleton_mem hF_U1) (gUnion_mem_U H (hG1.singleton_mem hT_U1) hNeutU1)
  have hF_mem : H.mem (gBoolFalse H) (gBoolCar H bud env U v) :=
    (mem_gBoolCar_iff H bud env U v).mpr (Or.inl rfl)
  have hrelU1 : H.mem (gBoolRel H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
    refine hG1.rawLam_mem hcarU1 fun x hx => ?_
    rcases (mem_gBoolCar_iff H bud env U v).mp hx with rfl | rfl | ⟨φ, hφ, _, rfl⟩
    · rw [ite_eq_left rfl]; exact encKSet_mem_U1 H _
    · rw [ite_eq_right (gBoolFalse_ne_gBoolTrue H).symm, ite_eq_left rfl]; exact encKSet_mem_U1 H _
    · rw [ite_eq_right (gBoolFalse_ne_gData H φ).symm,
        ite_eq_right (gBoolTrue_ne_gData H φ).symm]
      have hex : ∃ ψ, H.mem ψ (H.powerset (encBaseW H)) ∧ gData H φ = gData H ψ := ⟨φ, hφ, rfl⟩
      rw [dite_eq_left hex]; exact hG1.1 _ _ (Classical.choose_spec hex).1 hP1
  have hreflU1 : H.mem (gBoolRefl H bud env U v) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
    refine hG1.rawLam_mem hP1 fun φ hφ => ?_
    by_cases hTm : IsTmSyn InBound bud env U v (decKSet H (gBoolSyn H bud env U v)) (decKSet H φ)
    · rw [ite_eq_left hTm]
      exact hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 1) (hG1.1 _ _ hφ hP1))
    · rw [ite_eq_right hTm]; exact hF_U1
  have hGT : IsGTypeAt H bud env U v (.succ .zero) (gBoolType H bud env U v) := by
    refine ⟨trivial, false, H.pair (H.natVal 3) H.empty, gBoolSyn H bud env U v,
      gBoolCar H bud env U v, gBoolRel H bud env U v, gBoolRefl H bud env U v, gBoolFalse H,
      rfl, htagU1, encKSet_mem_powerset H _, gBoolSyn_isTySyn H bud env U v hcl, hF_mem,
      (fun ht => by cases ht), ?_, ?_, ?_⟩
    · intro _; refine ⟨by simp [VLevel.eval], fun hem => ?_⟩
      rcases (mem_gBoolCar_iff H bud env U v).mp hem with h1 | h2 | ⟨φ, _, _, h3⟩
      · exact gBoolFalse_ne_empty H h1.symm
      · exact gBoolTrue_ne_empty H h2.symm
      · exact gData_ne_empty H φ h3.symm
    · intro x hx
      unfold gBoolRel; rw [H.rawApp_rawLam hx]
      rcases (mem_gBoolCar_iff H bud env U v).mp hx with rfl | rfl | ⟨φ, hφ, hTm, rfl⟩
      · rw [ite_eq_left rfl]
        refine ⟨encKSet_mem_powerset H _, ?_⟩
        have hEq : decKSet H (gBoolFalseSyn H bud env U v) =
            (fun Δ e => IsDefEqB InBound bud env U v Δ e (.const vNameBoolFalse [])
              (.const vNameBool [])) := by
          funext Δ e; exact propext (decKSet_encKSet H _ Δ e)
        rw [hEq]; exact gBoolCtorSyn_isTmSyn H bud env U v hcl hcB hokB vNameBoolFalse
      · rw [ite_eq_right (gBoolFalse_ne_gBoolTrue H).symm, ite_eq_left rfl]
        refine ⟨encKSet_mem_powerset H _, ?_⟩
        have hEq : decKSet H (gBoolTrueSyn H bud env U v) =
            (fun Δ e => IsDefEqB InBound bud env U v Δ e (.const vNameBoolTrue [])
              (.const vNameBool [])) := by
          funext Δ e; exact propext (decKSet_encKSet H _ Δ e)
        rw [hEq]; exact gBoolCtorSyn_isTmSyn H bud env U v hcl hcB hokB vNameBoolTrue
      · rw [ite_eq_right (gBoolFalse_ne_gData H φ).symm,
          ite_eq_right (gBoolTrue_ne_gData H φ).symm]
        have hex : ∃ ψ, H.mem ψ (H.powerset (encBaseW H)) ∧ gData H φ = gData H ψ := ⟨φ, hφ, rfl⟩
        rw [dite_eq_left hex]
        have hch : Classical.choose hex = φ := (gData_inj H (Classical.choose_spec hex).2).symm
        rw [hch]; exact ⟨hφ, hTm⟩
    · intro φ hφ
      unfold gBoolRefl; rw [H.rawApp_rawLam hφ]
      by_cases hTm : IsTmSyn InBound bud env U v (decKSet H (gBoolSyn H bud env U v)) (decKSet H φ)
      · rw [ite_eq_left hTm]
        have hmem : H.mem (gData H φ) (gBoolCar H bud env U v) :=
          (mem_gBoolCar_iff H bud env U v).mpr (Or.inr (Or.inr ⟨φ, hφ, hTm, rfl⟩))
        refine ⟨hmem, fun _ Δ e he => ?_⟩
        unfold gBoolRel; rw [H.rawApp_rawLam hmem,
          ite_eq_right (gBoolFalse_ne_gData H φ).symm,
          ite_eq_right (gBoolTrue_ne_gData H φ).symm]
        have hex : ∃ ψ, H.mem ψ (H.powerset (encBaseW H)) ∧ gData H φ = gData H ψ := ⟨φ, hφ, rfl⟩
        rw [dite_eq_left hex]
        have hch : Classical.choose hex = φ := (gData_inj H (Classical.choose_spec hex).2).symm
        rwa [hch]
      · rw [ite_eq_right hTm]; exact ⟨hF_mem, fun h => False.elim (hTm h)⟩
  refine ⟨hGT, (mem_gSortCar_pos_iff H bud env U v (l := .succ .zero)
    (by simp [VLevel.eval]) H.inBound_one).mpr ⟨hGT, ?_, ?_⟩⟩
  · exact gType_mem_U H htagU1 hlvlU1 hsynU1 hcarU1 hrelU1 hreflU1 hF_U1
  · unfold gBoolType; rw [gCar_gType]; exact hcarU1

theorem gEffCar_gBoolType (hcl : env.Closed)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hokB : bud.okConst vNameBool []) :
    gEffCar H bud env U v (gBoolType H bud env U v) = gBoolCar H bud env U v := by
  have hB := (gBoolType_mem_gSortCar H bud env U v hcl hcB hokB).2
  rw [gEffCar_of_isGType H bud env U v
    (isGType_of_mem_gSortCar H bud env U v (l := .succ .zero) H.inBound_one hB)]
  unfold gBoolType; exact gCar_gType H ..

theorem gEffRel_gBoolFalse_iff (hcl : env.Closed)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hokB : bud.okConst vNameBool []) {Δ e} :
    gEffRel H bud env U v (gBoolType H bud env U v) (gBoolFalse H) Δ e ↔
      IsDefEqB InBound bud env U v Δ e (.const vNameBoolFalse []) (.const vNameBool []) := by
  have hB := (gBoolType_mem_gSortCar H bud env U v hcl hcB hokB).2
  rw [gEffRel_of_isGType H bud env U v
    (isGType_of_mem_gSortCar H bud env U v (l := .succ .zero) H.inBound_one hB)]
  unfold gBoolType; rw [gRelMap_gType]; unfold gBoolRel
  rw [H.rawApp_rawLam ((mem_gBoolCar_iff H bud env U v).mpr (Or.inl rfl)), ite_eq_left rfl]
  exact decKSet_encKSet H _ Δ e

theorem gEffRel_gBoolTrue_iff (hcl : env.Closed)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hokB : bud.okConst vNameBool []) {Δ e} :
    gEffRel H bud env U v (gBoolType H bud env U v) (gBoolTrue H) Δ e ↔
      IsDefEqB InBound bud env U v Δ e (.const vNameBoolTrue []) (.const vNameBool []) := by
  have hB := (gBoolType_mem_gSortCar H bud env U v hcl hcB hokB).2
  rw [gEffRel_of_isGType H bud env U v
    (isGType_of_mem_gSortCar H bud env U v (l := .succ .zero) H.inBound_one hB)]
  unfold gBoolType; rw [gRelMap_gType]; unfold gBoolRel
  rw [H.rawApp_rawLam ((mem_gBoolCar_iff H bud env U v).mpr (Or.inr (Or.inl rfl))),
    ite_eq_right (gBoolFalse_ne_gBoolTrue H).symm, ite_eq_left rfl]
  exact decKSet_encKSet H _ Δ e

end GBoolTypeSec

/-! ## 2. Glued Dependent Eliminator `gBoolRecVal` & Exact Iota Reduction -/

section GBoolRecSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Neutral syntactic term set for `Bool.rec.{l} em ecf ect eb` at motive `mot`, minors `cf, ct`,
and neutral scrutinee `b`. -/
@[expose] def boolRecNeutSyn (l : VLevel) (mot cf ct b : H.Val) (Δ : List VExpr) (e : VExpr) :
    Prop :=
  let B := gBoolType H bud env U v
  let S0 := gPi H bud env U v B (fun _ => gSort H bud env U v l)
  ∃ em ecf ect eb T,
    gEffRel H bud env U v S0 mot Δ em ∧
    gEffRel H bud env U v (gApp H mot (gBoolFalse H)) cf Δ ecf ∧
    gEffRel H bud env U v (gApp H mot (gBoolTrue H)) ct Δ ect ∧
    gEffRel H bud env U v B b Δ eb ∧
    decKSet H (gSyn H (gApp H mot b)) Δ T ∧
    IsDefEqB InBound bud env U v Δ e
      (.app (.app (.app (.app (.const vNameBool.mkRec [l]) em) ecf) ect) eb) T

/-- Glued dependent eliminator `Bool.rec.{l}`: reduces `gBoolFalse ↦ cf`, `gBoolTrue ↦ ct`,
and reflects neutral `Bool` terms into `gApp mot b` via `gEffRefl`! -/
@[expose] noncomputable def gBoolRecVal (l : VLevel) : H.Val :=
  let B := gBoolType H bud env U v
  let S0 := gPi H bud env U v B (fun _ => gSort H bud env U v l)
  gLam H bud env U v S0 fun mot =>
    gLam H bud env U v (gApp H mot (gBoolFalse H)) fun cf =>
      gLam H bud env U v (gApp H mot (gBoolTrue H)) fun ct =>
        gLam H bud env U v B fun b =>
          @ite _ (b = gBoolFalse H) (Classical.propDecidable _) cf
            (@ite _ (b = gBoolTrue H) (Classical.propDecidable _) ct
              (gEffRefl H bud env U v (gApp H mot b)
                (encKSet H (boolRecNeutSyn H bud env U v l mot cf ct b))))

theorem gBool_mot_syn_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hokB : bud.okConst vNameBool [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let B := gBoolType H bud env U v
    let S0 := gPi H bud env U v B (fun _ => gSort H bud env U v l)
    H.mem S0 (gSortCar H bud env U v (.imax (.succ .zero) (.succ l))) ∧
    (∀ Δ, decKSet H (gSyn H S0) Δ (.forallE (.const vNameBool []) (.sort l))) ∧
    (∀ {mot : H.Val}, H.mem mot (gEffCar H bud env U v S0) →
      ∀ {b : H.Val}, H.mem b (gEffCar H bud env U v B) →
        H.mem (gApp H mot b) (gSortCar H bud env U v l)) ∧
    (∀ {mot Δ em}, H.mem mot (gEffCar H bud env U v S0) →
      gEffRel H bud env U v S0 mot Δ em →
      HasTypeB InBound bud env U v Δ em (.forallE (.const vNameBool []) (.sort l)) ∧
      (∀ {em2}, gEffRel H bud env U v S0 mot Δ em2 →
        IsDefEqB InBound bud env U v Δ em em2 (.forallE (.const vNameBool []) (.sort l))) ∧
      (∀ {b eb}, H.mem b (gEffCar H bud env U v B) → gEffRel H bud env U v B b Δ eb →
        decKSet H (gSyn H (gApp H mot b)) Δ (.app em eb))) := by
  intro B S0
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBT := (gBoolType_mem_gSortCar H bud env U v hcl hcB hokB).2
  have hSMem := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBs).2
  have hS0Mem := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
    trivial hwl H.inBound_one hBs hBT (fun _ _ => hSMem)).2
  have hS0Syn : ∀ Δ, decKSet H (gSyn H S0) Δ (.forallE (.const vNameBool []) (.sort l)) := by
    intro Δ; rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    refine ⟨.const vNameBool [], .sort l, .imax (.succ .zero) (.succ l),
      by unfold B gBoolType; rw [gSyn_gType]; exact gBoolSyn_self H bud env U v hcB hokB Δ,
      ?_, ?_, ?_⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro pre Δ' _ _ _ _ _
      unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
      exact gSortSyn_self InBound bud env U v hwl Δ'
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨.succ .zero, .succ l, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · unfold B gBoolType; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · unfold gSort; dsimp only; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · exact .base ⟨.imax (.succ .zero) (.succ l), ⟨trivial, hwl⟩, VLevel.equiv_refl _,
        .forallEDF H.inBound_one hBs
          (.constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB)
          (.sortDF hwl hwl (VLevel.equiv_refl l) hBs)⟩
  have hAppMem : ∀ {mot b}, H.mem mot (gEffCar H bud env U v S0) →
      H.mem b (gEffCar H bud env U v B) →
      H.mem (gApp H mot b) (gSortCar H bud env U v l) := fun {mot b} hm hb => by
    have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
      trivial hwl H.inBound_one hBs hBT (fun _ _ => hSMem) hm hb
    rwa [gEffCar_gSort H bud env U v hwl hBl] at h1
  refine ⟨hS0Mem, hS0Syn, fun {mot} hmot {b} hb => hAppMem hmot hb, fun {mot Δ em} hmot hRm => ?_⟩
  have hS0GT := mem_gSortCar_isGTypeAt H bud env U v hS0Mem
  obtain ⟨_, _, _, syn0, car0, rel0, _, _, h0eq, _, _, hTy0, _, _, _, hrel0, _⟩ := hS0GT
  have hIs0 := isGType_of_mem_gSortCar H bud env U v hBim0 hS0Mem
  have hcar0 : gEffCar H bud env U v S0 = car0 := by
    rw [gEffCar_of_isGType H bud env U v hIs0, h0eq, gCar_gType]
  have hRm' : decKSet H (H.rawApp rel0 mot) Δ em := by
    rwa [gEffRel_of_isGType H bud env U v hIs0, h0eq, gRelMap_gType] at hRm
  have hSyn0' : decKSet H syn0 Δ (.forallE (.const vNameBool []) (.sort l)) := by
    have h1 : decKSet H (gSyn H (gPi H bud env U v (gBoolType H bud env U v)
        fun _ => gSort H bud env U v l)) Δ (.forallE (.const vNameBool []) (.sort l)) := hS0Syn Δ
    rwa [h0eq, gSyn_gType] at h1
  have hTm0 := (hrel0 mot (hcar0 ▸ hmot)).2
  refine ⟨isTmSyn_hasType_all InBound bud env U v hBim0 hTy0 hTm0 hRm' hSyn0',
    fun {em2} hRm2 => by
      have hRm2' : decKSet H (H.rawApp rel0 mot) Δ em2 := by
        rwa [gEffRel_of_isGType H bud env U v hIs0, h0eq, gRelMap_gType] at hRm2
      exact hTm0.2.2.2.1 Δ em em2 hRm' hRm2' _ hSyn0',
    fun {b eb} hb hRb => ?_⟩
  have hEl := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := .succ l)
    trivial hwl H.inBound_one hBs hBT (fun _ _ => hSMem) hmot hb hRm hRb
  rwa [gEffRel_gSort H bud env U v hwl hBl (hAppMem hmot hb)] at hEl

private theorem gBool_rel_defeq_aux (hcl : env.Closed)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hokB : bud.okConst vNameBool []) {b : H.Val} {Δ : List VExpr} {eb1 eb2 : VExpr}
    (hb : H.mem b (gEffCar H bud env U v (gBoolType H bud env U v)))
    (h1 : gEffRel H bud env U v (gBoolType H bud env U v) b Δ eb1)
    (h2 : gEffRel H bud env U v (gBoolType H bud env U v) b Δ eb2) :
    IsDefEqB InBound bud env U v Δ eb1 eb2 (.const vNameBool []) := by
  have hBT := (gBoolType_mem_gSortCar H bud env U v hcl hcB hokB).2
  have hGT := mem_gSortCar_isGTypeAt H bud env U v hBT
  obtain ⟨_, _, _, synB, carB, relB, _, _, hBeq, _, _, _, _, _, _, hrelB, _⟩ := hGT
  have hIsB := isGType_of_mem_gSortCar H bud env U v (l := .succ .zero) H.inBound_one hBT
  have hcarB : gEffCar H bud env U v (gBoolType H bud env U v) = carB := by
    rw [gEffCar_of_isGType H bud env U v hIsB, hBeq, gCar_gType]
  have h1' : decKSet H (H.rawApp relB b) Δ eb1 := by
    rwa [gEffRel_of_isGType H bud env U v hIsB, hBeq, gRelMap_gType] at h1
  have h2' : decKSet H (H.rawApp relB b) Δ eb2 := by
    rwa [gEffRel_of_isGType H bud env U v hIsB, hBeq, gRelMap_gType] at h2
  have hSynB : decKSet H synB Δ (.const vNameBool []) := by
    have hs := gBoolSyn_self H bud env U v hcB hokB Δ
    have : gSyn H (gBoolType H bud env U v) = synB := by rw [hBeq, gSyn_gType]
    rw [← this]; unfold gBoolType; rwa [gSyn_gType]
  exact (hrelB b (hcarB ▸ hb)).2.2.2.2.1 Δ eb1 eb2 h1' h2' (.const vNameBool []) hSynB

private theorem gBoolRec_app_isDefEqB (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hcF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hcT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hcR : env.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) (hokR : bud.okConst vNameBool.mkRec [l1.eval v])
    {mot cf ct b : H.Val} {Δ : List VExpr} {em1 em2 ecf1 ecf2 ect1 ect2 eb1 eb2 T : VExpr}
    (hmot : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l1)))
    (hcf : H.mem cf (gEffCar H bud env U v (gApp H mot (gBoolFalse H))))
    (hct : H.mem ct (gEffCar H bud env U v (gApp H mot (gBoolTrue H))))
    (hb : H.mem b (gEffCar H bud env U v (gBoolType H bud env U v)))
    (hRm1 : gEffRel H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l1) mot Δ em1)
    (hRm2 : gEffRel H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l1) mot Δ em2)
    (hRf1 : gEffRel H bud env U v (gApp H mot (gBoolFalse H)) cf Δ ecf1)
    (hRf2 : gEffRel H bud env U v (gApp H mot (gBoolFalse H)) cf Δ ecf2)
    (hRt1 : gEffRel H bud env U v (gApp H mot (gBoolTrue H)) ct Δ ect1)
    (hRt2 : gEffRel H bud env U v (gApp H mot (gBoolTrue H)) ct Δ ect2)
    (hRb1 : gEffRel H bud env U v (gBoolType H bud env U v) b Δ eb1)
    (hRb2 : gEffRel H bud env U v (gBoolType H bud env U v) b Δ eb2)
    (hTS : decKSet H (gSyn H (gApp H mot b)) Δ T) :
    IsDefEqB InBound bud env U v Δ
      (.app (.app (.app (.app (.const vNameBool.mkRec [l1]) em1) ecf1) ect1) eb1)
      (.app (.app (.app (.app (.const vNameBool.mkRec [l2]) em2) ecf2) ect2) eb2) T := by
  have hBl1 : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hF_mem : H.mem (gBoolFalse H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inl rfl)
  have hT_mem : H.mem (gBoolTrue H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inr (Or.inl rfl))
  obtain ⟨_, _, hAppMem, hMot⟩ := gBool_mot_syn_aux H bud env U v hcl hvPos hcB hokB hw1 hBs
  obtain ⟨_, hEmEq, hMotApp⟩ := hMot hmot hRm1
  have hRelF : gEffRel H bud env U v (gBoolType H bud env U v) (gBoolFalse H) Δ
      (.const vNameBoolFalse []) :=
    (gEffRel_gBoolFalse_iff H bud env U v hcl hcB hokB).mpr
      (.constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF)
  have hRelT : gEffRel H bud env U v (gBoolType H bud env U v) (gBoolTrue H) Δ
      (.const vNameBoolTrue []) :=
    (gEffRel_gBoolTrue_iff H bud env U v hcl hcB hokB).mpr
      (.constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT)
  have hDefEqAt : ∀ {A x e1 e2 E}, H.mem A (gSortCar H bud env U v l1) →
      H.mem x (gEffCar H bud env U v A) →
      gEffRel H bud env U v A x Δ e1 → gEffRel H bud env U v A x Δ e2 →
      decKSet H (gSyn H A) Δ E → IsDefEqB InBound bud env U v Δ e1 e2 E := by
    intro A x e1 e2 E hA hx h1 h2 hE
    obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, _, _, _, _, hrelA, _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v hA
    have hIsA := isGType_of_mem_gSortCar H bud env U v hBl1 hA
    have hcarA : gEffCar H bud env U v A = carA := by
      rw [gEffCar_of_isGType H bud env U v hIsA, hAeq, gCar_gType]
    rw [gEffRel_of_isGType H bud env U v hIsA, hAeq, gRelMap_gType] at h1 h2
    rw [hAeq, gSyn_gType] at hE
    exact (hrelA x (hcarA ▸ hx)).2.2.2.2.1 Δ e1 e2 h1 h2 E hE
  have hEm12 := hEmEq hRm2
  have hEcf12 := hDefEqAt (hAppMem hmot hF_mem) hcf hRf1 hRf2 (hMotApp hF_mem hRelF)
  have hEct12 := hDefEqAt (hAppMem hmot hT_mem) hct hRt1 hRt2 (hMotApp hT_mem hRelT)
  have hEb12 := gBool_rel_defeq_aux H bud env U v hcl hcB hokB hb hRb1 hRb2
  have hRecDF : IsDefEqB InBound bud env U v Δ
      (.const vNameBool.mkRec [l1]) (.const vNameBool.mkRec [l2]) (boolRecTyB.instL [l1]) :=
    .constDF hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hw1)
      (fun _ h => by simp at h; exact h ▸ hw2) (.cons heq .nil) (by simpa using hokR)
  have hRecTyEq : boolRecTyB.instL [l1] =
      .forallE (.forallE (.const vNameBool []) (.sort l1))
        (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))))) := by
    simp [boolRecTyB, VExpr.instL, VLevel.inst]
  rw [hRecTyEq] at hRecDF
  have hA1 := IsDefEqB.appDF hRecDF hEm12
  have hSub1 : (VExpr.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
      (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
        (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))))).inst em1 0 =
      .forallE (.app em1 (.const vNameBoolFalse []))
        (.forallE (.app (em1.liftN 1 0) (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app (em1.liftN 3 0) (.bvar 0)))) := by
    simp [VExpr.inst, VExpr.liftN_zero]
  rw [hSub1] at hA1
  have hA2 := IsDefEqB.appDF hA1 hEcf12
  have hSub2 : (VExpr.forallE (.app (em1.liftN 1 0) (.const vNameBoolTrue []))
      (.forallE (.const vNameBool []) (.app (em1.liftN 3 0) (.bvar 0)))).inst ecf1 0 =
      .forallE (.app em1 (.const vNameBoolTrue []))
        (.forallE (.const vNameBool []) (.app (em1.liftN 2 0) (.bvar 0))) := by
    simp [VExpr.inst, VExpr.inst_liftN,
      VExpr.inst_liftN_ge em1 ecf1 2 0 2 (Nat.zero_le _) (Nat.le_refl _)]
  rw [hSub2] at hA2
  have hA3 := IsDefEqB.appDF hA2 hEct12
  have hSub3 : (VExpr.forallE (.const vNameBool []) (.app (em1.liftN 2 0) (.bvar 0))).inst ect1 0 =
      .forallE (.const vNameBool []) (.app (em1.liftN 1 0) (.bvar 0)) := by
    simp [VExpr.inst, VExpr.inst_liftN_ge em1 ect1 1 0 1 (Nat.zero_le _) (Nat.le_refl _)]
  rw [hSub3] at hA3
  have hA4 := IsDefEqB.appDF hA3 hEb12
  have hSub4 : (VExpr.app (em1.liftN 1 0) (.bvar 0)).inst eb1 0 = .app em1 eb1 := by
    simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN]
  rw [hSub4] at hA4
  have hEmEbSyn := hMotApp hb hRb1
  obtain ⟨_, _, _, synB, _, _, _, _, hBeq, _, _, hTyB, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v (hAppMem hmot hb)
  rw [hBeq, gSyn_gType] at hEmEbSyn hTS
  exact (hTyB.2.2.2.1 Δ (.app em1 eb1) T hEmEbSyn hTS).transfer_isDefEqB hBl1 hA4

theorem gBoolRecVal_congr (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hcF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hcT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hcR : env.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) (hokR : bud.okConst vNameBool.mkRec [l1.eval v]) :
    gBoolRecVal H bud env U v l1 = gBoolRecVal H bud env U v l2 := by
  have hB1 : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hS_eq : gSort H bud env U v l1 = gSort H bud env U v l2 :=
    gSort_congr_lvl H bud env U v hw1 hw2 heq hB1
  unfold gBoolRecVal; simp only [hS_eq]
  refine gLam_congr H bud env U v fun mot hmot =>
    gLam_congr H bud env U v fun cf hcf =>
      gLam_congr H bud env U v fun ct hct =>
        gLam_congr H bud env U v fun b hb => ?_
  by_cases h1 : b = gBoolFalse H
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : b = gBoolTrue H
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      congr 1; apply encKSet_ext; intro Δ e
      have hmot1 : H.mem mot (gEffCar H bud env U v
          (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l1)) := by
        simpa only [hS_eq] using hmot
      constructor
      · rintro ⟨em, ecf, ect, eb, T, hm, hf, ht, hb', hT, he⟩
        exact ⟨em, ecf, ect, eb, T, by simpa only [hS_eq] using hm, hf, ht, hb', hT,
          .trans he (gBoolRec_app_isDefEqB H bud env U v hcl hvPos hcB hcF hcT hcR
            hokB hokF hokT hw1 hw2 heq hBs hokR hmot1 hcf hct hb hm hm hf hf ht ht hb' hb' hT)⟩
      · rintro ⟨em, ecf, ect, eb, T, hm, hf, ht, hb', hT, he⟩
        have hm1 : gEffRel H bud env U v
            (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l1)
            mot Δ em := by simpa only [hS_eq] using hm
        exact ⟨em, ecf, ect, eb, T, hm1, hf, ht, hb', hT,
          .trans he (.symm (gBoolRec_app_isDefEqB H bud env U v hcl hvPos hcB hcF hcT hcR
            hokB hokF hokT hw1 hw2 heq hBs hokR hmot1 hcf hct hb hm1 hm1 hf hf ht ht hb' hb' hT))⟩

theorem gEffRel_weaken_ctxConv_aux {T x : H.Val} {l : VLevel}
    (_hcl : env.Closed) (hBl : InBound (l.eval v))
    (hT : H.mem T (gSortCar H bud env U v l)) (hx : H.mem x (gEffCar H bud env U v T))
    {Δ pre Δ' : List VExpr} {e : VExpr}
    (hcc : CtxConvB InBound bud env U v (pre ++ Δ) Δ')
    (hR : gEffRel H bud env U v T x Δ e) :
    gEffRel H bud env U v T x Δ' (e.liftN pre.length 0) := by
  have hGT := mem_gSortCar_isGTypeAt H bud env U v hT
  obtain ⟨_, _, _, _, carT, relT, _, _, hTeq, _, _, _, _, _, _, hrelT, _⟩ := hGT
  have hIsT := isGType_of_mem_gSortCar H bud env U v hBl hT
  have hcarT : gEffCar H bud env U v T = carT := by
    rw [gEffCar_of_isGType H bud env U v hIsT, hTeq, gCar_gType]
  rw [gEffRel_of_isGType H bud env U v hIsT, hTeq, gRelMap_gType] at hR ⊢
  exact (hrelT x (hcarT ▸ hx)).2.2.2.1 _ _ _ hcc ((hrelT x (hcarT ▸ hx)).2.2.1 Δ pre e hR)

theorem boolRecNeutSyn_isTmSyn (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hcF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hcT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hcR : env.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameBool.mkRec [l.eval v])
    {mot cf ct b : H.Val}
    (hmot : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)))
    (hcf : H.mem cf (gEffCar H bud env U v (gApp H mot (gBoolFalse H))))
    (hct : H.mem ct (gEffCar H bud env U v (gApp H mot (gBoolTrue H))))
    (hb : H.mem b (gEffCar H bud env U v (gBoolType H bud env U v))) :
    IsTmSyn InBound bud env U v (decKSet H (gSyn H (gApp H mot b)))
      (boolRecNeutSyn H bud env U v l mot cf ct b) := by
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBT := (gBoolType_mem_gSortCar H bud env U v hcl hcB hokB).2
  have hF_mem : H.mem (gBoolFalse H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inl rfl)
  have hT_mem : H.mem (gBoolTrue H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inr (Or.inl rfl))
  obtain ⟨hS0Mem, _, hAppMem, _⟩ := gBool_mot_syn_aux H bud env U v hcl hvPos hcB hokB hwl hBs
  obtain ⟨_, _, _, synMb, _, _, _, _, hMbeq, _, _, hTyMb, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v (hAppMem hmot hb)
  have hSynMbEq : gSyn H (gApp H mot b) = synMb := by rw [hMbeq, gSyn_gType]
  refine ⟨fun Δ e ⟨_, _, _, _, T, _, _, _, _, hT, he⟩ => ⟨T, hT, IsDefEqB.refl_l he⟩,
    fun Δ pre e ⟨em, ecf, ect, eb, T, hm, hf, ht, hb', hT, he⟩ =>
      ⟨em.liftN pre.length 0, ecf.liftN pre.length 0, ect.liftN pre.length 0,
        eb.liftN pre.length 0, T.liftN pre.length 0,
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot (.refl _) hm,
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hF_mem) hcf (.refl _) hf,
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hT_mem) hct (.refl _) ht,
        gEffRel_weaken_ctxConv_aux H bud env U v hcl (l := .succ .zero) H.inBound_one hBT hb
          (.refl _) hb',
        by rw [hSynMbEq] at hT ⊢; exact hTyMb.2.1 Δ pre T hT,
        by simpa only [VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl he⟩,
    fun Δ1 Δ2 e hcc ⟨em, ecf, ect, eb, T, hm, hf, ht, hb', hT, he⟩ =>
      ⟨em, ecf, ect, eb, T,
        by simpa [VExpr.liftN_zero] using
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot (pre := []) hcc hm,
        by simpa [VExpr.liftN_zero] using
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hF_mem) hcf
            (pre := []) hcc hf,
        by simpa [VExpr.liftN_zero] using
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hT_mem) hct
            (pre := []) hcc ht,
        by simpa [VExpr.liftN_zero] using
          gEffRel_weaken_ctxConv_aux H bud env U v hcl (l := .succ .zero) H.inBound_one hBT hb
            (pre := []) hcc hb',
        by rw [hSynMbEq] at hT ⊢; exact hTyMb.2.2.1 Δ1 Δ2 T hcc hT,
        isDefEqB_ctxConvB hcl hcc he⟩,
    fun Δ e1 e2 ⟨em1, ecf1, ect1, eb1, T1, hm1, hf1, ht1, hb1, hT1, he1⟩
        ⟨em2, ecf2, ect2, eb2, T2, hm2, hf2, ht2, hb2, hT2, he2⟩ A hA => by
      have h1A := (hTyMb.2.2.2.1 Δ T1 A (hSynMbEq ▸ hT1) (hSynMbEq ▸ hA)).transfer_isDefEqB hBl he1
      have h2A := (hTyMb.2.2.2.1 Δ T2 A (hSynMbEq ▸ hT2) (hSynMbEq ▸ hA)).transfer_isDefEqB hBl he2
      have hRec12 := gBoolRec_app_isDefEqB H bud env U v hcl hvPos hcB hcF hcT hcR hokB hokF hokT
        hwl hwl (VLevel.equiv_refl l) hBs hokR hmot hcf hct hb hm1 hm2 hf1 hf2 ht1 ht2 hb1 hb2 hA
      exact .trans h1A (.trans hRec12 (.symm h2A)),
    fun Δ e1 e2 ⟨em, ecf, ect, eb, T, hm, hf, ht, hb', hT, he1⟩ ⟨A, hA, h12⟩ =>
      ⟨em, ecf, ect, eb, T, hm, hf, ht, hb', hT,
        .trans (.symm ((hTyMb.2.2.2.1 Δ A T (hSynMbEq ▸ hA) (hSynMbEq ▸ hT)).transfer_isDefEqB
          hBl h12)) he1⟩⟩

include H in
private theorem gBool_iota_apply_isDefEqB (hcl : env.Closed)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hcF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hcT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hcR : env.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩)
    (hdF : env.defeqs boolIotaFalseDfB) (hdT : env.defeqs boolIotaTrueDfB)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameBool.mkRec [l.eval v])
    (hokDF : bud.okDefEq boolIotaFalseDfB [l.eval v])
    (hokDT : bud.okDefEq boolIotaTrueDfB [l.eval v])
    {Δ : List VExpr} {em ecf ect : VExpr}
    (hem : HasTypeB InBound bud env U v Δ em (.forallE (.const vNameBool []) (.sort l)))
    (hecf : HasTypeB InBound bud env U v Δ ecf (.app em (.const vNameBoolFalse [])))
    (hect : HasTypeB InBound bud env U v Δ ect (.app em (.const vNameBoolTrue []))) :
    IsDefEqB InBound bud env U v Δ
      (.app (.app (.app (.app (.const vNameBool.mkRec [l]) em) ecf) ect) (.const vNameBoolFalse []))
      ecf (.app em (.const vNameBoolFalse [])) ∧
    IsDefEqB InBound bud env U v Δ
      (.app (.app (.app (.app (.const vNameBool.mkRec [l]) em) ecf) ect) (.const vNameBoolTrue []))
      ect (.app em (.const vNameBoolTrue [])) := by
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBoolTy : ∀ Γ',
      HasTypeB InBound bud env U v Γ' (.const vNameBool []) (.sort (.succ .zero)) :=
    fun _ => .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB
  have hFalseTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameBoolFalse [])
      (.const vNameBool []) :=
    fun _ => .constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
  have hTrueTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameBoolTrue [])
      (.const vNameBool []) :=
    fun _ => .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
  have hMotTy : HasTypeB InBound bud env U v Δ (.forallE (.const vNameBool []) (.sort l))
      (.sort (.imax (.succ .zero) (.succ l))) :=
    .forallEDF H.inBound_one hBs (hBoolTy Δ) (.sortDF hwl hwl (VLevel.equiv_refl l) hBs)
  have hRecTy0 : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameBool.mkRec [l])
      (.forallE (.forallE (.const vNameBool []) (.sort l))
        (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))) := fun Γ' => by
    have h1 : HasTypeB InBound bud env U v Γ' (.const vNameBool.mkRec [l]) (boolRecTyB.instL [l]) :=
      .constDF hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
        (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl l) .nil)
        (by simpa using hokR)
    simpa only [HasTypeB, boolRecTyB, VExpr.instL, VLevel.inst, List.map_nil,
      List.getD_cons_zero] using h1
  have hEmF : HasTypeB InBound bud env U v Δ (.app em (.const vNameBoolFalse [])) (.sort l) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hem (hFalseTy Δ)
  have hEmT : HasTypeB InBound bud env U v Δ (.app em (.const vNameBoolTrue [])) (.sort l) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hem (hTrueTy Δ)
  let M_ty := VExpr.forallE (.const vNameBool []) (.sort l)
  let Γ1 := M_ty :: Δ
  let Γ2 := VExpr.app (.bvar 0) (.const vNameBoolFalse []) :: Γ1
  let Γ3 := VExpr.app (.bvar 1) (.const vNameBoolTrue []) :: Γ2
  have hF1 : HasTypeB InBound bud env U v Γ1
      (.app (.bvar 0) (.const vNameBoolFalse [])) (.sort l) := by
    have h1 : HasTypeB InBound bud env U v Γ1 (.bvar 0)
        (.forallE (.const vNameBool []) (.sort l)) :=
      .bvar .zero
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h1 (hFalseTy Γ1)
  have hT2 : HasTypeB InBound bud env U v Γ2
      (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort l) := by
    have h1 : HasTypeB InBound bud env U v Γ2 (.bvar 1)
        (.forallE (.const vNameBool []) (.sort l)) :=
      .bvar (.succ .zero)
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h1 (hTrueTy Γ2)
  have hBodyRec : ∀ (c : VName) (hc : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const c [])
      (.const vNameBool [])),
      HasTypeB InBound bud env U v Γ3
        (.app (.app (.app (.app (.const vNameBool.mkRec [l]) (.bvar 2)) (.bvar 1)) (.bvar 0))
          (.const c []))
        (.app (.bvar 2) (.const c [])) := fun c hc => by
    have h1 := IsDefEqB.appDF (hRecTy0 Γ3) (.bvar (.succ (.succ .zero)))
    have hS1 : (VExpr.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))))).inst (.bvar 2) 0 =
        .forallE (.app (.bvar 2) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 3) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (.bvar 5) (.bvar 0)))) := by
      simp [VExpr.inst, VExpr.liftN]
    rw [hS1] at h1
    have h2 := IsDefEqB.appDF h1 (.bvar (.succ .zero))
    have hS2 : (VExpr.forallE (.app (.bvar 3) (.const vNameBoolTrue []))
        (.forallE (.const vNameBool []) (.app (.bvar 5) (.bvar 0)))).inst (.bvar 1) 0 =
        .forallE (.app (.bvar 2) (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app (.bvar 4) (.bvar 0))) := by
      simp [VExpr.inst]
    rw [hS2] at h2
    have h3 := IsDefEqB.appDF h2 (.bvar .zero)
    have hS3 : (VExpr.forallE (.const vNameBool []) (.app (.bvar 4) (.bvar 0))).inst (.bvar 0) 0 =
        .forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)) := by
      simp [VExpr.inst]
    rw [hS3] at h3
    have h4 := IsDefEqB.appDF h3 (hc Γ3)
    have hS4 : (VExpr.app (.bvar 3) (.bvar 0)).inst (.const c []) 0 =
        .app (.bvar 2) (.const c []) := by simp [VExpr.inst, VExpr.liftN]
    rwa [hS4] at h4
  have hApp3 : ∀ (body1 body2 resTy : VExpr) (c : VName)
      (hExtra : IsDefEqB InBound bud env U v Δ
        (.lam M_ty (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
          (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) body1)))
        (.lam M_ty (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
          (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) body2)))
        (.forallE M_ty (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) (.app (.bvar 2) (.const c []))))))
      (hB1 : HasTypeB InBound bud env U v Γ3 body1 (.app (.bvar 2) (.const c [])))
      (hB2 : HasTypeB InBound bud env U v Γ3 body2 (.app (.bvar 2) (.const c [])))
      (hR1 : ((body1.inst em 2).inst ecf 1).inst ect 0 =
        .app (.app (.app (.app (.const vNameBool.mkRec [l]) em) ecf) ect) (.const c []))
      (hR2 : ((body2.inst em 2).inst ecf 1).inst ect 0 = resTy),
      IsDefEqB InBound bud env U v Δ
        (.app (.app (.app (.app (.const vNameBool.mkRec [l]) em) ecf) ect) (.const c []))
        resTy (.app em (.const c [])) := by
    intro body1 body2 resTy c hExtra hB1 hB2 hR1 hR2
    have hA1 := IsDefEqB.appDF hExtra hem
    have hS1 : (VExpr.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const c [])))).inst em 0 =
        .forallE (.app em (.const vNameBoolFalse []))
          (.forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
            (.app (em.liftN 2 0) (.const c []))) := by
      simp [VExpr.inst, VExpr.liftN_zero]
    rw [hS1] at hA1
    have hA2 := IsDefEqB.appDF hA1 hecf
    have hS2 : (VExpr.forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
        (.app (em.liftN 2 0) (.const c []))).inst ecf 0 =
        .forallE (.app em (.const vNameBoolTrue [])) (.app (em.liftN 1 0) (.const c [])) := by
      simp only [VExpr.inst, VExpr.inst_liftN,
        VExpr.inst_liftN_ge em ecf 1 0 1 (Nat.zero_le _) (Nat.le_refl _)]
    rw [hS2] at hA2
    have hA3 := IsDefEqB.appDF hA2 hect
    have hS3 : (VExpr.app (em.liftN 1 0) (.const c [])).inst ect 0 = .app em (.const c []) := by
      simp [VExpr.inst, VExpr.inst_liftN]
    rw [hS3] at hA3
    have hBetaSide : ∀ (body : VExpr),
        HasTypeB InBound bud env U v Γ3 body (.app (.bvar 2) (.const c [])) →
        IsDefEqB InBound bud env U v Δ
          (.app (.app (.app (.lam M_ty (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
            (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) body))) em) ecf) ect)
          (((body.inst em 2).inst ecf 1).inst ect 0) (.app em (.const c [])) := by
      intro body hB
      have hLam1 := IsDefEqB.lamDF hBl hF1 (.lamDF hBl hT2 hB)
      have hb1 := IsDefEqB.beta hBim0 hMotTy hLam1 hem
      have hL1 : (VExpr.lam (.app (.bvar 0) (.const vNameBoolFalse []))
          (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) body)).inst em 0 =
          .lam (.app em (.const vNameBoolFalse []))
            (.lam (.app (em.liftN 1 0) (.const vNameBoolTrue [])) (body.inst em 2)) := by
        simp [VExpr.inst, VExpr.liftN_zero]
      rw [hL1, hS1] at hb1
      have hStep1 := IsDefEqB.appDF hb1 hecf
      rw [hS2] at hStep1
      have hLam2_0 : HasTypeB InBound bud env U v
          (.app (.bvar 0) (.const vNameBoolFalse []) :: M_ty :: Δ)
          (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) body)
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) (.app (.bvar 2) (.const c []))) :=
        .lamDF hBl hT2 hB
      have hLam2 := IsDefEqB.subst hcl (.succ (.zero hem)) hLam2_0
      have hL2 : (VExpr.lam (.app (.bvar 1) (.const vNameBoolTrue [])) body).inst em 1 =
          .lam (.app (em.liftN 1 0) (.const vNameBoolTrue [])) (body.inst em 2) := by
        simp [VExpr.inst]
      have hT2' : (VExpr.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const c []))).inst em 1 =
          .forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
            (.app (em.liftN 2 0) (.const c [])) := by simp [VExpr.inst]
      have hCtx2 : (VExpr.app (.bvar 0) (.const vNameBoolFalse [])).inst em 0 =
          .app em (.const vNameBoolFalse []) := by simp [VExpr.inst, VExpr.liftN_zero]
      rw [hL2, hT2', hCtx2] at hLam2
      have hb2 := IsDefEqB.beta hBl hEmF hLam2 hecf
      have hL3 : (VExpr.lam (.app (em.liftN 1 0) (.const vNameBoolTrue []))
          (body.inst em 2)).inst ecf 0 =
          .lam (.app em (.const vNameBoolTrue [])) ((body.inst em 2).inst ecf 1) := by
        simp [VExpr.inst, VExpr.inst_liftN]
      rw [hL3, hS2] at hb2
      have hStep2 := IsDefEqB.appDF (.trans hStep1 hb2) hect
      rw [hS3] at hStep2
      have hB_s0 := IsDefEqB.subst hcl (.succ (.succ (.zero hem))) hB
      have hCtx3 : (VExpr.app (.bvar 1) (.const vNameBoolTrue [])).inst em 1 =
          .app (em.liftN 1 0) (.const vNameBoolTrue []) := by simp [VExpr.inst]
      rw [hCtx2, hCtx3] at hB_s0
      have hB_s1 := IsDefEqB.subst hcl (.succ (.zero hecf)) hB_s0
      have hT3' : ((VExpr.app (.bvar 2) (.const c [])).inst em 2).inst ecf 1 =
          .app (em.liftN 1 0) (.const c []) := by
        simp [VExpr.inst, VExpr.inst_liftN_ge em ecf 1 0 1 (Nat.zero_le _) (Nat.le_refl _)]
      have hCtx3b : (VExpr.app (em.liftN 1 0) (.const vNameBoolTrue [])).inst ecf 0 =
          .app em (.const vNameBoolTrue []) := by simp [VExpr.inst, VExpr.inst_liftN]
      rw [hT3', hCtx3b] at hB_s1
      have hb3 := IsDefEqB.beta hBl hEmT hB_s1 hect
      rw [hS3] at hb3
      exact .trans hStep2 hb3
    have hL := hBetaSide body1 hB1
    have hR := hBetaSide body2 hB2
    rw [hR1] at hL; rw [hR2] at hR
    exact .trans (.symm hL) (.trans hA3 hR)
  have hExF : IsDefEqB InBound bud env U v Δ
      (boolIotaFalseDfB.lhs.instL [l]) (boolIotaFalseDfB.rhs.instL [l])
      (boolIotaFalseDfB.type.instL [l]) :=
    .extra hdF rfl (fun l' hl' => by simp at hl'; exact hl' ▸ hwl) (by simpa using hokDF)
  have hExT : IsDefEqB InBound bud env U v Δ
      (boolIotaTrueDfB.lhs.instL [l]) (boolIotaTrueDfB.rhs.instL [l])
      (boolIotaTrueDfB.type.instL [l]) :=
    .extra hdT rfl (fun l' hl' => by simp at hl'; exact hl' ▸ hwl) (by simpa using hokDT)
  have hEmSub3 : ((em.liftN 2 0).inst ecf 1).inst ect 0 = em := by
    rw [VExpr.inst_liftN_ge em ecf 1 0 1 (Nat.zero_le _) (Nat.le_refl _), VExpr.inst_liftN]
  refine ⟨hApp3 _ (.bvar 1) ecf vNameBoolFalse
      (by simpa only [boolIotaFalseDfB, M_ty, VExpr.instL, VLevel.inst, List.map_cons,
            List.map_nil, List.getD_cons_zero] using hExF)
      (hBodyRec vNameBoolFalse hFalseTy) (.bvar (.succ .zero))
      (by simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN, hEmSub3])
      (by simp [VExpr.inst, VExpr.inst_liftN]),
    hApp3 _ (.bvar 0) ect vNameBoolTrue
      (by simpa only [boolIotaTrueDfB, M_ty, VExpr.instL, VLevel.inst, List.map_cons,
            List.map_nil, List.getD_cons_zero] using hExT)
      (hBodyRec vNameBoolTrue hTrueTy) (.bvar .zero)
      (by simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN, hEmSub3])
      (by simp [VExpr.inst, VExpr.liftN_zero])⟩

/-- Generic 3-binder Π-type specification for `∀ (m : Bool → Sort l) (cf : m false) (ct : m true),
R_expr` — reused cleanly for `boolRecTyB`, `boolIotaFalseDfB.type`, and `boolIotaTrueDfB.type`! -/
theorem gBool_pi3_spec {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hcF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hcT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    (hMB : M vNameBool [] = gBoolType H bud env U v)
    (hMF : M vNameBoolFalse [] = gBoolFalse H)
    (hMT : M vNameBoolTrue [] = gBoolTrue H)
    {l wR : VLevel} (hwl : l.WF U) (hwR : wR.WF U)
    (hBs : InBound (l.eval v + 1)) (hBwR : InBound (wR.eval v))
    (R_expr : VExpr) (R_val : H.Val → H.Val)
    (hR_cl : R_expr.ClosedN 3)
    (hR_eval : ∀ mot cf ct, gEval H bud env U v M [ct, cf, mot] R_expr = R_val mot)
    (hR_mem : ∀ mot, H.mem mot (gEffCar H bud env U v
        (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)) →
      H.mem (R_val mot) (gSortCar H bud env U v wR))
    (hR_gt : ∀ mot cf ct, H.mem mot (gEffCar H bud env U v
        (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)) →
      GTypeSem H bud env U v M [ct, cf, mot] R_expr)
    (hR_syn : ∀ Δ mot cf ct em ecf ect,
      H.mem mot (gEffCar H bud env U v
        (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)) →
      H.mem cf (gEffCar H bud env U v (gApp H mot (gBoolFalse H))) →
      H.mem ct (gEffCar H bud env U v (gApp H mot (gBoolTrue H))) →
      gEffRel H bud env U v
        (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l) mot Δ em →
      gEffRel H bud env U v (gApp H mot (gBoolFalse H)) cf Δ ecf →
      gEffRel H bud env U v (gApp H mot (gBoolTrue H)) ct Δ ect →
      gSpineSyn H bud env U v M [ct, cf, mot] R_expr Δ [ect, ecf, em])
    (hR_ty : ∀ Δ, HasTypeB InBound bud env U v
      (.app (.bvar 1) (.const vNameBoolTrue []) ::
       .app (.bvar 0) (.const vNameBoolFalse []) ::
       .forallE (.const vNameBool []) (.sort l) :: Δ)
      R_expr (.sort wR)) :
    let T_expr := VExpr.forallE (.forallE (.const vNameBool []) (.sort l))
      (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr))
    let uTop := VLevel.imax (.imax (.succ .zero) (.succ l))
      (.imax l (.imax l wR))
    let S0 := gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l
    let T_val := gPi H bud env U v S0 fun mot =>
      gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
        gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot
    gEval H bud env U v M [] T_expr = T_val ∧
    uTop.WF U ∧ InBound (uTop.eval v) ∧
    H.mem T_val (gSortCar H bud env U v uTop) ∧
    GTypeSem H bud env U v M [] T_expr ∧
    (∀ Δ, decKSet H (gSyn H T_val) Δ T_expr) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] T_expr Δ []) := by
  intro T_expr uTop S0 T_val
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBim2 : InBound ((VLevel.imax l wR).eval v) := inBound_imax H hBl hBwR
  have hBim1 : InBound ((VLevel.imax l (.imax l wR)).eval v) := inBound_imax H hBl hBim2
  have hBtop : InBound (uTop.eval v) := inBound_imax H hBim0 hBim1
  have hwTop : uTop.WF U := ⟨⟨trivial, hwl⟩, ⟨hwl, ⟨hwl, hwR⟩⟩⟩
  have hF_mem : H.mem (gBoolFalse H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inl rfl)
  have hT_mem : H.mem (gBoolTrue H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inr (Or.inl rfl))
  obtain ⟨hS0Mem, hS0Syn, hAppMem, hMot⟩ :=
    gBool_mot_syn_aux H bud env U v hcl hvPos hcB hokB hwl hBs
  have hEvT : gEval H bud env U v M [] T_expr = T_val := by
    simp only [T_expr, T_val, S0, gEval, hMB, hMF, hMT, List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun mot _ => gPi_congr H bud env U v fun cf _ =>
      gPi_congr H bud env U v fun ct _ => hR_eval mot cf ct
  have hPi2Mem : ∀ mot, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)
        (gSortCar H bud env U v (.imax l wR)) := fun mot hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwl hwR hBl hBwR
      (hAppMem hmot hT_mem) (fun _ _ => hR_mem mot hmot)).2
  have hPi1Mem : ∀ mot, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
          gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)
        (gSortCar H bud env U v (.imax l (.imax l wR))) := fun mot hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l) (w := .imax l wR) hwl ⟨hwl, hwR⟩
      hBl hBim2 (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot)).2
  have hTopMem : H.mem T_val (gSortCar H bud env U v uTop) :=
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax l wR)) ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, hwR⟩⟩ hBim0 hBim1
      hS0Mem hPi1Mem).2
  have hGTT : GTypeSem H bud env U v M [] T_expr := by
    refine ⟨.imax (.succ .zero) (.succ l), ⟨trivial, hwl⟩, hBim0,
      by simpa only [gEval, hMB] using hS0Mem, fun mot hmot => ?_⟩
    simp only [gEval, hMB] at hmot
    refine ⟨l, hwl, hBl,
      by simpa only [gEval, hMF, List.getD_cons_zero] using hAppMem hmot hF_mem, fun cf _ => ?_⟩
    refine ⟨l, hwl, hBl,
      by simpa only [gEval, hMT, List.getD_cons_zero, List.getD_cons_succ] using
        hAppMem hmot hT_mem, fun ct _ => hR_gt mot cf ct hmot⟩
  have hRelF : ∀ Δ, gEffRel H bud env U v (gBoolType H bud env U v) (gBoolFalse H) Δ
      (.const vNameBoolFalse []) := fun Δ =>
    (gEffRel_gBoolFalse_iff H bud env U v hcl hcB hokB).mpr
      (.constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF)
  have hRelT : ∀ Δ, gEffRel H bud env U v (gBoolType H bud env U v) (gBoolTrue H) Δ
      (.const vNameBoolTrue []) := fun Δ =>
    (gEffRel_gBoolTrue_iff H bud env U v hcl hcB hokB).mpr
      (.constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT)
  have hBoolTy : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBool []) (.sort (.succ .zero)) :=
    fun _ => .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB
  have hFalseTy : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBoolFalse [])
      (.const vNameBool []) :=
    fun _ => .constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
  have hTrueTy : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBoolTrue [])
      (.const vNameBool []) :=
    fun _ => .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
  have hR2_cl : (VExpr.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr).ClosedN 2 :=
    ⟨⟨Nat.one_lt_two, trivial⟩, hR_cl⟩
  have hR1_cl : (VExpr.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
      (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)).ClosedN 1 :=
    ⟨⟨Nat.zero_lt_one, trivial⟩, hR2_cl⟩
  have hPi2Syn : ∀ Δ mot cf em ecf,
      H.mem mot (gEffCar H bud env U v S0) →
      H.mem cf (gEffCar H bud env U v (gApp H mot (gBoolFalse H))) →
      gEffRel H bud env U v S0 mot Δ em →
      gEffRel H bud env U v (gApp H mot (gBoolFalse H)) cf Δ ecf →
      decKSet H (gSyn H (gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)) Δ
        (vExprInstSub [ecf, em] 0
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)) := by
    intro Δ mot cf em ecf hmot hcf hRm hRf
    rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    obtain ⟨hemTy, _, hMotApp⟩ := hMot hmot hRm
    have hEmTSyn : decKSet H (gSyn H (gApp H mot (gBoolTrue H))) Δ
        (.app em (.const vNameBoolTrue [])) := hMotApp hT_mem (hRelT Δ)
    have hSubDom : vExprInstSub [ecf, em] 0 (.app (.bvar 1) (.const vNameBoolTrue [])) =
        .app em (.const vNameBoolTrue []) := by simp [vExprInstSub, VExpr.liftN_zero]
    have hSubAll : vExprInstSub [ecf, em] 0
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr) =
        .forallE (.app em (.const vNameBoolTrue [])) (vExprInstSub [ecf, em] 1 R_expr) := by
      change VExpr.forallE (vExprInstSub [ecf, em] 0 (.app (.bvar 1) (.const vNameBoolTrue [])))
        (vExprInstSub [ecf, em] 1 R_expr) = _
      rw [hSubDom]
    rw [hSubAll]
    refine ⟨.app em (.const vNameBoolTrue []), vExprInstSub [ecf, em] 1 R_expr, .imax l wR,
      hEmTSyn, ?_, ?_, ?_⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro pre Δ' ct ect hcc hct hRt
      have hRm' := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc hRm
      have hRf' :=
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hF_mem) hcf hcc hRf
      have hSpR := hR_syn Δ' mot cf ct (em.liftN pre.length 0) (ecf.liftN pre.length 0) ect
        hmot hcf hct hRm' hRf' hRt
      have hSpR' := gSpineSyn_of_isGType H bud env U v M
        (by rw [hR_eval]; exact isGType_of_mem_gSortCar H bud env U v hBwR (hR_mem mot hmot)) hSpR
      rw [hR_eval] at hSpR'
      have hInstSub : ((vExprInstSub [ecf, em] 1 R_expr).liftN pre.length 1).inst ect 0 =
          vExprInstSub [ect, ecf.liftN pre.length 0, em.liftN pre.length 0] 0 R_expr := by
        rw [← instSub_liftN_map (σ := [ecf, em]) (n := pre.length) (k := 1) hR_cl]
        simp only [List.map_cons, List.map_nil]
        exact (instSub_cons (σ := [ecf.liftN pre.length 0, em.liftN pre.length 0])
          (a := ect) (k := 0) hR_cl).symm
      rwa [hInstSub]
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨l, wR, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, hTeq, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v (hAppMem hmot hT_mem)
        rw [hTeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · obtain ⟨_, _, _, _, _, _, _, _, hReq, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v (hR_mem mot hmot)
        rw [hReq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · have hRty0 := hR_ty Δ
      have hSub1 := IsDefEqB.subst hcl (.succ (.succ (.zero hemTy))) hRty0
      have hFsub : (VExpr.app (.bvar 0) (.const vNameBoolFalse [])).inst em 0 =
          .app em (.const vNameBoolFalse []) := by simp [VExpr.inst, VExpr.liftN_zero]
      have hTsub : (VExpr.app (.bvar 1) (.const vNameBoolTrue [])).inst em 1 =
          .app (em.liftN 1 0) (.const vNameBoolTrue []) := by simp [VExpr.inst]
      rw [hFsub, hTsub] at hSub1
      have hecfTy : HasTypeB InBound bud env U v Δ ecf (.app em (.const vNameBoolFalse [])) := by
        have hGT := mem_gSortCar_isGTypeAt H bud env U v (hAppMem hmot hF_mem)
        obtain ⟨_, _, _, synF, carF, relF, _, _, hFeq, _, _, hTyF, _, _, _, hrelF, _⟩ := hGT
        have hIsF := isGType_of_mem_gSortCar H bud env U v hBl (hAppMem hmot hF_mem)
        have hcarF : gEffCar H bud env U v (gApp H mot (gBoolFalse H)) = carF := by
          rw [gEffCar_of_isGType H bud env U v hIsF, hFeq, gCar_gType]
        have hRf' : decKSet H (H.rawApp relF cf) Δ ecf := by
          rwa [gEffRel_of_isGType H bud env U v hIsF, hFeq, gRelMap_gType] at hRf
        have hSynF : decKSet H synF Δ (.app em (.const vNameBoolFalse [])) := by
          have h1 := hMotApp hF_mem (hRelF Δ); rwa [hFeq, gSyn_gType] at h1
        exact isTmSyn_hasType_all InBound bud env U v hBl hTyF (hrelF cf (hcarF ▸ hcf)).2 hRf' hSynF
      have hSub2 := IsDefEqB.subst hcl (.succ (.zero hecfTy)) hSub1
      have hTsub2 : (VExpr.app (em.liftN 1 0) (.const vNameBoolTrue [])).inst ecf 0 =
          .app em (.const vNameBoolTrue []) := by simp [VExpr.inst, VExpr.inst_liftN]
      rw [hTsub2] at hSub2
      have hEmT : HasTypeB InBound bud env U v Δ (.app em (.const vNameBoolTrue [])) (.sort l) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hemTy (hTrueTy Δ)
      have hInstEq : (R_expr.inst em 2).inst ecf 1 = vExprInstSub [ecf, em] 1 R_expr := by
        rw [instSub_cons (σ := [em]) (a := ecf) (k := 1) hR_cl,
          instSub_cons (σ := []) (a := em) (k := 2) hR_cl,
          instSub_closed (k := 3) (σ := []) hR_cl]
      rw [hInstEq] at hSub2
      exact .base ⟨.imax l wR, ⟨hwl, hwR⟩, VLevel.equiv_refl _, .forallEDF hBl hBwR hEmT hSub2⟩
  have hPi1Syn : ∀ Δ mot em,
      H.mem mot (gEffCar H bud env U v S0) →
      gEffRel H bud env U v S0 mot Δ em →
      decKSet H (gSyn H (gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
          gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)) Δ
        (vExprInstSub [em] 0 (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr))) := by
    intro Δ mot em hmot hRm
    rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    obtain ⟨hemTy, _, hMotApp⟩ := hMot hmot hRm
    have hEmFSyn := hMotApp hF_mem (hRelF Δ)
    have hSubDom : vExprInstSub [em] 0 (.app (.bvar 0) (.const vNameBoolFalse [])) =
        .app em (.const vNameBoolFalse []) := by simp [vExprInstSub, VExpr.liftN_zero]
    have hSubAll : vExprInstSub [em] 0 (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)) =
        .forallE (.app em (.const vNameBoolFalse []))
          (vExprInstSub [em] 1 (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)) := by
      change VExpr.forallE (vExprInstSub [em] 0 (.app (.bvar 0) (.const vNameBoolFalse [])))
        (vExprInstSub [em] 1 (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)) = _
      rw [hSubDom]
    rw [hSubAll]
    refine ⟨.app em (.const vNameBoolFalse []),
      vExprInstSub [em] 1 (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr),
      .imax l (.imax l wR), hEmFSyn, ?_, ?_, ?_⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro pre Δ' cf ecf hcc hcf hRf
      have hRm' := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc hRm
      have hInstSub : ((vExprInstSub [em] 1 (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          R_expr)).liftN pre.length 1).inst ecf 0 =
          vExprInstSub [ecf, em.liftN pre.length 0] 0
            (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr) := by
        rw [← instSub_liftN_map (σ := [em]) (n := pre.length) (k := 1) hR2_cl]
        simp only [List.map_cons, List.map_nil]
        exact (instSub_cons (σ := [em.liftN pre.length 0]) (a := ecf) (k := 0) hR2_cl).symm
      rw [hInstSub]; exact hPi2Syn Δ' mot cf (em.liftN pre.length 0) ecf hmot hcf hRm' hRf
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨l, .imax l wR, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, hFeq, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v (hAppMem hmot hF_mem)
        rw [hFeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · obtain ⟨_, _, _, _, _, _, _, _, h2eq, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v (hPi2Mem mot hmot)
        rw [h2eq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · have hT2 : HasTypeB InBound bud env U v
          (.app (.bvar 0) (.const vNameBoolFalse []) ::
           .forallE (.const vNameBool []) (.sort l) :: Δ)
          (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort l) := by
        have h1 : HasTypeB InBound bud env U v
            (.app (.bvar 0) (.const vNameBoolFalse []) ::
             .forallE (.const vNameBool []) (.sort l) :: Δ)
            (.bvar 1) (.forallE (.const vNameBool []) (.sort l)) := .bvar (.succ .zero)
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h1 (hTrueTy _)
      have hPi2Ty : HasTypeB InBound bud env U v
          (.app (.bvar 0) (.const vNameBoolFalse []) ::
           .forallE (.const vNameBool []) (.sort l) :: Δ)
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr) (.sort (.imax l wR)) :=
        .forallEDF hBl hBwR hT2 (hR_ty Δ)
      have hSub1 := IsDefEqB.subst hcl (.succ (.zero hemTy)) hPi2Ty
      have hFsub : (VExpr.app (.bvar 0) (.const vNameBoolFalse [])).inst em 0 =
          .app em (.const vNameBoolFalse []) := by simp [VExpr.inst, VExpr.liftN_zero]
      have hInst1 : (VExpr.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr).inst em 1 =
          vExprInstSub [em] 1 (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr) := by
        rw [instSub_cons (σ := []) (a := em) (k := 1) hR2_cl,
          instSub_closed (k := 2) (σ := []) hR2_cl]
      rw [hFsub, hInst1] at hSub1
      have hEmF : HasTypeB InBound bud env U v Δ
          (.app em (.const vNameBoolFalse [])) (.sort l) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hemTy (hFalseTy Δ)
      exact .base ⟨.imax l (.imax l wR), ⟨hwl, ⟨hwl, hwR⟩⟩, VLevel.equiv_refl _,
        .forallEDF hBl hBim2 hEmF hSub1⟩
  have hTopSyn : ∀ Δ, decKSet H (gSyn H T_val) Δ T_expr := by
    intro Δ; unfold T_val; rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    refine ⟨.forallE (.const vNameBool []) (.sort l),
      .forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr),
      uTop, hS0Syn Δ, ?_, ?_, ?_⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro pre Δ' mot em _ hmot hRm
      have hInst0 : ((VExpr.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)).liftN
          pre.length 1).inst em 0 =
          vExprInstSub [em] 0 (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
            (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)) := by
        rw [VExpr.liftN_closed hR1_cl, instSub_cons (σ := []) (a := em) (k := 0) hR1_cl,
          instSub_closed (k := 1) (σ := []) hR1_cl]
      rw [hInst0]; exact hPi1Syn Δ' mot em hmot hRm
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨.imax (.succ .zero) (.succ l), .imax l (.imax l wR), ?_, fun mot hmot => ?_,
        VLevel.equiv_refl _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, h0eq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hS0Mem
        dsimp only [S0]; rw [h0eq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · obtain ⟨_, _, _, _, _, _, _, _, h1eq, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v (hPi1Mem mot hmot)
        dsimp only; rw [h1eq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · have hMotTy : HasTypeB InBound bud env U v Δ (.forallE (.const vNameBool []) (.sort l))
          (.sort (.imax (.succ .zero) (.succ l))) :=
        .forallEDF H.inBound_one hBs (hBoolTy Δ) (.sortDF hwl hwl (VLevel.equiv_refl l) hBs)
      have hF1 : HasTypeB InBound bud env U v (.forallE (.const vNameBool []) (.sort l) :: Δ)
          (.app (.bvar 0) (.const vNameBoolFalse [])) (.sort l) := by
        have h1 : HasTypeB InBound bud env U v (.forallE (.const vNameBool []) (.sort l) :: Δ)
            (.bvar 0) (.forallE (.const vNameBool []) (.sort l)) := .bvar .zero
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h1 (hFalseTy _)
      have hT2 : HasTypeB InBound bud env U v
          (.app (.bvar 0) (.const vNameBoolFalse []) ::
           .forallE (.const vNameBool []) (.sort l) :: Δ)
          (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort l) := by
        have h1 : HasTypeB InBound bud env U v
            (.app (.bvar 0) (.const vNameBoolFalse []) ::
             .forallE (.const vNameBool []) (.sort l) :: Δ)
            (.bvar 1) (.forallE (.const vNameBool []) (.sort l)) := .bvar (.succ .zero)
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h1 (hTrueTy _)
      exact .base ⟨uTop, hwTop, VLevel.equiv_refl _,
        .forallEDF hBim0 hBim1 hMotTy
          (.forallEDF hBl hBim2 hF1 (.forallEDF hBl hBwR hT2 (hR_ty Δ)))⟩
  have hSpineT : ∀ Δ, gSpineSyn H bud env U v M [] T_expr Δ [] := by
    intro Δ
    refine ⟨fun _ => ?_, ?_, fun pre Δ' mot em _ hmot hRm => ?_⟩
    · rw [hEvT, instSub_closed (e := T_expr) (k := 0) (σ := []) ⟨⟨trivial, trivial⟩, hR1_cl⟩]
      exact hTopSyn Δ
    · simp only [gEval, hMB, vExprInstSub]; exact hS0Syn Δ
    · simp only [gEval, hMB] at hmot hRm
      have hEv1 : gEval H bud env U v M [mot] (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)) =
          gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
            gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot := by
        simp only [gEval, hMF, hMT, List.getD_cons_zero, List.getD_cons_succ]
        exact gPi_congr H bud env U v fun cf _ =>
          gPi_congr H bud env U v fun ct _ => hR_eval mot cf ct
      refine ⟨fun _ => ?_, ?_, fun pre2 Δ'' cf ecf hcc2 hcf hRf => ?_⟩
      · rw [hEv1]; simp only [List.map_nil]; exact hPi1Syn Δ' mot em hmot hRm
      · simp only [gEval, hMF, List.getD_cons_zero, List.map_nil, vExprInstSub,
          Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte, List.getElem?_cons_zero, VExpr.liftN_zero]
        exact (hMot hmot hRm).2.2 hF_mem (hRelF Δ')
      · simp only [gEval, hMF, List.getD_cons_zero] at hcf hRf
        have hRm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc2 hRm
        have hEv2 : gEval H bud env U v M [cf, mot]
            (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr) =
            gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot := by
          simp only [gEval, hMT, List.getD_cons_zero, List.getD_cons_succ]
          exact gPi_congr H bud env U v fun ct _ => hR_eval mot cf ct
        refine ⟨fun _ => ?_, ?_, fun pre3 Δ''' ct ect hcc3 hct hRt => ?_⟩
        · rw [hEv2]; simp only [List.map_cons, List.map_nil]
          exact hPi2Syn Δ'' mot cf (em.liftN pre2.length 0) ecf hmot hcf hRm2 hRf
        · simp only [gEval, hMT, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
            List.map_nil, vExprInstSub, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte,
            List.getElem?_cons_succ, List.getElem?_cons_zero, VExpr.liftN_zero]
          exact (hMot hmot hRm2).2.2 hT_mem (hRelT Δ'')
        · simp only [gEval, hMT, List.getD_cons_zero, List.getD_cons_succ] at hct hRt
          have hRm3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc3 hRm2
          have hRf3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hF_mem) hcf
            hcc3 hRf
          simp only [List.map_cons, List.map_nil]
          have hL : (em.liftN pre2.length 0).liftN pre3.length 0 =
              em.liftN (pre3.length + pre2.length) 0 := by
            rw [VExpr.liftN_liftN_same, Nat.add_comm]
          exact hR_syn Δ''' mot cf ct _ _ ect hmot hcf hct hRm3 hRf3 hRt
  exact ⟨hEvT, hwTop, hBtop, hTopMem, hGTT, hTopSyn, hSpineT⟩

theorem gBool_hasType_of_rel_aux {A x : H.Val} {l : VLevel} {Δ : List VExpr} {e E : VExpr}
    (hBl : InBound (l.eval v))
    (hA : H.mem A (gSortCar H bud env U v l)) (hx : H.mem x (gEffCar H bud env U v A))
    (hRel : gEffRel H bud env U v A x Δ e) (hE : decKSet H (gSyn H A) Δ E) :
    HasTypeB InBound bud env U v Δ e E := by
  obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, hTyA, _, _, _, hrelA, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hA
  have hIsA := isGType_of_mem_gSortCar H bud env U v hBl hA
  have hcarA : gEffCar H bud env U v A = carA := by
    rw [gEffCar_of_isGType H bud env U v hIsA, hAeq, gCar_gType]
  rw [gEffRel_of_isGType H bud env U v hIsA, hAeq, gRelMap_gType] at hRel
  rw [hAeq, gSyn_gType] at hE
  exact isTmSyn_hasType_all InBound bud env U v hBl hTyA (hrelA x (hcarA ▸ hx)).2 hRel hE

theorem gBool_rel_closed_isDefEqB_aux {A x : H.Val} {l : VLevel}
    {Δ : List VExpr} {e1 e2 E : VExpr}
    (hBl : InBound (l.eval v))
    (hA : H.mem A (gSortCar H bud env U v l)) (hx : H.mem x (gEffCar H bud env U v A))
    (hRel : gEffRel H bud env U v A x Δ e1) (hE : decKSet H (gSyn H A) Δ E)
    (h12 : IsDefEqB InBound bud env U v Δ e1 e2 E) :
    gEffRel H bud env U v A x Δ e2 := by
  obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, _, _, _, _, hrelA, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hA
  have hIsA := isGType_of_mem_gSortCar H bud env U v hBl hA
  have hcarA : gEffCar H bud env U v A = carA := by
    rw [gEffCar_of_isGType H bud env U v hIsA, hAeq, gCar_gType]
  rw [gEffRel_of_isGType H bud env U v hIsA, hAeq, gRelMap_gType] at hRel ⊢
  rw [hAeq, gSyn_gType] at hE
  exact (hrelA x (hcarA ▸ hx)).2.2.2.2.2 Δ e1 e2 hRel ⟨E, hE, h12⟩

private theorem gBoolRec_R_syn_body_aux
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hokB : bud.okConst vNameBool [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (Δ : List VExpr) (mot : H.Val) (em : VExpr)
    (hmot : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)))
    (hRm : gEffRel H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l) mot Δ em) :
    decKSet H (gSyn H (gPi H bud env U v (gBoolType H bud env U v) fun b => gApp H mot b)) Δ
      (.forallE (.const vNameBool []) (.app (em.liftN 1 0) (.bvar 0))) := by
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  obtain ⟨hS0Mem, _, hAppMem, hMot⟩ := gBool_mot_syn_aux H bud env U v hcl hvPos hcB hokB hwl hBs
  rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
  refine ⟨.const vNameBool [], .app (em.liftN 1 0) (.bvar 0), .imax (.succ .zero) l,
    by unfold gBoolType; rw [gSyn_gType]; exact gBoolSyn_self H bud env U v hcB hokB Δ,
    ?_, ?_, ?_⟩
  · unfold gPiBodySyn; rw [decKSet_encKSet]
    intro pre Δ' b eb hcc hb hRb
    have hRm' := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc hRm
    have hSub : ((VExpr.app (em.liftN 1 0) (.bvar 0)).liftN pre.length 1).inst eb 0 =
        .app (em.liftN pre.length 0) eb := by
      have hL : (em.liftN 1 0).liftN pre.length 1 = (em.liftN pre.length 0).liftN 1 0 :=
        VExpr.liftN_liftN_comm em 1 pre.length 0 0 (Nat.zero_le 0)
      simp [VExpr.liftN, VExpr.inst, hL, VExpr.inst_liftN, VExpr.liftN_zero]
    rw [hSub]; exact (hMot hmot hRm').2.2 hb hRb
  · unfold gPiLvl; rw [decLvlSet_encLvlSet]
    refine ⟨.succ .zero, l, ?_, fun b hb => ?_, VLevel.equiv_refl _⟩
    · unfold gBoolType; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · obtain ⟨_, _, _, _, _, _, _, _, hMbeq, _⟩ :=
        mem_gSortCar_isGTypeAt H bud env U v (hAppMem hmot hb)
      dsimp only; rw [hMbeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
  · have hemTy := (hMot hmot hRm).1
    have hemW : HasTypeB InBound bud env U v (.const vNameBool [] :: Δ) (em.liftN 1 0)
        (.forallE (.const vNameBool []) (.sort l)) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.weaken (B := .const vNameBool []) hcl hemTy
    have hAppTy : HasTypeB InBound bud env U v (.const vNameBool [] :: Δ)
        (.app (em.liftN 1 0) (.bvar 0)) (.sort l) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hemW (.bvar .zero)
    exact .base ⟨.imax (.succ .zero) l, ⟨trivial, hwl⟩, VLevel.equiv_refl _,
      .forallEDF H.inBound_one hBl
        (.constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB) hAppTy⟩

/-- Full `const_ok` specification for `Bool.rec.{l}` in ANY `(bud, env)` containing `vBoolDecl`! -/
theorem gBoolRec_const_spec {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hcF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hcT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hcR : env.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩)
    (hdF : env.defeqs boolIotaFalseDfB) (hdT : env.defeqs boolIotaTrueDfB)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    (hMB : M vNameBool [] = gBoolType H bud env U v)
    (hMF : M vNameBoolFalse [] = gBoolFalse H)
    (hMT : M vNameBoolTrue [] = gBoolTrue H)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameBool.mkRec [l.eval v])
    (hokDF : bud.okDefEq boolIotaFalseDfB [l.eval v])
    (hokDT : bud.okDefEq boolIotaTrueDfB [l.eval v]) :
    let tyL := boolRecTyB.instL [l]
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] tyL) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] tyL ∧
    H.mem (gBoolRecVal H bud env U v l)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] tyL Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyL)
      (gBoolRecVal H bud env U v l) Δ (.const vNameBool.mkRec [l])) := by
  intro tyL
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBwR : InBound ((VLevel.imax (.succ .zero) l).eval v) := inBound_imax H H.inBound_one hBl
  have hBim2 : InBound ((VLevel.imax l (.imax (.succ .zero) l)).eval v) := inBound_imax H hBl hBwR
  have hBim1 : InBound ((VLevel.imax l (.imax l (.imax (.succ .zero) l))).eval v) :=
    inBound_imax H hBl hBim2
  have hBT := (gBoolType_mem_gSortCar H bud env U v hcl hcB hokB).2
  have hF_mem : H.mem (gBoolFalse H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inl rfl)
  have hT_mem : H.mem (gBoolTrue H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inr (Or.inl rfl))
  obtain ⟨hS0Mem, _, hAppMem, hMot⟩ := gBool_mot_syn_aux H bud env U v hcl hvPos hcB hokB hwl hBs
  have htyEq : tyL = VExpr.forallE (.forallE (.const vNameBool []) (.sort l))
      (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))))) := by
    simp [tyL, boolRecTyB, VExpr.instL, VLevel.inst]
  let R_expr := VExpr.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))
  let R_val : H.Val → H.Val := fun mot => gPi H bud env U v (gBoolType H bud env U v) fun b =>
    gApp H mot b
  have hR_mem : ∀ mot, H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)) →
      H.mem (R_val mot) (gSortCar H bud env U v (.imax (.succ .zero) l)) := fun mot hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl
      H.inBound_one hBl hBT (fun b hb => hAppMem hmot hb)).2
  have hBoolTy : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBool []) (.sort (.succ .zero)) :=
    fun _ => .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB
  have hFalseTy : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBoolFalse [])
      (.const vNameBool []) :=
    fun _ => .constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
  have hTrueTy : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBoolTrue [])
      (.const vNameBool []) :=
    fun _ => .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
  have hR_syn_body := gBoolRec_R_syn_body_aux H bud env U v hcl hvPos hcB hokB hwl hBs
  have hPi3 := gBool_pi3_spec H bud env U v (M := M) hcl hvPos hcB hcF hcT hokB hokF hokT
    hMB hMF hMT hwl (wR := .imax (.succ .zero) l) ⟨trivial, hwl⟩ hBs hBwR R_expr R_val
    ⟨trivial, ⟨Nat.lt_succ_self 3, Nat.zero_lt_succ 3⟩⟩
    (fun mot cf ct => by simp [R_expr, R_val, gEval, hMB])
    hR_mem
    (fun mot cf ct hmot => ⟨.succ .zero, trivial, H.inBound_one,
      by simpa [gEval, hMB] using hBT, fun b hb => ⟨l, hwl, hBl,
        by simpa [gEval, List.getD_cons_zero, List.getD_cons_succ] using
          hAppMem hmot (by simpa [gEval, hMB] using hb)⟩⟩)
    (fun Δ mot cf ct em ecf ect hmot _ _ hRm _ _ => by
      refine ⟨fun _ => ?_, ?_, fun pre Δ' b eb hcc hb hRb => ?_⟩
      · have hEvR : gEval H bud env U v M [ct, cf, mot] R_expr = R_val mot := by
          simp [R_expr, R_val, gEval, hMB]
        have hSubR : vExprInstSub [ect, ecf, em] 0 R_expr =
            .forallE (.const vNameBool []) (.app (em.liftN 1 0) (.bvar 0)) := by
          simp [R_expr, vExprInstSub]
        rw [hEvR, hSubR]; exact hR_syn_body Δ mot em hmot hRm
      · simp only [gEval, hMB, vExprInstSub]
        unfold gBoolType; rw [gSyn_gType]; exact gBoolSyn_self H bud env U v hcB hokB Δ
      · simp only [gEval, hMB] at hb hRb
        have hRm' := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc hRm
        have hSubA : vExprInstSub (eb :: [ect, ecf, em].map (·.liftN pre.length 0)) 0
            (.app (.bvar 3) (.bvar 0)) = .app (em.liftN pre.length 0) eb := by
          simp [vExprInstSub, VExpr.liftN_zero]
        simp only [gSpineSyn, gEval, List.getD_cons_zero, List.getD_cons_succ, hSubA]
        exact (hMot hmot hRm').2.2 hb hRb)
    (fun Δ => by
      have hmTy : HasTypeB InBound bud env U v
          (.const vNameBool [] :: .app (.bvar 1) (.const vNameBoolTrue []) ::
           .app (.bvar 0) (.const vNameBoolFalse []) ::
           .forallE (.const vNameBool []) (.sort l) :: Δ)
          (.bvar 3) (.forallE (.const vNameBool []) (.sort l)) :=
        .bvar (.succ (.succ (.succ .zero)))
      have hApp : HasTypeB InBound bud env U v
          (.const vNameBool [] :: .app (.bvar 1) (.const vNameBoolTrue []) ::
           .app (.bvar 0) (.const vNameBoolFalse []) ::
           .forallE (.const vNameBool []) (.sort l) :: Δ)
          (.app (.bvar 3) (.bvar 0)) (.sort l) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hmTy (.bvar .zero)
      exact .forallEDF H.inBound_one hBl (hBoolTy _) hApp)
  obtain ⟨hEvT, hwTop, hBtop, hTopMem, hGTT, hTopSyn, hSpineT⟩ := hPi3
  have hPi2Mem : ∀ mot, H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)) →
      H.mem (gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)
        (gSortCar H bud env U v (.imax l (.imax (.succ .zero) l))) := fun mot hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l) (w := .imax (.succ .zero) l)
      hwl ⟨trivial, hwl⟩ hBl hBwR (hAppMem hmot hT_mem) (fun _ _ => hR_mem mot hmot)).2
  have hPi1Mem : ∀ mot, H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)) →
      H.mem (gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
          gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)
        (gSortCar H bud env U v (.imax l (.imax l (.imax (.succ .zero) l)))) := fun mot hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l) (w := .imax l (.imax (.succ .zero) l))
      hwl ⟨hwl, ⟨trivial, hwl⟩⟩ hBl hBim2 (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot)).2
  have hRecMem : H.mem (gBoolRecVal H bud env U v l)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) := by
    rw [htyEq, hEvT]; unfold gBoolRecVal
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax l (.imax (.succ .zero) l)))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, ⟨trivial, hwl⟩⟩⟩ hBim0 hBim1 hS0Mem hPi1Mem fun mot hmot =>
      gLam_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax l (.imax (.succ .zero) l))
        hwl ⟨hwl, ⟨trivial, hwl⟩⟩ hBl hBim2 (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot)
        fun cf hcf =>
        gLam_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax (.succ .zero) l)
          hwl ⟨trivial, hwl⟩ hBl hBwR (hAppMem hmot hT_mem) (fun _ _ => hR_mem mot hmot)
          fun ct hct =>
          gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := l)
            trivial hwl H.inBound_one hBl hBT (fun b hb => hAppMem hmot hb) fun b hb => ?_
    by_cases h1 : b = gBoolFalse H
    · subst h1; simpa only [↓reduceIte] using hcf
    · rw [ite_eq_right h1]
      by_cases h2 : b = gBoolTrue H
      · subst h2; simpa only [↓reduceIte] using hct
      · rw [ite_eq_right h2]
        exact gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H _)
  have hRelF : ∀ Δ, gEffRel H bud env U v (gBoolType H bud env U v) (gBoolFalse H) Δ
      (.const vNameBoolFalse []) := fun Δ =>
    (gEffRel_gBoolFalse_iff H bud env U v hcl hcB hokB).mpr (hFalseTy Δ)
  have hRelT : ∀ Δ, gEffRel H bud env U v (gBoolType H bud env U v) (gBoolTrue H) Δ
      (.const vNameBoolTrue []) := fun Δ =>
    (gEffRel_gBoolTrue_iff H bud env U v hcl hcB hokB).mpr (hTrueTy Δ)
  have hRecTy0 : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBool.mkRec [l]) tyL := fun Δ =>
    .constDF hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl l) .nil)
      (by simpa using hokR)
  have hRecTy1 : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBool.mkRec [l])
      (.forallE (.forallE (.const vNameBool []) (.sort l))
        (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr))) := fun Δ => by
    have h1 := hRecTy0 Δ; rwa [htyEq] at h1
  have hRecMem1 : H.mem (gBoolRecVal H bud env U v l)
      (gEffCar H bud env U v (gPi H bud env U v
        (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l) fun mot =>
          gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
            gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)) := by
    rwa [htyEq, hEvT] at hRecMem
  have hRelRec : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyL)
      (gBoolRecVal H bud env U v l) Δ (.const vNameBool.mkRec [l]) := by
    intro Δ; rw [htyEq, hEvT]
    refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax l (.imax (.succ .zero) l)))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, ⟨trivial, hwl⟩⟩⟩ hBim0 hBim1 hS0Mem hPi1Mem hRecMem1
      ⟨_, by rw [← gSyn_gPi]; exact hTopSyn Δ, hRecTy1 Δ⟩
      fun pre1 Δ1 mot em _ hmot hRm => ?_
    have hApp1 : gApp H (gBoolRecVal H bud env U v l) mot =
        gLam H bud env U v (gApp H mot (gBoolFalse H)) fun cf =>
          gLam H bud env U v (gApp H mot (gBoolTrue H)) fun ct =>
            gLam H bud env U v (gBoolType H bud env U v) fun b =>
              @ite _ (b = gBoolFalse H) (Classical.propDecidable _) cf
                (@ite _ (b = gBoolTrue H) (Classical.propDecidable _) ct
                  (gEffRefl H bud env U v (gApp H mot b)
                    (encKSet H (boolRecNeutSyn H bud env U v l mot cf ct b)))) :=
      gApp_gLam H bud env U v hmot
    rw [hApp1]
    have hemTy := (hMot hmot hRm).1
    have hRecA1 : HasTypeB InBound bud env U v Δ1 (.app (.const vNameBool.mkRec [l]) em)
        (.forallE (.app em (.const vNameBoolFalse []))
          (.forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (em.liftN 3 0) (.bvar 0))))) := by
      have h1 := IsDefEqB.appDF (hRecTy1 Δ1) hemTy
      have hS1 : (VExpr.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)).inst em 0 =
          .forallE (.app em (.const vNameBoolFalse []))
            (.forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
              (.forallE (.const vNameBool []) (.app (em.liftN 3 0) (.bvar 0)))) := by
        simp [R_expr, VExpr.inst, VExpr.liftN_zero]
      rwa [hS1] at h1
    have hSyn1 : decKSet H (gPiSyn H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
        gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot) Δ1
        (.forallE (.app em (.const vNameBoolFalse []))
          (.forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (em.liftN 3 0) (.bvar 0))))) := by
      have hSp1 := (hSpineT Δ1).2.2 [] Δ1 mot em (.refl _) (by simpa [gEval, hMB] using hmot)
        (by simpa [gEval, hMB] using hRm)
      have hEv : gEval H bud env U v M [mot]
          (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
            (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)) =
          gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
            gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot := by
        simp [R_expr, R_val, gEval, hMB, hMF, hMT]
      have hSp1' := hSp1.1 (by
        rw [hEv]; exact isGType_of_mem_gSortCar H bud env U v hBim1 (hPi1Mem mot hmot))
      have hSub : vExprInstSub [em] 0 (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)) =
          .forallE (.app em (.const vNameBoolFalse []))
            (.forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
              (.forallE (.const vNameBool []) (.app (em.liftN 3 0) (.bvar 0)))) := by
        simp [R_expr, vExprInstSub, VExpr.liftN_zero]
      rw [hEv, gSyn_gPi, List.map_nil, hSub] at hSp1'; exact hSp1'
    refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := l)
      (w := .imax l (.imax (.succ .zero) l)) hwl ⟨hwl, ⟨trivial, hwl⟩⟩ hBl hBim2
      (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot)
      (by
        have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
          (w := .imax l (.imax l (.imax (.succ .zero) l)))
          ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, ⟨trivial, hwl⟩⟩⟩ hBim0 hBim1 hS0Mem hPi1Mem hRecMem1 hmot
        rwa [hApp1] at h1)
      ⟨_, hSyn1, by simpa only [VExpr.liftN] using hRecA1⟩
      fun pre2 Δ2 cf ecf hcc2 hcf hRf => ?_
    have hApp2 : gApp H (gApp H (gBoolRecVal H bud env U v l) mot) cf =
        gLam H bud env U v (gApp H mot (gBoolTrue H)) fun ct =>
          gLam H bud env U v (gBoolType H bud env U v) fun b =>
            @ite _ (b = gBoolFalse H) (Classical.propDecidable _) cf
              (@ite _ (b = gBoolTrue H) (Classical.propDecidable _) ct
                (gEffRefl H bud env U v (gApp H mot b)
                  (encKSet H (boolRecNeutSyn H bud env U v l mot cf ct b)))) := by
      rw [hApp1]; exact gApp_gLam H bud env U v hcf
    rw [← hApp1, hApp2]
    have hRm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc2 hRm
    let em2 := em.liftN pre2.length 0
    have hem2Ty := (hMot hmot hRm2).1
    have hecfTy : HasTypeB InBound bud env U v Δ2 ecf (.app em2 (.const vNameBoolFalse [])) :=
      gBool_hasType_of_rel_aux H bud env U v hBl (hAppMem hmot hF_mem) hcf hRf
        ((hMot hmot hRm2).2.2 hF_mem (hRelF Δ2))
    have hRecA2 : HasTypeB InBound bud env U v Δ2
        (.app (.app (.const vNameBool.mkRec [l]) em2) ecf)
        (.forallE (.app em2 (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app (em2.liftN 2 0) (.bvar 0)))) := by
      have h1 := IsDefEqB.appDF (hRecTy1 Δ2) hem2Ty
      have hS1 : (VExpr.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)).inst em2 0 =
          .forallE (.app em2 (.const vNameBoolFalse []))
            (.forallE (.app (em2.liftN 1 0) (.const vNameBoolTrue []))
              (.forallE (.const vNameBool []) (.app (em2.liftN 3 0) (.bvar 0)))) := by
        simp [R_expr, VExpr.inst, VExpr.liftN_zero]
      rw [hS1] at h1
      have h2 := IsDefEqB.appDF h1 hecfTy
      have hS2 : (VExpr.forallE (.app (em2.liftN 1 0) (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app (em2.liftN 3 0) (.bvar 0)))).inst ecf 0 =
          .forallE (.app em2 (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (em2.liftN 2 0) (.bvar 0))) := by
        simp [VExpr.inst, VExpr.inst_liftN,
          VExpr.inst_liftN_ge em2 ecf 2 0 2 (Nat.zero_le _) (Nat.le_refl _)]
      rwa [hS2] at h2
    have hSyn2 : decKSet H (gPiSyn H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot) Δ2
        (.forallE (.app em2 (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app (em2.liftN 2 0) (.bvar 0)))) := by
      have hSp1 := (hSpineT Δ2).2.2 [] Δ2 mot em2 (.refl _) (by simpa [gEval, hMB] using hmot)
        (by simpa [gEval, hMB] using hRm2)
      have hSp2 := hSp1.2.2 [] Δ2 cf ecf (.refl _) (by simpa [gEval, hMF] using hcf)
        (by simpa [gEval, hMF] using hRf)
      have hEv : gEval H bud env U v M [cf, mot]
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr) =
          gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot := by
        simp [R_expr, R_val, gEval, hMB, hMT]
      have hSp2' := hSp2.1 (by
        rw [hEv]; exact isGType_of_mem_gSortCar H bud env U v hBim2 (hPi2Mem mot hmot))
      have hSub : vExprInstSub [ecf, em2] 0
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr) =
          .forallE (.app em2 (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (em2.liftN 2 0) (.bvar 0))) := by
        simp [R_expr, vExprInstSub, VExpr.liftN_zero]
      simp only [List.map_cons, List.map_nil, List.length_nil, VExpr.liftN_zero] at hSp2'
      rw [hEv, gSyn_gPi, hSub] at hSp2'
      exact hSp2'
    refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := l) (w := .imax (.succ .zero) l)
      hwl ⟨trivial, hwl⟩ hBl hBwR (hAppMem hmot hT_mem) (fun _ _ => hR_mem mot hmot)
      (by
        have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := l)
          (w := .imax l (.imax (.succ .zero) l)) hwl ⟨hwl, ⟨trivial, hwl⟩⟩ hBl hBim2
          (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot)
          (gApp_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
            (w := .imax l (.imax l (.imax (.succ .zero) l)))
            ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, ⟨trivial, hwl⟩⟩⟩ hBim0 hBim1 hS0Mem hPi1Mem hRecMem1 hmot)
          hcf
        rwa [hApp2] at h1)
      ⟨_, hSyn2, by simpa only [VExpr.liftN, em2] using hRecA2⟩
      fun pre3 Δ3 ct ect hcc3 hct hRt => ?_
    have hApp3 : gApp H (gApp H (gApp H (gBoolRecVal H bud env U v l) mot) cf) ct =
        gLam H bud env U v (gBoolType H bud env U v) fun b =>
          @ite _ (b = gBoolFalse H) (Classical.propDecidable _) cf
            (@ite _ (b = gBoolTrue H) (Classical.propDecidable _) ct
              (gEffRefl H bud env U v (gApp H mot b)
                (encKSet H (boolRecNeutSyn H bud env U v l mot cf ct b)))) := by
      rw [hApp2]; exact gApp_gLam H bud env U v hct
    rw [← hApp2, hApp3]
    have hRm3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc3 hRm2
    have hRf3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hF_mem) hcf hcc3 hRf
    let em3 := em2.liftN pre3.length 0
    let ecf3 := ecf.liftN pre3.length 0
    have hem3Ty := (hMot hmot hRm3).1
    have hecf3Ty : HasTypeB InBound bud env U v Δ3 ecf3 (.app em3 (.const vNameBoolFalse [])) :=
      gBool_hasType_of_rel_aux H bud env U v hBl (hAppMem hmot hF_mem) hcf hRf3
        ((hMot hmot hRm3).2.2 hF_mem (hRelF Δ3))
    have hectTy : HasTypeB InBound bud env U v Δ3 ect (.app em3 (.const vNameBoolTrue [])) :=
      gBool_hasType_of_rel_aux H bud env U v hBl (hAppMem hmot hT_mem) hct hRt
        ((hMot hmot hRm3).2.2 hT_mem (hRelT Δ3))
    have hRecA3 : HasTypeB InBound bud env U v Δ3
        (.app (.app (.app (.const vNameBool.mkRec [l]) em3) ecf3) ect)
        (.forallE (.const vNameBool []) (.app (em3.liftN 1 0) (.bvar 0))) := by
      have h1 := IsDefEqB.appDF (hRecTy1 Δ3) hem3Ty
      have hS1 : (VExpr.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)).inst em3 0 =
          .forallE (.app em3 (.const vNameBoolFalse []))
            (.forallE (.app (em3.liftN 1 0) (.const vNameBoolTrue []))
              (.forallE (.const vNameBool []) (.app (em3.liftN 3 0) (.bvar 0)))) := by
        simp [R_expr, VExpr.inst, VExpr.liftN_zero]
      rw [hS1] at h1
      have h2 := IsDefEqB.appDF h1 hecf3Ty
      have hS2 : (VExpr.forallE (.app (em3.liftN 1 0) (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app (em3.liftN 3 0) (.bvar 0)))).inst ecf3 0 =
          .forallE (.app em3 (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (em3.liftN 2 0) (.bvar 0))) := by
        simp [VExpr.inst, VExpr.inst_liftN,
          VExpr.inst_liftN_ge em3 ecf3 2 0 2 (Nat.zero_le _) (Nat.le_refl _)]
      rw [hS2] at h2
      have h3 := IsDefEqB.appDF h2 hectTy
      have hS3 : (VExpr.forallE (.const vNameBool []) (.app (em3.liftN 2 0) (.bvar 0))).inst ect 0 =
          .forallE (.const vNameBool []) (.app (em3.liftN 1 0) (.bvar 0)) := by
        simp [VExpr.inst, VExpr.inst_liftN_ge em3 ect 1 0 1 (Nat.zero_le _) (Nat.le_refl _)]
      rwa [hS3] at h3
    refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := l)
      trivial hwl H.inBound_one hBl hBT (fun b hb => hAppMem hmot hb)
      (by
        have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax (.succ .zero) l)
          hwl ⟨trivial, hwl⟩ hBl hBwR (hAppMem hmot hT_mem) (fun _ _ => hR_mem mot hmot)
          (gApp_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax l (.imax (.succ .zero) l))
            hwl ⟨hwl, ⟨trivial, hwl⟩⟩ hBl hBim2 (hAppMem hmot hF_mem)
            (fun _ _ => hPi2Mem mot hmot)
            (gApp_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
              (w := .imax l (.imax l (.imax (.succ .zero) l)))
              ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, ⟨trivial, hwl⟩⟩⟩ hBim0 hBim1 hS0Mem hPi1Mem hRecMem1 hmot)
            hcf) hct
        rwa [hApp3] at h1)
      ⟨_, by rw [← gSyn_gPi]; exact hR_syn_body Δ3 mot em3 hmot hRm3,
        by simpa only [VExpr.liftN, em3, ecf3] using hRecA3⟩
      fun pre4 Δ4 b eb hcc4 hb hRb => ?_
    rw [gApp_gLam H bud env U v hb]
    have hRm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc4 hRm3
    have hRf4 :=
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hF_mem) hcf hcc4 hRf3
    have hRt4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppMem hmot hT_mem) hct hcc4 hRt
    let em4 := em3.liftN pre4.length 0
    let ecf4 := ecf3.liftN pre4.length 0
    let ect4 := ect.liftN pre4.length 0
    have hLiftGoal : VExpr.app (((VExpr.app ((VExpr.app ((VExpr.const vNameBool.mkRec [l]).liftN
        pre1.length 0) em).liftN pre2.length 0) ecf).liftN pre3.length 0).app ect |>.liftN
        pre4.length 0) eb =
        .app (.app (.app (.app (.const vNameBool.mkRec [l]) em4) ecf4) ect4) eb := by
      simp [VExpr.liftN, em4, ecf4, ect4, em3, ecf3, em2]
    rw [hLiftGoal]
    have hem4Ty := (hMot hmot hRm4).1
    have hecf4Ty : HasTypeB InBound bud env U v Δ4 ecf4 (.app em4 (.const vNameBoolFalse [])) :=
      gBool_hasType_of_rel_aux H bud env U v hBl (hAppMem hmot hF_mem) hcf hRf4
        ((hMot hmot hRm4).2.2 hF_mem (hRelF Δ4))
    have hect4Ty : HasTypeB InBound bud env U v Δ4 ect4 (.app em4 (.const vNameBoolTrue [])) :=
      gBool_hasType_of_rel_aux H bud env U v hBl (hAppMem hmot hT_mem) hct hRt4
        ((hMot hmot hRm4).2.2 hT_mem (hRelT Δ4))
    by_cases h1 : b = gBoolFalse H
    · subst h1; rw [ite_eq_left rfl]
      have hebF : IsDefEqB InBound bud env U v Δ4 eb (.const vNameBoolFalse [])
          (.const vNameBool []) :=
        (gEffRel_gBoolFalse_iff H bud env U v hcl hcB hokB).mp hRb
      have hIota := (gBool_iota_apply_isDefEqB H bud env U v hcl hcB hcF hcT hcR hdF hdT
        hokB hokF hokT hwl hBs hokR hokDF hokDT hem4Ty hecf4Ty hect4Ty).1
      have hCong := gBoolRec_app_isDefEqB H bud env U v hcl hvPos hcB hcF hcT hcR hokB hokF hokT
        hwl hwl (VLevel.equiv_refl l) hBs hokR hmot hcf hct hF_mem hRm4 hRm4 hRf4 hRf4 hRt4 hRt4
        (hRelF Δ4) hRb ((hMot hmot hRm4).2.2 hF_mem (hRelF Δ4))
      exact gBool_rel_closed_isDefEqB_aux H bud env U v hBl (hAppMem hmot hF_mem) hcf hRf4
        ((hMot hmot hRm4).2.2 hF_mem (hRelF Δ4)) (.trans (.symm hIota) hCong)
    · rw [ite_eq_right h1]
      by_cases h2 : b = gBoolTrue H
      · subst h2; rw [ite_eq_left rfl]
        have hebT : IsDefEqB InBound bud env U v Δ4 eb (.const vNameBoolTrue [])
            (.const vNameBool []) :=
          (gEffRel_gBoolTrue_iff H bud env U v hcl hcB hokB).mp hRb
        have hIota := (gBool_iota_apply_isDefEqB H bud env U v hcl hcB hcF hcT hcR hdF hdT
          hokB hokF hokT hwl hBs hokR hokDF hokDT hem4Ty hecf4Ty hect4Ty).2
        have hCong := gBoolRec_app_isDefEqB H bud env U v hcl hvPos hcB hcF hcT hcR hokB hokF hokT
          hwl hwl (VLevel.equiv_refl l) hBs hokR hmot hcf hct hT_mem hRm4 hRm4 hRf4 hRf4 hRt4 hRt4
          (hRelT Δ4) hRb ((hMot hmot hRm4).2.2 hT_mem (hRelT Δ4))
        exact gBool_rel_closed_isDefEqB_aux H bud env U v hBl (hAppMem hmot hT_mem) hct hRt4
          ((hMot hmot hRm4).2.2 hT_mem (hRelT Δ4)) (.trans (.symm hIota) hCong)
      · rw [ite_eq_right h2]
        have hMbm := hAppMem hmot hb
        have hIsMb := isGType_of_mem_gSortCar H bud env U v hBl hMbm
        obtain ⟨_, _, _, synMb, _, relMb, reflMb, _, hMbeq, _, _, _, _, _, _, _, hreflMb⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v hMbm
        rw [gEffRel_of_isGType H bud env U v hIsMb, gEffRefl_of_isGType H bud env U v hIsMb,
          hMbeq, gRelMap_gType, gReflMap_gType]
        have hTmN : IsTmSyn InBound bud env U v (decKSet H synMb)
            (decKSet H (encKSet H (boolRecNeutSyn H bud env U v l mot cf ct b))) := by
          have hEq1 : decKSet H (encKSet H (boolRecNeutSyn H bud env U v l mot cf ct b)) =
              boolRecNeutSyn H bud env U v l mot cf ct b := by
            funext Δ' e'; exact propext (decKSet_encKSet H _ Δ' e')
          rw [hEq1]
          have hS : gSyn H (gApp H mot b) = synMb := by rw [hMbeq, gSyn_gType]
          rw [← hS]
          exact boolRecNeutSyn_isTmSyn H bud env U v hcl hvPos hcB hcF hcT hcR hokB hokF hokT
            hwl hBs hokR hmot hcf hct hb
        refine (hreflMb _ (encKSet_mem_powerset H _)).2 hTmN Δ4 _ ((decKSet_encKSet H _ _ _).mpr ?_)
        have hEmEb := (hMot hmot hRm4).2.2 hb hRb
        refine ⟨em4, ecf4, ect4, eb, .app em4 eb, hRm4, hRf4, hRt4, hRb, hEmEb, ?_⟩
        exact gBoolRec_app_isDefEqB H bud env U v hcl hvPos hcB hcF hcT hcR hokB hokF hokT
          hwl hwl (VLevel.equiv_refl l) hBs hokR hmot hcf hct hb hRm4 hRm4 hRf4 hRf4 hRt4 hRt4
          hRb hRb hEmEb
  exact ⟨⟨_, hwTop, hBtop, htyEq ▸ (hEvT ▸ hTopMem)⟩, htyEq ▸ hGTT, hRecMem,
    fun Δ => htyEq ▸ hSpineT Δ, hRelRec⟩

end GBoolRecSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 boolRecTyB
#assert_std3 boolIotaFalseDfB
#assert_std3 boolIotaTrueDfB
#assert_std3 gBoolFalse
#assert_std3 gBoolTrue
#assert_std3 gBoolFalse_ne_empty
#assert_std3 gBoolTrue_ne_empty
#assert_std3 gBoolFalse_ne_gBoolTrue
#assert_std3 gBoolFalse_ne_gData
#assert_std3 gBoolTrue_ne_gData
#assert_std3 gBoolFalse_mem_U1
#assert_std3 gBoolTrue_mem_U1
#assert_std3 gBoolSyn
#assert_std3 gBoolNeutCar
#assert_std3 gBoolCar
#assert_std3 gBoolFalseSyn
#assert_std3 gBoolTrueSyn
#assert_std3 gBoolRel
#assert_std3 gBoolRefl
#assert_std3 gBoolType
#assert_std3 mem_gBoolCar_iff
#assert_std3 gBoolSyn_isTySyn
#assert_std3 gBoolSyn_self
#assert_std3 gBoolType_mem_gSortCar
#assert_std3 gEffCar_gBoolType
#assert_std3 gEffRel_gBoolFalse_iff
#assert_std3 gEffRel_gBoolTrue_iff
#assert_std3 boolRecNeutSyn
#assert_std3 gBoolRecVal
#assert_std3 gBool_mot_syn_aux
#assert_std3 gBoolRecVal_congr
#assert_std3 gEffRel_weaken_ctxConv_aux
#assert_std3 boolRecNeutSyn_isTmSyn
#assert_std3 gBool_pi3_spec
#assert_std3 gBool_hasType_of_rel_aux
#assert_std3 gBool_rel_closed_isDefEqB_aux
#assert_std3 gBoolRec_const_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
