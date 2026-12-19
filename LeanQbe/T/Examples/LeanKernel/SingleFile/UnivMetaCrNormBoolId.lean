/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Complete `envBoolId` Glued Model, Inversion, & Head-CR Discharges
(`SingleFile/UnivMetaCrNormBoolId`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of the Kripke-glued model
and `CtxWfCastB`-guarded CR/normalization discharges for **`envBoolId`** (`Bool`, `Bool.false`,
`Bool.true`, dependent `Bool.rec.{u}` with BOTH iota defeqs, plus universe-polymorphic `myId.{u}`):

1. **`gBool_iota_defeq_spec`**: proves all 10 `defeq_ok` obligations for BOTH `boolIotaFalseDfB`
   and `boolIotaTrueDfB` uniformly in ANY `(bud, env)` containing `vBoolDecl`.
2. **`envBoolId_closed`**, **`gEnvModel_boolId`**, **`defEqsSynInvB_boolId`**, &
   **`defEqsLamInvCastB_boolId`**: work uniformly across BOTH `(budBoolId, boundedHierarchy8)`
   (unconditional `Sort 0..8`) AND `(VBudget.top, SemHierarchy (fun _ => True))` (Regime B)!
3. **`tEnvModel_boolId`** & **unconditional inductive/quotient head-CR discharges**
   (`pi_ind_disj_boolId`, `sort_ind_disj_boolId`, `quot_inj_boolId`, `ind_inj_boolId`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormBoolId leaked arch imports: {arch.toList}"

public section

/-! ## 1. Uniform `defeq_ok` Specification for Both `Bool.rec` Iota Rules -/

section BoolIotaDefEqSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

private theorem gBool_iota_rhs_rel {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hcF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hcT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    (hMB : M vNameBool [] = gBoolType H bud env U v)
    (hMF : M vNameBoolFalse [] = gBoolFalse H)
    (hMT : M vNameBoolTrue [] = gBoolTrue H)
    (isTrue : Bool) {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let df := if isTrue then boolIotaTrueDfB else boolIotaFalseDfB
    ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))
      (gEval H bud env U v M [] (df.rhs.instL [l])) Δ (df.rhs.instL [l]) := by
  intro df Δ
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBim2 : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBim1 : InBound ((VLevel.imax l (.imax l l)).eval v) := inBound_imax H hBl hBim2
  have hF_mem : H.mem (gBoolFalse H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inl rfl)
  have hT_mem : H.mem (gBoolTrue H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inr (Or.inl rfl))
  obtain ⟨hS0Mem, _, hAppMem, hMot⟩ :=
    gBool_mot_syn_aux H bud env U v hcl hvPos hcB hokB hwl hBs
  let cName := if isTrue then vNameBoolTrue else vNameBoolFalse
  let bVal := if isTrue then gBoolTrue H else gBoolFalse H
  let bodyRhs := if isTrue then VExpr.bvar 0 else VExpr.bvar 1
  have hbVal_mem : H.mem bVal (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    cases isTrue with | false => exact hF_mem | true => exact hT_mem
  have hMc : M cName [] = bVal := by cases isTrue <;> simp [cName, bVal, hMF, hMT]
  have hBoolTy : ∀ Γ',
      HasTypeB InBound bud env U v Γ' (.const vNameBool []) (.sort (.succ .zero)) :=
    fun _ => .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB
  have hFalseTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameBoolFalse [])
      (.const vNameBool []) :=
    fun _ => .constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
  have hTrueTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameBoolTrue [])
      (.const vNameBool []) :=
    fun _ => .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
  have hcTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const cName []) (.const vNameBool []) := by
    intro Γ'; cases isTrue with | false => exact hFalseTy Γ' | true => exact hTrueTy Γ'
  have hRelF : ∀ Γ', gEffRel H bud env U v (gBoolType H bud env U v) (gBoolFalse H) Γ'
      (.const vNameBoolFalse []) := fun Γ' =>
    (gEffRel_gBoolFalse_iff H bud env U v hcl hcB hokB).mpr (hFalseTy Γ')
  have hRelT : ∀ Γ', gEffRel H bud env U v (gBoolType H bud env U v) (gBoolTrue H) Γ'
      (.const vNameBoolTrue []) := fun Γ' =>
    (gEffRel_gBoolTrue_iff H bud env U v hcl hcB hokB).mpr (hTrueTy Γ')
  have hRelC : ∀ Γ', gEffRel H bud env U v (gBoolType H bud env U v) bVal Γ' (.const cName []) := by
    intro Γ'; cases isTrue with | false => exact hRelF Γ' | true => exact hRelT Γ'
  have hTyEq : df.type.instL [l] =
      .forallE (.forallE (.const vNameBool []) (.sort l))
        (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
            (.app (.bvar 2) (.const cName [])))) := by
    cases isTrue <;> simp [df, cName, boolIotaFalseDfB, boolIotaTrueDfB, VExpr.instL, VLevel.inst]
  have hRhsEq : df.rhs.instL [l] =
      .lam (.forallE (.const vNameBool []) (.sort l))
        (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
          (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) bodyRhs)) := by
    cases isTrue <;>
      simp [df, bodyRhs, boolIotaFalseDfB, boolIotaTrueDfB, VExpr.instL, VLevel.inst]
  let R_expr := VExpr.app (.bvar 2) (.const cName [])
  let R_val : H.Val → H.Val := fun mot => gApp H mot bVal
  have hPi3 := gBool_pi3_spec H bud env U v (M := M) hcl hvPos hcB hcF hcT hokB hokF hokT
    hMB hMF hMT hwl hwl hBs hBl R_expr R_val ⟨Nat.lt_succ_self 2, trivial⟩
    (fun mot cf ct => by simp [R_expr, R_val, gEval, hMc])
    (fun mot hmot => hAppMem hmot hbVal_mem)
    (fun mot cf ct hmot => ⟨l, hwl, hBl, by
      simpa [R_expr, gEval, hMc] using hAppMem hmot hbVal_mem⟩)
    (fun Γ' mot cf ct em ecf ect hmot _ _ hRm _ _ => by
      simp only [gSpineSyn, R_expr, gEval, hMc, List.getD_cons_zero, List.getD_cons_succ,
        vExprInstSub, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero, VExpr.liftN_zero]
      exact (hMot hmot hRm).2.2 hbVal_mem (hRelC Γ'))
    (fun Γ' => by
      have hm : HasTypeB InBound bud env U v
          (.app (.bvar 1) (.const vNameBoolTrue []) ::
           .app (.bvar 0) (.const vNameBoolFalse []) ::
           .forallE (.const vNameBool []) (.sort l) :: Γ')
          (.bvar 2) (.forallE (.const vNameBool []) (.sort l)) := .bvar (.succ (.succ .zero))
      simpa [HasTypeB, R_expr, VExpr.inst] using IsDefEqB.appDF hm (hcTy _))
  obtain ⟨hEvT, _, _, _, _, hTopSyn, hSpineT⟩ := hPi3
  have hPi2Mem : ∀ mot, H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)) →
      H.mem (gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)
        (gSortCar H bud env U v (.imax l l)) := fun mot hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwl hwl hBl hBl
      (hAppMem hmot hT_mem) (fun _ _ => hAppMem hmot hbVal_mem)).2
  have hPi1Mem : ∀ mot, H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)) →
      H.mem (gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
          gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)
        (gSortCar H bud env U v (.imax l (.imax l l))) := fun mot hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l) (w := .imax l l) hwl ⟨hwl, hwl⟩
      hBl hBim2 (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot)).2
  have hMemRhs1 : H.mem (gEval H bud env U v M [] (df.rhs.instL [l]))
      (gEffCar H bud env U v (gPi H bud env U v
        (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l) fun mot =>
          gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
            gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)) := by
    rw [hRhsEq]
    simp only [gEval, hMB, hMF, hMT, List.getD_cons_zero, List.getD_cons_succ]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax l l)) ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, hwl⟩⟩ hBim0 hBim1 hS0Mem hPi1Mem
      fun mot hmot =>
        gLam_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax l l) hwl ⟨hwl, hwl⟩ hBl hBim2
          (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot) fun cf hcf =>
            gLam_mem_gPi H bud env U v hcl hvPos hwl hwl hBl hBl
              (hAppMem hmot hT_mem) (fun _ _ => hAppMem hmot hbVal_mem) fun ct hct => ?_
    cases isTrue with
    | false => simpa [bodyRhs, bVal, R_val, gEval] using hcf
    | true => simpa [bodyRhs, bVal, R_val, gEval] using hct
  rw [hTyEq, hEvT]
  have hMotTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.forallE (.const vNameBool []) (.sort l))
      (.sort (.imax (.succ .zero) (.succ l))) := fun Γ' =>
    .forallEDF H.inBound_one hBs (hBoolTy Γ') (.sortDF hwl hwl (VLevel.equiv_refl l) hBs)
  have hF1 : ∀ Γ', HasTypeB InBound bud env U v (.forallE (.const vNameBool []) (.sort l) :: Γ')
      (.app (.bvar 0) (.const vNameBoolFalse [])) (.sort l) := fun Γ' => by
    have h1 : HasTypeB InBound bud env U v (.forallE (.const vNameBool []) (.sort l) :: Γ')
        (.bvar 0) (.forallE (.const vNameBool []) (.sort l)) := .bvar .zero
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h1 (hFalseTy _)
  have hT2 : ∀ Γ', HasTypeB InBound bud env U v
      (.app (.bvar 0) (.const vNameBoolFalse []) ::
       .forallE (.const vNameBool []) (.sort l) :: Γ')
      (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort l) := fun Γ' => by
    have h1 : HasTypeB InBound bud env U v
        (.app (.bvar 0) (.const vNameBoolFalse []) ::
         .forallE (.const vNameBool []) (.sort l) :: Γ')
        (.bvar 1) (.forallE (.const vNameBool []) (.sort l)) := .bvar (.succ .zero)
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h1 (hTrueTy _)
  have hBodyTy : ∀ Γ', HasTypeB InBound bud env U v
      (.app (.bvar 1) (.const vNameBoolTrue []) :: .app (.bvar 0) (.const vNameBoolFalse []) ::
       .forallE (.const vNameBool []) (.sort l) :: Γ')
      bodyRhs (.app (.bvar 2) (.const cName [])) := fun Γ' => by
    cases isTrue with
    | false =>
      have h1 : HasTypeB InBound bud env U v
          (.app (.bvar 1) (.const vNameBoolTrue []) ::
           .app (.bvar 0) (.const vNameBoolFalse []) ::
           .forallE (.const vNameBool []) (.sort l) :: Γ') (.bvar 1)
          (((VExpr.app (.bvar 0) (.const vNameBoolFalse [])).liftN 1 0).liftN 1 0) :=
        .bvar (.succ .zero)
      simpa [HasTypeB, bodyRhs, cName, VExpr.liftN] using h1
    | true =>
      have h1 : HasTypeB InBound bud env U v
          (.app (.bvar 1) (.const vNameBoolTrue []) ::
           .app (.bvar 0) (.const vNameBoolFalse []) ::
           .forallE (.const vNameBool []) (.sort l) :: Γ') (.bvar 0)
          ((VExpr.app (.bvar 1) (.const vNameBoolTrue [])).liftN 1 0) := .bvar .zero
      simpa [HasTypeB, bodyRhs, cName, VExpr.liftN] using h1
  have hRhsTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (df.rhs.instL [l])
      (.forallE (.forallE (.const vNameBool []) (.sort l))
        (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr))) := fun Γ' => by
    rw [hRhsEq]
    exact .lamDF hBim0 (hMotTy Γ') (.lamDF hBl (hF1 Γ') (.lamDF hBl (hT2 Γ') (hBodyTy Γ')))
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
    (w := .imax l (.imax l l)) ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, hwl⟩⟩ hBim0 hBim1 hS0Mem hPi1Mem
    hMemRhs1 ⟨_, by rw [← gSyn_gPi]; exact hTopSyn Δ, hRhsTy Δ⟩
    fun pre1 Δ1 mot em _ hmot hRm => ?_
  have hRhsLift1 : (df.rhs.instL [l]).liftN pre1.length 0 = df.rhs.instL [l] := by
    rw [hRhsEq]; cases isTrue <;> simp [bodyRhs, VExpr.liftN]
  rw [hRhsLift1]
  have hApp1 : gApp H (gEval H bud env U v M [] (df.rhs.instL [l])) mot =
      gLam H bud env U v (gApp H mot (gBoolFalse H)) fun cf =>
        gLam H bud env U v (gApp H mot (gBoolTrue H)) fun ct =>
          gEval H bud env U v M [ct, cf, mot] bodyRhs := by
    rw [hRhsEq]; simp only [gEval, hMB, hMF, hMT, List.getD_cons_zero, List.getD_cons_succ]
    exact gApp_gLam H bud env U v hmot
  have hemTy := (hMot hmot hRm).1
  have hBeta1 : IsDefEqB InBound bud env U v Δ1 (.app (df.rhs.instL [l]) em)
      (.lam (.app em (.const vNameBoolFalse []))
        (.lam (.app (em.liftN 1 0) (.const vNameBoolTrue [])) bodyRhs))
      (.forallE (.app em (.const vNameBoolFalse []))
        (.forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
          (.app (em.liftN 2 0) (.const cName [])))) := by
    rw [hRhsEq]
    have hb := IsDefEqB.beta hBim0 (hMotTy Δ1)
      (.lamDF hBl (hF1 Δ1) (.lamDF hBl (hT2 Δ1) (hBodyTy Δ1))) hemTy
    have hL1 : (VExpr.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) bodyRhs)).inst em 0 =
        .lam (.app em (.const vNameBoolFalse []))
          (.lam (.app (em.liftN 1 0) (.const vNameBoolTrue [])) bodyRhs) := by
      cases isTrue <;> simp [bodyRhs, VExpr.inst, VExpr.liftN_zero]
    have hT1 : (VExpr.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const cName [])))).inst em 0 =
        .forallE (.app em (.const vNameBoolFalse []))
          (.forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
            (.app (em.liftN 2 0) (.const cName []))) := by
      simp [VExpr.inst, VExpr.liftN_zero]
    rwa [hL1, hT1] at hb
  have hSyn1 : decKSet H (gPiSyn H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
      gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot) Δ1
      (.forallE (.app em (.const vNameBoolFalse []))
        (.forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
          (.app (em.liftN 2 0) (.const cName [])))) := by
    have hSp1 := (hSpineT Δ1).2.2 [] Δ1 mot em (.refl _) (by simpa [gEval, hMB] using hmot)
      (by simpa [gEval, hMB] using hRm)
    have hEv : gEval H bud env U v M [mot]
        (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)) =
        gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
          gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot := by
      simp [R_expr, R_val, gEval, hMF, hMT, hMc]
    have hSp1' := hSp1.1 (by
      rw [hEv]; exact isGType_of_mem_gSortCar H bud env U v hBim1 (hPi1Mem mot hmot))
    have hSub : vExprInstSub [em] 0 (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr)) =
        .forallE (.app em (.const vNameBoolFalse []))
          (.forallE (.app (em.liftN 1 0) (.const vNameBoolTrue []))
            (.app (em.liftN 2 0) (.const cName []))) := by
      simp [R_expr, vExprInstSub, VExpr.liftN_zero]
    rw [hEv, gSyn_gPi, List.map_nil, hSub] at hSp1'; exact hSp1'
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := l) (w := .imax l l) hwl ⟨hwl, hwl⟩
    hBl hBim2 (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot)
    (gApp_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax l l)) ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, hwl⟩⟩ hBim0 hBim1 hS0Mem hPi1Mem
      hMemRhs1 hmot)
    ⟨_, hSyn1, IsDefEqB.refl_l hBeta1⟩
    fun pre2 Δ2 cf ecf hcc2 hcf hRf => ?_
  have hApp2 : gApp H (gApp H (gEval H bud env U v M [] (df.rhs.instL [l])) mot) cf =
      gLam H bud env U v (gApp H mot (gBoolTrue H)) fun ct =>
        gEval H bud env U v M [ct, cf, mot] bodyRhs := by
    rw [hApp1]; exact gApp_gLam H bud env U v hcf
  have hRm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0Mem hmot hcc2 hRm
  let em2 := em.liftN pre2.length 0
  have hem2Ty := (hMot hmot hRm2).1
  have hecfTy : HasTypeB InBound bud env U v Δ2 ecf (.app em2 (.const vNameBoolFalse [])) :=
    gBool_hasType_of_rel_aux H bud env U v hBl (hAppMem hmot hF_mem) hcf hRf
      ((hMot hmot hRm2).2.2 hF_mem (hRelF Δ2))
  have hEm2F : HasTypeB InBound bud env U v Δ2
      (.app em2 (.const vNameBoolFalse [])) (.sort l) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hem2Ty (hFalseTy Δ2)
  have hBeta1_2 : IsDefEqB InBound bud env U v Δ2 (.app (df.rhs.instL [l]) em2)
      (.lam (.app em2 (.const vNameBoolFalse []))
        (.lam (.app (em2.liftN 1 0) (.const vNameBoolTrue [])) bodyRhs))
      (.forallE (.app em2 (.const vNameBoolFalse []))
        (.forallE (.app (em2.liftN 1 0) (.const vNameBoolTrue []))
          (.app (em2.liftN 2 0) (.const cName [])))) := by
    have h1 := isDefEqB_ctxConvB hcl hcc2 (IsDefEqB.weakenN (Δ := pre2) hcl hBeta1)
    have hRL : (df.rhs.instL [l]).liftN pre2.length 0 = df.rhs.instL [l] := by
      rw [hRhsEq]; cases isTrue <;> simp [bodyRhs, VExpr.liftN]
    have hL1 : (em.liftN 1 0).liftN pre2.length 1 = em2.liftN 1 0 :=
      VExpr.liftN_liftN_comm em 1 pre2.length 0 0 (Nat.zero_le 0)
    have hL2 : (em.liftN 2 0).liftN pre2.length 2 = em2.liftN 2 0 :=
      VExpr.liftN_liftN_comm em 2 pre2.length 0 0 (Nat.zero_le 0)
    have hB0 : bodyRhs.liftN pre2.length 2 = bodyRhs := by
      cases isTrue <;> simp [bodyRhs, VExpr.liftN]
    simpa only [VExpr.liftN, hRL, hL1, hL2, hB0, em2] using h1
  have hBeta2 : IsDefEqB InBound bud env U v Δ2
      (.app (.app (df.rhs.instL [l]) em2) ecf)
      (.lam (.app em2 (.const vNameBoolTrue [])) (bodyRhs.inst ecf 1))
      (.forallE (.app em2 (.const vNameBoolTrue []))
        (.app (em2.liftN 1 0) (.const cName []))) := by
    have hS1 := IsDefEqB.appDF hBeta1_2 hecfTy
    have hSub1 : (VExpr.forallE (.app (em2.liftN 1 0) (.const vNameBoolTrue []))
        (.app (em2.liftN 2 0) (.const cName []))).inst ecf 0 =
        .forallE (.app em2 (.const vNameBoolTrue []))
          (.app (em2.liftN 1 0) (.const cName [])) := by
      simp [VExpr.inst, VExpr.inst_liftN,
        VExpr.inst_liftN_ge em2 ecf 1 0 1 (Nat.zero_le _) (Nat.le_refl _)]
    rw [hSub1] at hS1
    have hLam0 : HasTypeB InBound bud env U v
        (.app (.bvar 0) (.const vNameBoolFalse []) ::
         .forallE (.const vNameBool []) (.sort l) :: Δ2)
        (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) bodyRhs)
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const cName []))) := .lamDF hBl (hT2 Δ2) (hBodyTy Δ2)
    have hLamSub := IsDefEqB.subst hcl (.succ (.zero hem2Ty)) hLam0
    have hCtx2 : (VExpr.app (.bvar 0) (.const vNameBoolFalse [])).inst em2 0 =
        .app em2 (.const vNameBoolFalse []) := by simp [VExpr.inst, VExpr.liftN_zero]
    have hL_s : (VExpr.lam (.app (.bvar 1) (.const vNameBoolTrue [])) bodyRhs).inst em2 1 =
        .lam (.app (em2.liftN 1 0) (.const vNameBoolTrue [])) bodyRhs := by
      cases isTrue <;> simp [bodyRhs, VExpr.inst]
    have hT_s : (VExpr.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
        (.app (.bvar 2) (.const cName []))).inst em2 1 =
        .forallE (.app (em2.liftN 1 0) (.const vNameBoolTrue []))
          (.app (em2.liftN 2 0) (.const cName [])) := by simp [VExpr.inst]
    rw [hCtx2, hL_s, hT_s] at hLamSub
    have hb2 := IsDefEqB.beta hBl hEm2F hLamSub hecfTy
    have hL2 : (VExpr.lam (.app (em2.liftN 1 0) (.const vNameBoolTrue [])) bodyRhs).inst ecf 0 =
        .lam (.app em2 (.const vNameBoolTrue [])) (bodyRhs.inst ecf 1) := by
      simp [VExpr.inst, VExpr.inst_liftN]
    rw [hL2, hSub1] at hb2
    exact .trans hS1 hb2
  have hSyn2 : decKSet H (gPiSyn H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot) Δ2
      (.forallE (.app em2 (.const vNameBoolTrue []))
        (.app (em2.liftN 1 0) (.const cName []))) := by
    have hSp1 := (hSpineT Δ2).2.2 [] Δ2 mot em2 (.refl _) (by simpa [gEval, hMB] using hmot)
      (by simpa [gEval, hMB] using hRm2)
    have hSp2 := hSp1.2.2 [] Δ2 cf ecf (.refl _) (by simpa [gEval, hMF] using hcf)
      (by simpa [gEval, hMF] using hRf)
    have hEv : gEval H bud env U v M [cf, mot]
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr) =
        gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot := by
      simp [R_expr, R_val, gEval, hMT, hMc]
    have hSp2' := hSp2.1 (by
      rw [hEv]; exact isGType_of_mem_gSortCar H bud env U v hBim2 (hPi2Mem mot hmot))
    have hSub : vExprInstSub [ecf, em2] 0
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue [])) R_expr) =
        .forallE (.app em2 (.const vNameBoolTrue []))
          (.app (em2.liftN 1 0) (.const cName [])) := by
      simp [R_expr, vExprInstSub, VExpr.liftN_zero]
    simp only [List.map_cons, List.map_nil, List.length_nil, VExpr.liftN_zero] at hSp2'
    rw [hEv, gSyn_gPi, hSub] at hSp2'; exact hSp2'
  have hLift2 : (VExpr.app (df.rhs.instL [l]) em).liftN pre2.length 0 =
      .app (df.rhs.instL [l]) em2 := by
    have hRL : (df.rhs.instL [l]).liftN pre2.length 0 = df.rhs.instL [l] := by
      rw [hRhsEq]; cases isTrue <;> simp [bodyRhs, VExpr.liftN]
    simp only [VExpr.liftN, hRL, em2]
  rw [hLift2]
  refine gEffRel_gPi_intro H bud env U v hcl hvPos hwl hwl hBl hBl
    (hAppMem hmot hT_mem) (fun _ _ => hAppMem hmot hbVal_mem)
    (gApp_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax l l) hwl ⟨hwl, hwl⟩ hBl hBim2
      (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot)
      (gApp_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
        (w := .imax l (.imax l l)) ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, hwl⟩⟩ hBim0 hBim1 hS0Mem hPi1Mem
        hMemRhs1 hmot) hcf)
    ⟨_, hSyn2, IsDefEqB.refl_l hBeta2⟩
    fun pre3 Δ3 ct ect hcc3 hct hRt => ?_
  rw [hApp2, gApp_gLam H bud env U v hct]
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
  have hEm3T : HasTypeB InBound bud env U v Δ3
      (.app em3 (.const vNameBoolTrue [])) (.sort l) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hem3Ty (hTrueTy Δ3)
  have hBeta2_3 : IsDefEqB InBound bud env U v Δ3
      (.app (.app (df.rhs.instL [l]) em3) ecf3)
      (.lam (.app em3 (.const vNameBoolTrue [])) (bodyRhs.inst ecf3 1))
      (.forallE (.app em3 (.const vNameBoolTrue []))
        (.app (em3.liftN 1 0) (.const cName []))) := by
    have h1 := isDefEqB_ctxConvB hcl hcc3 (IsDefEqB.weakenN (Δ := pre3) hcl hBeta2)
    have hRL : (df.rhs.instL [l]).liftN pre3.length 0 = df.rhs.instL [l] := by
      rw [hRhsEq]; cases isTrue <;> simp [bodyRhs, VExpr.liftN]
    have hL1 : (em2.liftN 1 0).liftN pre3.length 1 = em3.liftN 1 0 :=
      VExpr.liftN_liftN_comm em2 1 pre3.length 0 0 (Nat.zero_le 0)
    have hBL : (bodyRhs.inst ecf 1).liftN pre3.length 1 = bodyRhs.inst ecf3 1 := by
      cases isTrue with
      | false =>
        have hL : (ecf.liftN 1 0).liftN pre3.length 1 = ecf3.liftN 1 0 :=
          VExpr.liftN_liftN_comm ecf 1 pre3.length 0 0 (Nat.zero_le 0)
        simp [bodyRhs, VExpr.inst, hL]
      | true => simp [bodyRhs, VExpr.inst, VExpr.liftN]
    simpa only [VExpr.liftN, hRL, hL1, hBL, em3, ecf3] using h1
  have hLift3 : (VExpr.app (.app (df.rhs.instL [l]) em2) ecf).liftN pre3.length 0 =
      .app (.app (df.rhs.instL [l]) em3) ecf3 := by
    have hRL : (df.rhs.instL [l]).liftN pre3.length 0 = df.rhs.instL [l] := by
      rw [hRhsEq]; cases isTrue <;> simp [bodyRhs, VExpr.liftN]
    simp only [VExpr.liftN, hRL, em3, ecf3]
  rw [hLift3]
  have hS3 := IsDefEqB.appDF hBeta2_3 hectTy
  have hSub3 : (VExpr.app (em3.liftN 1 0) (.const cName [])).inst ect 0 =
      .app em3 (.const cName []) := by simp [VExpr.inst, VExpr.inst_liftN]
  rw [hSub3] at hS3
  have hB_s0 := IsDefEqB.subst hcl (.succ (.succ (.zero hem3Ty))) (hBodyTy Δ3)
  have hC2 : (VExpr.app (.bvar 0) (.const vNameBoolFalse [])).inst em3 0 =
      .app em3 (.const vNameBoolFalse []) := by simp [VExpr.inst, VExpr.liftN_zero]
  have hC3 : (VExpr.app (.bvar 1) (.const vNameBoolTrue [])).inst em3 1 =
      .app (em3.liftN 1 0) (.const vNameBoolTrue []) := by simp [VExpr.inst]
  have hB_eq1 : bodyRhs.inst em3 2 = bodyRhs := by cases isTrue <;> simp [bodyRhs, VExpr.inst]
  rw [hC2, hC3, hB_eq1] at hB_s0
  have hB_s1 := IsDefEqB.subst hcl (.succ (.zero hecf3Ty)) hB_s0
  have hC3b : (VExpr.app (em3.liftN 1 0) (.const vNameBoolTrue [])).inst ecf3 0 =
      .app em3 (.const vNameBoolTrue []) := by simp [VExpr.inst, VExpr.inst_liftN]
  have hT3' : ((VExpr.app (.bvar 2) (.const cName [])).inst em3 2).inst ecf3 1 =
      .app (em3.liftN 1 0) (.const cName []) := by
    simp [VExpr.inst, VExpr.inst_liftN_ge em3 ecf3 1 0 1 (Nat.zero_le _) (Nat.le_refl _)]
  rw [hC3b, hT3'] at hB_s1
  have hb3 := IsDefEqB.beta hBl hEm3T hB_s1 hectTy
  rw [hSub3] at hb3
  have hFull := IsDefEqB.trans hS3 hb3
  have hResSyn := (hMot hmot hRm3).2.2 hbVal_mem (hRelC Δ3)
  cases isTrue with
  | false =>
    have hRes : (bodyRhs.inst ecf3 1).inst ect 0 = ecf3 := by
      simp [bodyRhs, VExpr.inst, VExpr.inst_liftN]
    rw [hRes] at hFull
    have hEvB : gEval H bud env U v M [ct, cf, mot] bodyRhs = cf := rfl
    have hRv : R_val mot = gApp H mot (gBoolFalse H) := rfl
    rw [hEvB, hRv]
    exact gBool_rel_closed_isDefEqB_aux H bud env U v hBl (hAppMem hmot hF_mem) hcf hRf3
      hResSyn (.symm hFull)
  | true =>
    have hRes : (bodyRhs.inst ecf3 1).inst ect 0 = ect := by
      simp [bodyRhs, VExpr.inst, VExpr.liftN_zero]
    rw [hRes] at hFull
    have hEvB : gEval H bud env U v M [ct, cf, mot] bodyRhs = ct := rfl
    have hRv : R_val mot = gApp H mot (gBoolTrue H) := rfl
    rw [hEvB, hRv]
    exact gBool_rel_closed_isDefEqB_aux H bud env U v hBl (hAppMem hmot hT_mem) hct hRt
      hResSyn (.symm hFull)

/-- Uniform `defeq_ok` verification for BOTH `boolIotaFalseDfB` (`isTrue = false`) and
`boolIotaTrueDfB` (`isTrue = true`)! -/
theorem gBool_iota_defeq_spec {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hcF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hcT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    (hMB : M vNameBool [] = gBoolType H bud env U v)
    (hMF : M vNameBoolFalse [] = gBoolFalse H)
    (hMT : M vNameBoolTrue [] = gBoolTrue H)
    (hMR : ∀ l, M vNameBool.mkRec [l] = gBoolRecVal H bud env U v l)
    (isTrue : Bool) {df : VDefEq}
    (hdf : df = if isTrue then boolIotaTrueDfB else boolIotaFalseDfB)
    (hd : env.defeqs df)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokD : bud.okDefEq df [l.eval v]) :
    gEval H bud env U v M [] (df.lhs.instL [l]) = gEval H bud env U v M [] (df.rhs.instL [l]) ∧
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] (df.type.instL [l])) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] (df.type.instL [l]) ∧
    H.mem (gEval H bud env U v M [] (df.lhs.instL [l]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))) ∧
    (∀ l', l'.WF U → InBound (l'.eval v) →
      H.mem (gEval H bud env U v M [] (df.lhs.instL [l])) (gSortCar H bud env U v l') →
      GTypeSem H bud env U v M [] (df.lhs.instL [l]) ∧
      GTypeSem H bud env U v M [] (df.rhs.instL [l])) ∧
    (∀ A B, df.lhs.instL [l] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (df.lhs.instL [l]) Δ []) ∧
    (∀ A B, df.rhs.instL [l] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (df.rhs.instL [l]) Δ []) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (df.type.instL [l]) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))
      (gEval H bud env U v M [] (df.lhs.instL [l])) Δ (df.lhs.instL [l])) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))
      (gEval H bud env U v M [] (df.rhs.instL [l])) Δ (df.rhs.instL [l])) := by
  subst hdf
  let df := if isTrue then boolIotaTrueDfB else boolIotaFalseDfB
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBim2 : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBim1 : InBound ((VLevel.imax l (.imax l l)).eval v) := inBound_imax H hBl hBim2
  have hBT := (gBoolType_mem_gSortCar H bud env U v hcl hcB hokB).2
  have hF_mem : H.mem (gBoolFalse H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inl rfl)
  have hT_mem : H.mem (gBoolTrue H) (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    rw [gEffCar_gBoolType H bud env U v hcl hcB hokB]
    exact (mem_gBoolCar_iff H bud env U v).mpr (Or.inr (Or.inl rfl))
  obtain ⟨hS0Mem, _, hAppMem, hMot⟩ := gBool_mot_syn_aux H bud env U v hcl hvPos hcB hokB hwl hBs
  let cName := if isTrue then vNameBoolTrue else vNameBoolFalse
  let bVal := if isTrue then gBoolTrue H else gBoolFalse H
  let bodyRhs := if isTrue then VExpr.bvar 0 else VExpr.bvar 1
  have hbVal_mem : H.mem bVal (gEffCar H bud env U v (gBoolType H bud env U v)) := by
    cases isTrue with
    | false => exact hF_mem
    | true => exact hT_mem
  have hMc : M cName [] = bVal := by cases isTrue <;> simp [cName, bVal, hMF, hMT]
  have hBoolTy : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBool []) (.sort (.succ .zero)) :=
    fun _ => .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB
  have hFalseTy : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBoolFalse [])
      (.const vNameBool []) :=
    fun _ => .constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
  have hTrueTy : ∀ Δ, HasTypeB InBound bud env U v Δ (.const vNameBoolTrue [])
      (.const vNameBool []) :=
    fun _ => .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
  have hcTy : ∀ Δ, HasTypeB InBound bud env U v Δ (.const cName []) (.const vNameBool []) := by
    intro Δ; cases isTrue with
    | false => exact hFalseTy Δ
    | true => exact hTrueTy Δ
  have hRelF : ∀ Δ, gEffRel H bud env U v (gBoolType H bud env U v) (gBoolFalse H) Δ
      (.const vNameBoolFalse []) := fun Δ =>
    (gEffRel_gBoolFalse_iff H bud env U v hcl hcB hokB).mpr (hFalseTy Δ)
  have hRelT : ∀ Δ, gEffRel H bud env U v (gBoolType H bud env U v) (gBoolTrue H) Δ
      (.const vNameBoolTrue []) := fun Δ =>
    (gEffRel_gBoolTrue_iff H bud env U v hcl hcB hokB).mpr (hTrueTy Δ)
  have hRelC : ∀ Δ, gEffRel H bud env U v (gBoolType H bud env U v) bVal Δ (.const cName []) := by
    intro Δ; cases isTrue with
    | false => exact hRelF Δ
    | true => exact hRelT Δ
  have hTyEq : (if isTrue then boolIotaTrueDfB else boolIotaFalseDfB).type.instL [l] =
      .forallE (.forallE (.const vNameBool []) (.sort l))
        (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
            (.app (.bvar 2) (.const cName [])))) := by
    cases isTrue <;> simp [cName, boolIotaFalseDfB, boolIotaTrueDfB, VExpr.instL, VLevel.inst]
  have hLhsEq : (if isTrue then boolIotaTrueDfB else boolIotaFalseDfB).lhs.instL [l] =
      .lam (.forallE (.const vNameBool []) (.sort l))
        (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
          (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
            (.app (.app (.app (.app (.const vNameBool.mkRec [l]) (.bvar 2)) (.bvar 1)) (.bvar 0))
              (.const cName [])))) := by
    cases isTrue <;> simp [cName, boolIotaFalseDfB, boolIotaTrueDfB, VExpr.instL, VLevel.inst]
  have hRhsEq : (if isTrue then boolIotaTrueDfB else boolIotaFalseDfB).rhs.instL [l] =
      .lam (.forallE (.const vNameBool []) (.sort l))
        (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
          (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) bodyRhs)) := by
    cases isTrue <;>
      simp [bodyRhs, boolIotaFalseDfB, boolIotaTrueDfB, VExpr.instL, VLevel.inst]
  let R_expr := VExpr.app (.bvar 2) (.const cName [])
  let R_val : H.Val → H.Val := fun mot => gApp H mot bVal
  have hPi3 := gBool_pi3_spec H bud env U v (M := M) hcl hvPos hcB hcF hcT hokB hokF hokT
    hMB hMF hMT hwl hwl hBs hBl R_expr R_val ⟨Nat.lt_succ_self 2, trivial⟩
    (fun mot cf ct => by simp [R_expr, R_val, gEval, hMc])
    (fun mot hmot => hAppMem hmot hbVal_mem)
    (fun mot cf ct hmot => ⟨l, hwl, hBl, by
      simpa [R_expr, gEval, hMc] using hAppMem hmot hbVal_mem⟩)
    (fun Δ mot cf ct em ecf ect hmot _ _ hRm _ _ => by
      simp only [gSpineSyn, R_expr, gEval, hMc, List.getD_cons_zero, List.getD_cons_succ,
        vExprInstSub, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero, VExpr.liftN_zero]
      exact (hMot hmot hRm).2.2 hbVal_mem (hRelC Δ))
    (fun Δ => by
      have hm : HasTypeB InBound bud env U v
          (.app (.bvar 1) (.const vNameBoolTrue []) ::
           .app (.bvar 0) (.const vNameBoolFalse []) ::
           .forallE (.const vNameBool []) (.sort l) :: Δ)
          (.bvar 2) (.forallE (.const vNameBool []) (.sort l)) := .bvar (.succ (.succ .zero))
      simpa [HasTypeB, R_expr, VExpr.inst] using IsDefEqB.appDF hm (hcTy _))
  obtain ⟨hEvT, hwTop, hBtop, hTopMem, hGTT, hTopSyn, hSpineT⟩ := hPi3
  have hPi2Mem : ∀ mot, H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)) →
      H.mem (gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)
        (gSortCar H bud env U v (.imax l l)) := fun mot hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwl hwl hBl hBl
      (hAppMem hmot hT_mem) (fun _ _ => hAppMem hmot hbVal_mem)).2
  have hPi1Mem : ∀ mot, H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gBoolType H bud env U v) fun _ => gSort H bud env U v l)) →
      H.mem (gPi H bud env U v (gApp H mot (gBoolFalse H)) fun _ =>
          gPi H bud env U v (gApp H mot (gBoolTrue H)) fun _ => R_val mot)
        (gSortCar H bud env U v (.imax l (.imax l l))) := fun mot hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l) (w := .imax l l) hwl ⟨hwl, hwl⟩
      hBl hBim2 (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot)).2
  have hEvEq : gEval H bud env U v M [] (df.lhs.instL [l]) =
      gEval H bud env U v M [] (df.rhs.instL [l]) := by
    rw [hLhsEq, hRhsEq]
    simp only [gEval, hMB, hMF, hMT, hMc, hMR, List.getD_cons_zero, List.getD_cons_succ]
    refine gLam_congr H bud env U v fun mot hmot =>
      gLam_congr H bud env U v fun cf hcf =>
        gLam_congr H bud env U v fun ct hct => ?_
    unfold gBoolRecVal
    rw [gApp_gLam H bud env U v hmot, gApp_gLam H bud env U v hcf,
      gApp_gLam H bud env U v hct, gApp_gLam H bud env U v hbVal_mem]
    cases isTrue with
    | false => simp [bVal, bodyRhs, gEval]
    | true => simp [bVal, bodyRhs, gEval, (gBoolFalse_ne_gBoolTrue H).symm]
  have hMemRhs : H.mem (gEval H bud env U v M [] (df.rhs.instL [l]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))) := by
    rw [hRhsEq, hTyEq, hEvT]
    simp only [gEval, hMB, hMF, hMT, List.getD_cons_zero, List.getD_cons_succ]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax l l)) ⟨trivial, hwl⟩ ⟨hwl, ⟨hwl, hwl⟩⟩ hBim0 hBim1 hS0Mem hPi1Mem
      fun mot hmot =>
        gLam_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax l l) hwl ⟨hwl, hwl⟩ hBl hBim2
          (hAppMem hmot hF_mem) (fun _ _ => hPi2Mem mot hmot) fun cf hcf =>
            gLam_mem_gPi H bud env U v hcl hvPos hwl hwl hBl hBl
              (hAppMem hmot hT_mem) (fun _ _ => hAppMem hmot hbVal_mem) fun ct hct => ?_
    cases isTrue with
    | false => simpa [bodyRhs, bVal, R_val, gEval] using hcf
    | true => simpa [bodyRhs, bVal, R_val, gEval] using hct
  have hNotSort : ∀ l', l'.WF U → InBound (l'.eval v) →
      H.mem (gEval H bud env U v M [] (df.lhs.instL [l])) (gSortCar H bud env U v l') → False := by
    intro l' _ _ hmem
    have hGT := mem_gSortCar_isGTypeAt H bud env U v hmem
    obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ := hGT
    have hmp : H.mem (gEval H bud env U v M [] (df.lhs.instL [l]))
        (gEffCar H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))) :=
      hEvEq.symm ▸ hMemRhs
    rw [hTyEq, hEvT] at hmp
    rw [gEffCar_of_isGType H bud env U v
      (isGType_of_mem_gSortCar H bud env U v hBtop hTopMem)] at hmp
    rw [gPi] at hmp; dsimp only at hmp
    split at hmp
    · rw [gCar_gType, H.mem_singleton, hEqG] at hmp
      exact gType_ne_empty H _ _ _ _ _ _ _ _ hmp
    · rw [gCar_gType, hEqG] at hmp
      exact pair_empty_not_mem_rawPi H _ _ _ hmp
  have hRelRhs : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))
      (gEval H bud env U v M [] (df.rhs.instL [l])) Δ (df.rhs.instL [l]) :=
    gBool_iota_rhs_rel H bud env U v hcl hvPos hcB hcF hcT hokB hokF hokT hMB hMF hMT
      isTrue hwl hBs
  have hRelLhs : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL [l]))
      (gEval H bud env U v M [] (df.lhs.instL [l])) Δ (df.lhs.instL [l]) := by
    intro Δ; rw [hEvEq]
    have hEx : IsDefEqB InBound bud env U v Δ (df.lhs.instL [l]) (df.rhs.instL [l])
        (df.type.instL [l]) :=
      .extra (ls := [l]) hd (by cases isTrue <;> rfl)
        (fun l' hl' => by simp at hl'; exact hl' ▸ hwl) (by simpa using hokD)
    exact gBool_rel_closed_isDefEqB_aux H bud env U v hBtop (hTyEq ▸ (hEvT ▸ hTopMem)) hMemRhs
      (hRelRhs Δ) (by rw [hTyEq, hEvT]; exact hTopSyn Δ) (.symm hEx)
  exact ⟨hEvEq, ⟨_, hwTop, hBtop, hTyEq ▸ (hEvT ▸ hTopMem)⟩, hTyEq ▸ hGTT,
    hEvEq.symm ▸ hMemRhs,
    (fun l' hwl' hBl' hm => False.elim (hNotSort l' hwl' hBl' hm)),
    (fun _ _ hc => by rw [hLhsEq] at hc; cases hc),
    (fun _ _ hc => by rw [hRhsEq] at hc; cases hc),
    (fun Δ => hTyEq ▸ hSpineT Δ), hRelLhs, hRelRhs⟩

end BoolIotaDefEqSec

/-! ## 2. `envBoolId` Glued Model, Syntactic Inversion, & Head-CR Discharges -/

private theorem ne_myId_boolRec : vNameMyId ≠ vNameBool.mkRec :=
  VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
private theorem ne_myId_boolTrue : vNameMyId ≠ vNameBoolTrue :=
  VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
private theorem ne_myId_boolFalse : vNameMyId ≠ vNameBoolFalse :=
  VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
private theorem ne_myId_bool : vNameMyId ≠ vNameBool := fun h => by
  injection h with _ h'; exact (by decide : "myId" ≠ "Bool") (String.toUTF8_toList_inj h')
private theorem ne_boolRec_boolTrue : vNameBool.mkRec ≠ vNameBoolTrue :=
  (VName.mkStr2_ne_of_snd_ne (by decide)).symm
private theorem ne_boolRec_boolFalse : vNameBool.mkRec ≠ vNameBoolFalse :=
  (VName.mkStr2_ne_of_snd_ne (by decide)).symm
private theorem ne_boolRec_bool : vNameBool.mkRec ≠ vNameBool :=
  (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
private theorem ne_boolTrue_boolFalse : vNameBoolTrue ≠ vNameBoolFalse :=
  (VName.mkStr2_ne_of_snd_ne (by decide)).symm
private theorem ne_boolTrue_bool : vNameBoolTrue ≠ vNameBool :=
  (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true").symm
private theorem ne_boolFalse_bool : vNameBoolFalse ≠ vNameBool :=
  (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false").symm

private theorem envBoolId_defeqs_iff (df : VDefEq) :
    envBoolId.defeqs df ↔ df = boolIotaFalseDfB ∨ df = boolIotaTrueDfB ∨ df = vMyIdDf := by
  have hAllEq : vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
  change ((False ∨ df ∈ vBoolDecl.allDefEqs) ∨ df = vMyIdDf) ↔ _
  rw [hAllEq]; simp [or_assoc]

private theorem envBoolId_const_eq (c : VName) :
    envBoolId.constants c =
      if c = vNameMyId then some ⟨1, vMyIdTy⟩
      else if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else none := rfl

private theorem envBoolId_const_bool :
    envBoolId.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
  rw [envBoolId_const_eq]
  simp [ne_myId_bool.symm, ne_boolRec_bool.symm, ne_boolTrue_bool.symm, ne_boolFalse_bool.symm]

theorem envBoolId_closed : envBoolId.Closed := by
  refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
  · rw [envBoolId_const_eq] at hc
    split at hc
    · injection hc with h; subst h
      exact ⟨by simp [vMyIdTy, VExpr.LevelWF, VLevel.WF], by simp [vMyIdTy, VExpr.ClosedN]⟩
    · split at hc
      · injection hc with h; subst h
        exact ⟨by simp [boolRecTyB, VExpr.LevelWF, VLevel.WF], by simp [boolRecTyB, VExpr.ClosedN]⟩
      · split at hc
        · injection hc with h; subst h; exact ⟨by simp [VExpr.LevelWF], trivial⟩
        · split at hc
          · injection hc with h; subst h; exact ⟨by simp [VExpr.LevelWF], trivial⟩
          · split at hc
            · injection hc with h; subst h; exact ⟨by simp [VExpr.LevelWF, VLevel.WF], trivial⟩
            · cases hc
  · rcases (envBoolId_defeqs_iff df).mp hd with rfl | rfl | rfl
    · exact ⟨⟨by simp [boolIotaFalseDfB, VExpr.LevelWF, VLevel.WF],
              by simp [boolIotaFalseDfB, VExpr.ClosedN]⟩,
             ⟨by simp [boolIotaFalseDfB, VExpr.LevelWF, VLevel.WF],
              by simp [boolIotaFalseDfB, VExpr.ClosedN]⟩,
             ⟨by simp [boolIotaFalseDfB, VExpr.LevelWF, VLevel.WF],
              by simp [boolIotaFalseDfB, VExpr.ClosedN]⟩⟩
    · exact ⟨⟨by simp [boolIotaTrueDfB, VExpr.LevelWF, VLevel.WF],
              by simp [boolIotaTrueDfB, VExpr.ClosedN]⟩,
             ⟨by simp [boolIotaTrueDfB, VExpr.LevelWF, VLevel.WF],
              by simp [boolIotaTrueDfB, VExpr.ClosedN]⟩,
             ⟨by simp [boolIotaTrueDfB, VExpr.LevelWF, VLevel.WF],
              by simp [boolIotaTrueDfB, VExpr.ClosedN]⟩⟩
    · exact ⟨⟨by simp [vMyIdDf, VExpr.LevelWF, VLevel.WF], by simp [vMyIdDf, VExpr.ClosedN]⟩,
             ⟨by simp [vMyIdDf, vMyIdVal, VExpr.LevelWF, VLevel.WF],
              by simp [vMyIdDf, vMyIdVal, VExpr.ClosedN]⟩,
             ⟨by simp [vMyIdDf, vMyIdTy, VExpr.LevelWF, VLevel.WF],
              by simp [vMyIdDf, vMyIdTy, VExpr.ClosedN]⟩⟩

/-- Canonical glued valuation for `envBoolId`. -/
@[expose] noncomputable def gBoolIdM {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (U : Nat) (v : Nat → Nat) : VName → List VLevel → H.Val :=
  fun c ls =>
    if c = vNameMyId then gMyIdVal H bud envBoolId U v (ls.getD 0 .zero)
    else if c = vNameBool.mkRec then gBoolRecVal H bud envBoolId U v (ls.getD 0 .zero)
    else if c = vNameBoolTrue then gBoolTrue H
    else if c = vNameBoolFalse then gBoolFalse H
    else if c = vNameBool then gBoolType H bud envBoolId U v
    else H.empty

/-- Full Kripke-glued `GEnvModel` for `envBoolId` (works for BOTH `budBoolId` at `InBound8`
AND `VBudget.top` in Regime B!). -/
theorem gEnvModel_boolId {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i) (hB2 : InBound 2)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    (hBRec : ∀ k, bud.okConst vNameBool.mkRec [k] →
      InBound (k + 1) ∧ bud.okDefEq boolIotaFalseDfB [k] ∧ bud.okDefEq boolIotaTrueDfB [k])
    (hBIdC : ∀ k, bud.okConst vNameMyId [k] → InBound (k + 1) ∧ bud.okDefEq vMyIdDf [k])
    (hBIdD : ∀ k, bud.okDefEq vMyIdDf [k] → InBound (k + 1) ∧ bud.okConst vNameMyId [k])
    (hBIotaF : ∀ k, bud.okDefEq boolIotaFalseDfB [k] → InBound (k + 1))
    (hBIotaT : ∀ k, bud.okDefEq boolIotaTrueDfB [k] → InBound (k + 1)) :
    GEnvModel H bud envBoolId U v (gBoolIdM H bud U v) := by
  have hcl := envBoolId_closed
  have hConstEq := envBoolId_const_eq
  have hcMyId : envBoolId.constants vNameMyId = some ⟨1, vMyIdTy⟩ := by rw [hConstEq]; simp
  have hcR : envBoolId.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩ := by
    rw [hConstEq]; simp [ne_myId_boolRec.symm]
  have hcT : envBoolId.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    rw [hConstEq]; simp [ne_myId_boolTrue.symm, ne_boolRec_boolTrue.symm]
  have hcF : envBoolId.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ := by
    rw [hConstEq]
    simp [ne_myId_boolFalse.symm, ne_boolRec_boolFalse.symm, ne_boolTrue_boolFalse.symm]
  have hcB := envBoolId_const_bool
  have hdMyId : envBoolId.defeqs vMyIdDf := (envBoolId_defeqs_iff _).mpr (Or.inr (Or.inr rfl))
  have hdF : envBoolId.defeqs boolIotaFalseDfB := (envBoolId_defeqs_iff _).mpr (Or.inl rfl)
  have hdT : envBoolId.defeqs boolIotaTrueDfB := (envBoolId_defeqs_iff _).mpr (Or.inr (Or.inl rfl))
  have hMB : gBoolIdM H bud U v vNameBool [] = gBoolType H bud envBoolId U v := by
    simp [gBoolIdM, ne_myId_bool.symm, ne_boolRec_bool.symm, ne_boolTrue_bool.symm,
      ne_boolFalse_bool.symm]
  have hMF : gBoolIdM H bud U v vNameBoolFalse [] = gBoolFalse H := by
    simp [gBoolIdM, ne_myId_boolFalse.symm, ne_boolRec_boolFalse.symm, ne_boolTrue_boolFalse.symm]
  have hMT : gBoolIdM H bud U v vNameBoolTrue [] = gBoolTrue H := by
    simp [gBoolIdM, ne_myId_boolTrue.symm, ne_boolRec_boolTrue.symm]
  have hMR : ∀ l, gBoolIdM H bud U v vNameBool.mkRec [l] = gBoolRecVal H bud envBoolId U v l :=
    fun l => by simp [gBoolIdM, ne_myId_boolRec.symm]
  have hMId : ∀ l, gBoolIdM H bud U v vNameMyId [l] = gMyIdVal H bud envBoolId U v l :=
    fun l => by simp [gBoolIdM]
  refine ⟨fun {c ci ls1 ls2} hc hl1 hl2 hw1 hw2 hleq hok => ?_,
    fun {c ci ls} hc hl hw hok => ?_,
    fun {df ls} hd hl hw hok => ?_⟩
  · rw [hConstEq] at hc
    by_cases h1 : c = vNameMyId
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      cases ls1 with
      | nil => cases hl1
      | cons l1 t1 =>
        cases t1 with
        | cons _ _ => cases hl1
        | nil =>
          cases ls2 with
          | nil => cases hl2
          | cons l2 t2 =>
            cases t2 with
            | cons _ _ => cases hl2
            | nil =>
              cases hleq with
              | cons heq _ =>
                have hBs := (hBIdC (l1.eval v) (by simpa using hok)).1
                rw [hMId, hMId]
                exact gMyIdVal_congr H bud envBoolId U v (hw1 l1 (by simp)) (hw2 l2 (by simp))
                  heq (H.inBound_down (Nat.le_succ _) hBs)
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : c = vNameBool.mkRec
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        cases ls1 with
        | nil => cases hl1
        | cons l1 t1 =>
          cases t1 with
          | cons _ _ => cases hl1
          | nil =>
            cases ls2 with
            | nil => cases hl2
            | cons l2 t2 =>
              cases t2 with
              | cons _ _ => cases hl2
              | nil =>
                cases hleq with
                | cons heq _ =>
                  have hBs := (hBRec (l1.eval v) (by simpa using hok)).1
                  rw [hMR, hMR]
                  exact gBoolRecVal_congr H bud envBoolId U v hcl hvPos hcB hcF hcT hcR
                    hokB hokF hokT (hw1 l1 (by simp)) (hw2 l2 (by simp)) heq hBs
                    (by simpa using hok)
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : c = vNameBoolTrue
        · subst h3; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          cases ls1 with | cons _ _ => cases hl1 | nil =>
          cases ls2 with | cons _ _ => cases hl2 | nil => rfl
        · simp only [h3, ↓reduceIte] at hc
          by_cases h4 : c = vNameBoolFalse
          · subst h4; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            cases ls1 with | cons _ _ => cases hl1 | nil =>
            cases ls2 with | cons _ _ => cases hl2 | nil => rfl
          · simp only [h4, ↓reduceIte] at hc
            by_cases h5 : c = vNameBool
            · subst h5; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
              cases ls1 with | cons _ _ => cases hl1 | nil =>
              cases ls2 with | cons _ _ => cases hl2 | nil => rfl
            · simp only [h5, ↓reduceIte] at hc; cases hc
  · rw [hConstEq] at hc
    by_cases h1 : c = vNameMyId
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      cases ls with
      | nil => cases hl
      | cons l t =>
        cases t with
        | cons _ _ => cases hl
        | nil =>
          have ⟨hBs, hokD⟩ := hBIdC (l.eval v) (by simpa using hok)
          have hSp := gMyId_spec H bud envBoolId U v (M := gBoolIdM H bud U v) hcl hvPos
            hcMyId hdMyId (hw l (by simp)) hBs (by simpa using hok) hokD
          rw [hMId]
          exact ⟨hSp.2.1, hSp.2.2.1, hSp.2.2.2.1, hSp.2.2.2.2.1, hSp.2.2.2.2.2.1⟩
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : c = vNameBool.mkRec
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        cases ls with
        | nil => cases hl
        | cons l t =>
          cases t with
          | cons _ _ => cases hl
          | nil =>
            have ⟨hBs, hokDF, hokDT⟩ := hBRec (l.eval v) (by simpa using hok)
            rw [hMR]
            exact gBoolRec_const_spec H bud envBoolId U v (M := gBoolIdM H bud U v)
              hcl hvPos hcB hcF hcT hcR hdF hdT hokB hokF hokT hMB hMF hMT
              (hw l (by simp)) hBs (by simpa using hok) hokDF hokDT
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : c = vNameBoolTrue
        · subst h3; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          cases ls with | cons _ _ => cases hl | nil =>
          have hBT := (gBoolType_mem_gSortCar H bud envBoolId U v hcl hcB hokB).2
          have hCar := gEffCar_gBoolType H bud envBoolId U v hcl hcB hokB
          simp only [VExpr.instL, List.map_nil, gEval, hMB, hMT, hCar]
          refine ⟨⟨.succ .zero, trivial, H.inBound_one, hBT⟩,
            ⟨.succ .zero, trivial, H.inBound_one, by simpa [gEval, hMB] using hBT⟩,
            (mem_gBoolCar_iff H bud envBoolId U v).mpr (Or.inr (Or.inl rfl)),
            fun Δ => by
              simp only [gSpineSyn, gEval, hMB, vExprInstSub]
              unfold gBoolType; rw [gSyn_gType]; exact gBoolSyn_self H bud envBoolId U v hcB hokB Δ,
            fun Δ => (gEffRel_gBoolTrue_iff H bud envBoolId U v hcl hcB hokB).mpr
              (.constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT)⟩
        · simp only [h3, ↓reduceIte] at hc
          by_cases h4 : c = vNameBoolFalse
          · subst h4; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            cases ls with | cons _ _ => cases hl | nil =>
            have hBT := (gBoolType_mem_gSortCar H bud envBoolId U v hcl hcB hokB).2
            have hCar := gEffCar_gBoolType H bud envBoolId U v hcl hcB hokB
            simp only [VExpr.instL, List.map_nil, gEval, hMB, hMF, hCar]
            refine ⟨⟨.succ .zero, trivial, H.inBound_one, hBT⟩,
              ⟨.succ .zero, trivial, H.inBound_one, by simpa [gEval, hMB] using hBT⟩,
              (mem_gBoolCar_iff H bud envBoolId U v).mpr (Or.inl rfl),
              fun Δ => by
                simp only [gSpineSyn, gEval, hMB, vExprInstSub]
                unfold gBoolType; rw [gSyn_gType]
                exact gBoolSyn_self H bud envBoolId U v hcB hokB Δ,
              fun Δ => (gEffRel_gBoolFalse_iff H bud envBoolId U v hcl hcB hokB).mpr
                (.constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF)⟩
          · simp only [h4, ↓reduceIte] at hc
            by_cases h5 : c = vNameBool
            · subst h5; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
              cases ls with | cons _ _ => cases hl | nil =>
              have hBT := (gBoolType_mem_gSortCar H bud envBoolId U v hcl hcB hokB).2
              have hSM := (isGTypeAt_gSort H bud envBoolId U v hcl hvPos
                (l := .succ .zero) trivial hB2).2
              simp only [VExpr.instL, VLevel.inst, gEval, hMB,
                gEffCar_gSort H bud envBoolId U v (l := .succ .zero) trivial H.inBound_one]
              refine ⟨⟨.succ (.succ .zero), trivial, hB2, hSM⟩, ⟨trivial, H.inBound_one⟩, hBT,
                fun Δ => by
                  simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
                  rw [gSyn_gType, decKSet_encKSet]
                  exact gSortSyn_self InBound bud envBoolId U v (l := .succ .zero) trivial Δ,
                fun Δ => by
                  rw [gEffRel_gSort H bud envBoolId U v (l := .succ .zero) trivial
                    H.inBound_one hBT]
                  unfold gBoolType; rw [gSyn_gType]
                  exact gBoolSyn_self H bud envBoolId U v hcB hokB Δ⟩
            · simp only [h5, ↓reduceIte] at hc; cases hc
  · rcases (envBoolId_defeqs_iff df).mp hd with rfl | rfl | rfl
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      exact gBool_iota_defeq_spec H bud envBoolId U v (M := gBoolIdM H bud U v)
        hcl hvPos hcB hcF hcT hokB hokF hokT hMB hMF hMT hMR false rfl hdF (hw l (by simp))
        (hBIotaF (l.eval v) (by simpa using hok)) (by simpa using hok)
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      exact gBool_iota_defeq_spec H bud envBoolId U v (M := gBoolIdM H bud U v)
        hcl hvPos hcB hcF hcT hokB hokF hokT hMB hMF hMT hMR true rfl hdT (hw l (by simp))
        (hBIotaT (l.eval v) (by simpa using hok)) (by simpa using hok)
    · cases ls with | nil => cases hl | cons l t => cases t with | cons _ _ => cases hl | nil =>
      have ⟨hBs, hokC⟩ := hBIdD (l.eval v) (by simpa using hok)
      have hSp := gMyId_spec H bud envBoolId U v (M := gBoolIdM H bud U v) hcl hvPos
        hcMyId hdMyId (hw l (by simp)) hBs hokC (by simpa using hok)
      have hLhsEq : vMyIdDf.lhs.instL [l] = .const vNameMyId [l] := by
        simp [vMyIdDf, VExpr.instL, VLevel.inst]
      have hEvLhs : gEval H bud envBoolId U v (gBoolIdM H bud U v) [] (vMyIdDf.lhs.instL [l]) =
          gMyIdVal H bud envBoolId U v l := by
        rw [hLhsEq]; simp [gEval, hMId]
      have hNotSort : ∀ l', l'.WF U → InBound (l'.eval v) →
          H.mem (gMyIdVal H bud envBoolId U v l) (gSortCar H bud envBoolId U v l') → False := by
        intro l' _ _ hmem
        have hGT := mem_gSortCar_isGTypeAt H bud envBoolId U v hmem
        obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ := hGT
        have hmp := hSp.2.2.2.1
        have htyEq : vMyIdTy.instL [l] = .forallE (.sort l) (.forallE (.bvar 0) (.bvar 1)) := by
          simp [vMyIdTy, VExpr.instL, VLevel.inst]
        rw [htyEq] at hmp
        simp only [gEval, List.getD_cons_zero, List.getD_cons_succ] at hmp
        have hIsTy := isGType_of_mem_gSortCar H bud envBoolId U v hSp.2.1.choose_spec.2.1
          (by simpa only [htyEq, gEval, List.getD_cons_zero, List.getD_cons_succ] using
            hSp.2.1.choose_spec.2.2)
        rw [gEffCar_of_isGType H bud envBoolId U v hIsTy] at hmp
        unfold gPi at hmp; dsimp only at hmp
        split at hmp
        · rw [gCar_gType, H.mem_singleton, hEqG] at hmp
          exact gType_ne_empty H _ _ _ _ _ _ _ _ hmp
        · rw [gCar_gType, hEqG] at hmp
          exact pair_empty_not_mem_rawPi H _ _ _ hmp
      exact ⟨hEvLhs.trans hSp.1.symm, hSp.2.1, hSp.2.2.1, hEvLhs.symm ▸ hSp.2.2.2.1,
        (fun l' hwl' hBl' hm => False.elim (hNotSort l' hwl' hBl' (hEvLhs ▸ hm))),
        (fun _ _ hc => by rw [hLhsEq] at hc; cases hc),
        (fun _ _ hc => by simp [vMyIdDf, vMyIdVal, VExpr.instL] at hc),
        hSp.2.2.2.2.1,
        (fun Δ => by rw [hEvLhs, hLhsEq]; exact hSp.2.2.2.2.2.1 Δ),
        (fun Δ => by
          change gEffRel H bud envBoolId U v
            (gEval H bud envBoolId U v (gBoolIdM H bud U v) [] (vMyIdDf.type.instL [l]))
            (gEval H bud envBoolId U v (gBoolIdM H bud U v) [] (vMyIdDf.rhs.instL [l])) Δ
            (vMyIdDf.rhs.instL [l])
          rw [show vMyIdDf.rhs = vMyIdVal from rfl, hSp.1]; exact hSp.2.2.2.2.2.2 Δ)⟩

theorem defEqsSynInvB_boolId {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} (hB2 : InBound 2)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    (hBRec : ∀ k, bud.okConst vNameBool.mkRec [k] → InBound (k + 1))
    (hBIdC : ∀ k, bud.okConst vNameMyId [k] → InBound (k + 1))
    (hBIdD : ∀ k, bud.okDefEq vMyIdDf [k] → InBound (k + 1))
    (hBIotaF : ∀ k, bud.okDefEq boolIotaFalseDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameBool.mkRec [k])
    (hBIotaT : ∀ k, bud.okDefEq boolIotaTrueDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameBool.mkRec [k]) :
    DefEqsSynInvB InBound bud envBoolId := by
  have hConstEq := envBoolId_const_eq
  have hcMyId : envBoolId.constants vNameMyId = some ⟨1, vMyIdTy⟩ := by rw [hConstEq]; simp
  have hcR : envBoolId.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩ := by
    rw [hConstEq]; simp [ne_myId_boolRec.symm]
  have hcT : envBoolId.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    rw [hConstEq]; simp [ne_myId_boolTrue.symm, ne_boolRec_boolTrue.symm]
  have hcF : envBoolId.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ := by
    rw [hConstEq]
    simp [ne_myId_boolFalse.symm, ne_boolRec_boolFalse.symm, ne_boolTrue_boolFalse.symm]
  have hcB := envBoolId_const_bool
  have hIotaLam : ∀ (isTrue : Bool) (k : Nat),
      let df := if isTrue then boolIotaTrueDfB else boolIotaFalseDfB
      let v0 : Nat → Nat := fun i => [k].getD i 0
      InBound (k + 1) → bud.okConst vNameBool.mkRec [k] →
      (∀ A b, df.lhs = .lam A b →
        ∃ u B, u.WF 1 ∧ InBound (u.eval v0) ∧ df.type = .forallE A B ∧
          HasTypeB InBound bud envBoolId 1 v0 [] A (.sort u) ∧
          HasTypeB InBound bud envBoolId 1 v0 [A] b B) ∧
      (∀ A b, df.rhs = .lam A b →
        ∃ u B, u.WF 1 ∧ InBound (u.eval v0) ∧ df.type = .forallE A B ∧
          HasTypeB InBound bud envBoolId 1 v0 [] A (.sort u) ∧
          HasTypeB InBound bud envBoolId 1 v0 [A] b B) := by
    intro isTrue k df v0 hBs hokR
    have hBk : InBound k := H.inBound_down (Nat.le_succ _) hBs
    have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ (.param 0))).eval v0) :=
      inBound_imax H H.inBound_one (by simpa [v0, VLevel.eval] using hBs)
    have hBoolTy : ∀ Γ', HasTypeB InBound bud envBoolId 1 v0 Γ' (.const vNameBool [])
        (.sort (.succ .zero)) := fun _ =>
      .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB
    have hFalseTy : ∀ Γ', HasTypeB InBound bud envBoolId 1 v0 Γ' (.const vNameBoolFalse [])
        (.const vNameBool []) := fun _ =>
      .constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
    have hTrueTy : ∀ Γ', HasTypeB InBound bud envBoolId 1 v0 Γ' (.const vNameBoolTrue [])
        (.const vNameBool []) := fun _ =>
      .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
    have hDom : HasTypeB InBound bud envBoolId 1 v0 []
        (.forallE (.const vNameBool []) (.sort (.param 0)))
        (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
      .forallEDF H.inBound_one (by simpa [v0, VLevel.eval] using hBs) (hBoolTy [])
        (.sortDF (by simp [VLevel.WF]) (by simp [VLevel.WF]) (VLevel.equiv_refl _)
          (by simpa [v0, VLevel.eval] using hBs))
    let M_ty := VExpr.forallE (.const vNameBool []) (.sort (.param 0))
    have hF1 : HasTypeB InBound bud envBoolId 1 v0 [M_ty]
        (.app (.bvar 0) (.const vNameBoolFalse [])) (.sort (.param 0)) := by
      have h1 : HasTypeB InBound bud envBoolId 1 v0 [M_ty] (.bvar 0) M_ty := .bvar .zero
      simpa [HasTypeB, M_ty, VExpr.inst] using IsDefEqB.appDF h1 (hFalseTy _)
    have hT2 : HasTypeB InBound bud envBoolId 1 v0
        [.app (.bvar 0) (.const vNameBoolFalse []), M_ty]
        (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort (.param 0)) := by
      have h1 : HasTypeB InBound bud envBoolId 1 v0
          [.app (.bvar 0) (.const vNameBoolFalse []), M_ty] (.bvar 1) M_ty := .bvar (.succ .zero)
      simpa [HasTypeB, M_ty, VExpr.inst] using IsDefEqB.appDF h1 (hTrueTy _)
    have hRecTy0 : HasTypeB InBound bud envBoolId 1 v0
        [.app (.bvar 1) (.const vNameBoolTrue []), .app (.bvar 0) (.const vNameBoolFalse []), M_ty]
        (.const vNameBool.mkRec [.param 0])
        (.forallE M_ty (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))) := by
      have h1 : HasTypeB InBound bud envBoolId 1 v0
          [.app (.bvar 1) (.const vNameBoolTrue []),
           .app (.bvar 0) (.const vNameBoolFalse []), M_ty]
          (.const vNameBool.mkRec [.param 0]) (boolRecTyB.instL [.param 0]) :=
        .constDF hcR rfl rfl (fun l hl => by simp at hl; subst hl; simp [VLevel.WF])
          (fun l hl => by simp at hl; subst hl; simp [VLevel.WF])
          (.cons (VLevel.equiv_refl _) .nil) (by simpa [v0, VLevel.eval] using hokR)
      simpa only [HasTypeB, boolRecTyB, M_ty, VExpr.instL, VLevel.inst, List.map_nil,
        List.getD_cons_zero] using h1
    have hRecApp : ∀ c, (∀ Γ', HasTypeB InBound bud envBoolId 1 v0 Γ' (.const c [])
        (.const vNameBool [])) →
        HasTypeB InBound bud envBoolId 1 v0
          [.app (.bvar 1) (.const vNameBoolTrue []),
           .app (.bvar 0) (.const vNameBoolFalse []), M_ty]
          (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const c []))
          (.app (.bvar 2) (.const c [])) := fun c hc => by
      have h1 := IsDefEqB.appDF hRecTy0 (.bvar (.succ (.succ .zero)))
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
            (.forallE (.const vNameBool []) (.app (.bvar 4) (.bvar 0))) := by simp [VExpr.inst]
      rw [hS2] at h2
      have h3 := IsDefEqB.appDF h2 (.bvar .zero)
      have hS3 : (VExpr.forallE (.const vNameBool []) (.app (.bvar 4) (.bvar 0))).inst (.bvar 0) 0 =
          .forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)) := by simp [VExpr.inst]
      rw [hS3] at h3
      have h4 := IsDefEqB.appDF h3 (hc _)
      have hS4 : (VExpr.app (.bvar 3) (.bvar 0)).inst (.const c []) 0 =
          .app (.bvar 2) (.const c []) := by simp [VExpr.inst, VExpr.liftN]
      rwa [hS4] at h4
    cases isTrue with
    | false =>
      refine ⟨fun A b h => by
        simp only [df, boolIotaFalseDfB] at h; injection h with hA hb; subst hA; subst hb
        exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, by simp [VLevel.WF], hBim0, rfl, hDom,
          .lamDF (by simpa [v0, VLevel.eval] using hBk) hF1
            (.lamDF (by simpa [v0, VLevel.eval] using hBk) hT2
              (hRecApp vNameBoolFalse hFalseTy))⟩,
        fun A b h => by
        simp only [df, boolIotaFalseDfB] at h; injection h with hA hb; subst hA; subst hb
        exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, by simp [VLevel.WF], hBim0, rfl, hDom,
          .lamDF (by simpa [v0, VLevel.eval] using hBk) hF1
            (.lamDF (by simpa [v0, VLevel.eval] using hBk) hT2 (.bvar (.succ .zero)))⟩⟩
    | true =>
      refine ⟨fun A b h => by
        simp only [df, boolIotaTrueDfB] at h; injection h with hA hb; subst hA; subst hb
        exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, by simp [VLevel.WF], hBim0, rfl, hDom,
          .lamDF (by simpa [v0, VLevel.eval] using hBk) hF1
            (.lamDF (by simpa [v0, VLevel.eval] using hBk) hT2
              (hRecApp vNameBoolTrue hTrueTy))⟩,
        fun A b h => by
        simp only [df, boolIotaTrueDfB] at h; injection h with hA hb; subst hA; subst hb
        exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, by simp [VLevel.WF], hBim0, rfl, hDom,
          .lamDF (by simpa [v0, VLevel.eval] using hBk) hF1
            (.lamDF (by simpa [v0, VLevel.eval] using hBk) hT2 (.bvar .zero))⟩⟩
  refine ⟨fun df _ hd _ _ => ?_, fun df hd => ?_, fun df hd => ?_, fun df hd => ?_,
    fun df us hd _ _ => ?_, fun df us hd hlen hok => ?_,
    fun {c ci ls1 ls2 U v} hc hl1 hl2 hw1 hw2 hleq hok => ?_⟩
  · rcases (envBoolId_defeqs_iff df).mp hd with rfl | rfl | rfl <;>
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  · rcases (envBoolId_defeqs_iff df).mp hd with rfl | rfl | rfl <;>
      exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
  · rcases (envBoolId_defeqs_iff df).mp hd with rfl | rfl | rfl <;>
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  · rcases (envBoolId_defeqs_iff df).mp hd with rfl | rfl | rfl <;>
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  · rcases (envBoolId_defeqs_iff df).mp hd with rfl | rfl | rfl
    · exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
    · exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
    · refine ⟨fun c ls hc => ?_, (fun _ _ hc => by cases hc)⟩
      simp only [vMyIdDf] at hc; injection hc with hcc hll; subst hcc; subst hll
      exact ⟨⟨1, vMyIdTy⟩, hcMyId, rfl,
        fun l hl => by simp only [List.mem_singleton] at hl; subst hl; simp [vMyIdDf, VLevel.WF],
        by simp [vMyIdDf, vMyIdTy, VExpr.instL, VLevel.inst]⟩
  · rcases (envBoolId_defeqs_iff df).mp hd with rfl | rfl | rfl
    · cases us with | nil => cases hlen | cons k t => cases t with | cons _ _ => cases hlen | nil =>
      obtain ⟨hBs, hokR⟩ := hBIotaF k hok
      exact hIotaLam false k hBs hokR
    · cases us with | nil => cases hlen | cons k t => cases t with | cons _ _ => cases hlen | nil =>
      obtain ⟨hBs, hokR⟩ := hBIotaT k hok
      exact hIotaLam true k hBs hokR
    · refine ⟨(fun _ _ hc => by cases hc), fun A b hc => ?_⟩
      simp only [vMyIdDf, vMyIdVal] at hc; injection hc with hAA hbb; subst hAA; subst hbb
      cases us with | nil => cases hlen | cons k t => cases t with | cons _ _ => cases hlen | nil =>
      have hBs := hBIdD k hok
      have hBk := H.inBound_down (Nat.le_succ _) hBs
      exact ⟨.succ (.param 0), .forallE (.bvar 0) (.bvar 1), by simp [vMyIdDf, VLevel.WF],
        by simpa [VLevel.eval] using hBs, rfl,
        .sortDF (by simp [vMyIdDf, VLevel.WF]) (by simp [vMyIdDf, VLevel.WF])
          (VLevel.equiv_refl _) (by simpa [VLevel.eval] using hBs),
        .lamDF (by simpa [VLevel.eval] using hBk) (.bvar .zero) (.bvar .zero)⟩
  · rw [hConstEq] at hc
    by_cases h1 : c = vNameMyId
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      cases ls1 with
      | nil => cases hl1
      | cons l1 t1 =>
        cases t1 with | cons _ _ => cases hl1 | nil =>
        cases ls2 with
        | nil => cases hl2
        | cons l2 t2 =>
          cases t2 with | cons _ _ => cases hl2 | nil =>
          cases hleq with | cons heq _ =>
          have hBs := hBIdC (l1.eval v) (by simpa using hok)
          have hB1 := H.inBound_down (Nat.le_succ _) hBs
          exact ⟨.imax (.succ l1) (.imax l1 l1), inBound_imax H hBs (inBound_imax H hB1 hB1),
            gMyId_ty_eq_isDefEqB H bud envBoolId U v (hw1 l1 (by simp)) (hw2 l2 (by simp)) heq hBs⟩
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : c = vNameBool.mkRec
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        cases ls1 with
        | nil => cases hl1
        | cons l1 t1 =>
          cases t1 with | cons _ _ => cases hl1 | nil =>
          cases ls2 with
          | nil => cases hl2
          | cons l2 t2 =>
            cases t2 with | cons _ _ => cases hl2 | nil =>
            cases hleq with | cons heq _ =>
        have hBs := hBRec (l1.eval v) (by simpa using hok)
        have hB1 := H.inBound_down (Nat.le_succ _) hBs
        have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l1)).eval v) :=
          inBound_imax H (u := .succ .zero) H.inBound_one hBs
        have hBwR : InBound ((VLevel.imax (.succ .zero) l1).eval v) :=
          inBound_imax H (u := .succ .zero) H.inBound_one hB1
        have hBim2 : InBound ((VLevel.imax l1 (.imax (.succ .zero) l1)).eval v) :=
          inBound_imax H hB1 hBwR
        have hBim1 : InBound ((VLevel.imax l1 (.imax l1 (.imax (.succ .zero) l1))).eval v) :=
          inBound_imax H hB1 hBim2
        have hBoolTy : ∀ Γ', HasTypeB InBound bud envBoolId U v Γ' (.const vNameBool [])
            (.sort (.succ .zero)) := fun _ =>
          .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB
        have hFalseTy : ∀ Γ', HasTypeB InBound bud envBoolId U v Γ' (.const vNameBoolFalse [])
            (.const vNameBool []) := fun _ =>
          .constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
        have hTrueTy : ∀ Γ', HasTypeB InBound bud envBoolId U v Γ' (.const vNameBoolTrue [])
            (.const vNameBool []) := fun _ =>
          .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
        have hS12 : IsDefEqB InBound bud envBoolId U v []
            (.forallE (.const vNameBool []) (.sort l1))
            (.forallE (.const vNameBool []) (.sort l2))
            (.sort (.imax (.succ .zero) (.succ l1))) :=
          .forallEDF H.inBound_one hBs (hBoolTy [])
            (.sortDF (hw1 l1 (by simp)) (hw2 l2 (by simp)) heq hBs)
        let M1 := VExpr.forallE (.const vNameBool []) (.sort l1)
        have hF1 : HasTypeB InBound bud envBoolId U v [M1]
            (.app (.bvar 0) (.const vNameBoolFalse [])) (.sort l1) := by
          have h0 : HasTypeB InBound bud envBoolId U v [M1] (.bvar 0) M1 := .bvar .zero
          simpa [HasTypeB, M1, VExpr.inst] using IsDefEqB.appDF h0 (hFalseTy _)
        have hT2 : HasTypeB InBound bud envBoolId U v
            [.app (.bvar 0) (.const vNameBoolFalse []), M1]
            (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort l1) := by
          have h0 : HasTypeB InBound bud envBoolId U v
              [.app (.bvar 0) (.const vNameBoolFalse []), M1] (.bvar 1) M1 := .bvar (.succ .zero)
          simpa [HasTypeB, M1, VExpr.inst] using IsDefEqB.appDF h0 (hTrueTy _)
        have hBody : HasTypeB InBound bud envBoolId U v
            [.app (.bvar 1) (.const vNameBoolTrue []),
             .app (.bvar 0) (.const vNameBoolFalse []), M1]
            (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))
            (.sort (.imax (.succ .zero) l1)) := by
          have h0 : HasTypeB InBound bud envBoolId U v
              [.const vNameBool [], .app (.bvar 1) (.const vNameBoolTrue []),
               .app (.bvar 0) (.const vNameBoolFalse []), M1] (.bvar 3) M1 :=
            .bvar (.succ (.succ (.succ .zero)))
          exact .forallEDF H.inBound_one hB1 (hBoolTy _)
            (by simpa [HasTypeB, M1, VExpr.inst] using IsDefEqB.appDF h0 (.bvar .zero))
        exact ⟨_, inBound_imax H hBim0 hBim1, by
          simpa only [boolRecTyB, M1, VExpr.instL, VLevel.inst, List.map_nil,
            List.getD_cons_zero] using
            IsDefEqB.forallEDF hBim0 hBim1 hS12
              (.forallEDF hB1 hBim2 hF1 (.forallEDF hB1 hBwR hT2 hBody))⟩
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : c = vNameBoolTrue
        · subst h3; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          cases ls1 with | cons _ _ => cases hl1 | nil =>
          cases ls2 with | cons _ _ => cases hl2 | nil =>
          exact ⟨.succ .zero, H.inBound_one,
            .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB⟩
        · simp only [h3, ↓reduceIte] at hc
          by_cases h4 : c = vNameBoolFalse
          · subst h4; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            cases ls1 with | cons _ _ => cases hl1 | nil =>
            cases ls2 with | cons _ _ => cases hl2 | nil =>
            exact ⟨.succ .zero, H.inBound_one,
              .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB⟩
          · simp only [h4, ↓reduceIte] at hc
            by_cases h5 : c = vNameBool
            · subst h5; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
              cases ls1 with | cons _ _ => cases hl1 | nil =>
              cases ls2 with | cons _ _ => cases hl2 | nil =>
              exact ⟨.succ (.succ .zero), hB2,
                .sortDF trivial trivial (VLevel.equiv_refl _) hB2⟩
            · simp only [h5, ↓reduceIte] at hc; cases hc

theorem defEqsLamInvCastB_boolId {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hB2 : InBound 2)
    (hokB : bud.okConst vNameBool []) (hokF : bud.okConst vNameBoolFalse [])
    (hokT : bud.okConst vNameBoolTrue [])
    (hBRec : ∀ k, bud.okConst vNameBool.mkRec [k] → InBound (k + 1))
    (hBIdC : ∀ k, bud.okConst vNameMyId [k] → InBound (k + 1))
    (hBIdD : ∀ k, bud.okDefEq vMyIdDf [k] → InBound (k + 1))
    (hBIotaF : ∀ k, bud.okDefEq boolIotaFalseDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameBool.mkRec [k])
    (hBIotaT : ∀ k, bud.okDefEq boolIotaTrueDfB [k] →
      InBound (k + 1) ∧ bud.okConst vNameBool.mkRec [k]) :
    DefEqsLamInvCastB InBound bud envBoolId oc := by
  have hSyn := defEqsSynInvB_boolId H hB2 hokB hokF hokT hBRec hBIdC hBIdD hBIotaF hBIotaT
  intro df us hd hlen hok
  obtain ⟨hL, hR⟩ := hSyn.lam_ty df us hd hlen hok
  exact ⟨fun A b h => let ⟨u, B, _, hBu, _, hA, hb⟩ := hL A b h
           ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩,
         fun A b h => let ⟨u, B, _, hBu, _, hA, hb⟩ := hR A b h
           ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩⟩

private theorem foralls_ne_const {doms : List VExpr} {l : VLevel} {c : VName} {ls : List VLevel} :
    VExpr.foralls doms (.sort l) ≠ .const c ls := by
  cases doms <;> simp [VExpr.foralls]

private theorem foralls_tail_sort_eq_bvar {doms : List VExpr} {l : VLevel} {i : Nat} :
    VExpr.foralls doms (.sort l) ≠ .bvar i := by
  cases doms <;> simp [VExpr.foralls]

private theorem foralls_tail_sort_eq_app {doms : List VExpr} {l : VLevel} {f a : VExpr} :
    VExpr.foralls doms (.sort l) ≠ .app f a := by
  cases doms <;> simp [VExpr.foralls]

private theorem foralls_sort_ne_myIdTy {doms : List VExpr} {l : VLevel} :
    VExpr.foralls doms (.sort l) ≠ vMyIdTy := by
  cases doms with
  | nil => simp [VExpr.foralls, vMyIdTy]
  | cons d1 r1 =>
    cases r1 with
    | nil => simp [VExpr.foralls, vMyIdTy]
    | cons d2 r2 =>
      cases r2 with
      | nil => simp [VExpr.foralls, vMyIdTy]
      | cons _ _ => simp [VExpr.foralls, vMyIdTy]

private theorem foralls_sort_ne_boolRecTyB {doms : List VExpr} {l : VLevel} :
    VExpr.foralls doms (.sort l) ≠ boolRecTyB := by
  cases doms with
  | nil => simp [VExpr.foralls, boolRecTyB]
  | cons _ r1 =>
    cases r1 with
    | nil => simp [VExpr.foralls, boolRecTyB]
    | cons _ r2 =>
      cases r2 with
      | nil => simp [VExpr.foralls, boolRecTyB]
      | cons _ r3 =>
        cases r3 with
        | nil => simp [VExpr.foralls, boolRecTyB]
        | cons _ r4 =>
          cases r4 with
          | nil => simp [VExpr.foralls, boolRecTyB]
          | cons _ _ => simp [VExpr.foralls, boolRecTyB]

private theorem envBoolId_indConst_eq_bool {I : VName} {decl : VInductDecl} {d : Nat}
    {hd : d < decl.types.length}
    (hNm : (decl.types[d]'hd).name = I)
    (hc : envBoolId.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) :
    I = vNameBool ∧ decl.uvars = 0 ∧ decl.numParams = 0 ∧ (decl.types[d]'hd).indices = [] := by
  have hConstEq : ∀ c, envBoolId.constants c =
      if c = vNameMyId then some ⟨1, vMyIdTy⟩
      else if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else none := fun _ => rfl
  rw [hConstEq] at hc
  by_cases h1 : I = vNameMyId
  · subst h1; simp only [↓reduceIte, Option.some.injEq] at hc
    have hTy := (VConstant.mk.inj hc).2
    exact False.elim (foralls_sort_ne_myIdTy hTy.symm)
  · simp only [h1, ↓reduceIte] at hc
    by_cases h2 : I = vNameBool.mkRec
    · subst h2; simp only [↓reduceIte, Option.some.injEq] at hc
      have hTy := (VConstant.mk.inj hc).2
      exact False.elim (foralls_sort_ne_boolRecTyB hTy.symm)
    · simp only [h2, ↓reduceIte] at hc
      by_cases h3 : I = vNameBoolTrue
      · subst h3; simp only [↓reduceIte, Option.some.injEq] at hc
        have hTy := (VConstant.mk.inj hc).2
        exact False.elim (foralls_ne_const hTy.symm)
      · simp only [h3, ↓reduceIte] at hc
        by_cases h4 : I = vNameBoolFalse
        · subst h4; simp only [↓reduceIte, Option.some.injEq] at hc
          have hTy := (VConstant.mk.inj hc).2
          exact False.elim (foralls_ne_const hTy.symm)
        · simp only [h4, ↓reduceIte] at hc
          by_cases h5 : I = vNameBool
          · subst h5; simp only [↓reduceIte, Option.some.injEq] at hc
            have hInj := VConstant.mk.inj hc
            have hU : decl.uvars = 0 := hInj.1.symm
            have hTy : VExpr.foralls (decl.params ++ (decl.types[d]'hd).indices)
                (.sort decl.level) = .sort (.succ .zero) := hInj.2.symm
            have hAppNil : decl.params ++ (decl.types[d]'hd).indices = [] := by
              cases hL : decl.params ++ (decl.types[d]'hd).indices with
              | nil => rfl
              | cons _ _ => rw [hL] at hTy; simp [VExpr.foralls] at hTy
            have hP : decl.params = [] := (List.append_eq_nil_iff.mp hAppNil).1
            have hI : (decl.types[d]'hd).indices = [] := (List.append_eq_nil_iff.mp hAppNil).2
            exact ⟨rfl, hU, by simp [VInductDecl.numParams, hP], hI⟩
          · simp only [h5, ↓reduceIte] at hc; cases hc

private theorem gPi_ne_gBoolType {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat) (S : H.Val) (F : H.Val → H.Val) :
    gPi H bud env U v S F ≠ gBoolType H bud env U v := by
  intro h
  have hT := congrArg (fun x => H.fst (H.snd (H.fst (gBody H x)))) h
  unfold gPi gBoolType at hT; dsimp only at hT
  split at hT <;>
  · rw [gBody_gType, gBody_gType, H.fst_pair, H.fst_pair, H.snd_pair, H.snd_pair,
      H.fst_pair, H.fst_pair] at hT
    have h1 := (H.pair_inj hT).1
    exact (by decide : (1 : Nat) ≠ 3) (H.natVal_inj h1)

private theorem gSort_ne_gBoolType {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat) (l : VLevel) :
    gSort H bud env U v l ≠ gBoolType H bud env U v := by
  intro h
  have hT := congrArg (fun x => H.fst (H.snd (H.fst (gBody H x)))) h
  unfold gSort gBoolType at hT; dsimp only at hT
  rw [gBody_gType, gBody_gType, H.fst_pair, H.fst_pair, H.snd_pair, H.snd_pair,
    H.fst_pair, H.fst_pair] at hT
  have h1 := (H.pair_inj hT).1
  exact (by decide : (0 : Nat) ≠ 3) (H.natVal_inj h1)

private theorem boolId_apps_bool_args_nil {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud envBoolId U v (gBoolIdM H bud U v))
    (hSyn : DefEqsSynInvB InBound bud envBoolId)
    {Γ : List VExpr} {ls0 : List VLevel} {args0 : List VExpr} {e : VExpr}
    (hwf : CtxWfCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ)
    (h : HasTypeCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const vNameBool ls0) args0)) :
    args0 = [] := by
  cases args0 with
  | nil => rfl
  | cons a rest =>
    exfalso
    have hcl := envBoolId_closed
    have hwfB := ctxWfCastB_to_ctxWfB H bud envBoolId U v hcl hvPos hM hSyn hwf
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud envBoolId U v hcl hvPos hM hwfB
    obtain ⟨_, _, hS⟩ :=
      (isDefEqCastB_to_isDefEqTopB H bud envBoolId U v hcl hvPos hM hSyn hwf h).hasTypeB_l
    have hAppTy : ∃ u, HasTypeB InBound bud envBoolId U v Γ
        (VExpr.apps (.const vNameBool ls0) (a :: rest)) (.sort u) := by
      have hIsApp : ∃ f x, VExpr.apps (.const vNameBool ls0) (a :: rest) = .app f x := by
        have hStep : ∀ (hd : VExpr) (xs : List VExpr) (y : VExpr),
            ∃ f x, VExpr.apps hd (y :: xs) = .app f x := by
          intro hd xs; induction xs generalizing hd with
          | nil => intro y; exact ⟨hd, y, rfl⟩
          | cons z zs ih2 => intro y; exact ih2 (.app hd y) z
        exact hStep _ rest a
      obtain ⟨f0, x0, hEqA⟩ := hIsApp
      rw [hEqA] at hS
      cases hS with
      | ofTy _ ht =>
        obtain ⟨u', _, _, h1⟩ := ht.symm.hasType_l
        rw [← hEqA] at h1; exact ⟨u', h1⟩
    obtain ⟨u, hTyApp⟩ := hAppTy
    have hPeel : ∀ (xs : List VExpr) (hd : VExpr) (T : VExpr),
        HasTypeB InBound bud envBoolId U v Γ (VExpr.apps hd xs) T →
        xs ≠ [] → ∃ A B, HasTypeB InBound bud envBoolId U v Γ hd (.forallE A B) := by
      intro xs; induction xs with
      | nil => intro _ _ _ hne; exact absurd rfl hne
      | cons y ys ih =>
        intro hd T hT _
        cases ys with
        | nil =>
          obtain ⟨A, B, hf, _, _⟩ :=
            (isDefEqB_gTypeEq_inv H bud envBoolId U v hcl hvPos hM hSyn hT hS0.to_envRel).1
              hd y rfl
          exact ⟨A, B, hf⟩
        | cons z zs =>
          have ⟨A1, B1, h1⟩ := ih (.app hd y) T hT (by simp)
          obtain ⟨A, B, hf, _, _⟩ :=
            (isDefEqB_gTypeEq_inv H bud envBoolId U v hcl hvPos hM hSyn h1 hS0.to_envRel).1
              hd y rfl
          exact ⟨A, B, hf⟩
    obtain ⟨A, B, hBoolPi⟩ := hPeel (a :: rest) (.const vNameBool ls0) (.sort u) hTyApp (by simp)
    obtain ⟨ci, hc, hEv⟩ :=
      (isDefEqB_sem_type_inv H bud envBoolId U v hcl hvPos hM hSyn hBoolPi hS0.to_envRel).1.2.2.1
        vNameBool ls0 rfl
    rw [envBoolId_const_bool] at hc; injection hc with hci; subst hci
    simp only [VExpr.instL, VLevel.inst, gEval] at hEv
    exact gPi_ne_gSort H bud envBoolId U v _ _ (.succ .zero) hEv

/-- Unconditional `pi_ind_disj` on `envBoolId` directly from `gEnvModel_boolId`! -/
theorem pi_ind_disj_boolId {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud envBoolId U v (gBoolIdM H bud U v))
    (hSyn : DefEqsSynInvB InBound bud envBoolId)
    {Γ : List VExpr} {e A B : VExpr} {I : VName} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ)
    (hInd : ∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = I ∧
      envBoolId.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hPi : HasTypeCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (hI : HasTypeCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const I ls) args)) : False := by
  obtain ⟨decl, d, hd, hNm, hcI⟩ := hInd
  obtain ⟨rfl, _, _, _⟩ := envBoolId_indConst_eq_bool hNm hcI
  have hNil := boolId_apps_bool_args_nil H hvPos hM hSyn hwf hI
  subst hNil; simp only [VExpr.apps, List.foldl_nil] at hI
  have hcl := envBoolId_closed
  have hwfB := ctxWfCastB_to_ctxWfB H bud envBoolId U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud envBoolId U v hcl hvPos hM hwfB
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud envBoolId U v hcl hvPos hM hSyn hwf hPi).hasTypeB_l
  obtain ⟨T2, h2, hS2⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud envBoolId U v hcl hvPos hM hSyn hwf hI).hasTypeB_l
  have hS12 := isDefEqB_type_uniq_wf H bud envBoolId U v hcl hvPos hM hSyn hwfB h1 h2
  have hSPiB := (hS1.symm InBound bud envBoolId U v hcl).trans_wf H bud envBoolId U v hcl hvPos
    hM hSyn hwfB (hS12.trans_wf H bud envBoolId U v hcl hvPos hM hSyn hwfB hS2)
  have hEv := hSPiB.gEval_eq H bud envBoolId U v hcl hvPos hM hS0.to_envRel
  have hMB : gBoolIdM H bud U v vNameBool ls = gBoolType H bud envBoolId U v := by
    simp [gBoolIdM, ne_myId_bool.symm, ne_boolRec_bool.symm, ne_boolTrue_bool.symm,
      ne_boolFalse_bool.symm]
  simp only [gEval, hMB] at hEv
  exact gPi_ne_gBoolType H bud envBoolId U v _ _ hEv

/-- Unconditional `sort_ind_disj` on `envBoolId` directly from `gEnvModel_boolId`! -/
theorem sort_ind_disj_boolId {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud envBoolId U v (gBoolIdM H bud U v))
    (hSyn : DefEqsSynInvB InBound bud envBoolId)
    {Γ : List VExpr} {u' : VLevel} {I : VName} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ)
    (hInd : ∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = I ∧
      envBoolId.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hI : HasTypeCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
      (VExpr.apps (.const I ls) args)) : False := by
  obtain ⟨decl, d, hd, hNm, hcI⟩ := hInd
  obtain ⟨rfl, _, _, _⟩ := envBoolId_indConst_eq_bool hNm hcI
  have hNil := boolId_apps_bool_args_nil H hvPos hM hSyn hwf hI
  subst hNil; simp only [VExpr.apps, List.foldl_nil] at hI
  have hcl := envBoolId_closed
  have hwfB := ctxWfCastB_to_ctxWfB H bud envBoolId U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud envBoolId U v hcl hvPos hM hwfB
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud envBoolId U v hcl hvPos hM hSyn hwf hI).hasTypeB_l
  have hEv1 := (isDefEqB_sem_type_inv H bud envBoolId U v hcl hvPos hM hSyn h1
    hS0.to_envRel).1.2.1 u' rfl
  have hEv2 := hS1.gEval_eq H bud envBoolId U v hcl hvPos hM hS0.to_envRel
  have hMB : gBoolIdM H bud U v vNameBool ls = gBoolType H bud envBoolId U v := by
    simp [gBoolIdM, ne_myId_bool.symm, ne_boolRec_bool.symm, ne_boolTrue_bool.symm,
      ne_boolFalse_bool.symm]
  have hEq := hEv1.symm.trans hEv2
  simp only [gEval, hMB] at hEq
  exact gSort_ne_gBoolType H bud envBoolId U v (.succ u') hEq

/-- Unconditional `quot_inj` on `envBoolId` (`envBoolId` has no `Quot`). -/
theorem quot_inj_boolId {InBound : Nat → Prop} {bud : VBudget} {v : Nat → Nat}
    {U : Nat} {Γ : List VExpr} {_x : VExpr} {u1 u2 : VLevel} {α1 α2 r1 r2 : VExpr}
    (hQ : QuotInitialized envBoolId) :
    u1.Equiv u2 ∧
    IsDefEqCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ α1 α2 (.sort u1) ∧
    IsDefEqCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ r1 r2
      (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) := by
  have hne1 : vNameQuot ≠ vNameMyId := fun h => by
    injection h with _ h'; exact (by decide : "Quot" ≠ "myId") (String.toUTF8_toList_inj h')
  have hne2 : vNameQuot ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Quot" "Bool" "rec"
  have hne3 : vNameQuot ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Quot" "Bool" "true"
  have hne4 : vNameQuot ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Quot" "Bool" "false"
  have hne5 : vNameQuot ≠ vNameBool := fun h => by
    injection h with _ h'; exact (by decide : "Quot" ≠ "Bool") (String.toUTF8_toList_inj h')
  have hNone : envBoolId.constants vNameQuot = none := by
    rw [envBoolId_const_eq]; simp [hne1, hne2, hne3, hne4, hne5]
  have hSome := hQ.1
  rw [hNone] at hSome; cases hSome

/-- Unconditional `ind_inj` on `envBoolId` (`Bool` has `uvars = 0`, `numParams = 0`, no indices). -/
theorem ind_inj_boolId {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud envBoolId U v (gBoolIdM H bud U v))
    (hSyn : DefEqsSynInvB InBound bud envBoolId)
    {Γ : List VExpr} {x : VExpr} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
    {us1 us2 : List VLevel} {ps1 ps2 idxs1 idxs2 : List VExpr}
    (hwf : CtxWfCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ)
    (hc : envBoolId.constants (decl.types[d]'hd).name =
      some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hP1 : ps1.length = decl.numParams) (hI1 : idxs1.length = (decl.types[d]'hd).indices.length)
    (hP2 : ps2.length = decl.numParams) (hI2 : idxs2.length = (decl.types[d]'hd).indices.length)
    (hx1 : HasTypeCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us1) (ps1 ++ idxs1)))
    (hx2 : HasTypeCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us2) (ps2 ++ idxs2))) :
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ
        (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ
        (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := by
  obtain ⟨hNmB, hUv0, hNp0, hIdxNil⟩ := envBoolId_indConst_eq_bool rfl hc
  rw [hNmB] at hx1 hx2
  have hps1 : ps1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hidx1 : idxs1 = [] := List.eq_nil_of_length_eq_zero (by rw [hIdxNil] at hI1; exact hI1)
  have hps2 : ps2 = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hidx2 : idxs2 = [] := List.eq_nil_of_length_eq_zero (by rw [hIdxNil] at hI2; exact hI2)
  subst hps1; subst hidx1; subst hps2; subst hidx2
  simp only [List.append_nil, VExpr.apps, List.foldl_nil] at hx1 hx2
  have hcl := envBoolId_closed
  have hwfB := ctxWfCastB_to_ctxWfB H bud envBoolId U v hcl hvPos hM hSyn hwf
  have hLen0 : ∀ (ls : List VLevel),
      HasTypeCastB InBound bud envBoolId (fun _ _ _ _ _ _ => False) U v Γ x
        (.const vNameBool ls) → ls = [] := fun ls hx => by
    obtain ⟨_, _, hS⟩ :=
      (isDefEqCastB_to_isDefEqTopB H bud envBoolId U v hcl hvPos hM hSyn hwf hx).hasTypeB_l
    cases hS with
    | ofTy _ ht =>
      obtain ⟨_, _, _, hBoolTy⟩ := ht.symm.hasType_l
      have hConstLen : ∀ {Γ0 e1 e2 A0}, IsDefEqB InBound bud envBoolId U v Γ0 e1 e2 A0 →
          (e1 = .const vNameBool ls → ls.length = 0) ∧
          (e2 = .const vNameBool ls → ls.length = 0) := by
        intro Γ0 e1 e2 A0 hd; induction hd with
        | bvar _ | sortDF _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
        | @constDF _ c' ci' ls1 ls2 hc' hl1 hl2 _ _ _ _ =>
          refine ⟨fun h => by
            injection h with hcc hll; subst hcc; subst hll
            rw [envBoolId_const_bool] at hc'; injection hc' with hci; subst hci; exact hl1,
            fun h => by
            injection h with hcc hll; subst hcc; subst hll
            rw [envBoolId_const_bool] at hc'; injection hc' with hci; subst hci; exact hl2⟩
        | defeq _ _ _ _ ihe => exact ihe
        | @beta _ _ b _ _ _ _ _ _ _ _ ihb iha =>
          refine ⟨(fun h => by cases h), fun h => ?_⟩
          cases b with
          | bvar j =>
            cases j with
            | zero => simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at h
                      exact iha.1 h
            | succ _ => simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at h
                        cases h
          | const _ _ => simp only [VExpr.inst] at h; exact ihb.1 h
          | sort _ | app _ _ | lam _ _ | forallE _ _ => cases h
        | eta _ _ _ ihf _ => exact ⟨(fun h => by cases h), ihf.1⟩
        | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
        | @extra _ df ls' hdf _ _ _ =>
          rcases (envBoolId_defeqs_iff df).mp hdf with rfl | rfl | rfl
          · exact ⟨(fun h => by simp [boolIotaFalseDfB, VExpr.instL] at h),
                   (fun h => by simp [boolIotaFalseDfB, VExpr.instL] at h)⟩
          · exact ⟨(fun h => by simp [boolIotaTrueDfB, VExpr.instL] at h),
                   (fun h => by simp [boolIotaTrueDfB, VExpr.instL] at h)⟩
          · refine ⟨fun h => ?_, (fun h => by simp [vMyIdDf, vMyIdVal, VExpr.instL] at h)⟩
            simp only [vMyIdDf, VExpr.instL] at h; injection h with hnm _
            exact False.elim (ne_myId_bool hnm)
      exact List.eq_nil_of_length_eq_zero ((hConstLen hBoolTy).1 rfl)
  rw [hLen0 us1 hx1, hLen0 us2 hx2]
  exact ⟨.nil, (fun _ hi => nomatch hi), (fun _ hj => nomatch hj)⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gBool_iota_defeq_spec
#assert_std3 envBoolId_closed
#assert_std3 gBoolIdM
#assert_std3 gEnvModel_boolId
#assert_std3 defEqsSynInvB_boolId
#assert_std3 defEqsLamInvCastB_boolId
#assert_std3 pi_ind_disj_boolId
#assert_std3 sort_ind_disj_boolId
#assert_std3 quot_inj_boolId
#assert_std3 ind_inj_boolId

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
