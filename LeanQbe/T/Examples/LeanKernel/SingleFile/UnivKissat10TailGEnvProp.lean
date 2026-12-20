/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqSep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRecConst
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Steps 6–7 Master Combinator Module
(`Eq.{u}` & 4-Index `Prop` K-Target `NativeBinWp` / `vPropK4Decl`)
(`SingleFile/UnivKissat10TailGEnvProp`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) master hub re-exporting ALL Step 6
(`Eq.{u}`) combinators AND completing ALL Step 7 (`vPropK4Decl` / `vNativeBinWpDecl`) `GEnvModel`,
`DefEqsSynInvB`, and tag-separation (`hPiInd`, `hSortInd`, `hIndInj`) combinators:
- `gPropK4_iota_defeq_spec` & `gPropK4_k_defeq_spec` (full 10-conjunct `GEnvModel.defeq_ok`),
- `gPropK4_apps_eval_exact`, `gPropK4_pi_ind_disj`, `gPropK4_sort_ind_disj`, `gPropK4_ind_inj`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvProp

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqSep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRecConst

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvProp leaked arch imports: {arch.toList}"

public section

section PropK4DefEqAndSepSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-! ## 1. Full 10-Conjunct `GEnvModel.defeq_ok` for `cfg.iotaDf` & `cfg.kDf` -/

/-- Full 10-conjunct `GEnvModel.defeq_ok` specification for `cfg.iotaDf`! -/
theorem gPropK4_iota_defeq_spec {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (S : PropK4Sem H bud env U v cfg M)
    (hd : env.defeqs cfg.iotaDf)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    (hMC : M cfg.ctorNm [] = H.empty)
    {uE : VLevel} (hwE : uE.WF U) (hBEs : InBound (uE.eval v + 1))
    (hokR : bud.okConst cfg.indNm.mkRec [uE.eval v])
    (hokD : bud.okDefEq cfg.iotaDf [uE.eval v])
    (hMR : M cfg.indNm.mkRec [uE] = gPropK4RecVal H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3)
      (gEval H bud env U v M [] cfg.e0) (gEval H bud env U v M [] cfg.e1)
      (gEval H bud env U v M [] cfg.e2) (gEval H bud env U v M [] cfg.e3) uE)
    (hTy0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty0 (.sort (.succ .zero)))
    (hTy1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty1 (.sort (.succ .zero)))
    (hTy2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty2 (.sort (.succ .zero)))
    (hTy3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty3 (.sort (.succ .zero)))
    (he0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e0 cfg.ty0)
    (he1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e1 cfg.ty1)
    (he2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e2 cfg.ty2)
    (he3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e3 cfg.ty3) :
    gEval H bud env U v M [] (cfg.iotaDf.lhs.instL [uE]) =
      gEval H bud env U v M [] (cfg.iotaDf.rhs.instL [uE]) ∧
    (∃ u', u'.WF U ∧ InBound (u'.eval v) ∧
      H.mem (gEval H bud env U v M [] (cfg.iotaDf.type.instL [uE])) (gSortCar H bud env U v u')) ∧
    GTypeSem H bud env U v M [] (cfg.iotaDf.type.instL [uE]) ∧
    H.mem (gEval H bud env U v M [] (cfg.iotaDf.lhs.instL [uE]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (cfg.iotaDf.type.instL [uE]))) ∧
    (∀ l, l.WF U → InBound (l.eval v) →
      H.mem (gEval H bud env U v M [] (cfg.iotaDf.lhs.instL [uE])) (gSortCar H bud env U v l) →
      GTypeSem H bud env U v M [] (cfg.iotaDf.lhs.instL [uE]) ∧
      GTypeSem H bud env U v M [] (cfg.iotaDf.rhs.instL [uE])) ∧
    (∀ A B, cfg.iotaDf.lhs.instL [uE] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (cfg.iotaDf.lhs.instL [uE]) Δ []) ∧
    (∀ A B, cfg.iotaDf.rhs.instL [uE] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (cfg.iotaDf.rhs.instL [uE]) Δ []) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (cfg.iotaDf.type.instL [uE]) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (cfg.iotaDf.type.instL [uE]))
      (gEval H bud env U v M [] (cfg.iotaDf.lhs.instL [uE])) Δ (cfg.iotaDf.lhs.instL [uE])) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (cfg.iotaDf.type.instL [uE]))
      (gEval H bud env U v M [] (cfg.iotaDf.rhs.instL [uE])) Δ (cfg.iotaDf.rhs.instL [uE])) := by
  let T0 := gEval H bud env U v M [] cfg.ty0; let T1 := gEval H bud env U v M [] cfg.ty1
  let T2 := gEval H bud env U v M [] cfg.ty2; let T3 := gEval H bud env U v M [] cfg.ty3
  let v0 := gEval H bud env U v M [] cfg.e0; let v1 := gEval H bud env U v M [] cfg.e1
  let v2 := gEval H bud env U v M [] cfg.e2; let v3 := gEval H bud env U v M [] cfg.e3
  let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero (.succ uE)))))
  have hwMot : uMot.WF U := ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩⟩⟩
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBMot := inBound_imax H hB1 (inBound_imax H hB1 (inBound_imax H hB1
    (inBound_imax H hB1 (inBound_imax H hB0 hBEs'))))
  have hBim2 := inBound_imax H hBE hBE; have hBtop := inBound_imax H hBMot hBim2
  have hI0 := vExpr_instL_wf00 S.wf.ty0.1; have hI1 := vExpr_instL_wf00 S.wf.ty1.1
  have hI2 := vExpr_instL_wf00 S.wf.ty2.1; have hI3 := vExpr_instL_wf00 S.wf.ty3.1
  have hIe0 := vExpr_instL_wf00 S.wf.e0.1; have hIe1 := vExpr_instL_wf00 S.wf.e1.1
  have hIe2 := vExpr_instL_wf00 S.wf.e2.1; have hIe3 := vExpr_instL_wf00 S.wf.e3.1
  have hIne0 := vExpr_inst_wf00 S.wf.e0.2; have hIne1 := vExpr_inst_wf00 S.wf.e1.2
  have hIne2 := vExpr_inst_wf00 S.wf.e2.2; have hIne3 := vExpr_inst_wf00 S.wf.e3.2
  have hSe0 := vExprInstSub_closed0 S.wf.e0.2; have hSe1 := vExprInstSub_closed0 S.wf.e1.2
  have hSe2 := vExprInstSub_closed0 S.wf.e2.2; have hSe3 := vExprInstSub_closed0 S.wf.e3.2
  have hLc : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hEv0 : ∀ ρ, gEval H bud env U v M ρ cfg.ty0 = T0 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty0.2 ρ
  have hEv1 : ∀ ρ, gEval H bud env U v M ρ cfg.ty1 = T1 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty1.2 ρ
  have hEv2 : ∀ ρ, gEval H bud env U v M ρ cfg.ty2 = T2 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty2.2 ρ
  have hEv3 : ∀ ρ, gEval H bud env U v M ρ cfg.ty3 = T3 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty3.2 ρ
  have hEve0 : ∀ ρ, gEval H bud env U v M ρ cfg.e0 = v0 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e0.2 ρ
  have hEve1 : ∀ ρ, gEval H bud env U v M ρ cfg.e1 = v1 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e1.2 ρ
  have hEve2 : ∀ ρ, gEval H bud env U v M ρ cfg.e2 = v2 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e2.2 ρ
  have hEve3 : ∀ ρ, gEval H bud env U v M ρ cfg.e3 = v3 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e3.2 ρ
  have hEvApp : ∀ x0 x1 x2 x3,
      H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      gEval H bud env U v M [x3, x2, x1, x0] cfg.app4 =
        gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3 :=
          fun x0 x1 x2 x3 h0 h1 h2 h3 => by
    simp only [PropK4Cfg.app4, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hMI, gPropK4Val]
    dsimp only [T0, T1, T2, T3] at h0 h1 h2 h3
    rw [gApp_gLam H bud env U v h0, gApp_gLam H bud env U v h1, gApp_gLam H bud env U v h2,
      gApp_gLam H bud env U v h3]
  have hEvMot : gEval H bud env U v M [] (cfg.motTy uE) =
      gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE := by
    simp only [PropK4Cfg.motTy, gEval, hEv1, hEv2, hEv3]; unfold gPropK4MotTy
    exact gPi_congr H bud env U v fun x0 h0 => gPi_congr H bud env U v fun x1 h1 =>
      gPi_congr H bud env U v fun x2 h2 => gPi_congr H bud env U v fun x3 h3 => by
        rw [hEvApp x0 x1 x2 x3 h0 h1 h2 h3]
  have hEvMin : ∀ mot, gEval H bud env U v M [mot] cfg.minTy =
      gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty := fun mot => by
    simp [PropK4Cfg.minTy, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3, hMC]
  let eR2 : VExpr := VExpr.apps (.bvar 1) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]
  let eT2 : VExpr := .forallE cfg.minTy eR2
  have htyEq : cfg.iotaDf.type.instL [uE] = .forallE (cfg.motTy uE) eT2 := by
    simp [PropK4Cfg.iotaDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4, eT2, eR2,
      VExpr.apps, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3]
  have hRhsEq : cfg.iotaDf.rhs.instL [uE] = .lam (cfg.motTy uE) (.lam cfg.minTy (.bvar 0)) := by
    simp [PropK4Cfg.iotaDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4,
      VExpr.apps, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3]
  obtain ⟨hMotM, hAppM, hMotAppSyn⟩ := gPropK4Mot_aux H bud env U v hcl hvPos S hwE hBEs
  have hP2 : ∀ mot, H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm
        T0 T1 T2 T3 uE)) →
      H.mem (gEval H bud env U v M [mot] eT2) (gSortCar H bud env U v (.imax uE uE)) ∧
      GTypeSem H bud env U v M [mot] eT2 := fun mot hm => by
    have hH0M := hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3
    have h := gPi_step_spec H bud env U v hcl hvPos (u := uE) (w := uE) hwE hwE hBE hBE
      (M := M) (ρ := [mot]) (A := cfg.minTy) (B := eR2) (by rw [hEvMin]; exact hH0M)
      (fun _ _ => by simpa [eR2, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3, hMC] using hH0M)
      (fun _ _ => ⟨uE, hwE, hBE,
        by simpa [eR2, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3, hMC] using hH0M⟩)
    exact ⟨h.1, h.2.1⟩
  have hP1 := gPi_step_spec H bud env U v hcl hvPos (u := uMot) (w := .imax uE uE)
    hwMot ⟨hwE, hwE⟩ hBMot hBim2 (M := M) (ρ := []) (A := cfg.motTy uE) (B := eT2)
    (by rw [hEvMot]; exact hMotM)
    (fun mot hm => by rw [hEvMot] at hm; exact (hP2 mot hm).1)
    (fun mot hm => by rw [hEvMot] at hm; exact (hP2 mot hm).2)
  have hEqSem : gEval H bud env U v M [] (cfg.iotaDf.lhs.instL [uE]) =
      gEval H bud env U v M [] (cfg.iotaDf.rhs.instL [uE]) := by
    have hLhsEq : cfg.iotaDf.lhs.instL [uE] = .lam (cfg.motTy uE) (.lam cfg.minTy
        (VExpr.apps (.const cfg.indNm.mkRec [uE])
          [.bvar 1, .bvar 0, cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []])) := by
      simp [PropK4Cfg.iotaDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4,
        VExpr.apps, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3]
    rw [hLhsEq, hRhsEq]
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hEvMot, hMR, hMC,
      hEve0, hEve1, hEve2, hEve3]
    refine gLam_congr H bud env U v fun mot hm => ?_
    rw [hEvMin mot]
    refine gLam_congr H bud env U v fun h0 hh0 => ?_
    unfold gPropK4RecVal
    dsimp only [T0, T1, T2, T3, v0, v1, v2, v3] at hm hh0 ⊢
    have hC0 : H.mem H.empty (gEffCar H bud env U v (gPropK4App H bud env U v cfg.indNm
        (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
        (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3)
        (gEval H bud env U v M [] cfg.e0) (gEval H bud env U v M [] cfg.e1)
        (gEval H bud env U v M [] cfg.e2) (gEval H bud env U v M [] cfg.e3))) := by
      rw [gEffCar_gPropK4App H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3, H.mem_singleton]
    rw [gApp_gLam H bud env U v hm, gApp_gLam H bud env U v hh0,
      gApp_gLam H bud env U v S.hV0, gApp_gLam H bud env U v S.hV1,
      gApp_gLam H bud env U v S.hV2, gApp_gLam H bud env U v S.hV3,
      gApp_gLam H bud env U v hC0, ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
  have hMemR : H.mem (gEval H bud env U v M [] (cfg.iotaDf.rhs.instL [uE]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (cfg.iotaDf.type.instL [uE]))) := by
    rw [htyEq, hRhsEq]
    simp only [gEval, hEvMot]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := uMot) (w := .imax uE uE)
      hwMot ⟨hwE, hwE⟩ hBMot hBim2 hMotM (fun mot hm => (hP2 mot hm).1) fun mot hm => ?_
    have hH0M := hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3
    have hEq2 : gEval H bud env U v M [mot] eT2 = gPi H bud env U v
        (gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty)
        (fun _ => gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty) := by
      simp [eT2, eR2, VExpr.apps, gEval, hEvMin, hEve0, hEve1, hEve2, hEve3, hMC]
    rw [hEq2, hEvMin mot]
    exact gLam_mem_gPi H bud env U v hcl hvPos (u := uE) (w := uE) hwE hwE hBE hBE
      hH0M (fun _ _ => hH0M) (fun _ hh0 => hh0)
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] (cfg.iotaDf.type.instL [uE]) Δ [] := fun Δ => by
    rw [htyEq]
    have hClM : (cfg.motTy uE).ClosedN 0 :=
      ⟨S.wf.ty0.2, VExpr.closedN_mono (Nat.zero_le 1) S.wf.ty1.2,
       VExpr.closedN_mono (Nat.zero_le 2) S.wf.ty2.2,
       VExpr.closedN_mono (Nat.zero_le 3) S.wf.ty3.2,
       by simp [PropK4Cfg.app4, VExpr.apps, VExpr.ClosedN]⟩
    have hCl2 : eT2.ClosedN 1 := by
      simp [eT2, eR2, PropK4Cfg.minTy, VExpr.apps, VExpr.ClosedN,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.e0.2,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.e1.2,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.e2.2,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.e3.2]
    refine hP1.2.2 Δ [] hCl2
      (by rw [hEvMot, instSub_closed hClM]
          exact gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE
            (VLevel.equiv_refl _) hBEs Δ)
      fun pre1 Δ1 mot em _ hm rm => ?_
    rw [hEvMot] at hm rm
    have hH0M := hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3
    have hS2 := gPi_step_spec H bud env U v hcl hvPos (u := uE) (w := uE) hwE hwE hBE hBE
      (M := M) (ρ := [mot]) (A := cfg.minTy) (B := eR2) (by rw [hEvMin]; exact hH0M)
      (fun _ _ => by simpa [eR2, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3, hMC] using hH0M)
      (fun _ _ => ⟨uE, hwE, hBE,
        by simpa [eR2, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3, hMC] using hH0M⟩)
    refine hS2.2.2 Δ1 [em] hCl2.2 ?_ fun pre2 Δ2 h0 eh0 hcc2 _ _ => ?_
    · rw [hEvMin]
      simpa [PropK4Cfg.minTy, VExpr.apps, vExprInstSub, hSe0, hSe1, hSe2, hSe3,
        VExpr.liftN_zero] using hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm
          (S.hR0 Δ1) (S.hR1 Δ1) (S.hR2 Δ1) (S.hR3 Δ1) (gPropK4Ctor_rel_self H bud env U v hcl S Δ1)
    · have rm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc2 rm
      simpa [gSpineSyn, eR2, VExpr.apps, gEval, vExprInstSub, hSe0, hSe1, hSe2, hSe3,
        hEve0, hEve1, hEve2, hEve3, hMC, VExpr.liftN_zero] using
        hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm2
          (S.hR0 Δ2) (S.hR1 Δ2) (S.hR2 Δ2) (S.hR3 Δ2) (gPropK4Ctor_rel_self H bud env U v hcl S Δ2)
  refine gDefEq_all10_of_pi_core H bud env U v hcl hvPos hd rfl (by simp [hwE])
    (by simpa using hokD) (u := .imax uMot (.imax uE uE)) ⟨hwMot, ⟨hwE, hwE⟩⟩ hBtop
    (by rw [htyEq]; rfl) (htyEq ▸ hP1.1) (htyEq ▸ hP1.2.1) hSp hEqSem hMemR ?_
    (fun _ _ h => by simp [PropK4Cfg.iotaDf, VExpr.instL] at h)
    (fun _ _ h => by simp [PropK4Cfg.iotaDf, VExpr.instL] at h)
  intro Δ
  have hTyRhs : ∀ Δ', HasTypeB InBound bud env U v Δ'
      (.lam (cfg.motTy uE) (.lam cfg.minTy (.bvar 0))) (.forallE (cfg.motTy uE) eT2) := fun Δ' => by
    obtain ⟨hM', hH', _, _, hIR', _, _⟩ :=
      vPropK4Decl_bodies_hasTypeB H bud env U v S.wf S.hcI S.hcC S.hcR S.hokI S.hokC hwE hBEs hokR
        hTy0 hTy1 hTy2 hTy3 he0 he1 he2 he3 Δ'
    exact .lamDF hBMot hM' (.lamDF hBE hH' hIR')
  have hSp' : ∀ Δ', gSpineSyn H bud env U v M [] (.forallE (cfg.motTy uE) eT2) Δ' [] :=
    fun Δ' => htyEq ▸ hSp Δ'
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] (.forallE (cfg.motTy uE) eT2))) Δ
      (.forallE (cfg.motTy uE) eT2) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBtop hP1.1) (hSp' Δ)
    have hclT : (VExpr.forallE (cfg.motTy uE) eT2).ClosedN 0 :=
      htyEq ▸ VExpr.closedN_instL (hcl.2 _ hd).2.2.2
    rwa [instSub_closed hclT] at h1
  have hLiftRhs : ∀ n, (VExpr.lam (cfg.motTy uE) (.lam cfg.minTy (.bvar 0))).liftN n 0 =
      .lam (cfg.motTy uE) (.lam cfg.minTy (.bvar 0)) := fun n =>
    VExpr.liftN_closed (hRhsEq ▸ VExpr.closedN_instL (hcl.2 _ hd).2.1.2)
  have hAppLift : ∀ (f a : VExpr) (n : Nat), (VExpr.app f a).liftN n 0 =
      .app (f.liftN n 0) (a.liftN n 0) := fun _ _ _ => rfl
  rw [htyEq, hRhsEq] at hMemR ⊢
  rw [show gEval H bud env U v M [] (.forallE (cfg.motTy uE) eT2) =
      gPi H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)
        (fun mot => gEval H bud env U v M [mot] eT2) from by
          simp [gEval, hEvMot]] at hSynTop hMemR ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := uMot) (w := .imax uE uE) hwMot ⟨hwE, hwE⟩
    hBMot hBim2 hMotM (fun mot hm => (hP2 mot hm).1) hMemR
    ⟨_, by simpa [gSyn_gPi] using hSynTop, hTyRhs Δ⟩ fun pre1 Δ1 mot em _ hm rm => ?_
  have hM2 := gApp_mem_gPi H bud env U v hcl hvPos (u := uMot) (w := .imax uE uE) hwMot ⟨hwE, hwE⟩
    hBMot hBim2 hMotM (fun mot0 hm0 => (hP2 mot0 hm0).1) hMemR hm
  have hSp2 := (hSp' Δ1).2.2 [] Δ1 mot em (.refl _) (by rw [hEvMot]; exact hm)
    (by rw [hEvMot]; exact rm)
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim2 (hP2 mot hm).1) hSp2
  have hmT1 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ1)
  have hApp1 := IsDefEqB.appDF (hTyRhs Δ1) hmT1
  simp [eT2, eR2, PropK4Cfg.minTy, VExpr.apps, VExpr.inst, VExpr.liftN_zero,
    hIne0, hIne1, hIne2, hIne3] at hApp1
  have hEv1 : gApp H (gEval H bud env U v M [] (.lam (cfg.motTy uE) (.lam cfg.minTy (.bvar 0))))
      mot = gLam H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty)
        fun h0 => h0 := by
    simp only [gEval, hEvMot]; rw [gApp_gLam H bud env U v hm, hEvMin mot]; rfl
  rw [hEv1] at hM2 ⊢
  have hH0M := hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3
  have hEq2 : gEval H bud env U v M [mot] eT2 = gPi H bud env U v
      (gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty)
      (fun _ => gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty) := by
    simp [eT2, eR2, VExpr.apps, gEval, hEvMin, hEve0, hEve1, hEve2, hEve3, hMC]
  rw [hEq2] at hM2 hSyn2 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := uE) (w := uE) hwE hwE hBE hBE
    hH0M (fun _ _ => hH0M) hM2
    ⟨_, by simpa [gSyn_gPi, eT2, eR2, PropK4Cfg.minTy, VExpr.apps, vExprInstSub,
          hSe0, hSe1, hSe2, hSe3, VExpr.liftN_zero] using hSyn2,
      by rw [hLiftRhs]; simpa [HasTypeB, PropK4Cfg.minTy, VExpr.apps] using hApp1⟩
    fun pre2 Δ2 h0 eh0 hcc2 hh0 rh0 => ?_
  rw [gApp_gLam H bud env U v hh0]
  have rm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc2 rm
  have hmT2 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm2
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ2)
  have hSynTarget := hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm2 (S.hR0 Δ2) (S.hR1 Δ2) (S.hR2 Δ2)
    (S.hR3 Δ2) (gPropK4Ctor_rel_self H bud env U v hcl S Δ2)
  have hhT2 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 rh0 hSynTarget
  obtain ⟨hM2', hH2', _, _, hIR2', _, _⟩ :=
    vPropK4Decl_bodies_hasTypeB H bud env U v S.wf S.hcI S.hcC S.hcR S.hokI S.hokC hwE hBEs hokR
      hTy0 hTy1 hTy2 hTy3 he0 he1 he2 he3 Δ2
  have hL1' := IsDefEqB.lamDF hBE hH2' hIR2'
  have hB1 := IsDefEqB.beta hBMot hM2' hL1' hmT2
  have hH2s := IsDefEqB.subst0 hcl hmT2 hH2'
  have hIR2s := IsDefEqB.subst hcl (.succ (.zero hmT2)) hIR2'
  simp [PropK4Cfg.minTy, VExpr.apps, VExpr.inst, VExpr.liftN_zero,
    hIne0, hIne1, hIne2, hIne3] at hB1 hH2s hIR2s
  have hB2 := IsDefEqB.beta hBE hH2s hIR2s (by simpa [HasTypeB, VExpr.apps] using hhT2)
  simp [VExpr.inst, VExpr.liftN_zero, hIne0, hIne1, hIne2, hIne3, hLc] at hB2
  have h12 := IsDefEqB.trans
    (by simpa [VExpr.inst, VExpr.liftN_zero, hIne0, hIne1, hIne2, hIne3, hLc] using
      IsDefEqB.appDF hB1 (by simpa [HasTypeB, VExpr.apps] using hhT2)) hB2
  have hRel := gBool_rel_closed_isDefEqB_aux H bud env U v hBE hH0M hh0 rh0
    (by simpa [VExpr.apps] using hSynTarget) (.symm h12)
  simp only [hAppLift, hLiftRhs]
  simpa only [PropK4Cfg.minTy, VExpr.apps, List.foldl_cons, List.foldl_nil] using hRel

/-- Full 10-conjunct `GEnvModel.defeq_ok` specification for `cfg.kDf`! -/
theorem gPropK4_k_defeq_spec {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (S : PropK4Sem H bud env U v cfg M)
    (hd : env.defeqs cfg.kDf)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    (hMC : M cfg.ctorNm [] = H.empty)
    {uE : VLevel} (hwE : uE.WF U) (hBEs : InBound (uE.eval v + 1))
    (hokR : bud.okConst cfg.indNm.mkRec [uE.eval v])
    (hokD : bud.okDefEq cfg.kDf [uE.eval v])
    (hMR : M cfg.indNm.mkRec [uE] = gPropK4RecVal H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3)
      (gEval H bud env U v M [] cfg.e0) (gEval H bud env U v M [] cfg.e1)
      (gEval H bud env U v M [] cfg.e2) (gEval H bud env U v M [] cfg.e3) uE)
    (hTy0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty0 (.sort (.succ .zero)))
    (hTy1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty1 (.sort (.succ .zero)))
    (hTy2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty2 (.sort (.succ .zero)))
    (hTy3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty3 (.sort (.succ .zero)))
    (he0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e0 cfg.ty0)
    (he1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e1 cfg.ty1)
    (he2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e2 cfg.ty2)
    (he3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e3 cfg.ty3) :
    gEval H bud env U v M [] (cfg.kDf.lhs.instL [uE]) =
      gEval H bud env U v M [] (cfg.kDf.rhs.instL [uE]) ∧
    (∃ u', u'.WF U ∧ InBound (u'.eval v) ∧
      H.mem (gEval H bud env U v M [] (cfg.kDf.type.instL [uE])) (gSortCar H bud env U v u')) ∧
    GTypeSem H bud env U v M [] (cfg.kDf.type.instL [uE]) ∧
    H.mem (gEval H bud env U v M [] (cfg.kDf.lhs.instL [uE]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (cfg.kDf.type.instL [uE]))) ∧
    (∀ l, l.WF U → InBound (l.eval v) →
      H.mem (gEval H bud env U v M [] (cfg.kDf.lhs.instL [uE])) (gSortCar H bud env U v l) →
      GTypeSem H bud env U v M [] (cfg.kDf.lhs.instL [uE]) ∧
      GTypeSem H bud env U v M [] (cfg.kDf.rhs.instL [uE])) ∧
    (∀ A B, cfg.kDf.lhs.instL [uE] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (cfg.kDf.lhs.instL [uE]) Δ []) ∧
    (∀ A B, cfg.kDf.rhs.instL [uE] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (cfg.kDf.rhs.instL [uE]) Δ []) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (cfg.kDf.type.instL [uE]) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (cfg.kDf.type.instL [uE]))
      (gEval H bud env U v M [] (cfg.kDf.lhs.instL [uE])) Δ (cfg.kDf.lhs.instL [uE])) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (cfg.kDf.type.instL [uE]))
      (gEval H bud env U v M [] (cfg.kDf.rhs.instL [uE])) Δ (cfg.kDf.rhs.instL [uE])) := by
  let T0 := gEval H bud env U v M [] cfg.ty0; let T1 := gEval H bud env U v M [] cfg.ty1
  let T2 := gEval H bud env U v M [] cfg.ty2; let T3 := gEval H bud env U v M [] cfg.ty3
  let v0 := gEval H bud env U v M [] cfg.e0; let v1 := gEval H bud env U v M [] cfg.e1
  let v2 := gEval H bud env U v M [] cfg.e2; let v3 := gEval H bud env U v M [] cfg.e3
  let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero (.succ uE)))))
  have hwMot : uMot.WF U := ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩⟩⟩
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBMot := inBound_imax H hB1 (inBound_imax H hB1 (inBound_imax H hB1
    (inBound_imax H hB1 (inBound_imax H hB0 hBEs'))))
  have hBim3 := inBound_imax H hB0 hBE; have hBim2 := inBound_imax H hBE hBim3
  have hBtop := inBound_imax H hBMot hBim2
  have hI0 := vExpr_instL_wf00 S.wf.ty0.1; have hI1 := vExpr_instL_wf00 S.wf.ty1.1
  have hI2 := vExpr_instL_wf00 S.wf.ty2.1; have hI3 := vExpr_instL_wf00 S.wf.ty3.1
  have hIe0 := vExpr_instL_wf00 S.wf.e0.1; have hIe1 := vExpr_instL_wf00 S.wf.e1.1
  have hIe2 := vExpr_instL_wf00 S.wf.e2.1; have hIe3 := vExpr_instL_wf00 S.wf.e3.1
  have hIne0 := vExpr_inst_wf00 S.wf.e0.2; have hIne1 := vExpr_inst_wf00 S.wf.e1.2
  have hIne2 := vExpr_inst_wf00 S.wf.e2.2; have hIne3 := vExpr_inst_wf00 S.wf.e3.2
  have hSe0 := vExprInstSub_closed0 S.wf.e0.2; have hSe1 := vExprInstSub_closed0 S.wf.e1.2
  have hSe2 := vExprInstSub_closed0 S.wf.e2.2; have hSe3 := vExprInstSub_closed0 S.wf.e3.2
  have hLc : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hLc2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hEv0 : ∀ ρ, gEval H bud env U v M ρ cfg.ty0 = T0 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty0.2 ρ
  have hEv1 : ∀ ρ, gEval H bud env U v M ρ cfg.ty1 = T1 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty1.2 ρ
  have hEv2 : ∀ ρ, gEval H bud env U v M ρ cfg.ty2 = T2 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty2.2 ρ
  have hEv3 : ∀ ρ, gEval H bud env U v M ρ cfg.ty3 = T3 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty3.2 ρ
  have hEve0 : ∀ ρ, gEval H bud env U v M ρ cfg.e0 = v0 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e0.2 ρ
  have hEve1 : ∀ ρ, gEval H bud env U v M ρ cfg.e1 = v1 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e1.2 ρ
  have hEve2 : ∀ ρ, gEval H bud env U v M ρ cfg.e2 = v2 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e2.2 ρ
  have hEve3 : ∀ ρ, gEval H bud env U v M ρ cfg.e3 = v3 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e3.2 ρ
  have hEvApp : ∀ x0 x1 x2 x3,
      H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      gEval H bud env U v M [x3, x2, x1, x0] cfg.app4 =
        gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3 :=
          fun x0 x1 x2 x3 h0 h1 h2 h3 => by
    simp only [PropK4Cfg.app4, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hMI, gPropK4Val]
    dsimp only [T0, T1, T2, T3] at h0 h1 h2 h3
    rw [gApp_gLam H bud env U v h0, gApp_gLam H bud env U v h1, gApp_gLam H bud env U v h2,
      gApp_gLam H bud env U v h3]
  have hEvMot : gEval H bud env U v M [] (cfg.motTy uE) =
      gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE := by
    simp only [PropK4Cfg.motTy, gEval, hEv1, hEv2, hEv3]; unfold gPropK4MotTy
    exact gPi_congr H bud env U v fun x0 h0 => gPi_congr H bud env U v fun x1 h1 =>
      gPi_congr H bud env U v fun x2 h2 => gPi_congr H bud env U v fun x3 h3 => by
        rw [hEvApp x0 x1 x2 x3 h0 h1 h2 h3]
  have hEvMin : ∀ mot, gEval H bud env U v M [mot] cfg.minTy =
      gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty := fun mot => by
    simp [PropK4Cfg.minTy, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3, hMC]
  have hEvCtor : ∀ ρ, gEval H bud env U v M ρ cfg.ctorTy =
      gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3 := fun ρ => by
    simp only [PropK4Cfg.ctorTy, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval,
      hMI, gPropK4Val, hEve0, hEve1, hEve2, hEve3]
    dsimp only [T0, T1, T2, T3, v0, v1, v2, v3]
    rw [gApp_gLam H bud env U v S.hV0, gApp_gLam H bud env U v S.hV1,
      gApp_gLam H bud env U v S.hV2, gApp_gLam H bud env U v S.hV3]
  have hAppVM := (gPropK4App_mem_gSortCar H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3).2.2
  have hAppVC := gEffCar_gPropK4App H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3
  let eR3 : VExpr := VExpr.apps (.bvar 2) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .bvar 0]
  let eT3 : VExpr := .forallE cfg.ctorTy eR3
  let eT2 : VExpr := .forallE cfg.minTy eT3
  have htyEq : cfg.kDf.type.instL [uE] = .forallE (cfg.motTy uE) eT2 := by
    simp [PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.app4,
      eT2, eT3, eR3, VExpr.apps, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3, hIe0, hIe1,
      hIe2, hIe3]
  have hRhsEq : cfg.kDf.rhs.instL [uE] =
      .lam (cfg.motTy uE) (.lam cfg.minTy (.lam cfg.ctorTy (.bvar 1))) := by
    simp [PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.app4,
      VExpr.apps, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3]
  obtain ⟨hMotM, hAppM, hMotAppSyn⟩ := gPropK4Mot_aux H bud env U v hcl hvPos S hwE hBEs
  have hP3 : ∀ mot h0, H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm
        T0 T1 T2 T3 uE)) →
      H.mem (gEval H bud env U v M [h0, mot] eT3) (gSortCar H bud env U v (.imax .zero uE)) ∧
      GTypeSem H bud env U v M [h0, mot] eT3 := fun mot h0 hm => by
    have hH0M := hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE
      (M := M) (ρ := [h0, mot]) (A := cfg.ctorTy) (B := eR3) (by rw [hEvCtor]; exact hAppVM)
      (fun q hq => by
        rw [hEvCtor, hAppVC, H.mem_singleton] at hq; subst hq
        simpa [eR3, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3] using hH0M)
      (fun q hq => by
        rw [hEvCtor, hAppVC, H.mem_singleton] at hq; subst hq
        exact ⟨uE, hwE, hBE,
          by simpa [eR3, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3] using hH0M⟩)
    exact ⟨h.1, h.2.1⟩
  have hP2 : ∀ mot, H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm
        T0 T1 T2 T3 uE)) →
      H.mem (gEval H bud env U v M [mot] eT2) (gSortCar H bud env U v (.imax uE (.imax .zero uE))) ∧
      GTypeSem H bud env U v M [mot] eT2 := fun mot hm => by
    have hH0M := hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3
    have h := gPi_step_spec H bud env U v hcl hvPos (u := uE) (w := .imax .zero uE)
      hwE ⟨trivial, hwE⟩ hBE hBim3 (M := M) (ρ := [mot]) (A := cfg.minTy) (B := eT3)
      (by rw [hEvMin]; exact hH0M) (fun h0 _ => (hP3 mot h0 hm).1) (fun h0 _ => (hP3 mot h0 hm).2)
    exact ⟨h.1, h.2.1⟩
  have hP1 := gPi_step_spec H bud env U v hcl hvPos (u := uMot) (w := .imax uE (.imax .zero uE))
    hwMot ⟨hwE, ⟨trivial, hwE⟩⟩ hBMot hBim2 (M := M) (ρ := []) (A := cfg.motTy uE) (B := eT2)
    (by rw [hEvMot]; exact hMotM)
    (fun mot hm => by rw [hEvMot] at hm; exact (hP2 mot hm).1)
    (fun mot hm => by rw [hEvMot] at hm; exact (hP2 mot hm).2)
  have hEqSem : gEval H bud env U v M [] (cfg.kDf.lhs.instL [uE]) =
      gEval H bud env U v M [] (cfg.kDf.rhs.instL [uE]) := by
    have hLhsEq : cfg.kDf.lhs.instL [uE] = .lam (cfg.motTy uE) (.lam cfg.minTy (.lam cfg.ctorTy
        (VExpr.apps (.const cfg.indNm.mkRec [uE])
          [.bvar 2, .bvar 1, cfg.e0, cfg.e1, cfg.e2, cfg.e3, .bvar 0]))) := by
      simp [PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.app4,
        VExpr.apps, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3]
    rw [hLhsEq, hRhsEq]
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hEvMot, hMR,
      hEve0, hEve1, hEve2, hEve3]
    refine gLam_congr H bud env U v fun mot hm => ?_
    rw [hEvMin mot]
    refine gLam_congr H bud env U v fun h0 hh0 => ?_
    rw [hEvCtor [h0, mot]]
    refine gLam_congr H bud env U v fun q hq => ?_
    unfold gPropK4RecVal
    dsimp only [T0, T1, T2, T3, v0, v1, v2, v3] at hm hh0 hq ⊢
    rw [gApp_gLam H bud env U v hm, gApp_gLam H bud env U v hh0,
      gApp_gLam H bud env U v S.hV0, gApp_gLam H bud env U v S.hV1,
      gApp_gLam H bud env U v S.hV2, gApp_gLam H bud env U v S.hV3,
      gApp_gLam H bud env U v hq, ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
  have hMemR : H.mem (gEval H bud env U v M [] (cfg.kDf.rhs.instL [uE]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (cfg.kDf.type.instL [uE]))) := by
    rw [htyEq, hRhsEq]
    simp only [gEval, hEvMot]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := uMot) (w := .imax uE (.imax .zero uE))
      hwMot ⟨hwE, ⟨trivial, hwE⟩⟩ hBMot hBim2 hMotM (fun mot hm => (hP2 mot hm).1) fun mot hm => ?_
    have hH0M := hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3
    have hEq2 : gEval H bud env U v M [mot] eT2 = gPi H bud env U v
        (gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty)
        (fun h0 => gEval H bud env U v M [h0, mot] eT3) := by simp [eT2, gEval, hEvMin]
    rw [hEq2, hEvMin mot]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := uE) (w := .imax .zero uE) hwE ⟨trivial, hwE⟩
      hBE hBim3 hH0M (fun h0 _ => (hP3 mot h0 hm).1) fun h0 hh0 => ?_
    have hEq3 : gEval H bud env U v M [h0, mot] eT3 = gPi H bud env U v
        (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3)
        (fun q => gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) q) := by
      simp [eT3, eR3, VExpr.apps, gEval, hEvCtor, hEve0, hEve1, hEve2, hEve3]
    rw [hEq3, hEvCtor [h0, mot]]
    exact gLam_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE hAppVM
      (fun q hq => by rw [hAppVC, H.mem_singleton] at hq; subst hq; exact hH0M)
      (fun q hq => by rw [hAppVC, H.mem_singleton] at hq; subst hq; exact hh0)
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] (cfg.kDf.type.instL [uE]) Δ [] := fun Δ => by
    rw [htyEq]
    have hClM : (cfg.motTy uE).ClosedN 0 :=
      ⟨S.wf.ty0.2, VExpr.closedN_mono (Nat.zero_le 1) S.wf.ty1.2,
       VExpr.closedN_mono (Nat.zero_le 2) S.wf.ty2.2,
       VExpr.closedN_mono (Nat.zero_le 3) S.wf.ty3.2,
       by simp [PropK4Cfg.app4, VExpr.apps, VExpr.ClosedN]⟩
    have hCl2 : eT2.ClosedN 1 := by
      simp [eT2, eT3, eR3, PropK4Cfg.minTy, PropK4Cfg.ctorTy, VExpr.apps, VExpr.ClosedN,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.e0.2,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.e1.2,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.e2.2,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.e3.2]
    refine hP1.2.2 Δ [] hCl2
      (by rw [hEvMot, instSub_closed hClM]
          exact gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE
            (VLevel.equiv_refl _) hBEs Δ)
      fun pre1 Δ1 mot em _ hm rm => ?_
    rw [hEvMot] at hm rm
    have hH0M := hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3
    have hS2 := gPi_step_spec H bud env U v hcl hvPos (u := uE) (w := .imax .zero uE)
      hwE ⟨trivial, hwE⟩ hBE hBim3 (M := M) (ρ := [mot]) (A := cfg.minTy) (B := eT3)
      (by rw [hEvMin]; exact hH0M) (fun h0 _ => (hP3 mot h0 hm).1) (fun h0 _ => (hP3 mot h0 hm).2)
    refine hS2.2.2 Δ1 [em] hCl2.2 ?_ fun pre2 Δ2 h0 eh0 hcc2 _ _ => ?_
    · rw [hEvMin]
      simpa [PropK4Cfg.minTy, VExpr.apps, vExprInstSub, hSe0, hSe1, hSe2, hSe3,
        VExpr.liftN_zero] using hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm
          (S.hR0 Δ1) (S.hR1 Δ1) (S.hR2 Δ1) (S.hR3 Δ1) (gPropK4Ctor_rel_self H bud env U v hcl S Δ1)
    · have rm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc2 rm
      have hS3 := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE
        (M := M) (ρ := [h0, mot]) (A := cfg.ctorTy) (B := eR3) (by rw [hEvCtor]; exact hAppVM)
        (fun q hq => by
          rw [hEvCtor, hAppVC, H.mem_singleton] at hq; subst hq
          simpa [eR3, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3] using hH0M)
        (fun q hq => by
          rw [hEvCtor, hAppVC, H.mem_singleton] at hq; subst hq
          exact ⟨uE, hwE, hBE,
            by simpa [eR3, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3] using hH0M⟩)
      refine hS3.2.2 Δ2 [eh0, em.liftN pre2.length 0] hCl2.2.2 ?_ fun pre3 Δ3 q et hcc3 hq rq => ?_
      · rw [hEvCtor]
        simpa [PropK4Cfg.ctorTy, VExpr.apps, vExprInstSub, hSe0, hSe1, hSe2, hSe3] using
          (gPropK4Syn_self H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3
            (S.hR0 Δ2) (S.hR1 Δ2) (S.hR2 Δ2) (S.hR3 Δ2)).2
      · rw [hEvCtor, hAppVC, H.mem_singleton] at hq; subst hq
        rw [hEvCtor] at rq
        have rm3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc3 rm2
        simpa [gSpineSyn, eR3, VExpr.apps, gEval, vExprInstSub, hSe0, hSe1, hSe2, hSe3,
          hEve0, hEve1, hEve2, hEve3, VExpr.liftN_zero] using
          hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm3 (S.hR0 Δ3) (S.hR1 Δ3) (S.hR2 Δ3) (S.hR3 Δ3) rq
  refine gDefEq_all10_of_pi_core H bud env U v hcl hvPos hd rfl (by simp [hwE])
    (by simpa using hokD) (u := .imax uMot (.imax uE (.imax .zero uE)))
    ⟨hwMot, ⟨hwE, ⟨trivial, hwE⟩⟩⟩ hBtop (by rw [htyEq]; rfl)
    (htyEq ▸ hP1.1) (htyEq ▸ hP1.2.1) hSp hEqSem hMemR ?_
    (fun _ _ h => by simp [PropK4Cfg.kDf, VExpr.instL] at h)
    (fun _ _ h => by simp [PropK4Cfg.kDf, VExpr.instL] at h)
  intro Δ
  have hTyRhs : ∀ Δ', HasTypeB InBound bud env U v Δ'
      (.lam (cfg.motTy uE) (.lam cfg.minTy (.lam cfg.ctorTy (.bvar 1))))
      (.forallE (cfg.motTy uE) eT2) := fun Δ' => by
    obtain ⟨hM', hH', hQ', _, _, _, hKR'⟩ :=
      vPropK4Decl_bodies_hasTypeB H bud env U v S.wf S.hcI S.hcC S.hcR S.hokI S.hokC hwE hBEs hokR
        hTy0 hTy1 hTy2 hTy3 he0 he1 he2 he3 Δ'
    exact .lamDF hBMot hM' (.lamDF hBE hH' (.lamDF hB0 hQ' hKR'))
  have hSp' : ∀ Δ', gSpineSyn H bud env U v M [] (.forallE (cfg.motTy uE) eT2) Δ' [] :=
    fun Δ' => htyEq ▸ hSp Δ'
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] (.forallE (cfg.motTy uE) eT2))) Δ
      (.forallE (cfg.motTy uE) eT2) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBtop hP1.1) (hSp' Δ)
    have hclT : (VExpr.forallE (cfg.motTy uE) eT2).ClosedN 0 :=
      htyEq ▸ VExpr.closedN_instL (hcl.2 _ hd).2.2.2
    rwa [instSub_closed hclT] at h1
  have hLiftRhs : ∀ n,
      (VExpr.lam (cfg.motTy uE) (.lam cfg.minTy (.lam cfg.ctorTy (.bvar 1)))).liftN n 0 =
      .lam (cfg.motTy uE) (.lam cfg.minTy (.lam cfg.ctorTy (.bvar 1))) := fun n =>
    VExpr.liftN_closed (hRhsEq ▸ VExpr.closedN_instL (hcl.2 _ hd).2.1.2)
  have hAppLift : ∀ (f a : VExpr) (n : Nat), (VExpr.app f a).liftN n 0 =
      .app (f.liftN n 0) (a.liftN n 0) := fun _ _ _ => rfl
  rw [htyEq, hRhsEq] at hMemR ⊢
  rw [show gEval H bud env U v M [] (.forallE (cfg.motTy uE) eT2) =
      gPi H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)
        (fun mot => gEval H bud env U v M [mot] eT2) from by
          simp [gEval, hEvMot]] at hSynTop hMemR ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := uMot) (w := .imax uE (.imax .zero uE))
    hwMot ⟨hwE, ⟨trivial, hwE⟩⟩ hBMot hBim2 hMotM (fun mot hm => (hP2 mot hm).1) hMemR
    ⟨_, by simpa [gSyn_gPi] using hSynTop, hTyRhs Δ⟩ fun pre1 Δ1 mot em _ hm rm => ?_
  have hM2 := gApp_mem_gPi H bud env U v hcl hvPos (u := uMot) (w := .imax uE (.imax .zero uE))
    hwMot ⟨hwE, ⟨trivial, hwE⟩⟩ hBMot hBim2 hMotM (fun mot0 hm0 => (hP2 mot0 hm0).1) hMemR hm
  have hSp2 := (hSp' Δ1).2.2 [] Δ1 mot em (.refl _) (by rw [hEvMot]; exact hm)
    (by rw [hEvMot]; exact rm)
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim2 (hP2 mot hm).1) hSp2
  have hmT1 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ1)
  have hApp1 := IsDefEqB.appDF (hTyRhs Δ1) hmT1
  simp [eT2, eT3, eR3, PropK4Cfg.minTy, PropK4Cfg.ctorTy, VExpr.apps, VExpr.inst,
    VExpr.liftN_zero, hIne0, hIne1, hIne2, hIne3] at hApp1
  have hEv1 : gApp H (gEval H bud env U v M []
        (.lam (cfg.motTy uE) (.lam cfg.minTy (.lam cfg.ctorTy (.bvar 1))))) mot =
      gLam H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty)
        fun h0 => gLam H bud env U v (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3)
          fun _ => h0 := by
    simp only [gEval, hEvMot]; rw [gApp_gLam H bud env U v hm, hEvMin mot]
    exact gLam_congr H bud env U v fun h0 _ => by rw [hEvCtor [h0, mot]]; rfl
  rw [hEv1] at hM2 ⊢
  have hH0M := hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3
  have hEq2 : gEval H bud env U v M [mot] eT2 = gPi H bud env U v
      (gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty)
      (fun h0 => gEval H bud env U v M [h0, mot] eT3) := by simp [eT2, gEval, hEvMin]
  rw [hEq2] at hM2 hSyn2 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := uE) (w := .imax .zero uE)
    hwE ⟨trivial, hwE⟩ hBE hBim3 hH0M (fun h0 _ => (hP3 mot h0 hm).1) hM2
    ⟨_, by simpa [gSyn_gPi, eT2, eT3, eR3, PropK4Cfg.minTy, PropK4Cfg.ctorTy, VExpr.apps,
          vExprInstSub, hSe0, hSe1, hSe2, hSe3, VExpr.liftN_zero] using hSyn2,
      by rw [hLiftRhs]; simpa [HasTypeB, PropK4Cfg.minTy, PropK4Cfg.ctorTy, VExpr.apps] using hApp1⟩
    fun pre2 Δ2 h0 eh0 hcc2 hh0 rh0 => ?_
  have hM3 := gApp_mem_gPi H bud env U v hcl hvPos (u := uE) (w := .imax .zero uE)
    hwE ⟨trivial, hwE⟩ hBE hBim3 hH0M (fun h0' _ => (hP3 mot h0' hm).1) hM2 hh0
  rw [gApp_gLam H bud env U v hh0] at hM3 ⊢
  have rm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc2 rm
  have hSp3 := hSp2.2.2 pre2 Δ2 h0 eh0 hcc2 (by rw [hEvMin]; exact hh0) (by rw [hEvMin]; exact rh0)
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim3 (hP3 mot h0 hm).1) hSp3
  have hmT2 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm2
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ2)
  have hhT2 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 rh0
    (hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm2 (S.hR0 Δ2) (S.hR1 Δ2) (S.hR2 Δ2) (S.hR3 Δ2)
      (gPropK4Ctor_rel_self H bud env U v hcl S Δ2))
  have hApp2a := IsDefEqB.appDF (hTyRhs Δ2) hmT2
  simp [eT2, eT3, eR3, PropK4Cfg.minTy, PropK4Cfg.ctorTy, VExpr.apps, VExpr.inst,
    VExpr.liftN_zero, hIne0, hIne1, hIne2, hIne3] at hApp2a
  have hApp2 := IsDefEqB.appDF hApp2a (by simpa [HasTypeB, VExpr.apps] using hhT2)
  simp [VExpr.inst, hIne0, hIne1, hIne2, hIne3, hLc2] at hApp2
  have hEq3 : gEval H bud env U v M [h0, mot] eT3 = gPi H bud env U v
      (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3)
      (fun q => gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) q) := by
    simp [eT3, eR3, VExpr.apps, gEval, hEvCtor, hEve0, hEve1, hEve2, hEve3]
  rw [hEq3] at hM3 hSyn3 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE
    hAppVM (fun q hq => by rw [hAppVC, H.mem_singleton] at hq; subst hq; exact hH0M) hM3
    ⟨_, by simpa [gSyn_gPi, eT3, eR3, PropK4Cfg.ctorTy, VExpr.apps, vExprInstSub,
          hSe0, hSe1, hSe2, hSe3, VExpr.liftN_zero] using hSyn3,
      by simp only [hAppLift, hLiftRhs]
         simpa [HasTypeB, PropK4Cfg.minTy, PropK4Cfg.ctorTy, VExpr.apps] using hApp2⟩
    fun pre3 Δ3 q et hcc3 hq rq => ?_
  rw [gApp_gLam H bud env U v hq]
  rw [hAppVC, H.mem_singleton] at hq; subst hq
  have rm3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc3 rm2
  have rh3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 hcc3 rh0
  have hmT3 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm3
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ3)
  have hhT3 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 rh3
    (hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm3 (S.hR0 Δ3) (S.hR1 Δ3) (S.hR2 Δ3) (S.hR3 Δ3)
      (gPropK4Ctor_rel_self H bud env U v hcl S Δ3))
  have htT3 := gBool_hasType_of_rel_aux H bud env U v hB0 hAppVM
    (by rw [hAppVC, H.mem_singleton]) rq
    (gPropK4Syn_self H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3
      (S.hR0 Δ3) (S.hR1 Δ3) (S.hR2 Δ3) (S.hR3 Δ3)).2
  obtain ⟨hM3', hH3', hQ3', _, _, _, hKR3'⟩ :=
    vPropK4Decl_bodies_hasTypeB H bud env U v S.wf S.hcI S.hcC S.hcR S.hokI S.hokC hwE hBEs hokR
      hTy0 hTy1 hTy2 hTy3 he0 he1 he2 he3 Δ3
  have hL2' := IsDefEqB.lamDF hB0 hQ3' hKR3'
  have hL1' := IsDefEqB.lamDF hBE hH3' hL2'
  have hB1 := IsDefEqB.beta hBMot hM3' hL1' hmT3
  have hH3s1 := IsDefEqB.subst0 hcl hmT3 hH3'
  have hL2s1 := IsDefEqB.subst hcl (.succ (.zero hmT3)) hL2'
  have hQ3s1 := IsDefEqB.subst hcl (.succ (.zero hmT3)) hQ3'
  have hKR3s1 := IsDefEqB.subst hcl (.succ (.succ (.zero hmT3))) hKR3'
  simp [PropK4Cfg.minTy, PropK4Cfg.ctorTy, VExpr.apps, VExpr.inst, VExpr.liftN_zero,
    hIne0, hIne1, hIne2, hIne3] at hB1 hH3s1 hL2s1 hQ3s1 hKR3s1
  have hB2 := IsDefEqB.beta hBE hH3s1 hL2s1 (by simpa [HasTypeB, VExpr.apps] using hhT3)
  have hQ3s2 := IsDefEqB.subst0 hcl (by simpa [HasTypeB, VExpr.apps] using hhT3) hQ3s1
  have hKR3s2 := IsDefEqB.subst hcl
    (.succ (.zero (by simpa [HasTypeB, VExpr.apps] using hhT3))) hKR3s1
  simp [VExpr.inst, hIne0, hIne1, hIne2, hIne3, hLc2] at hB2 hQ3s2 hKR3s2
  have hB3 := IsDefEqB.beta hB0 hQ3s2 hKR3s2 (by simpa [HasTypeB, PropK4Cfg.ctorTy, VExpr.apps]
    using htT3)
  simp [VExpr.inst, VExpr.liftN_zero, hIne0, hIne1, hIne2, hIne3, hLc] at hB3
  have h12 := IsDefEqB.trans
    (by simpa [VExpr.inst, hIne0, hIne1, hIne2, hIne3, hLc2] using
      IsDefEqB.appDF hB1 (by simpa [HasTypeB, VExpr.apps] using hhT3)) hB2
  have h123 := IsDefEqB.trans
    (by simpa [VExpr.inst, VExpr.liftN_zero, hIne0, hIne1, hIne2, hIne3, hLc] using
      IsDefEqB.appDF h12 (by simpa [HasTypeB, PropK4Cfg.ctorTy, VExpr.apps] using htT3)) hB3
  have hSynTarget := hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm3 (S.hR0 Δ3) (S.hR1 Δ3) (S.hR2 Δ3)
    (S.hR3 Δ3) rq
  have hRel := gBool_rel_closed_isDefEqB_aux H bud env U v hBE hH0M hh0 rh3
    (by simpa [VExpr.apps] using hSynTarget) (.symm h123)
  simp only [hAppLift, hLiftRhs]
  simpa only [PropK4Cfg.minTy, PropK4Cfg.ctorTy, VExpr.apps, List.foldl_cons, List.foldl_nil]
    using hRel

/-! ## 2. Tag-Separation (`hPiInd`, `hSortInd`) & 4-Index Injectivity (`hIndInj`) for `PropK4Cfg` -/

/-- Exact semantic evaluation of a `HasTypeCastB` target `VExpr.apps (.const cfg.indNm us) args`! -/
theorem gPropK4_apps_eval_exact {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hwfCfg : PropK4WF cfg) (hcI : env.constants cfg.indNm = some ⟨0, cfg.indTy⟩)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    {Γ : List VExpr} {x : VExpr} {us : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hx : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const cfg.indNm us) args)) :
    ∃ a0 a1 a2 a3, us = [] ∧ args = [a0, a1, a2, a3] ∧
      HasTypeB InBound bud env U v Γ a0 cfg.ty0 ∧ HasTypeB InBound bud env U v Γ a1 cfg.ty1 ∧
      HasTypeB InBound bud env U v Γ a2 cfg.ty2 ∧ HasTypeB InBound bud env U v Γ a3 cfg.ty3 ∧
      ∀ ρ, GSubRel H bud env U v M Γ Γ (idSub Γ.length) ρ →
        gEval H bud env U v M ρ (VExpr.apps (.const cfg.indNm us) args) =
          gPropK4App H bud env U v cfg.indNm
            (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
            (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3)
            (gEval H bud env U v M ρ a0) (gEval H bud env U v M ρ a1)
            (gEval H bud env U v M ρ a2) (gEval H bud env U v M ρ a3) := by
  have hI0 := vExpr_instL_wf00 hwfCfg.ty0.1 []; have hI1 := vExpr_instL_wf00 hwfCfg.ty1.1 []
  have hI2 := vExpr_instL_wf00 hwfCfg.ty2.1 []; have hI3 := vExpr_instL_wf00 hwfCfg.ty3.1 []
  have hIn1 := vExpr_inst_wf00 hwfCfg.ty1.2; have hIn2 := vExpr_inst_wf00 hwfCfg.ty2.2
  have hIn3 := vExpr_inst_wf00 hwfCfg.ty3.2
  have hcF : env.constants cfg.indNm =
      some ⟨0, VExpr.foralls [cfg.ty0, cfg.ty1, cfg.ty2, cfg.ty3] (.sort .zero)⟩ := hcI
  obtain ⟨hLenA, hLenL, _, _, hTyApp⟩ :=
    apps_const_args_len_eq_of_hasTypeCastB H bud env U v hcl hvPos hM hSyn hwf hcF hx
  have hnil := List.eq_nil_of_length_eq_zero hLenL; subst hnil
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hLenA
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ, hS⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil] at hTyApp
  obtain ⟨_, _, hf3, ha3, _⟩ :=
    (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hTyApp hS.to_envRel).1.2.2.2.1 _ _ rfl
  obtain ⟨_, _, hf2, ha2, _⟩ :=
    (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hf3 hS.to_envRel).1.2.2.2.1 _ _ rfl
  obtain ⟨_, _, hf1, ha1, _⟩ :=
    (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hf2 hS.to_envRel).1.2.2.2.1 _ _ rfl
  obtain ⟨_, _, hf0, ha0, _⟩ :=
    (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hf1 hS.to_envRel).1.2.2.2.1 _ _ rfl
  obtain ⟨hHdExact, _, _⟩ :=
    (hasTypeB_const_exact H bud env U v hcl hvPos hM hSyn hcI hf0).1 rfl
  simp only [PropK4Cfg.indTy, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3] at hHdExact
  have hTransfer : ∀ {A B A' B' y},
      SpineTyEq InBound bud env U v Γ (.forallE A B) (.forallE A' B') →
      HasTypeB InBound bud env U v Γ y A → HasTypeB InBound bud env U v Γ y A' := by
    intro A B A' B' y hU hy
    cases hU with
    | ofTy _ hPiEq =>
      obtain ⟨_, _, _, _, hBA, _, hAEq, _⟩ :=
        isDefEqB_pi_inj_wf H bud env U v hcl hvPos hM hSyn.pi_inv hwfB hPiEq
      exact hAEq.transfer_isDefEqB hBA hy
    | forallE hBA hAEq _ => exact hAEq.transfer_isDefEqB hBA hy
  have t0 : HasTypeB InBound bud env U v Γ a0 cfg.ty0 :=
    hTransfer (isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hf0 hHdExact) ha0
  have hf1' : HasTypeB InBound bud env U v Γ (.app (.const cfg.indNm []) a0)
      (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero)))) := by
    simpa [HasTypeB, VExpr.inst, hIn1, hIn2, hIn3] using IsDefEqB.appDF hHdExact t0
  have t1 : HasTypeB InBound bud env U v Γ a1 cfg.ty1 :=
    hTransfer (isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hf1 hf1') ha1
  have hf2' : HasTypeB InBound bud env U v Γ (.app (.app (.const cfg.indNm []) a0) a1)
      (.forallE cfg.ty2 (.forallE cfg.ty3 (.sort .zero))) := by
    simpa [HasTypeB, VExpr.inst, hIn2, hIn3] using IsDefEqB.appDF hf1' t1
  have t2 : HasTypeB InBound bud env U v Γ a2 cfg.ty2 :=
    hTransfer (isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hf2 hf2') ha2
  have hf3' : HasTypeB InBound bud env U v Γ
      (.app (.app (.app (.const cfg.indNm []) a0) a1) a2) (.forallE cfg.ty3 (.sort .zero)) := by
    simpa [HasTypeB, VExpr.inst, hIn3] using IsDefEqB.appDF hf2' t2
  have t3 : HasTypeB InBound bud env U v Γ a3 cfg.ty3 :=
    hTransfer (isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hf3 hf3') ha3
  refine ⟨a0, a1, a2, a3, rfl, rfl, t0, t1, t2, t3, fun ρ0 hS0 => ?_⟩
  have hS0' := hS0.to_envRel
  have hSem0 := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM t0 hS0'
  have hSem1 := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM t1 hS0'
  have hSem2 := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM t2 hS0'
  have hSem3 := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM t3 hS0'
  have hSemHd0 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hHdExact hS0').2.1
  obtain ⟨u0, _, hBu0, hT0M, hTail1⟩ := hSemHd0
  have hM0 : H.mem (gEval H bud env U v M ρ0 a0)
      (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty0)) := by
    have h := hSem0.2.2.1
    rw [gSpineCar_of_isGType H bud env U v M (isGType_of_mem_gSortCar H bud env U v hBu0 hT0M),
      gEval_closed0 H bud env U v M hwfCfg.ty0.2 ρ0] at h; exact h
  obtain ⟨u1, _, hBu1, hT1M, hTail2⟩ := hTail1 _ (by
    rw [gEval_closed0 H bud env U v M hwfCfg.ty0.2 ρ0]; exact hM0)
  have hM1 : H.mem (gEval H bud env U v M ρ0 a1)
      (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty1)) := by
    have h := hSem1.2.2.1
    rw [gEval_closed0 H bud env U v M hwfCfg.ty1.2 _] at hT1M
    rw [gSpineCar_of_isGType H bud env U v M (gEval_closed0 H bud env U v M hwfCfg.ty1.2 ρ0 ▸
      isGType_of_mem_gSortCar H bud env U v hBu1 hT1M),
      gEval_closed0 H bud env U v M hwfCfg.ty1.2 ρ0] at h; exact h
  obtain ⟨u2, _, hBu2, hT2M, hTail3⟩ := hTail2 _ (by
    rw [gEval_closed0 H bud env U v M hwfCfg.ty1.2 _]; exact hM1)
  have hM2 : H.mem (gEval H bud env U v M ρ0 a2)
      (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty2)) := by
    have h := hSem2.2.2.1
    rw [gEval_closed0 H bud env U v M hwfCfg.ty2.2 _] at hT2M
    rw [gSpineCar_of_isGType H bud env U v M (gEval_closed0 H bud env U v M hwfCfg.ty2.2 ρ0 ▸
      isGType_of_mem_gSortCar H bud env U v hBu2 hT2M),
      gEval_closed0 H bud env U v M hwfCfg.ty2.2 ρ0] at h; exact h
  obtain ⟨u3, _, hBu3, hT3M, _⟩ := hTail3 _ (by
    rw [gEval_closed0 H bud env U v M hwfCfg.ty2.2 _]; exact hM2)
  have hM3 : H.mem (gEval H bud env U v M ρ0 a3)
      (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty3)) := by
    have h := hSem3.2.2.1
    rw [gEval_closed0 H bud env U v M hwfCfg.ty3.2 _] at hT3M
    rw [gSpineCar_of_isGType H bud env U v M (gEval_closed0 H bud env U v M hwfCfg.ty3.2 ρ0 ▸
      isGType_of_mem_gSortCar H bud env U v hBu3 hT3M),
      gEval_closed0 H bud env U v M hwfCfg.ty3.2 ρ0] at h; exact h
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMI, gPropK4Val]
  rw [gApp_gLam H bud env U v hM0, gApp_gLam H bud env U v hM1,
    gApp_gLam H bud env U v hM2, gApp_gLam H bud env U v hM3]

/-- `hPiInd` tag separation for `cfg.indNm`! -/
theorem gPropK4_pi_ind_disj {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hwfCfg : PropK4WF cfg) (hcI : env.constants cfg.indNm = some ⟨0, cfg.indTy⟩)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    {Γ : List VExpr} {x A B : VExpr} {us : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x (.forallE A B))
    (h2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const cfg.indNm us) args)) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hEv⟩ :=
    gPropK4_apps_eval_exact H bud env U v hcl hvPos hM hSyn hwfCfg hcI hMI hwf h2
  exact pi_ind_disj_of_eval_ne_gPi H bud env U v hcl hvPos hM hSyn hwf h1 h2
    fun ρ hS => by rw [hEv ρ hS]; exact gPropInd_ne_gPi H bud env U v _ _ _ _

/-- `hSortInd` tag separation for `cfg.indNm`! -/
theorem gPropK4_sort_ind_disj {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hwfCfg : PropK4WF cfg) (hcI : env.constants cfg.indNm = some ⟨0, cfg.indTy⟩)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    {Γ : List VExpr} {u' : VLevel} {us : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
      (VExpr.apps (.const cfg.indNm us) args)) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hEv⟩ :=
    gPropK4_apps_eval_exact H bud env U v hcl hvPos hM hSyn hwfCfg hcI hMI hwf hI
  exact sort_ind_disj_of_eval_ne_gSort H bud env U v hcl hvPos hM hSyn hwf hI
    fun ρ hS => by rw [hEv ρ hS]; exact gPropInd_ne_gSort H bud env U v _ _ _

/-- `hIndInj` 4-index injectivity for `cfg.indNm`! -/
theorem gPropK4_ind_inj {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (S : PropK4Sem H bud env U v cfg M)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    {Γ : List VExpr} {x : VExpr} {us1 us2 : List VLevel} {ps1 idxs1 ps2 idxs2 : List VExpr}
    (hP1 : ps1.length = 0) (hI1 : idxs1.length = 4)
    (hP2 : ps2.length = 0) (hI2 : idxs2.length = 4)
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hx1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const cfg.indNm us1) (ps1 ++ idxs1)))
    (hx2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const cfg.indNm us2) (ps2 ++ idxs2))) :
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := by
  have hP1n := List.eq_nil_of_length_eq_zero hP1; subst hP1n
  have hP2n := List.eq_nil_of_length_eq_zero hP2; subst hP2n
  rcases idxs1 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hI1
  rcases idxs2 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hI2
  obtain ⟨a0', a1', a2', a3', rfl, hA1, t0a, t1a, t2a, t3a, hEv1⟩ :=
    gPropK4_apps_eval_exact H bud env U v hcl hvPos hM hSyn S.wf S.hcI hMI hwf hx1
  obtain ⟨b0', b1', b2', b3', rfl, hA2, t0b, t1b, t2b, t3b, hEv2⟩ :=
    gPropK4_apps_eval_exact H bud env U v hcl hvPos hM hSyn S.wf S.hcI hMI hwf hx2
  simp only [List.nil_append, List.cons.injEq, and_true] at hA1 hA2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hA1; obtain ⟨rfl, rfl, rfl, rfl⟩ := hA2
  obtain ⟨ρ0, hS0, hEvEq⟩ := gEval_eq_of_hasTypeCastB_pair H bud env U v hcl hvPos hM hSyn hwf
    hx1 hx2
  rw [hEv1 ρ0 hS0, hEv2 ρ0 hS0] at hEvEq
  have hInj := encNatSet_inj H (gPropInd_inj_payload H bud env U v hEvEq).1
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hMemAndRel : ∀ {ty a : VExpr} (hclTy : ty.ClosedN 0)
      (hT : H.mem (gEval H bud env U v M [] ty) (gSortCar H bud env U v (.succ .zero)))
      (ha : HasTypeB InBound bud env U v Γ a ty),
      H.mem (gEval H bud env U v M ρ0 a) (gEffCar H bud env U v (gEval H bud env U v M [] ty)) ∧
      gEffRel H bud env U v (gEval H bud env U v M [] ty) (gEval H bud env U v M ρ0 a) Γ a := by
    intro ty a hclTy hT ha
    have hIs := isGType_of_mem_gSortCar H bud env U v hB1 hT
    have hEqEv := gEval_closed0 H bud env U v M hclTy ρ0
    have hSem := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha hS0.to_envRel).2.2.1
    rw [gSpineCar_of_isGType H bud env U v M (hEqEv ▸ hIs), hEqEv] at hSem
    have hRel := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM ha hS0).2.1
    rw [instSub_idSub (by simpa [Nat.zero_add] using (IsDefEqB.closedN hcl ha).1),
      gSpineRel_of_isGType H bud env U v M (hEqEv ▸ hIs), hEqEv] at hRel
    exact ⟨hSem, hRel⟩
  obtain ⟨hM0a, hR0a⟩ := hMemAndRel S.wf.ty0.2 S.hT0 t0a
  obtain ⟨hM1a, hR1a⟩ := hMemAndRel S.wf.ty1.2 S.hT1 t1a
  obtain ⟨hM2a, hR2a⟩ := hMemAndRel S.wf.ty2.2 S.hT2 t2a
  obtain ⟨hM3a, hR3a⟩ := hMemAndRel S.wf.ty3.2 S.hT3 t3a
  obtain ⟨_, hR0b⟩ := hMemAndRel S.wf.ty0.2 S.hT0 t0b
  obtain ⟨_, hR1b⟩ := hMemAndRel S.wf.ty1.2 S.hT1 t1b
  obtain ⟨_, hR2b⟩ := hMemAndRel S.wf.ty2.2 S.hT2 t2b
  obtain ⟨_, hR3b⟩ := hMemAndRel S.wf.ty3.2 S.hT3 t3b
  have hR0b' : gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty0)
      (gEval H bud env U v M ρ0 a0) Γ b0 := by
    have h := (hInj (natPair 1 (natOfCtxExpr Γ b0))).mpr (Or.inr (Or.inl ⟨Γ, b0, rfl, hR0b⟩))
    rcases h with h0 | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
    · exact absurd (natPair_inj h0).1 (by decide)
    · obtain ⟨rfl, rfl⟩ := natOfCtxExpr_inj (natPair_inj h1).2; exact h2
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
  have hR1b' : gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M ρ0 a1) Γ b1 := by
    have h := (hInj (natPair 2 (natOfCtxExpr Γ b1))).mpr
      (Or.inr (Or.inr (Or.inl ⟨Γ, b1, rfl, hR1b⟩)))
    rcases h with h0 | ⟨_, _, h1, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
    · exact absurd (natPair_inj h0).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · obtain ⟨rfl, rfl⟩ := natOfCtxExpr_inj (natPair_inj h1).2; exact h2
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
  have hR2b' : gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty2)
      (gEval H bud env U v M ρ0 a2) Γ b2 := by
    have h := (hInj (natPair 3 (natOfCtxExpr Γ b2))).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨Γ, b2, rfl, hR2b⟩))))
    rcases h with h0 | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, _⟩
    · exact absurd (natPair_inj h0).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · obtain ⟨rfl, rfl⟩ := natOfCtxExpr_inj (natPair_inj h1).2; exact h2
    · exact absurd (natPair_inj h1).1 (by decide)
  have hR3b' : gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty3)
      (gEval H bud env U v M ρ0 a3) Γ b3 := by
    have h := (hInj (natPair 4 (natOfCtxExpr Γ b3))).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨Γ, b3, rfl, hR3b⟩))))
    rcases h with h0 | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, h2⟩
    · exact absurd (natPair_inj h0).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · obtain ⟨rfl, rfl⟩ := natOfCtxExpr_inj (natPair_inj h1).2; exact h2
  have eq0 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT0 hM0a hR0a hR0b' (S.hSyn0 Γ)
  have eq1 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT1 hM1a hR1a hR1b' (S.hSyn1 Γ)
  have eq2 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT2 hM2a hR2a hR2b' (S.hSyn2 Γ)
  have eq3 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT3 hM3a hR3a hR3b' (S.hSyn3 Γ)
  refine ⟨.nil, fun i hi => absurd hi (Nat.not_lt_zero i), fun j hj => ?_⟩
  cases j with
  | zero => exact ⟨cfg.ty0, isDefEqB_to_isDefEqCastB eq0⟩
  | succ j => cases j with
    | zero => exact ⟨cfg.ty1, isDefEqB_to_isDefEqCastB eq1⟩
    | succ j => cases j with
      | zero => exact ⟨cfg.ty2, isDefEqB_to_isDefEqCastB eq2⟩
      | succ j => cases j with
        | zero => exact ⟨cfg.ty3, isDefEqB_to_isDefEqCastB eq3⟩
        | succ k => simp at hj; omega

end PropK4DefEqAndSepSec

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 gPropK4_iota_defeq_spec
#assert_std3 gPropK4_k_defeq_spec
#assert_std3 gPropK4_apps_eval_exact
#assert_std3 gPropK4_pi_ind_disj
#assert_std3 gPropK4_sort_ind_disj
#assert_std3 gPropK4_ind_inj

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvProp
