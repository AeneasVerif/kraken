/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Step 7 (`vPropK4Decl` / `NativeBinWp`) Recursor `const_ok`
(`SingleFile/UnivKissat10TailGEnvWpRecConst`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) full `GEnvModel.const_ok` specification
`gPropK4Rec_const_spec` for `cfg.indNm.mkRec`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRecConst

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRec

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvWpRecConst leaked arch imports: {arch.toList}"

public section

section PropK4RecConstSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Helper: 7-argument recursor congruence and motive congruence for the K-reduction branch. -/
private theorem gPropK4Rec_app7_congr {cfg : PropK4Cfg} (hwf : PropK4WF cfg)
    (hcR : env.constants cfg.indNm.mkRec = some ⟨1, cfg.recTy⟩)
    {uE : VLevel} (hwE : uE.WF U) (hokR : bud.okConst cfg.indNm.mkRec [uE.eval v])
    {Δ : List VExpr} {em eh a0 a1 a2 a3 et : VExpr}
    (hm : HasTypeB InBound bud env U v Δ em (cfg.motTy uE))
    (hh : HasTypeB InBound bud env U v Δ eh
      (VExpr.apps em [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]))
    (e0 : IsDefEqB InBound bud env U v Δ a0 cfg.e0 cfg.ty0)
    (e1 : IsDefEqB InBound bud env U v Δ a1 cfg.e1 cfg.ty1)
    (e2 : IsDefEqB InBound bud env U v Δ a2 cfg.e2 cfg.ty2)
    (e3 : IsDefEqB InBound bud env U v Δ a3 cfg.e3 cfg.ty3)
    (ht : HasTypeB InBound bud env U v Δ et (VExpr.apps (.const cfg.indNm []) [a0, a1, a2, a3])) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const cfg.indNm.mkRec [uE]) [em, eh, a0, a1, a2, a3, et])
      (VExpr.apps (.const cfg.indNm.mkRec [uE]) [em, eh, cfg.e0, cfg.e1, cfg.e2, cfg.e3, et])
      (VExpr.apps em [a0, a1, a2, a3, et]) ∧
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps em [a0, a1, a2, a3, et])
      (VExpr.apps em [cfg.e0, cfg.e1, cfg.e2, cfg.e3, et]) (.sort uE) := by
  have hI0 := vExpr_instL_wf00 hwf.ty0.1; have hI1 := vExpr_instL_wf00 hwf.ty1.1
  have hI2 := vExpr_instL_wf00 hwf.ty2.1; have hI3 := vExpr_instL_wf00 hwf.ty3.1
  have hIe0 := vExpr_instL_wf00 hwf.e0.1; have hIe1 := vExpr_instL_wf00 hwf.e1.1
  have hIe2 := vExpr_instL_wf00 hwf.e2.1; have hIe3 := vExpr_instL_wf00 hwf.e3.1
  have hIn0 := vExpr_inst_wf00 hwf.ty0.2; have hIn1 := vExpr_inst_wf00 hwf.ty1.2
  have hIn2 := vExpr_inst_wf00 hwf.ty2.2; have hIn3 := vExpr_inst_wf00 hwf.ty3.2
  have hIne0 := vExpr_inst_wf00 hwf.e0.2; have hIne1 := vExpr_inst_wf00 hwf.e1.2
  have hIne2 := vExpr_inst_wf00 hwf.e2.2; have hIne3 := vExpr_inst_wf00 hwf.e3.2
  have hLc : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hLc2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hLc3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
    VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
  have hLc4 : ∀ (x y : VExpr), (x.liftN 4 0).inst y 3 = x.liftN 3 0 := fun x y =>
    VExpr.inst_liftN_ge x y 3 0 3 (Nat.zero_le 3) (Nat.le_refl 3)
  have hLc5 : ∀ (x y : VExpr), (x.liftN 5 0).inst y 4 = x.liftN 4 0 := fun x y =>
    VExpr.inst_liftN_ge x y 4 0 4 (Nat.zero_le 4) (Nat.le_refl 4)
  have hLc6 : ∀ (x y : VExpr), (x.liftN 6 0).inst y 5 = x.liftN 5 0 := fun x y =>
    VExpr.inst_liftN_ge x y 5 0 5 (Nat.zero_le 5) (Nat.le_refl 5)
  constructor
  · have hC : HasTypeB InBound bud env U v Δ (.const cfg.indNm.mkRec [uE]) (cfg.recTy.instL [uE]) :=
      .constDF hcR rfl rfl (by simp [hwE]) (by simp [hwE]) (VLevel.listEquiv_refl _)
        (by simpa using hokR)
    simp only [PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4, VExpr.apps,
      List.foldl_cons, List.foldl_nil, VExpr.instL, List.map_nil, VLevel.inst,
      List.getD_cons_zero, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3] at hC
    have h1 := IsDefEqB.appDF hC (by simpa [HasTypeB, PropK4Cfg.motTy, PropK4Cfg.app4,
      VExpr.apps] using hm)
    simp [VExpr.inst, VExpr.liftN_zero, hIn0, hIn1, hIn2, hIn3, hIne0, hIne1, hIne2, hIne3] at h1
    have h2 := IsDefEqB.appDF h1 (by simpa [HasTypeB, VExpr.apps] using hh)
    simp [VExpr.inst, hIn0, hIn1, hIn2, hIn3, hLc6] at h2
    have h3 := IsDefEqB.appDF h2 e0; simp [VExpr.inst, hIn1, hIn2, hIn3, hLc5] at h3
    have h4 := IsDefEqB.appDF h3 e1; simp [VExpr.inst, hIn2, hIn3, hLc3, hLc4] at h4
    have h5 := IsDefEqB.appDF h4 e2; simp [VExpr.inst, hIn3, hLc2, hLc3] at h5
    have h6 := IsDefEqB.appDF h5 e3; simp [VExpr.inst, VExpr.liftN_zero, hLc, hLc2] at h6
    simpa [VExpr.apps, VExpr.inst, VExpr.liftN_zero, hLc] using
      IsDefEqB.appDF h6 (by simpa [HasTypeB, VExpr.apps] using ht)
  · have h1 := IsDefEqB.appDF hm e0
    simp [PropK4Cfg.app4, VExpr.apps, VExpr.inst, hIn1, hIn2, hIn3] at h1
    have h2 := IsDefEqB.appDF h1 e1; simp [VExpr.inst, hIn2, hIn3, hLc3] at h2
    have h3 := IsDefEqB.appDF h2 e2; simp [VExpr.inst, hIn3, hLc2] at h3
    have h4 := IsDefEqB.appDF h3 e3; simp [VExpr.inst, VExpr.liftN_zero, hLc] at h4
    simpa [VExpr.apps, VExpr.inst] using IsDefEqB.appDF h4 (by
        simpa [HasTypeB, VExpr.apps] using ht)

/-- Helper: 3-argument application typing for `cfg.indNm.mkRec`! -/
private theorem gPropK4Rec_app3_hasTypeB {cfg : PropK4Cfg} (hwf : PropK4WF cfg)
    (hcR : env.constants cfg.indNm.mkRec = some ⟨1, cfg.recTy⟩)
    {uE : VLevel} (hwE : uE.WF U) (hokR : bud.okConst cfg.indNm.mkRec [uE.eval v])
    {Δ : List VExpr} {em eh a0 : VExpr}
    (hm : HasTypeB InBound bud env U v Δ em (cfg.motTy uE))
    (hh : HasTypeB InBound bud env U v Δ eh
      (VExpr.apps em [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]))
    (t0 : HasTypeB InBound bud env U v Δ a0 cfg.ty0) :
    HasTypeB InBound bud env U v Δ (VExpr.apps (.const cfg.indNm.mkRec [uE]) [em, eh, a0])
      (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3 (.forallE
        (VExpr.apps (.const cfg.indNm []) [a0.liftN 3 0, .bvar 2, .bvar 1, .bvar 0])
        (VExpr.apps (em.liftN 4 0) [a0.liftN 4 0, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))) := by
  have hI0 := vExpr_instL_wf00 hwf.ty0.1; have hI1 := vExpr_instL_wf00 hwf.ty1.1
  have hI2 := vExpr_instL_wf00 hwf.ty2.1; have hI3 := vExpr_instL_wf00 hwf.ty3.1
  have hIe0 := vExpr_instL_wf00 hwf.e0.1; have hIe1 := vExpr_instL_wf00 hwf.e1.1
  have hIe2 := vExpr_instL_wf00 hwf.e2.1; have hIe3 := vExpr_instL_wf00 hwf.e3.1
  have hIn0 := vExpr_inst_wf00 hwf.ty0.2; have hIn1 := vExpr_inst_wf00 hwf.ty1.2
  have hIn2 := vExpr_inst_wf00 hwf.ty2.2; have hIn3 := vExpr_inst_wf00 hwf.ty3.2
  have hIne0 := vExpr_inst_wf00 hwf.e0.2; have hIne1 := vExpr_inst_wf00 hwf.e1.2
  have hIne2 := vExpr_inst_wf00 hwf.e2.2; have hIne3 := vExpr_inst_wf00 hwf.e3.2
  have hLc5 : ∀ (x y : VExpr), (x.liftN 5 0).inst y 4 = x.liftN 4 0 := fun x y =>
    VExpr.inst_liftN_ge x y 4 0 4 (Nat.zero_le 4) (Nat.le_refl 4)
  have hLc6 : ∀ (x y : VExpr), (x.liftN 6 0).inst y 5 = x.liftN 5 0 := fun x y =>
    VExpr.inst_liftN_ge x y 5 0 5 (Nat.zero_le 5) (Nat.le_refl 5)
  have hC : HasTypeB InBound bud env U v Δ (.const cfg.indNm.mkRec [uE]) (cfg.recTy.instL [uE]) :=
    .constDF hcR rfl rfl (by simp [hwE]) (by simp [hwE]) (VLevel.listEquiv_refl _)
      (by simpa using hokR)
  simp only [PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4, VExpr.apps,
    List.foldl_cons, List.foldl_nil, VExpr.instL, List.map_nil, VLevel.inst,
    List.getD_cons_zero, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3] at hC
  have h1 := IsDefEqB.appDF hC (by simpa [HasTypeB, PropK4Cfg.motTy, PropK4Cfg.app4,
    VExpr.apps] using hm)
  simp [VExpr.inst, VExpr.liftN_zero, hIn0, hIn1, hIn2, hIn3, hIne0, hIne1, hIne2, hIne3] at h1
  have h2 := IsDefEqB.appDF h1 (by simpa [HasTypeB, VExpr.apps] using hh)
  simp [VExpr.inst, hIn0, hIn1, hIn2, hIn3, hLc6] at h2
  have h3 := IsDefEqB.appDF h2 t0
  simpa [HasTypeB, VExpr.apps, VExpr.inst, hIn1, hIn2, hIn3, hLc5] using h3

/-- Full `GEnvModel.const_ok` specification for `cfg.indNm.mkRec`! -/
theorem gPropK4Rec_const_spec {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (S : PropK4Sem H bud env U v cfg M)
    (hdK : env.defeqs cfg.kDf)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    (hMC : M cfg.ctorNm [] = H.empty)
    {uE : VLevel} (hwE : uE.WF U) (hBEs : InBound (uE.eval v + 1))
    (hokR : bud.okConst cfg.indNm.mkRec [uE.eval v])
    (hokK : bud.okDefEq cfg.kDf [uE.eval v])
    (hTy0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty0 (.sort (.succ .zero)))
    (hTy1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty1 (.sort (.succ .zero)))
    (hTy2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty2 (.sort (.succ .zero)))
    (hTy3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty3 (.sort (.succ .zero)))
    (he0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e0 cfg.ty0)
    (he1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e1 cfg.ty1)
    (he2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e2 cfg.ty2)
    (he3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e3 cfg.ty3) :
    let T0 := gEval H bud env U v M [] cfg.ty0; let T1 := gEval H bud env U v M [] cfg.ty1
    let T2 := gEval H bud env U v M [] cfg.ty2; let T3 := gEval H bud env U v M [] cfg.ty3
    let v0 := gEval H bud env U v M [] cfg.e0; let v1 := gEval H bud env U v M [] cfg.e1
    let v2 := gEval H bud env U v M [] cfg.e2; let v3 := gEval H bud env U v M [] cfg.e3
    let tyL := cfg.recTy.instL [uE]
    (∃ l, l.WF U ∧ InBound (l.eval v) ∧
      H.mem (gEval H bud env U v M [] tyL) (gSortCar H bud env U v l)) ∧
    GTypeSem H bud env U v M [] tyL ∧
    H.mem (gPropK4RecVal H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3 uE)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] tyL Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyL)
      (gPropK4RecVal H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3 uE) Δ
      (.const cfg.indNm.mkRec [uE])) := by
  intro T0 T1 T2 T3 v0 v1 v2 v3 tyL
  obtain ⟨hwTop, hBtop, hTyM, hTyGT, hMem, hSp, hP⟩ :=
    gPropK4Rec_ty_spec H bud env U v hcl hvPos S hMI hMC hwE hBEs
  refine ⟨⟨_, hwTop, hBtop, hTyM⟩, hTyGT, hMem, hSp, fun Δ => ?_⟩
  let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero (.succ uE)))))
  let u7 := VLevel.imax .zero uE
  let u6 := VLevel.imax (.succ .zero) u7; let u5 := VLevel.imax (.succ .zero) u6
  let u4 := VLevel.imax (.succ .zero) u5; let u3 := VLevel.imax (.succ .zero) u4
  let u2 := VLevel.imax uE u3
  have hwMot : uMot.WF U := ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩⟩⟩
  have hw7 : u7.WF U := ⟨trivial, hwE⟩; have hw6 : u6.WF U := ⟨trivial, hw7⟩
  have hw5 : u5.WF U := ⟨trivial, hw6⟩; have hw4 : u4.WF U := ⟨trivial, hw5⟩
  have hw3 : u3.WF U := ⟨trivial, hw4⟩; have hw2 : u2.WF U := ⟨hwE, hw3⟩
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBMot := inBound_imax H hB1 (inBound_imax H hB1 (inBound_imax H hB1
    (inBound_imax H hB1 (inBound_imax H hB0 hBEs'))))
  have hBu7 := inBound_imax H hB0 hBE; have hBu6 := inBound_imax H hB1 hBu7
  have hBu5 := inBound_imax H hB1 hBu6; have hBu4 := inBound_imax H hB1 hBu5
  have hBu3 := inBound_imax H hB1 hBu4; have hBu2 := inBound_imax H hBE hBu3
  have hI0 := vExpr_instL_wf00 S.wf.ty0.1; have hI1 := vExpr_instL_wf00 S.wf.ty1.1
  have hI2 := vExpr_instL_wf00 S.wf.ty2.1; have hI3 := vExpr_instL_wf00 S.wf.ty3.1
  have hIe0 := vExpr_instL_wf00 S.wf.e0.1; have hIe1 := vExpr_instL_wf00 S.wf.e1.1
  have hIe2 := vExpr_instL_wf00 S.wf.e2.1; have hIe3 := vExpr_instL_wf00 S.wf.e3.1
  have hIn0 := vExpr_inst_wf00 S.wf.ty0.2; have hIn1 := vExpr_inst_wf00 S.wf.ty1.2
  have hIn2 := vExpr_inst_wf00 S.wf.ty2.2; have hIn3 := vExpr_inst_wf00 S.wf.ty3.2
  have hIne0 := vExpr_inst_wf00 S.wf.e0.2; have hIne1 := vExpr_inst_wf00 S.wf.e1.2
  have hIne2 := vExpr_inst_wf00 S.wf.e2.2; have hIne3 := vExpr_inst_wf00 S.wf.e3.2
  have hS0 := vExprInstSub_closed0 S.wf.ty0.2; have hS1 := vExprInstSub_closed0 S.wf.ty1.2
  have hS2 := vExprInstSub_closed0 S.wf.ty2.2; have hS3 := vExprInstSub_closed0 S.wf.ty3.2
  have hSe0 := vExprInstSub_closed0 S.wf.e0.2; have hSe1 := vExprInstSub_closed0 S.wf.e1.2
  have hSe2 := vExprInstSub_closed0 S.wf.e2.2; have hSe3 := vExprInstSub_closed0 S.wf.e3.2
  have hLc : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hLc2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hLc3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
    VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
  have hLc4 : ∀ (x y : VExpr), (x.liftN 4 0).inst y 3 = x.liftN 3 0 := fun x y =>
    VExpr.inst_liftN_ge x y 3 0 3 (Nat.zero_le 3) (Nat.le_refl 3)
  have hLc6 : ∀ (x y : VExpr), (x.liftN 6 0).inst y 5 = x.liftN 5 0 := fun x y =>
    VExpr.inst_liftN_ge x y 5 0 5 (Nat.zero_le 5) (Nat.le_refl 5)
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
  have hEvApp : ∀ (ρ : List H.Val) x0 x1 x2 x3,
      H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      gEval H bud env U v M (x3 :: x2 :: x1 :: x0 :: ρ) cfg.app4 =
        gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3 :=
    fun ρ x0 x1 x2 x3 h0 h1 h2 h3 => by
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
        rw [hEvApp [] x0 x1 x2 x3 h0 h1 h2 h3]
  have hEvMin : ∀ mot, gEval H bud env U v M [mot] cfg.minTy =
      gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty := fun mot => by
    simp [PropK4Cfg.minTy, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3, hMC]
  obtain ⟨hMotM, hAppM, hMotAppSyn⟩ := gPropK4Mot_aux H bud env U v hcl hvPos S hwE hBEs
  let eR7 : VExpr := VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let eT7 : VExpr := .forallE cfg.app4 eR7; let eT6 : VExpr := .forallE cfg.ty3 eT7
  let eT5 : VExpr := .forallE cfg.ty2 eT6; let eT4 : VExpr := .forallE cfg.ty1 eT5
  let eT3 : VExpr := .forallE cfg.ty0 eT4; let eT2 : VExpr := .forallE cfg.minTy eT3
  have htyEq : cfg.recTy.instL [uE] = .forallE (cfg.motTy uE) eT2 := by
    simp [PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4, eT2, eT3, eT4,
      eT5, eT6, eT7, eR7, VExpr.apps, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3, hIe0, hIe1,
      hIe2, hIe3]
  have hTyR : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const cfg.indNm.mkRec [uE])
      (cfg.recTy.instL [uE]) := fun Δ' =>
    .constDF S.hcR rfl rfl (by simp [hwE]) (by simp [hwE]) (VLevel.listEquiv_refl _)
      (by simpa using hokR)
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] (cfg.recTy.instL [uE]))) Δ
      (cfg.recTy.instL [uE]) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBtop hTyM) (hSp Δ)
    simpa [instSub_closed (VExpr.closedN_instL (hcl.1 _ _ S.hcR).2)] using h1
  dsimp only [tyL]
  rw [htyEq] at hSynTop hMem hTyR ⊢
  rw [show gEval H bud env U v M [] (.forallE (cfg.motTy uE) eT2) =
      gPi H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)
        (fun mot => gEval H bud env U v M [mot] eT2) from by simp [gEval, hEvMot]] at hSynTop hMem ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := uMot) (w := u2) hwMot hw2 hBMot hBu2
    hMotM (fun mot hm => (hP mot hm).1) hMem
    ⟨_, by simpa [gSyn_gPi] using hSynTop, hTyR Δ⟩ fun pre1 Δ1 mot em _ hm rm => ?_
  have hM2 := gApp_mem_gPi H bud env U v hcl hvPos (u := uMot) (w := u2) hwMot hw2 hBMot hBu2
    hMotM (fun mot0 hm0 => (hP mot0 hm0).1) hMem hm
  rw [gPropK4RecVal, gApp_gLam H bud env U v hm] at hM2 ⊢
  have hSp2 := (htyEq ▸ hSp Δ1).2.2 [] Δ1 mot em (.refl _) (by rw [hEvMot]; exact hm)
    (by rw [hEvMot]; exact rm)
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu2 (hP mot hm).1) hSp2
  have hmT1 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ1)
  have hApp1 := IsDefEqB.appDF (hTyR Δ1) hmT1
  simp [eT2, eT3, eT4, eT5, eT6, eT7, eR7, PropK4Cfg.minTy, PropK4Cfg.app4, VExpr.apps,
    VExpr.inst, VExpr.liftN_zero, hIn0, hIn1, hIn2, hIn3, hIne0, hIne1, hIne2, hIne3] at hApp1
  have hH0M := hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3
  have hEq2 : gEval H bud env U v M [mot] eT2 = gPi H bud env U v
      (gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty)
      (fun h0 => gEval H bud env U v M [h0, mot] eT3) := by simp [eT2, gEval, hEvMin]
  rw [hEq2] at hM2 hSyn2 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := uE) (w := u3) hwE hw3 hBE hBu3 hH0M
    (fun h0 _ => ((hP mot hm).2 h0).1) hM2
    ⟨_, by simpa [gSyn_gPi, eT2, eT3, eT4, eT5, eT6, eT7, eR7, PropK4Cfg.minTy, PropK4Cfg.app4,
          VExpr.apps, vExprInstSub, hS0, hS1, hS2, hS3, hSe0, hSe1, hSe2, hSe3,
          VExpr.liftN_zero] using hSyn2, by simpa [HasTypeB, VExpr.liftN] using hApp1⟩
    fun pre2 Δ2 h0 eh0 hcc2 hh0 rh0 => ?_
  have hM3 := gApp_mem_gPi H bud env U v hcl hvPos (u := uE) (w := u3) hwE hw3 hBE hBu3 hH0M
    (fun h0' _ => ((hP mot hm).2 h0').1) hM2 hh0
  rw [gApp_gLam H bud env U v hh0] at hM3 ⊢
  have rm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc2 rm
  have hSp3 := hSp2.2.2 pre2 Δ2 h0 eh0 hcc2 (by rw [hEvMin]; exact hh0) (by rw [hEvMin]; exact rh0)
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu3 ((hP mot hm).2 h0).1) hSp3
  have hmT2 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm2
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ2)
  have hhT2 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 rh0
    (hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm2 (S.hR0 Δ2) (S.hR1 Δ2) (S.hR2 Δ2) (S.hR3 Δ2)
      (gPropK4Ctor_rel_self H bud env U v hcl S Δ2))
  have hApp2a := IsDefEqB.appDF (hTyR Δ2) hmT2
  simp [eT2, eT3, eT4, eT5, eT6, eT7, eR7, PropK4Cfg.minTy, PropK4Cfg.app4, VExpr.apps,
    VExpr.inst, VExpr.liftN_zero, hIn0, hIn1, hIn2, hIn3, hIne0, hIne1, hIne2, hIne3] at hApp2a
  have hApp2 := IsDefEqB.appDF hApp2a (by simpa [HasTypeB, VExpr.apps] using hhT2)
  simp [VExpr.inst, hIn0, hIn1, hIn2, hIn3, hLc6] at hApp2
  have hEq3 : gEval H bud env U v M [h0, mot] eT3 = gPi H bud env U v T0
      (fun x0 => gEval H bud env U v M [x0, h0, mot] eT4) := by simp [eT3, gEval, hEv0]
  rw [hEq3] at hM3 hSyn3 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial hw4
    hB1 hBu4 S.hT0 (fun x0 hx0 => (((hP mot hm).2 h0).2 x0 hx0).1) hM3
    ⟨_, by simpa [gSyn_gPi, eT3, eT4, eT5, eT6, eT7, eR7, PropK4Cfg.app4, VExpr.apps, vExprInstSub,
          hS0, hS1, hS2, hS3, VExpr.liftN_zero] using hSyn3,
      by simpa [HasTypeB, VExpr.liftN] using hApp2⟩
    fun pre3 Δ3 x0 a0 hcc3 hx0 r0 => ?_
  have hM4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial hw4
    hB1 hBu4 S.hT0 (fun x0' hx0' => (((hP mot hm).2 h0).2 x0' hx0').1) hM3 hx0
  rw [gApp_gLam H bud env U v hx0] at hM4 ⊢
  have rm3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc3 rm2
  have rh3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 hcc3 rh0
  have hSp4 := hSp3.2.2 pre3 Δ3 x0 a0 hcc3 (by rw [hEv0]; exact hx0) (by rw [hEv0]; exact r0)
  have hSyn4 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu4 (((hP mot hm).2 h0).2 x0 hx0).1) hSp4
  have hmT3 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm3
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ3)
  have hhT3 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 rh3
    (hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm3 (S.hR0 Δ3) (S.hR1 Δ3) (S.hR2 Δ3) (S.hR3 Δ3)
      (gPropK4Ctor_rel_self H bud env U v hcl S Δ3))
  have t0_3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 hx0 r0 (S.hSyn0 Δ3)
  have hEq4 : gEval H bud env U v M [x0, h0, mot] eT4 = gPi H bud env U v T1
      (fun x1 => gEval H bud env U v M [x1, x0, h0, mot] eT5) := by simp [eT4, gEval, hEv1]
  rw [hEq4] at hM4 hSyn4 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u5) trivial hw5
    hB1 hBu5 S.hT1 (fun x1 hx1 => ((((hP mot hm).2 h0).2 x0 hx0).2 x1 hx1).1) hM4
    ⟨_, by simpa [gSyn_gPi, eT4, eT5, eT6, eT7, eR7, PropK4Cfg.app4, VExpr.apps, vExprInstSub,
          hS1, hS2, hS3, VExpr.liftN_zero] using hSyn4,
      by simpa [HasTypeB, VExpr.apps, VExpr.liftN] using
        gPropK4Rec_app3_hasTypeB bud env U v S.wf S.hcR hwE hokR hmT3 hhT3 t0_3⟩
    fun pre4 Δ4 x1 a1 hcc4 hx1 r1 => ?_
  have hM5 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u5) trivial hw5
    hB1 hBu5 S.hT1 (fun x1' hx1' => ((((hP mot hm).2 h0).2 x0 hx0).2 x1' hx1').1) hM4 hx1
  rw [gApp_gLam H bud env U v hx1] at hM5 ⊢
  have rm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc4 rm3
  have rh4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 hcc4 rh3
  have r0_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc4 r0
  have hSp5 := hSp4.2.2 pre4 Δ4 x1 a1 hcc4 (by rw [hEv1]; exact hx1) (by rw [hEv1]; exact r1)
  have hSyn5 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu5 ((((hP mot hm).2 h0).2 x0 hx0).2 x1 hx1).1) hSp5
  have hmT4 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm4
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ4)
  have hhT4 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 rh4
    (hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm4 (S.hR0 Δ4) (S.hR1 Δ4) (S.hR2 Δ4) (S.hR3 Δ4)
      (gPropK4Ctor_rel_self H bud env U v hcl S Δ4))
  have t0_4 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 hx0 r0_4 (S.hSyn0 Δ4)
  have t1_4 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 hx1 r1 (S.hSyn1 Δ4)
  have hApp4 := IsDefEqB.appDF
    (gPropK4Rec_app3_hasTypeB bud env U v S.wf S.hcR hwE hokR hmT4 hhT4 t0_4) t1_4
  simp [VExpr.apps, VExpr.inst, hIn2, hIn3, hLc3, hLc4] at hApp4
  have hEq5 : gEval H bud env U v M [x1, x0, h0, mot] eT5 = gPi H bud env U v T2
      (fun x2 => gEval H bud env U v M [x2, x1, x0, h0, mot] eT6) := by simp [eT5, gEval, hEv2]
  rw [hEq5] at hM5 hSyn5 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u6) trivial hw6
    hB1 hBu6 S.hT2 (fun x2 hx2 => (((((hP mot hm).2 h0).2 x0 hx0).2 x1 hx1).2 x2 hx2).1) hM5
    ⟨_, by simpa [gSyn_gPi, eT5, eT6, eT7, eR7, PropK4Cfg.app4, VExpr.apps, vExprInstSub,
          hS2, hS3, VExpr.liftN_zero] using hSyn5, by simpa [HasTypeB, VExpr.liftN] using hApp4⟩
    fun pre5 Δ5 x2 a2 hcc5 hx2 r2 => ?_
  have hM6 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u6) trivial hw6
    hB1 hBu6 S.hT2 (fun x2' hx2' => (((((hP mot hm).2 h0).2 x0 hx0).2 x1 hx1).2 x2' hx2').1) hM5 hx2
  rw [gApp_gLam H bud env U v hx2] at hM6 ⊢
  have rm5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc5 rm4
  have rh5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 hcc5 rh4
  have r0_5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc5 r0_4
  have r1_5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 hcc5 r1
  have hSp6 := hSp5.2.2 pre5 Δ5 x2 a2 hcc5 (by rw [hEv2]; exact hx2) (by rw [hEv2]; exact r2)
  have hSyn6 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu6
      (((((hP mot hm).2 h0).2 x0 hx0).2 x1 hx1).2 x2 hx2).1) hSp6
  have hmT5 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm5
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ5)
  have hhT5 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 rh5
    (hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm5 (S.hR0 Δ5) (S.hR1 Δ5) (S.hR2 Δ5) (S.hR3 Δ5)
      (gPropK4Ctor_rel_self H bud env U v hcl S Δ5))
  have t0_5 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 hx0 r0_5 (S.hSyn0 Δ5)
  have t1_5 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 hx1 r1_5 (S.hSyn1 Δ5)
  have t2_5 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 hx2 r2 (S.hSyn2 Δ5)
  have hApp5a := IsDefEqB.appDF
    (gPropK4Rec_app3_hasTypeB bud env U v S.wf S.hcR hwE hokR hmT5 hhT5 t0_5) t1_5
  simp [VExpr.apps, VExpr.inst, hIn2, hIn3, hLc3, hLc4] at hApp5a
  have hApp5 := IsDefEqB.appDF hApp5a t2_5
  simp [VExpr.inst, hIn3, hLc2, hLc3] at hApp5
  have hEq6 : gEval H bud env U v M [x2, x1, x0, h0, mot] eT6 = gPi H bud env U v T3
      (fun x3 => gEval H bud env U v M [x3, x2, x1, x0, h0, mot] eT7) := by simp [eT6, gEval, hEv3]
  rw [hEq6] at hM6 hSyn6 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u7) trivial hw7
    hB1 hBu7 S.hT3 (fun x3 hx3 => (((((hP mot hm).2 h0).2 x0 hx0).2 x1 hx1).2 x2 hx2).2 x3 hx3) hM6
    ⟨_, by simpa [gSyn_gPi, eT6, eT7, eR7, PropK4Cfg.app4, VExpr.apps, vExprInstSub,
          hS3, VExpr.liftN_zero] using hSyn6, by simpa [HasTypeB, VExpr.liftN] using hApp5⟩
    fun pre6 Δ6 x3 a3 hcc6 hx3 r3 => ?_
  have hM7 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u7) trivial hw7
    hB1 hBu7 S.hT3
    (fun x3' hx3' => (((((hP mot hm).2 h0).2 x0 hx0).2 x1 hx1).2 x2 hx2).2 x3' hx3') hM6 hx3
  rw [gApp_gLam H bud env U v hx3] at hM7 ⊢
  have rm6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc6 rm5
  have rh6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 hcc6 rh5
  have r0_6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc6 r0_5
  have r1_6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 hcc6 r1_5
  have r2_6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 hx2 hcc6 r2
  have hSp7 := hSp6.2.2 pre6 Δ6 x3 a3 hcc6 (by rw [hEv3]; exact hx3) (by rw [hEv3]; exact r3)
  have hSyn7 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu7
      ((((((hP mot hm).2 h0).2 x0 hx0).2 x1 hx1).2 x2 hx2).2 x3 hx3)) hSp7
  have hmT6 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm6
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ6)
  have hhT6 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 rh6
    (hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm6 (S.hR0 Δ6) (S.hR1 Δ6) (S.hR2 Δ6) (S.hR3 Δ6)
      (gPropK4Ctor_rel_self H bud env U v hcl S Δ6))
  have t0_6 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 hx0 r0_6 (S.hSyn0 Δ6)
  have t1_6 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 hx1 r1_6 (S.hSyn1 Δ6)
  have t2_6 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 hx2 r2_6 (S.hSyn2 Δ6)
  have t3_6 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT3 hx3 r3 (S.hSyn3 Δ6)
  have hApp6a := IsDefEqB.appDF
    (gPropK4Rec_app3_hasTypeB bud env U v S.wf S.hcR hwE hokR hmT6 hhT6 t0_6) t1_6
  simp [VExpr.apps, VExpr.inst, hIn2, hIn3, hLc3, hLc4] at hApp6a
  have hApp6b := IsDefEqB.appDF hApp6a t2_6; simp [VExpr.inst, hIn3, hLc2, hLc3] at hApp6b
  have hApp6 := IsDefEqB.appDF hApp6b t3_6; simp [VExpr.inst, VExpr.liftN_zero, hLc, hLc2] at hApp6
  have hAppMx := (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2
  have hAppCx := gEffCar_gPropK4App H bud env U v hcl S hx0 hx1 hx2 hx3
  have hEq7 : gEval H bud env U v M [x3, x2, x1, x0, h0, mot] eT7 =
      gPi H bud env U v (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
        (fun t => gApp H (gApp H (gApp H (gApp H (gApp H mot x0) x1) x2) x3) t) := by
    simp [eT7, eR7, VExpr.apps, gEval, hEvApp [h0, mot] x0 x1 x2 x3 hx0 hx1 hx2 hx3]
  rw [hEq7] at hM7 hSyn7 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE hAppMx
    (fun t ht => by
      rw [hAppCx, H.mem_singleton] at ht; subst ht
      exact hAppM mot x0 x1 x2 x3 hm hx0 hx1 hx2 hx3) hM7
    ⟨_, by simpa [gSyn_gPi, eT7, eR7, PropK4Cfg.app4, VExpr.apps, vExprInstSub,
          VExpr.liftN_zero] using hSyn7, by simpa [HasTypeB, VExpr.liftN] using hApp6⟩
    fun pre7 Δ7 t et hcc7 ht rt => ?_
  rw [gApp_gLam H bud env U v ht]
  rw [hAppCx, H.mem_singleton] at ht; subst ht
  have rm7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc7 rm6
  have rh7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 hcc7 rh6
  have r0_7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc7 r0_6
  have r1_7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 hcc7 r1_6
  have r2_7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 hx2 hcc7 r2_6
  have r3_7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT3 hx3 hcc7 r3
  have hmT7 := gBool_hasType_of_rel_aux H bud env U v hBMot hMotM hm rm7
    (gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE (VLevel.equiv_refl _) hBEs Δ7)
  have hhT7 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 rh7
    (hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm7 (S.hR0 Δ7) (S.hR1 Δ7) (S.hR2 Δ7) (S.hR3 Δ7)
      (gPropK4Ctor_rel_self H bud env U v hcl S Δ7))
  have t0_7 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 hx0 r0_7 (S.hSyn0 Δ7)
  have t1_7 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 hx1 r1_7 (S.hSyn1 Δ7)
  have t2_7 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 hx2 r2_7 (S.hSyn2 Δ7)
  have t3_7 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT3 hx3 r3_7 (S.hSyn3 Δ7)
  have htT7 := gBool_hasType_of_rel_aux H bud env U v hB0 hAppMx
    (by rw [hAppCx, H.mem_singleton]) rt
    (gPropK4Syn_self H bud env U v hcl S hx0 hx1 hx2 hx3 r0_7 r1_7 r2_7 r3_7).2
  by_cases hEqV : x0 = v0 ∧ x1 = v1 ∧ x2 = v2 ∧ x3 = v3
  · rw [ite_eq_left hEqV]; rcases hEqV with ⟨rfl, rfl, rfl, rfl⟩
    have e0 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT0 S.hV0 r0_7 (S.hR0 Δ7) (S.hSyn0 Δ7)
    have e1 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT1 S.hV1 r1_7 (S.hR1 Δ7) (S.hSyn1 Δ7)
    have e2 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT2 S.hV2 r2_7 (S.hR2 Δ7) (S.hSyn2 Δ7)
    have e3 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT3 S.hV3 r3_7 (S.hR3 Δ7) (S.hSyn3 Δ7)
    have hIC : HasTypeB InBound bud env U v Δ7 (.const cfg.indNm []) cfg.indTy := by
      simpa [HasTypeB, PropK4Cfg.indTy, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Δ7) S.hcI rfl rfl (by simp) (by simp) .nil S.hokI
    have hITyEq : IsDefEqB InBound bud env U v Δ7
        (VExpr.apps (.const cfg.indNm []) [
          (((a0.liftN pre4.length 0).liftN pre5.length 0).liftN pre6.length 0).liftN pre7.length 0,
          ((a1.liftN pre5.length 0).liftN pre6.length 0).liftN pre7.length 0,
          (a2.liftN pre6.length 0).liftN pre7.length 0,
          a3.liftN pre7.length 0])
        cfg.ctorTy (.sort .zero) := by
      have ha1 := IsDefEqB.appDF hIC e0; simp only [VExpr.inst, hIn1, hIn2, hIn3] at ha1
      have ha2 := IsDefEqB.appDF ha1 e1; simp only [VExpr.inst, hIn2, hIn3] at ha2
      have ha3 := IsDefEqB.appDF ha2 e2; simp only [VExpr.inst, hIn3] at ha3
      simpa [PropK4Cfg.ctorTy, VExpr.apps, VExpr.inst] using IsDefEqB.appDF ha3 e3
    have htC : HasTypeB InBound bud env U v Δ7 et cfg.ctorTy := .defeq hB0 hITyEq htT7
    have hRedK := vPropK4Decl_k_beta_red H bud env U v hcl S.wf S.hcI S.hcC S.hcR hdK S.hokI S.hokC
      hwE hBEs hokR hokK hTy0 hTy1 hTy2 hTy3 he0 he1 he2 he3 hmT7 hhT7 htC
    obtain ⟨hCong, hMotCong⟩ := gPropK4Rec_app7_congr bud env U v S.wf S.hcR hwE hokR hmT7 hhT7
      e0 e1 e2 e3 htT7
    have hFull := IsDefEqB.symm (.trans (.defeq hBE hMotCong hCong) hRedK)
    have hSynTarget := hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm7 (S.hR0 Δ7) (S.hR1 Δ7) (S.hR2 Δ7)
      (S.hR3 Δ7) (by
        rw [gEffRel_gPropK4App_iff H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3]
        have hS := (gPropK4Syn_self H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3
          (S.hR0 Δ7) (S.hR1 Δ7) (S.hR2 Δ7) (S.hR3 Δ7)).2
        rw [gPropK4App, gSyn_gPropInd] at hS; exact ⟨cfg.ctorTy, hS, htC⟩)
    simpa [VExpr.apps, VExpr.liftN] using
      gBool_rel_closed_isDefEqB_aux H bud env U v hBE hH0M hh0 rh7 hSynTarget hFull
  · rw [ite_eq_right hEqV]
    have hTargetM := hAppM mot x0 x1 x2 x3 hm hx0 hx1 hx2 hx3
    have hIsT := isGType_of_mem_gSortCar H bud env U v hBE hTargetM
    obtain ⟨_, _, _, synT, _, _, reflT, _, hTeq, _, _, _, _, _, _, _, hreflT⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v hTargetM
    rw [gEffRefl_of_isGType H bud env U v hIsT, gEffRel_of_isGType H bud env U v hIsT, hTeq,
      gReflMap_gType, gRelMap_gType]
    have hTm := gPropK4RecNeutSyn_isTmSyn H bud env U v hcl hvPos S hMI hwE hBEs hm hh0 hx0 hx1
      hx2 hx3
    rw [hTeq, gSyn_gType] at hTm
    have hTmDec : IsTmSyn InBound bud env U v (decKSet H synT)
        (decKSet H (encKSet H (gPropK4RecNeutSyn H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3
          uE mot h0 x0 x1 x2 x3))) := by
      have hEq : decKSet H (encKSet H (gPropK4RecNeutSyn H bud env U v cfg.indNm T0 T1 T2 T3
          v0 v1 v2 v3 uE mot h0 x0 x1 x2 x3)) =
          gPropK4RecNeutSyn H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3 uE mot h0 x0 x1 x2
            x3 := by
        funext Δ' e'; exact propext (decKSet_encKSet H _ Δ' e')
      rw [hEq]; exact hTm
    refine (hreflT _ (encKSet_mem_powerset H _)).2 hTmDec Δ7 _ ((decKSet_encKSet H _ _ _).mpr ?_)
    have hResSyn := hMotAppSyn hm hx0 hx1 hx2 hx3 rm7 r0_7 r1_7 r2_7 r3_7 rt
    have hApp7a := IsDefEqB.appDF
      (gPropK4Rec_app3_hasTypeB bud env U v S.wf S.hcR hwE hokR hmT7 hhT7 t0_7) t1_7
    simp [VExpr.apps, VExpr.inst, hIn2, hIn3, hLc3, hLc4] at hApp7a
    have hApp7b := IsDefEqB.appDF hApp7a t2_7; simp [VExpr.inst, hIn3, hLc2, hLc3] at hApp7b
    have hApp7c := IsDefEqB.appDF hApp7b t3_7; simp [VExpr.inst, VExpr.liftN_zero, hLc,
      hLc2] at hApp7c
    have hApp7 := IsDefEqB.appDF hApp7c (by simpa [HasTypeB, VExpr.apps] using htT7)
    simp [VExpr.inst, VExpr.liftN_zero, hLc] at hApp7
    exact ⟨uE, _, _, _, _, _, _, _, _, VLevel.equiv_refl _, hwE, hokR, rm7, rh7, r0_7, r1_7,
      r2_7, r3_7, rt, hResSyn, by simpa [HasTypeB, VExpr.apps, VExpr.liftN] using hApp7⟩

end PropK4RecConstSec

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 gPropK4Rec_const_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRecConst
