/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWp
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Step 7 (`vPropK4Decl` / `NativeBinWp`) Body Typing, K-Beta &
`DefEqsSynInvB`
(`SingleFile/UnivKissat10TailGEnvWpInv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) syntactic inversion and K-reduction
combinators for `PropK4Cfg` (`vPropK4Decl_bodies_hasTypeB`, `vPropK4Decl_k_beta_red`,
`vPropK4Decl_defeqs_synInvB`, `vPropK4Decl_const_ty_equiv`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpInv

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

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvWpInv leaked arch imports: {arch.toList}"

public section

section PropK4InvSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
include H

/-! ## 3. `PropK4Cfg` Body Typing, K-Beta Reduction, & `DefEqsSynInvB` Step Combinators -/

/-- Uniform `HasTypeB` derivations for the nested lambda bodies of `cfg.iotaDf` and `cfg.kDf`! -/
theorem vPropK4Decl_bodies_hasTypeB {cfg : PropK4Cfg} (hwf : PropK4WF cfg)
    (hcI : env.constants cfg.indNm = some ⟨0, cfg.indTy⟩)
    (hcC : env.constants cfg.ctorNm = some ⟨0, cfg.ctorTy⟩)
    (hcR : env.constants cfg.indNm.mkRec = some ⟨1, cfg.recTy⟩)
    (hokI : bud.okConst cfg.indNm []) (hokC : bud.okConst cfg.ctorNm [])
    {uE : VLevel} (hwE : uE.WF U) (hBEs : InBound (uE.eval v + 1))
    (hokR : bud.okConst cfg.indNm.mkRec [uE.eval v])
    (hTy0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty0 (.sort (.succ .zero)))
    (hTy1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty1 (.sort (.succ .zero)))
    (hTy2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty2 (.sort (.succ .zero)))
    (hTy3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty3 (.sort (.succ .zero)))
    (he0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e0 cfg.ty0)
    (he1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e1 cfg.ty1)
    (he2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e2 cfg.ty2)
    (he3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e3 cfg.ty3) (Δ : List VExpr) :
    let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ uE)))))
    let Γ2 := cfg.minTy :: cfg.motTy uE :: Δ
    let Γ3 := cfg.ctorTy :: Γ2
    HasTypeB InBound bud env U v Δ (cfg.motTy uE) (.sort uMot) ∧
    HasTypeB InBound bud env U v (cfg.motTy uE :: Δ) cfg.minTy (.sort uE) ∧
    HasTypeB InBound bud env U v Γ2 cfg.ctorTy (.sort .zero) ∧
    HasTypeB InBound bud env U v Γ2
      (VExpr.apps (.const cfg.indNm.mkRec [uE])
        [.bvar 1, .bvar 0, cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []])
      (VExpr.apps (.bvar 1) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]) ∧
    HasTypeB InBound bud env U v Γ2 (.bvar 0)
      (VExpr.apps (.bvar 1) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]) ∧
    HasTypeB InBound bud env U v Γ3
      (VExpr.apps (.const cfg.indNm.mkRec [uE])
        [.bvar 2, .bvar 1, cfg.e0, cfg.e1, cfg.e2, cfg.e3, .bvar 0])
      (VExpr.apps (.bvar 2) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .bvar 0]) ∧
    HasTypeB InBound bud env U v Γ3 (.bvar 1)
      (VExpr.apps (.bvar 2) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .bvar 0]) := by
  intro uMot Γ2 Γ3
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBm0 := inBound_imax H hB0 hBEs'
  have hBm1 := inBound_imax H hB1 hBm0
  have hBm2 := inBound_imax H hB1 hBm1
  have hBm3 := inBound_imax H hB1 hBm2
  have hL0 := vExpr_liftN_wf00 hwf.ty0.2; have hL1 := vExpr_liftN_wf00 hwf.ty1.2
  have hL2 := vExpr_liftN_wf00 hwf.ty2.2; have hL3 := vExpr_liftN_wf00 hwf.ty3.2
  have hLe0 := vExpr_liftN_wf00 hwf.e0.2; have hLe1 := vExpr_liftN_wf00 hwf.e1.2
  have hLe2 := vExpr_liftN_wf00 hwf.e2.2; have hLe3 := vExpr_liftN_wf00 hwf.e3.2
  have hI0 := vExpr_instL_wf00 hwf.ty0.1; have hI1 := vExpr_instL_wf00 hwf.ty1.1
  have hI2 := vExpr_instL_wf00 hwf.ty2.1; have hI3 := vExpr_instL_wf00 hwf.ty3.1
  have hIe0 := vExpr_instL_wf00 hwf.e0.1; have hIe1 := vExpr_instL_wf00 hwf.e1.1
  have hIe2 := vExpr_instL_wf00 hwf.e2.1; have hIe3 := vExpr_instL_wf00 hwf.e3.1
  have hIn0 := vExpr_inst_wf00 hwf.ty0.2; have hIn1 := vExpr_inst_wf00 hwf.ty1.2
  have hIn2 := vExpr_inst_wf00 hwf.ty2.2; have hIn3 := vExpr_inst_wf00 hwf.ty3.2
  have hIne0 := vExpr_inst_wf00 hwf.e0.2; have hIne1 := vExpr_inst_wf00 hwf.e1.2
  have hIne2 := vExpr_inst_wf00 hwf.e2.2; have hIne3 := vExpr_inst_wf00 hwf.e3.2
  have hMkI : ∀ {Γ0 a0 a1 a2 a3},
      HasTypeB InBound bud env U v Γ0 a0 cfg.ty0 → HasTypeB InBound bud env U v Γ0 a1 cfg.ty1 →
      HasTypeB InBound bud env U v Γ0 a2 cfg.ty2 → HasTypeB InBound bud env U v Γ0 a3 cfg.ty3 →
      HasTypeB InBound bud env U v Γ0 (VExpr.apps (.const cfg.indNm []) [a0, a1, a2, a3])
        (.sort .zero) := fun {Γ0 a0 a1 a2 a3} t0 t1 t2 t3 => by
    have hC : HasTypeB InBound bud env U v Γ0 (.const cfg.indNm []) cfg.indTy := by
      simpa [HasTypeB, PropK4Cfg.indTy, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ0) hcI rfl rfl (by simp) (by simp) .nil hokI
    have h1 := IsDefEqB.appDF hC t0; simp only [VExpr.inst, hIn1, hIn2, hIn3] at h1
    have h2 := IsDefEqB.appDF h1 t1; simp only [VExpr.inst, hIn2, hIn3] at h2
    have h3 := IsDefEqB.appDF h2 t2; simp only [VExpr.inst, hIn3] at h3
    simpa [HasTypeB, VExpr.apps, VExpr.inst] using IsDefEqB.appDF h3 t3
  have hMkC : ∀ Γ0, HasTypeB InBound bud env U v Γ0 (.const cfg.ctorNm []) cfg.ctorTy :=
    fun Γ0 => by
    simpa [HasTypeB, PropK4Cfg.ctorTy, VExpr.apps, VExpr.instL, VLevel.inst,
        hIe0, hIe1, hIe2, hIe3] using
      IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ0) hcC rfl rfl (by simp) (by simp) .nil hokC
  have hMkR : ∀ {Γ0 emot eh0 a0 a1 a2 a3 et},
      HasTypeB InBound bud env U v Γ0 emot (cfg.motTy uE) →
      HasTypeB InBound bud env U v Γ0 eh0
        (VExpr.apps emot [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]) →
      HasTypeB InBound bud env U v Γ0 a0 cfg.ty0 → HasTypeB InBound bud env U v Γ0 a1 cfg.ty1 →
      HasTypeB InBound bud env U v Γ0 a2 cfg.ty2 → HasTypeB InBound bud env U v Γ0 a3 cfg.ty3 →
      HasTypeB InBound bud env U v Γ0 et (VExpr.apps (.const cfg.indNm []) [a0, a1, a2, a3]) →
      HasTypeB InBound bud env U v Γ0
        (VExpr.apps (.const cfg.indNm.mkRec [uE]) [emot, eh0, a0, a1, a2, a3, et])
        (VExpr.apps emot [a0, a1, a2, a3, et]) := fun {Γ0 emot eh0 a0 a1 a2 a3 et} hm hh t0 t1 t2 t3
          ht => by
    have hC : HasTypeB InBound bud env U v Γ0 (.const cfg.indNm.mkRec [uE])
        (cfg.recTy.instL [uE]) :=
      .constDF hcR rfl rfl (by simp [hwE]) (by simp [hwE]) (VLevel.listEquiv_refl _)
        (by simpa using hokR)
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
    simp only [PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4, VExpr.apps,
      List.foldl_cons, List.foldl_nil, VExpr.instL, List.map_nil, VLevel.inst,
      List.getD_cons_zero, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3] at hC
    have h1 := IsDefEqB.appDF hC (by simpa [HasTypeB, PropK4Cfg.motTy, PropK4Cfg.app4,
      VExpr.apps] using hm)
    simp [VExpr.inst, VExpr.liftN_zero, hIn0, hIn1, hIn2, hIn3, hIne0, hIne1, hIne2, hIne3] at h1
    have h2 := IsDefEqB.appDF h1 (by simpa [HasTypeB, VExpr.apps] using hh)
    simp [VExpr.inst, hIn0, hIn1, hIn2, hIn3, hLc6] at h2
    have h3 := IsDefEqB.appDF h2 t0
    simp [VExpr.inst, hIn1, hIn2, hIn3, hLc5] at h3
    have h4 := IsDefEqB.appDF h3 t1
    simp [VExpr.inst, hIn2, hIn3, hLc3, hLc4] at h4
    have h5 := IsDefEqB.appDF h4 t2
    simp [VExpr.inst, hIn3, hLc2, hLc3] at h5
    have h6 := IsDefEqB.appDF h5 t3
    simp [VExpr.inst, VExpr.liftN_zero, hLc, hLc2] at h6
    simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN_zero, hLc] using
      IsDefEqB.appDF h6 (by simpa [HasTypeB, VExpr.apps] using ht)
  have hMotTy : HasTypeB InBound bud env U v Δ (cfg.motTy uE) (.sort uMot) := by
    let Γ4 := cfg.ty3 :: cfg.ty2 :: cfg.ty1 :: cfg.ty0 :: Δ
    have b3 : HasTypeB InBound bud env U v Γ4 (.bvar 3) cfg.ty0 := by
      simpa [HasTypeB, hL0] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) (.succ (.succ (.succ .zero)))
    have b2 : HasTypeB InBound bud env U v Γ4 (.bvar 2) cfg.ty1 := by
      simpa [HasTypeB, hL1] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) (.succ (.succ .zero))
    have b1 : HasTypeB InBound bud env U v Γ4 (.bvar 1) cfg.ty2 := by
      simpa [HasTypeB, hL2] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) (.succ .zero)
    have b0 : HasTypeB InBound bud env U v Γ4 (.bvar 0) cfg.ty3 := by
      simpa [HasTypeB, hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) .zero
    exact .forallEDF hB1 hBm3 (hTy0 _) (.forallEDF hB1 hBm2 (hTy1 _) (.forallEDF hB1 hBm1 (hTy2 _)
      (.forallEDF hB1 hBm0 (hTy3 _) (.forallEDF H.inBound_zero hBEs (hMkI b3 b2 b1 b0)
        (.sortDF hwE hwE (VLevel.equiv_refl _) hBEs)))))
  have hMinTy : HasTypeB InBound bud env U v (cfg.motTy uE :: Δ) cfg.minTy (.sort uE) := by
    have hm0 : HasTypeB InBound bud env U v (cfg.motTy uE :: Δ) (.bvar 0) (cfg.motTy uE) := by
      simpa [HasTypeB, PropK4Cfg.motTy, PropK4Cfg.app4, VExpr.apps, VExpr.liftN, hL0, hL1, hL2,
        hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := cfg.motTy uE :: Δ) .zero
    have h1 := IsDefEqB.appDF hm0 (he0 _)
    simp [PropK4Cfg.app4, VExpr.apps, VExpr.inst, hIn1, hIn2, hIn3, hLe0] at h1
    have h2 := IsDefEqB.appDF h1 (he1 _); simp [VExpr.inst, hIn2, hIn3, hLe1, hIne0] at h2
    have h3 := IsDefEqB.appDF h2 (he2 _); simp [VExpr.inst, hIn3, hLe2, hIne0, hIne1] at h3
    have h4 := IsDefEqB.appDF h3 (he3 _); simp [VExpr.inst, hLe3, hIne0, hIne1, hIne2] at h4
    simpa [HasTypeB, PropK4Cfg.minTy, VExpr.apps, VExpr.inst] using
      IsDefEqB.appDF h4 (by simpa [HasTypeB, PropK4Cfg.ctorTy, VExpr.apps] using hMkC _)
  have hCtorTy : HasTypeB InBound bud env U v Γ2 cfg.ctorTy (.sort .zero) :=
    hMkI (he0 _) (he1 _) (he2 _) (he3 _)
  have hm2 : HasTypeB InBound bud env U v Γ2 (.bvar 1) (cfg.motTy uE) := by
    simpa [HasTypeB, PropK4Cfg.motTy, PropK4Cfg.app4, VExpr.apps, VExpr.liftN, hL0, hL1, hL2,
      hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
      (Γ := Γ2) (.succ .zero)
  have hh2 : HasTypeB InBound bud env U v Γ2 (.bvar 0)
      (VExpr.apps (.bvar 1) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]) := by
    simpa [HasTypeB, PropK4Cfg.minTy, VExpr.apps, VExpr.liftN, hLe0, hLe1, hLe2, hLe3] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ2) .zero
  have hIL := hMkR hm2 hh2 (he0 _) (he1 _) (he2 _) (he3 _) (hMkC _)
  have hm3 : HasTypeB InBound bud env U v Γ3 (.bvar 2) (cfg.motTy uE) := by
    simpa [HasTypeB, PropK4Cfg.motTy, PropK4Cfg.app4, VExpr.apps, VExpr.liftN, hL0, hL1, hL2,
      hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
      (Γ := Γ3) (.succ (.succ .zero))
  have hh3 : HasTypeB InBound bud env U v Γ3 (.bvar 1)
      (VExpr.apps (.bvar 2) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]) := by
    simpa [HasTypeB, PropK4Cfg.minTy, VExpr.apps, VExpr.liftN, hLe0, hLe1, hLe2, hLe3] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ3) (.succ .zero)
  have ht3 : HasTypeB InBound bud env U v Γ3 (.bvar 0) cfg.ctorTy := by
    simpa [HasTypeB, PropK4Cfg.ctorTy, VExpr.apps, VExpr.liftN, hLe0, hLe1, hLe2, hLe3] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ3) .zero
  have hKL := hMkR hm3 hh3 (he0 _) (he1 _) (he2 _) (he3 _) ht3
  have hKR : HasTypeB InBound bud env U v Γ3 (.bvar 1)
      (VExpr.apps (.bvar 2) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .bvar 0]) := by
    have hPrf : IsDefEqB InBound bud env U v Γ3 (.const cfg.ctorNm []) (.bvar 0) cfg.ctorTy :=
      .proofIrrel (hMkI (he0 _) (he1 _) (he2 _) (he3 _)) (hMkC _) ht3
    have h1 := IsDefEqB.appDF hm3 (he0 _)
    simp [PropK4Cfg.app4, VExpr.apps, VExpr.inst, hIn1, hIn2, hIn3, hLe0] at h1
    have h2 := IsDefEqB.appDF h1 (he1 _); simp [VExpr.inst, hIn2, hIn3, hLe1, hIne0] at h2
    have h3 := IsDefEqB.appDF h2 (he2 _); simp [VExpr.inst, hIn3, hLe2, hIne0, hIne1] at h3
    have h4 := IsDefEqB.appDF h3 (he3 _); simp [VExpr.inst, hLe3, hIne0, hIne1, hIne2] at h4
    have hTyEq : IsDefEqB InBound bud env U v Γ3
        (VExpr.apps (.bvar 2) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []])
        (VExpr.apps (.bvar 2) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .bvar 0]) (.sort uE) := by
      simpa [VExpr.apps, VExpr.inst] using
        IsDefEqB.appDF h4 (by simpa [PropK4Cfg.ctorTy, VExpr.apps] using hPrf)
    exact .defeq hBE hTyEq hh3
  exact ⟨hMotTy, hMinTy, hCtorTy, hIL, hh2, hKL, hKR⟩

/-- Applied K-reduction in `IsDefEqB`: from `cfg.kDf` in `env.defeqs`, derives
`I.rec.{uE} emot eh0 e0 e1 e2 e3 et ≡ eh0 : emot e0 e1 e2 e3 et`! -/
theorem vPropK4Decl_k_beta_red {cfg : PropK4Cfg} (hcl : env.Closed) (hwf : PropK4WF cfg)
    (hcI : env.constants cfg.indNm = some ⟨0, cfg.indTy⟩)
    (hcC : env.constants cfg.ctorNm = some ⟨0, cfg.ctorTy⟩)
    (hcR : env.constants cfg.indNm.mkRec = some ⟨1, cfg.recTy⟩)
    (hdK : env.defeqs cfg.kDf)
    (hokI : bud.okConst cfg.indNm []) (hokC : bud.okConst cfg.ctorNm [])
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
    (he3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e3 cfg.ty3)
    {Δ : List VExpr} {emot eh0 et : VExpr}
    (hm : HasTypeB InBound bud env U v Δ emot (cfg.motTy uE))
    (hh : HasTypeB InBound bud env U v Δ eh0
      (VExpr.apps emot [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .const cfg.ctorNm []]))
    (ht : HasTypeB InBound bud env U v Δ et cfg.ctorTy) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const cfg.indNm.mkRec [uE]) [emot, eh0, cfg.e0, cfg.e1, cfg.e2, cfg.e3, et])
      eh0 (VExpr.apps emot [cfg.e0, cfg.e1, cfg.e2, cfg.e3, et]) := by
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBMot := inBound_imax H hB1 (inBound_imax H hB1 (inBound_imax H hB1
    (inBound_imax H hB1 (inBound_imax H hB0 hBEs'))))
  have hI0 := vExpr_instL_wf00 hwf.ty0.1; have hI1 := vExpr_instL_wf00 hwf.ty1.1
  have hI2 := vExpr_instL_wf00 hwf.ty2.1; have hI3 := vExpr_instL_wf00 hwf.ty3.1
  have hIe0 := vExpr_instL_wf00 hwf.e0.1; have hIe1 := vExpr_instL_wf00 hwf.e1.1
  have hIe2 := vExpr_instL_wf00 hwf.e2.1; have hIe3 := vExpr_instL_wf00 hwf.e3.1
  have hIne0 := vExpr_inst_wf00 hwf.e0.2; have hIne1 := vExpr_inst_wf00 hwf.e1.2
  have hIne2 := vExpr_inst_wf00 hwf.e2.2; have hIne3 := vExpr_inst_wf00 hwf.e3.2
  have hLc : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hLc2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  obtain ⟨hMotTy, hMinTy, hCtorTy, _, _, hKL, hKR⟩ :=
    vPropK4Decl_bodies_hasTypeB H bud env U v hwf hcI hcC hcR hokI hokC hwE hBEs hokR
      hTy0 hTy1 hTy2 hTy3 he0 he1 he2 he3 Δ
  have hEx0 : IsDefEqB InBound bud env U v Δ (cfg.kDf.lhs.instL [uE]) (cfg.kDf.rhs.instL [uE])
      (cfg.kDf.type.instL [uE]) := .extra hdK rfl (by simp [hwE]) (by simpa using hokK)
  have hEx : IsDefEqB InBound bud env U v Δ
      (.lam (cfg.motTy uE) (.lam cfg.minTy (.lam cfg.ctorTy
        (VExpr.apps (.const cfg.indNm.mkRec [uE]) [.bvar 2, .bvar 1, cfg.e0, cfg.e1, cfg.e2, cfg.e3,
          .bvar 0]))))
      (.lam (cfg.motTy uE) (.lam cfg.minTy (.lam cfg.ctorTy (.bvar 1))))
      (.forallE (cfg.motTy uE) (.forallE cfg.minTy (.forallE cfg.ctorTy
        (VExpr.apps (.bvar 2) [cfg.e0, cfg.e1, cfg.e2, cfg.e3, .bvar 0])))) := by
    simpa [PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.app4,
      VExpr.apps, VExpr.instL, VLevel.inst, List.getD_cons_zero, hI0, hI1, hI2, hI3,
      hIe0, hIe1, hIe2, hIe3] using hEx0
  have hL2L := IsDefEqB.lamDF hB0 hCtorTy hKL
  have hL2R := IsDefEqB.lamDF hB0 hCtorTy hKR
  have hL1L := IsDefEqB.lamDF hBE hMinTy hL2L
  have hL1R := IsDefEqB.lamDF hBE hMinTy hL2R
  have hP1 := IsDefEqB.app_lam_congr hBMot hEx hMotTy hL1L hL1R hm
  have hMin1 := IsDefEqB.subst0 hcl hm hMinTy
  have hL2L' := IsDefEqB.subst hcl (.succ (.zero hm)) hL2L
  have hL2R' := IsDefEqB.subst hcl (.succ (.zero hm)) hL2R
  have hCtor1 := IsDefEqB.subst hcl (.succ (.zero hm)) hCtorTy
  have hKL1 := IsDefEqB.subst hcl (.succ (.succ (.zero hm))) hKL
  have hKR1 := IsDefEqB.subst hcl (.succ (.succ (.zero hm))) hKR
  simp [PropK4Cfg.minTy, PropK4Cfg.ctorTy, VExpr.apps, VExpr.inst, VExpr.liftN_zero,
    hIne0, hIne1, hIne2, hIne3] at hP1 hMin1 hL2L' hL2R' hCtor1 hKL1 hKR1
  have hP2 := IsDefEqB.app_lam_congr hBE hP1 hMin1 hL2L' hL2R' (by
      simpa [HasTypeB, VExpr.apps] using hh)
  have hCtor2 := IsDefEqB.subst0 hcl (by simpa [HasTypeB, VExpr.apps] using hh) hCtor1
  have hKL' := IsDefEqB.subst hcl (.succ (.zero (by simpa [HasTypeB, VExpr.apps] using hh))) hKL1
  have hKR' := IsDefEqB.subst hcl (.succ (.zero (by simpa [HasTypeB, VExpr.apps] using hh))) hKR1
  simp [VExpr.inst, hIne0, hIne1, hIne2, hIne3, hLc2]
    at hP2 hCtor2 hKL' hKR'
  have hP3 := IsDefEqB.app_lam_congr hB0 hP2 hCtor2 hKL' hKR'
    (by simpa [HasTypeB, PropK4Cfg.ctorTy, VExpr.apps] using ht)
  simpa [VExpr.apps, VExpr.inst, VExpr.liftN_zero, hIne0, hIne1, hIne2, hIne3, hLc] using hP3

/-- `DefEqsSynInvB` obligations for `df ∈ cfg.decl.allDefEqs` (`cfg.iotaDf`, `cfg.kDf`)! -/
theorem vPropK4Decl_defeqs_synInvB {cfg : PropK4Cfg} (hwf : PropK4WF cfg)
    (hcI : env.constants cfg.indNm = some ⟨0, cfg.indTy⟩)
    (hcC : env.constants cfg.ctorNm = some ⟨0, cfg.ctorTy⟩)
    (hcR : env.constants cfg.indNm.mkRec = some ⟨1, cfg.recTy⟩)
    (hTy0 : ∀ v0 Γ, HasTypeB InBound bud env 1 v0 Γ cfg.ty0 (.sort (.succ .zero)))
    (hTy1 : ∀ v0 Γ, HasTypeB InBound bud env 1 v0 Γ cfg.ty1 (.sort (.succ .zero)))
    (hTy2 : ∀ v0 Γ, HasTypeB InBound bud env 1 v0 Γ cfg.ty2 (.sort (.succ .zero)))
    (hTy3 : ∀ v0 Γ, HasTypeB InBound bud env 1 v0 Γ cfg.ty3 (.sort (.succ .zero)))
    (he0 : ∀ v0 Γ, HasTypeB InBound bud env 1 v0 Γ cfg.e0 cfg.ty0)
    (he1 : ∀ v0 Γ, HasTypeB InBound bud env 1 v0 Γ cfg.e1 cfg.ty1)
    (he2 : ∀ v0 Γ, HasTypeB InBound bud env 1 v0 Γ cfg.e2 cfg.ty2)
    (he3 : ∀ v0 Γ, HasTypeB InBound bud env 1 v0 Γ cfg.e3 cfg.ty3)
    (hOk : ∀ df uE, df ∈ cfg.decl.allDefEqs → bud.okDefEq df [uE] →
      InBound (uE + 1) ∧ bud.okConst cfg.indNm [] ∧ bud.okConst cfg.ctorNm [] ∧
      bud.okConst cfg.indNm.mkRec [uE])
    {df : VDefEq} (hm : df ∈ cfg.decl.allDefEqs) :
    ((∀ l, df.lhs ≠ .sort l) ∧ (∀ l, df.rhs ≠ .sort l)) ∧
    ((∀ A B, df.lhs ≠ .forallE A B) ∧ (∀ A B, df.rhs ≠ .forallE A B)) ∧
    ((∀ f a, df.lhs ≠ .app f a) ∧ (∀ f a, df.rhs ≠ .app f a)) ∧
    (∀ us, us.length = df.uvars → bud.okDefEq df us →
      ((∀ c ls, df.lhs = .const c ls → ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
          (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls) ∧
       (∀ c ls, df.rhs = .const c ls → ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
          (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls)) ∧
      (let v0 := fun i => us.getD i 0
       (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
          df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
          HasTypeB InBound bud env df.uvars v0 [A] b B) ∧
       (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧
          df.type = .forallE A B ∧ HasTypeB InBound bud env df.uvars v0 [] A (.sort u) ∧
          HasTypeB InBound bud env df.uvars v0 [A] b B))) := by
  have hAll := cfg.decl_allDefEqs_eq hwf
  rw [hAll, List.mem_cons, List.mem_singleton] at hm
  rcases hm with rfl | rfl
  · refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl hok => ?_⟩
    rcases us with _ | ⟨uE, _ | _⟩ <;> simp [PropK4Cfg.iotaDf] at hl
    let v0 : Nat → Nat := fun i => ([uE]).getD i 0
    obtain ⟨hBEs, hokI, hokC, hokR⟩ := hOk cfg.iotaDf uE (by rw [hAll]; simp) hok
    have hB0 : InBound (VLevel.eval v0 .zero) := H.inBound_zero
    have hB1' : InBound (VLevel.eval v0 (.succ .zero)) := H.inBound_one
    have hBEs' : InBound (VLevel.eval v0 (.succ (.param 0))) := by
      simpa [v0, VLevel.eval] using hBEs
    have hBE : InBound (VLevel.eval v0 (.param 0)) := by
      simpa [v0, VLevel.eval] using H.inBound_down (Nat.le_succ _) hBEs
    have hBMot := inBound_imax H hB1' (inBound_imax H hB1'
      (inBound_imax H hB1' (inBound_imax H hB1' (inBound_imax H hB0 hBEs'))))
    obtain ⟨hMotTy, hMinTy, _, hIL, hIR, _, _⟩ :=
      vPropK4Decl_bodies_hasTypeB H bud env 1 v0 hwf hcI hcC hcR hokI hokC (uE := .param 0)
        Nat.zero_lt_one (by simpa [v0, VLevel.eval] using hBEs)
        (by simpa [v0, VLevel.eval] using hokR)
        (hTy0 v0) (hTy1 v0) (hTy2 v0) (hTy3 v0) (he0 v0) (he1 v0) (he2 v0) (he3 v0) []
    refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
            (.imax (.succ .zero) (.imax .zero (.succ (.param 0)))))), _,
          ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, Nat.zero_lt_one⟩⟩⟩⟩⟩,
          hBMot, rfl, hMotTy, .lamDF hBE hMinTy hIL⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
            (.imax (.succ .zero) (.imax .zero (.succ (.param 0)))))), _,
          ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, Nat.zero_lt_one⟩⟩⟩⟩⟩,
          hBMot, rfl, hMotTy, .lamDF hBE hMinTy hIR⟩⟩
  · refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl hok => ?_⟩
    rcases us with _ | ⟨uE, _ | _⟩ <;> simp [PropK4Cfg.kDf] at hl
    let v0 : Nat → Nat := fun i => ([uE]).getD i 0
    obtain ⟨hBEs, hokI, hokC, hokR⟩ := hOk cfg.kDf uE (by rw [hAll]; simp) hok
    have hB0 : InBound (VLevel.eval v0 .zero) := H.inBound_zero
    have hB1' : InBound (VLevel.eval v0 (.succ .zero)) := H.inBound_one
    have hBEs' : InBound (VLevel.eval v0 (.succ (.param 0))) := by
      simpa [v0, VLevel.eval] using hBEs
    have hBE : InBound (VLevel.eval v0 (.param 0)) := by
      simpa [v0, VLevel.eval] using H.inBound_down (Nat.le_succ _) hBEs
    have hBMot := inBound_imax H hB1' (inBound_imax H hB1'
      (inBound_imax H hB1' (inBound_imax H hB1' (inBound_imax H hB0 hBEs'))))
    obtain ⟨hMotTy, hMinTy, hCtorTy, _, _, hKL, hKR⟩ :=
      vPropK4Decl_bodies_hasTypeB H bud env 1 v0 hwf hcI hcC hcR hokI hokC (uE := .param 0)
        Nat.zero_lt_one (by simpa [v0, VLevel.eval] using hBEs)
        (by simpa [v0, VLevel.eval] using hokR)
        (hTy0 v0) (hTy1 v0) (hTy2 v0) (hTy3 v0) (he0 v0) (he1 v0) (he2 v0) (he3 v0) []
    refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
            (.imax (.succ .zero) (.imax .zero (.succ (.param 0)))))), _,
          ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, Nat.zero_lt_one⟩⟩⟩⟩⟩, hBMot, rfl,
          hMotTy, .lamDF hBE hMinTy (.lamDF hB0 hCtorTy hKL)⟩,
      fun A b h => by
        injection h with h1 h2; subst h1; subst h2
        exact ⟨.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
            (.imax (.succ .zero) (.imax .zero (.succ (.param 0)))))), _,
          ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, Nat.zero_lt_one⟩⟩⟩⟩⟩, hBMot, rfl,
          hMotTy, .lamDF hBE hMinTy (.lamDF hB0 hCtorTy hKR)⟩⟩

/-- `DefEqsSynInvB.const_ty_equiv` for `cfg.indNm`, `cfg.ctorNm`, and `cfg.indNm.mkRec`! -/
theorem vPropK4Decl_const_ty_equiv {cfg : PropK4Cfg} (hwf : PropK4WF cfg)
    (hcI : env.constants cfg.indNm = some ⟨0, cfg.indTy⟩)
    (hcC : env.constants cfg.ctorNm = some ⟨0, cfg.ctorTy⟩)
    (hcR : env.constants cfg.indNm.mkRec = some ⟨1, cfg.recTy⟩)
    (hOkI : bud.okConst cfg.indNm []) (hOkC : bud.okConst cfg.ctorNm [])
    (hOkR : ∀ k, bud.okConst cfg.indNm.mkRec [k] → InBound (k + 1))
    (hTy0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty0 (.sort (.succ .zero)))
    (hTy1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty1 (.sort (.succ .zero)))
    (hTy2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty2 (.sort (.succ .zero)))
    (hTy3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty3 (.sort (.succ .zero)))
    (he0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e0 cfg.ty0)
    (he1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e1 cfg.ty1)
    (he2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e2 cfg.ty2)
    (he3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e3 cfg.ty3) :
    ∀ {c ci ls1 ls2},
      (c = cfg.indNm ∨ c = cfg.ctorNm ∨ c = cfg.indNm.mkRec) →
      env.constants c = some ci →
      ls1.length = ci.uvars → ls2.length = ci.uvars →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 →
      bud.okConst c (ls1.map (VLevel.eval v)) →
      ∃ u, InBound (u.eval v) ∧
        IsDefEqB InBound bud env U v [] (ci.type.instL ls1) (ci.type.instL ls2) (.sort u) := by
  intro c ci ls1 ls2 hMem hc hl1 hl2 hw1 hw2 hleq hok
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hI0 := vExpr_instL_wf00 hwf.ty0.1; have hI1 := vExpr_instL_wf00 hwf.ty1.1
  have hI2 := vExpr_instL_wf00 hwf.ty2.1; have hI3 := vExpr_instL_wf00 hwf.ty3.1
  have hIe0 := vExpr_instL_wf00 hwf.e0.1; have hIe1 := vExpr_instL_wf00 hwf.e1.1
  have hIe2 := vExpr_instL_wf00 hwf.e2.1; have hIe3 := vExpr_instL_wf00 hwf.e3.1
  have hL0 := vExpr_liftN_wf00 hwf.ty0.2; have hL1 := vExpr_liftN_wf00 hwf.ty1.2
  have hL2 := vExpr_liftN_wf00 hwf.ty2.2; have hL3 := vExpr_liftN_wf00 hwf.ty3.2
  have hIn1 := vExpr_inst_wf00 hwf.ty1.2; have hIn2 := vExpr_inst_wf00 hwf.ty2.2
  have hIn3 := vExpr_inst_wf00 hwf.ty3.2
  have hMkI : ∀ {Γ0 a0 a1 a2 a3},
      HasTypeB InBound bud env U v Γ0 a0 cfg.ty0 → HasTypeB InBound bud env U v Γ0 a1 cfg.ty1 →
      HasTypeB InBound bud env U v Γ0 a2 cfg.ty2 → HasTypeB InBound bud env U v Γ0 a3 cfg.ty3 →
      HasTypeB InBound bud env U v Γ0 (VExpr.apps (.const cfg.indNm []) [a0, a1, a2, a3])
        (.sort .zero) := fun {Γ0 a0 a1 a2 a3} t0 t1 t2 t3 => by
    have hC : HasTypeB InBound bud env U v Γ0 (.const cfg.indNm []) cfg.indTy := by
      simpa [HasTypeB, PropK4Cfg.indTy, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ0) hcI rfl rfl (by simp) (by simp) .nil hOkI
    have h1 := IsDefEqB.appDF hC t0; simp only [VExpr.inst, hIn1, hIn2, hIn3] at h1
    have h2 := IsDefEqB.appDF h1 t1; simp only [VExpr.inst, hIn2, hIn3] at h2
    have h3 := IsDefEqB.appDF h2 t2; simp only [VExpr.inst, hIn3] at h3
    simpa [HasTypeB, VExpr.apps, VExpr.inst] using IsDefEqB.appDF h3 t3
  rcases hMem with rfl | rfl | rfl
  · rw [hcI] at hc; injection hc with hci; subst hci
    have hn1 := List.eq_nil_of_length_eq_zero hl1; have hn2 := List.eq_nil_of_length_eq_zero hl2
    subst hn1; subst hn2
    have hBim3 := inBound_imax H hB1 hB1
    have hBim2 := inBound_imax H hB1 hBim3
    have hBim1 := inBound_imax H hB1 hBim2
    refine ⟨_, inBound_imax H hB1 hBim1, ?_⟩
    simp only [PropK4Cfg.indTy, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3]
    exact .forallEDF hB1 hBim1 (hTy0 _) (.forallEDF hB1 hBim2 (hTy1 _)
      (.forallEDF hB1 hBim3 (hTy2 _) (.forallEDF hB1 hB1 (hTy3 _)
        (.sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one))))
  · rw [hcC] at hc; injection hc with hci; subst hci
    have hn1 := List.eq_nil_of_length_eq_zero hl1; have hn2 := List.eq_nil_of_length_eq_zero hl2
    subst hn1; subst hn2
    refine ⟨.zero, H.inBound_zero, ?_⟩
    simpa [HasTypeB, PropK4Cfg.ctorTy, VExpr.apps, VExpr.instL, hIe0, hIe1, hIe2, hIe3] using
      hMkI (he0 []) (he1 []) (he2 []) (he3 [])
  · rw [hcR] at hc; injection hc with hci; subst hci
    rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
    cases hleq with | cons heq _ =>
    have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
    have hBEs := hOkR (u1.eval v) (by simpa using hok)
    have hBEs' : InBound (VLevel.eval v (.succ u1)) := hBEs
    have hBE : InBound (VLevel.eval v u1) := H.inBound_down (Nat.le_succ _) hBEs
    have hBm0 := inBound_imax H hB0 hBEs'
    have hBm1 := inBound_imax H hB1 hBm0
    have hBm2 := inBound_imax H hB1 hBm1
    have hBm3 := inBound_imax H hB1 hBm2
    have hBMot := inBound_imax H hB1 hBm3
    have hBr0 := inBound_imax H hB0 hBE
    have hBr1 := inBound_imax H hB1 hBr0
    have hBr2 := inBound_imax H hB1 hBr1
    have hBr3 := inBound_imax H hB1 hBr2
    have hBr4 := inBound_imax H hB1 hBr3
    have hBr5 := inBound_imax H hBE hBr4
    refine ⟨_, inBound_imax H hBMot hBr5, ?_⟩
    have hMotEq : IsDefEqB InBound bud env U v [] (cfg.motTy u1) (cfg.motTy u2)
        (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
          (.imax (.succ .zero) (.imax .zero (.succ u1))))))) := by
      let Γ4 := [cfg.ty3, cfg.ty2, cfg.ty1, cfg.ty0]
      have b3 : HasTypeB InBound bud env U v Γ4 (.bvar 3) cfg.ty0 := by
        simpa [HasTypeB, hL0] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
          (U := U) (v := v) (Γ := Γ4) (.succ (.succ (.succ .zero)))
      have b2 : HasTypeB InBound bud env U v Γ4 (.bvar 2) cfg.ty1 := by
        simpa [HasTypeB, hL1] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
          (U := U) (v := v) (Γ := Γ4) (.succ (.succ .zero))
      have b1 : HasTypeB InBound bud env U v Γ4 (.bvar 1) cfg.ty2 := by
        simpa [HasTypeB, hL2] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
          (U := U) (v := v) (Γ := Γ4) (.succ .zero)
      have b0 : HasTypeB InBound bud env U v Γ4 (.bvar 0) cfg.ty3 := by
        simpa [HasTypeB, hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
          (U := U) (v := v) (Γ := Γ4) .zero
      exact .forallEDF hB1 hBm3 (hTy0 _) (.forallEDF hB1 hBm2 (hTy1 _) (.forallEDF hB1 hBm1 (hTy2 _)
        (.forallEDF hB1 hBm0 (hTy3 _) (.forallEDF H.inBound_zero hBEs (hMkI b3 b2 b1 b0)
          (.sortDF (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq hBEs)))))
    obtain ⟨_, hMinTy, _, _, _, _, _⟩ :=
      vPropK4Decl_bodies_hasTypeB H bud env U v hwf hcI hcC hcR hOkI hOkC
        (hw1 u1 (by simp)) hBEs (by simpa using hok) hTy0 hTy1 hTy2 hTy3 he0 he1 he2 he3 []
    let Γ6 := [cfg.ty3, cfg.ty2, cfg.ty1, cfg.ty0, cfg.minTy, cfg.motTy u1]
    have b3 : HasTypeB InBound bud env U v Γ6 (.bvar 3) cfg.ty0 := by
      simpa [HasTypeB, hL0] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ6) (.succ (.succ (.succ .zero)))
    have b2 : HasTypeB InBound bud env U v Γ6 (.bvar 2) cfg.ty1 := by
      simpa [HasTypeB, hL1] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ6) (.succ (.succ .zero))
    have b1 : HasTypeB InBound bud env U v Γ6 (.bvar 1) cfg.ty2 := by
      simpa [HasTypeB, hL2] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ6) (.succ .zero)
    have b0 : HasTypeB InBound bud env U v Γ6 (.bvar 0) cfg.ty3 := by
      simpa [HasTypeB, hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ6) .zero
    let Γ7 := cfg.app4 :: Γ6
    have hm7 : HasTypeB InBound bud env U v Γ7 (.bvar 6) (cfg.motTy u1) := by
      simpa [HasTypeB, PropK4Cfg.motTy, PropK4Cfg.app4, VExpr.apps, VExpr.liftN, hL0, hL1, hL2,
        hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ7) (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    have a0_7 : HasTypeB InBound bud env U v Γ7 (.bvar 4) cfg.ty0 := by
      simpa [HasTypeB, hL0] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ7) (.succ (.succ (.succ (.succ .zero))))
    have a1_7 : HasTypeB InBound bud env U v Γ7 (.bvar 3) cfg.ty1 := by
      simpa [HasTypeB, hL1] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ7) (.succ (.succ (.succ .zero)))
    have a2_7 : HasTypeB InBound bud env U v Γ7 (.bvar 2) cfg.ty2 := by
      simpa [HasTypeB, hL2] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ7) (.succ (.succ .zero))
    have a3_7 : HasTypeB InBound bud env U v Γ7 (.bvar 1) cfg.ty3 := by
      simpa [HasTypeB, hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ7) (.succ .zero)
    have ht7 : HasTypeB InBound bud env U v Γ7 (.bvar 0)
        (VExpr.apps (.const cfg.indNm []) [.bvar 4, .bvar 3, .bvar 2, .bvar 1]) := by
      simpa [HasTypeB, PropK4Cfg.app4, VExpr.apps, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ :=
          Γ7) .zero
    have hRes7 : HasTypeB InBound bud env U v Γ7
        (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.sort u1) := by
      have h1 := IsDefEqB.appDF hm7 a0_7
      simp [PropK4Cfg.app4, VExpr.apps, VExpr.inst, VExpr.liftN, hIn1, hIn2, hIn3] at h1
      have h2 := IsDefEqB.appDF h1 a1_7; simp [VExpr.inst, VExpr.liftN, hIn2, hIn3] at h2
      have h3 := IsDefEqB.appDF h2 a2_7; simp [VExpr.inst, VExpr.liftN, hIn3] at h3
      have h4 := IsDefEqB.appDF h3 a3_7; simp [VExpr.inst, VExpr.liftN] at h4
      simpa [HasTypeB, VExpr.apps, VExpr.inst] using IsDefEqB.appDF h4 (by simpa [HasTypeB,
        VExpr.apps] using ht7)
    simp only [PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4, VExpr.apps,
      List.foldl_cons, List.foldl_nil, VExpr.instL, List.map_nil, VLevel.inst,
      List.getD_cons_zero, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3]
    exact .forallEDF hBMot hBr5 (by simpa [PropK4Cfg.motTy, PropK4Cfg.app4,
                                      VExpr.apps] using hMotEq)
      (.forallEDF hBE hBr4 (by simpa [HasTypeB, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4,
          VExpr.apps] using hMinTy)
        (.forallEDF hB1 hBr3 (hTy0 _) (.forallEDF hB1 hBr2 (hTy1 _)
          (.forallEDF hB1 hBr1 (hTy2 _) (.forallEDF hB1 hBr0 (hTy3 _)
            (.forallEDF hB0 hBE (by simpa [HasTypeB, Γ6, PropK4Cfg.motTy, PropK4Cfg.minTy,
                PropK4Cfg.app4, VExpr.apps] using hMkI b3 b2 b1 b0)
              (by simpa [HasTypeB, Γ7, Γ6, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4,
                VExpr.apps] using hRes7)))))))

end PropK4InvSec

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 vPropK4Decl_bodies_hasTypeB
#assert_std3 vPropK4Decl_k_beta_red
#assert_std3 vPropK4Decl_defeqs_synInvB
#assert_std3 vPropK4Decl_const_ty_equiv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpInv
