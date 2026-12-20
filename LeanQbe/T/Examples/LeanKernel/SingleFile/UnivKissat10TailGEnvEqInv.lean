/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Step 6 (`Eq.{u}`) Body Typing, K-Beta Reduction & `DefEqsSynInvB`
(`SingleFile/UnivKissat10TailGEnvEqInv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) syntactic inversion and K-reduction
combinators for `vEqDecl` (`vEqDecl_bodies_hasTypeB`, `vEqDecl_eqK_beta_red`,
`vEqDecl_defeqs_synInvB`, `vEqDecl_const_ty_equiv`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvEqInv leaked arch imports: {arch.toList}"

public section

section EqInvSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
include H
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-! ## 3. `Eq` Body Typing, `eqKDfG` Beta Reduction, & `DefEqsSynInvB` Step Combinators -/

/-- Uniform `HasTypeB` derivations for the nested lambda bodies of `eqIotaDfG` and `eqKDfG` at any
`(U, v, Δ, uE, u)`. -/
theorem vEqDecl_bodies_hasTypeB
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hcRec : env.constants vNameEq.mkRec = some ⟨2, eqRecTyG⟩)
    {uE u : VLevel} (hwE : uE.WF U) (hwu : u.WF U)
    (hBEs : InBound (uE.eval v + 1)) (hBus : InBound (u.eval v + 1))
    (hokEq : bud.okConst vNameEq [u.eval v])
    (hokRefl : bud.okConst vNameEqRefl [u.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [uE.eval v, u.eval v]) (Δ : List VExpr) :
    let eMot : VExpr := .forallE (.bvar 1)
      (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 2, .bvar 1, .bvar 0]) (.sort uE))
    let eH0 : VExpr := .app (.app (.bvar 0) (.bvar 1))
      (VExpr.apps (.const vNameEqRefl [u]) [.bvar 2, .bvar 1])
    let eEqAA : VExpr := VExpr.apps (.const vNameEq [u]) [.bvar 3, .bvar 2, .bvar 2]
    let Γ4 := eH0 :: eMot :: .bvar 0 :: .sort u :: Δ
    let Γ5 := eEqAA :: Γ4
    HasTypeB InBound bud env U v (.bvar 0 :: .sort u :: Δ) eMot
      (.sort (.imax u (.imax .zero (.succ uE)))) ∧
    HasTypeB InBound bud env U v (eMot :: .bvar 0 :: .sort u :: Δ) eH0 (.sort uE) ∧
    HasTypeB InBound bud env U v Γ4 eEqAA (.sort .zero) ∧
    HasTypeB InBound bud env U v Γ4
      (VExpr.apps (.const vNameEq.mkRec [uE, u])
        [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2,
          VExpr.apps (.const vNameEqRefl [u]) [.bvar 3, .bvar 2]])
      (.app (.app (.bvar 1) (.bvar 2))
        (VExpr.apps (.const vNameEqRefl [u]) [.bvar 3, .bvar 2])) ∧
    HasTypeB InBound bud env U v Γ4 (.bvar 0)
      (.app (.app (.bvar 1) (.bvar 2))
        (VExpr.apps (.const vNameEqRefl [u]) [.bvar 3, .bvar 2])) ∧
    HasTypeB InBound bud env U v Γ5
      (VExpr.apps (.const vNameEq.mkRec [uE, u])
        [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0])
      (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)) ∧
    HasTypeB InBound bud env U v Γ5 (.bvar 1)
      (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)) := by
  intro eMot eH0 eEqAA Γ4 Γ5
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBim0 : InBound ((VLevel.imax .zero (.succ uE)).eval v) :=
    inBound_imax H H.inBound_zero hBEs
  have hBimM : InBound ((VLevel.imax u (.imax .zero (.succ uE))).eval v) :=
    inBound_imax H hBu hBim0
  have hMkEq : ∀ {Γ0} {eα ea eb : VExpr},
      HasTypeB InBound bud env U v Γ0 eα (.sort u) →
      HasTypeB InBound bud env U v Γ0 ea eα →
      HasTypeB InBound bud env U v Γ0 eb eα →
      HasTypeB InBound bud env U v Γ0 (VExpr.apps (.const vNameEq [u]) [eα, ea, eb])
        (.sort .zero) := fun {Γ0 eα ea eb} hα ha hb => by
    have hC : HasTypeB InBound bud env U v Γ0 (.const vNameEq [u]) (vEqType.instL [u]) :=
      .constDF hcEq rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _)
        (by simpa using hokEq)
    have h1 : HasTypeB InBound bud env U v Γ0 (.app (.const vNameEq [u]) eα)
        (.forallE eα (.forallE (eα.liftN 1 0) (.sort .zero))) := by
      simpa [HasTypeB, vEqType, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
        VExpr.liftN_zero] using IsDefEqB.appDF hC hα
    have hL : (eα.liftN 1 0).inst ea 0 = eα := by
      simpa [VExpr.liftN_zero] using VExpr.inst_liftN eα ea 0
    have h2 : HasTypeB InBound bud env U v Γ0 (.app (.app (.const vNameEq [u]) eα) ea)
        (.forallE eα (.sort .zero)) := by
      simpa [HasTypeB, VExpr.inst, hL] using IsDefEqB.appDF h1 ha
    simpa [HasTypeB, VExpr.apps, VExpr.inst] using IsDefEqB.appDF h2 hb
  have hMkRefl : ∀ {Γ0} {eα ea : VExpr},
      HasTypeB InBound bud env U v Γ0 eα (.sort u) →
      HasTypeB InBound bud env U v Γ0 ea eα →
      HasTypeB InBound bud env U v Γ0 (VExpr.apps (.const vNameEqRefl [u]) [eα, ea])
        (VExpr.apps (.const vNameEq [u]) [eα, ea, ea]) := fun {Γ0 eα ea} hα ha => by
    have hC : HasTypeB InBound bud env U v Γ0 (.const vNameEqRefl [u]) (vEqReflType.instL [u]) :=
      .constDF hcRefl rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _)
        (by simpa using hokRefl)
    have h1 : HasTypeB InBound bud env U v Γ0 (.app (.const vNameEqRefl [u]) eα)
        (.forallE eα (VExpr.apps (.const vNameEq [u]) [eα.liftN 1 0, .bvar 0, .bvar 0])) := by
      simpa [HasTypeB, vEqReflType, VExpr.instL, VLevel.inst, VExpr.apps, VExpr.inst,
        VExpr.liftN, VExpr.liftN_zero] using IsDefEqB.appDF hC hα
    have hL : (eα.liftN 1 0).inst ea 0 = eα := VExpr.inst_liftN eα ea 0
    simpa [HasTypeB, VExpr.apps, VExpr.inst, hL, VExpr.liftN_zero] using IsDefEqB.appDF h1 ha
  have hMkRec : ∀ {Γ0} {eα ea emot eh0 eb eeq : VExpr},
      HasTypeB InBound bud env U v Γ0 eα (.sort u) →
      HasTypeB InBound bud env U v Γ0 ea eα →
      HasTypeB InBound bud env U v Γ0 emot (.forallE eα
        (.forallE (VExpr.apps (.const vNameEq [u]) [eα.liftN 1 0, ea.liftN 1 0, .bvar 0])
          (.sort uE))) →
      HasTypeB InBound bud env U v Γ0 eh0
        (.app (.app emot ea) (VExpr.apps (.const vNameEqRefl [u]) [eα, ea])) →
      HasTypeB InBound bud env U v Γ0 eb eα →
      HasTypeB InBound bud env U v Γ0 eeq (VExpr.apps (.const vNameEq [u]) [eα, ea, eb]) →
      HasTypeB InBound bud env U v Γ0
        (VExpr.apps (.const vNameEq.mkRec [uE, u]) [eα, ea, emot, eh0, eb, eeq])
        (.app (.app emot eb) eeq) := fun {Γ0 eα ea emot eh0 eb eeq} hα ha hm hh hb hq => by
    have hC : HasTypeB InBound bud env U v Γ0 (.const vNameEq.mkRec [uE, u])
        (eqRecTyG.instL [uE, u]) :=
      .constDF hcRec rfl rfl (by simp [hwE, hwu]) (by simp [hwE, hwu])
        (VLevel.listEquiv_refl _) (by simpa using hokRec)
    have hL1 : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
    have hL2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
      VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
    have hL3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
      VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
    have hL4 : ∀ (x y : VExpr), (x.liftN 4 0).inst y 3 = x.liftN 3 0 := fun x y =>
      VExpr.inst_liftN_ge x y 3 0 3 (Nat.zero_le 3) (Nat.le_refl 3)
    have hL1' : ∀ (x : VExpr), (x.liftN 1 0).liftN 1 0 = x.liftN 2 0 := fun x =>
      VExpr.liftN_liftN_same x 1 1 0
    have h1 := IsDefEqB.appDF hC hα
    simp [VExpr.instL, VLevel.inst, VExpr.apps, VExpr.inst, VExpr.liftN_zero] at h1
    have h2 := IsDefEqB.appDF h1 ha
    simp [VExpr.inst, hL1, hL2, hL3, hL4] at h2
    have h3 := IsDefEqB.appDF h2 hm
    simp [VExpr.inst, VExpr.liftN_zero, hL1, hL2, hL3] at h3
    have h4 := IsDefEqB.appDF h3 hh
    simp [VExpr.inst, hL1, hL2, hL3] at h4
    have h5 := IsDefEqB.appDF h4 hb
    simp [VExpr.inst, VExpr.liftN_zero, hL1, hL2] at h5
    have h6 := IsDefEqB.appDF h5 hq
    simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN_zero, hL1] using h6
  -- Now instantiate at concrete contexts!
  have hMotTy : HasTypeB InBound bud env U v (.bvar 0 :: .sort u :: Δ) eMot
      (.sort (.imax u (.imax .zero (.succ uE)))) := by
    have hα1 : HasTypeB InBound bud env U v (.bvar 0 :: .sort u :: Δ) (.bvar 1) (.sort u) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .bvar 0 :: .sort u :: Δ) (.succ .zero)
    have hα2 : HasTypeB InBound bud env U v (.bvar 1 :: .bvar 0 :: .sort u :: Δ) (.bvar 2)
        (.sort u) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .bvar 1 :: .bvar 0 :: .sort u :: Δ) (.succ (.succ .zero))
    have ha2 : HasTypeB InBound bud env U v (.bvar 1 :: .bvar 0 :: .sort u :: Δ) (.bvar 1)
        (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .bvar 1 :: .bvar 0 :: .sort u :: Δ) (.succ .zero)
    have hb2 : HasTypeB InBound bud env U v (.bvar 1 :: .bvar 0 :: .sort u :: Δ) (.bvar 0)
        (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .bvar 1 :: .bvar 0 :: .sort u :: Δ) .zero
    exact .forallEDF hBu hBim0 hα1 (.forallEDF H.inBound_zero hBEs (hMkEq hα2 ha2 hb2)
      (.sortDF hwE hwE (VLevel.equiv_refl _) hBEs))
  have hH0Ty : HasTypeB InBound bud env U v (eMot :: .bvar 0 :: .sort u :: Δ) eH0 (.sort uE) := by
    have hα : HasTypeB InBound bud env U v (eMot :: .bvar 0 :: .sort u :: Δ) (.bvar 2)
        (.sort u) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := eMot :: .bvar 0 :: .sort u :: Δ) (.succ (.succ .zero))
    have ha : HasTypeB InBound bud env U v (eMot :: .bvar 0 :: .sort u :: Δ) (.bvar 1)
        (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := eMot :: .bvar 0 :: .sort u :: Δ) (.succ .zero)
    have hm : HasTypeB InBound bud env U v (eMot :: .bvar 0 :: .sort u :: Δ) (.bvar 0)
        (.forallE (.bvar 2)
          (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 3, .bvar 2, .bvar 0]) (.sort uE))) := by
      simpa [HasTypeB, eMot, VExpr.apps, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := eMot :: .bvar 0 :: .sort u :: Δ) .zero
    have h1 : HasTypeB InBound bud env U v (eMot :: .bvar 0 :: .sort u :: Δ)
        (.app (.bvar 0) (.bvar 1))
        (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 2, .bvar 1, .bvar 1]) (.sort uE)) := by
      simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN_zero] using IsDefEqB.appDF hm ha
    simpa [HasTypeB, eH0, VExpr.apps, VExpr.inst] using IsDefEqB.appDF h1 (hMkRefl hα ha)
  have hα4 : HasTypeB InBound bud env U v Γ4 (.bvar 3) (.sort u) := by
    simpa [HasTypeB, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ4) (.succ (.succ (.succ .zero)))
  have ha4 : HasTypeB InBound bud env U v Γ4 (.bvar 2) (.bvar 3) := by
    simpa [HasTypeB, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ4) (.succ (.succ .zero))
  have hm4 : HasTypeB InBound bud env U v Γ4 (.bvar 1)
      (.forallE (.bvar 3)
        (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 0]) (.sort uE))) := by
    simpa [HasTypeB, eMot, VExpr.apps, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ4) (.succ .zero)
  have hh4 : HasTypeB InBound bud env U v Γ4 (.bvar 0)
      (.app (.app (.bvar 1) (.bvar 2))
        (VExpr.apps (.const vNameEqRefl [u]) [.bvar 3, .bvar 2])) := by
    simpa [HasTypeB, eH0, VExpr.apps, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ4) .zero
  have hEqAATy : HasTypeB InBound bud env U v Γ4 eEqAA (.sort .zero) := hMkEq hα4 ha4 ha4
  have hIotaL : HasTypeB InBound bud env U v Γ4
      (VExpr.apps (.const vNameEq.mkRec [uE, u])
        [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2,
          VExpr.apps (.const vNameEqRefl [u]) [.bvar 3, .bvar 2]])
      (.app (.app (.bvar 1) (.bvar 2))
        (VExpr.apps (.const vNameEqRefl [u]) [.bvar 3, .bvar 2])) :=
    hMkRec hα4 ha4 (by simpa [VExpr.liftN] using hm4) hh4 ha4 (hMkRefl hα4 ha4)
  have hα5 : HasTypeB InBound bud env U v Γ5 (.bvar 4) (.sort u) := by
    simpa [HasTypeB, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ5) (.succ (.succ (.succ (.succ .zero))))
  have ha5 : HasTypeB InBound bud env U v Γ5 (.bvar 3) (.bvar 4) := by
    simpa [HasTypeB, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ5) (.succ (.succ (.succ .zero)))
  have hm5 : HasTypeB InBound bud env U v Γ5 (.bvar 2)
      (.forallE (.bvar 4)
        (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 5, .bvar 4, .bvar 0]) (.sort uE))) := by
    simpa [HasTypeB, eMot, VExpr.apps, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ5) (.succ (.succ .zero))
  have hh5 : HasTypeB InBound bud env U v Γ5 (.bvar 1)
      (.app (.app (.bvar 2) (.bvar 3))
        (VExpr.apps (.const vNameEqRefl [u]) [.bvar 4, .bvar 3])) := by
    simpa [HasTypeB, eH0, VExpr.apps, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ5) (.succ .zero)
  have hq5 : HasTypeB InBound bud env U v Γ5 (.bvar 0)
      (VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 3]) := by
    simpa [HasTypeB, eEqAA, VExpr.apps, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ5) .zero
  have hKL : HasTypeB InBound bud env U v Γ5
      (VExpr.apps (.const vNameEq.mkRec [uE, u])
        [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0])
      (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)) :=
    hMkRec hα5 ha5 (by simpa [VExpr.liftN] using hm5) hh5 ha5 hq5
  have hKR : HasTypeB InBound bud env U v Γ5 (.bvar 1)
      (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)) := by
    have hEqP : HasTypeB InBound bud env U v Γ5
        (VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 3]) (.sort .zero) :=
      hMkEq hα5 ha5 ha5
    have hPrf : IsDefEqB InBound bud env U v Γ5
        (VExpr.apps (.const vNameEqRefl [u]) [.bvar 4, .bvar 3]) (.bvar 0)
        (VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 3]) :=
      .proofIrrel hEqP (hMkRefl hα5 ha5) hq5
    have hm5a : HasTypeB InBound bud env U v Γ5 (.app (.bvar 2) (.bvar 3))
        (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 3]) (.sort uE)) := by
      simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN_zero] using IsDefEqB.appDF hm5 ha5
    have hTyEq : IsDefEqB InBound bud env U v Γ5
        (.app (.app (.bvar 2) (.bvar 3)) (VExpr.apps (.const vNameEqRefl [u]) [.bvar 4, .bvar 3]))
        (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)) (.sort uE) := by
      simpa [VExpr.inst] using IsDefEqB.appDF hm5a hPrf
    exact .defeq hBE hTyEq hh5
  exact ⟨hMotTy, hH0Ty, hEqAATy, hIotaL, hh4, hKL, hKR⟩

/-- Applied K-reduction in `IsDefEqB`: from `eqKDfG` in `env.defeqs`, derives
`Eq.rec.{uE, u} eα ea emot eh0 ea eeq ≡ eh0 : emot ea eeq`! -/
theorem vEqDecl_eqK_beta_red (hcl : env.Closed)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hcRec : env.constants vNameEq.mkRec = some ⟨2, eqRecTyG⟩)
    (hdK : env.defeqs eqKDfG)
    {uE u : VLevel} (hwE : uE.WF U) (hwu : u.WF U)
    (hBEs : InBound (uE.eval v + 1)) (hBus : InBound (u.eval v + 1))
    (hokEq : bud.okConst vNameEq [u.eval v])
    (hokRefl : bud.okConst vNameEqRefl [u.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [uE.eval v, u.eval v])
    (hokK : bud.okDefEq eqKDfG [uE.eval v, u.eval v])
    {Δ : List VExpr} {eα ea emot eh0 eeq : VExpr}
    (hα : HasTypeB InBound bud env U v Δ eα (.sort u))
    (ha : HasTypeB InBound bud env U v Δ ea eα)
    (hm : HasTypeB InBound bud env U v Δ emot (.forallE eα
      (.forallE (VExpr.apps (.const vNameEq [u]) [eα.liftN 1 0, ea.liftN 1 0, .bvar 0])
        (.sort uE))))
    (hh : HasTypeB InBound bud env U v Δ eh0
      (.app (.app emot ea) (VExpr.apps (.const vNameEqRefl [u]) [eα, ea])))
    (hq : HasTypeB InBound bud env U v Δ eeq (VExpr.apps (.const vNameEq [u]) [eα, ea, ea])) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameEq.mkRec [uE, u]) [eα, ea, emot, eh0, ea, eeq])
      eh0 (.app (.app emot ea) eeq) := by
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBimM : InBound ((VLevel.imax u (.imax .zero (.succ uE))).eval v) :=
    inBound_imax H hBu (inBound_imax H H.inBound_zero hBEs)
  obtain ⟨hMotTy, hH0Ty, hEqAATy, _, _, hKL, hKR⟩ :=
    vEqDecl_bodies_hasTypeB H bud env U v hcEq hcRefl hcRec hwE hwu hBEs hBus hokEq hokRefl hokRec Δ
  have hEx0 : IsDefEqB InBound bud env U v Δ
      (eqKDfG.lhs.instL [uE, u]) (eqKDfG.rhs.instL [uE, u]) (eqKDfG.type.instL [uE, u]) :=
    .extra hdK rfl (by simp [hwE, hwu]) (by simpa using hokK)
  have hL1 : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hL2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hL3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
    VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
  have hL4 : ∀ (x y : VExpr), (x.liftN 4 0).inst y 3 = x.liftN 3 0 := fun x y =>
    VExpr.inst_liftN_ge x y 3 0 3 (Nat.zero_le 3) (Nat.le_refl 3)
  have hS : HasTypeB InBound bud env U v Δ (.sort u) (.sort (.succ u)) :=
    .sortDF hwu hwu (VLevel.equiv_refl _) hBus
  have hBv0 : HasTypeB InBound bud env U v (.sort u :: Δ) (.bvar 0) (.sort u) := by
    simpa [HasTypeB, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := .sort u :: Δ) .zero
  -- Build nested lambda typings of `lhs`/`rhs` at depth 4, 3, 2, 1:
  have hL4L := IsDefEqB.lamDF H.inBound_zero hEqAATy hKL
  have hL4R := IsDefEqB.lamDF H.inBound_zero hEqAATy hKR
  have hL3L := IsDefEqB.lamDF hBE hH0Ty hL4L
  have hL3R := IsDefEqB.lamDF hBE hH0Ty hL4R
  have hL2L := IsDefEqB.lamDF hBimM hMotTy hL3L
  have hL2R := IsDefEqB.lamDF hBimM hMotTy hL3R
  have hL1L := IsDefEqB.lamDF hBu hBv0 hL2L
  have hL1R := IsDefEqB.lamDF hBu hBv0 hL2R
  -- Step 1: peel `eα`
  simp [eqKDfG, VExpr.apps, VExpr.instL, VLevel.inst] at hEx0
  have hP1 := IsDefEqB.app_lam_congr hBus hEx0 hS hL1L hL1R hα
  have hL2L' := IsDefEqB.subst hcl (.succ (.zero hα)) hL2L
  have hL2R' := IsDefEqB.subst hcl (.succ (.zero hα)) hL2R
  have hMot1 := IsDefEqB.subst hcl (.succ (.zero hα)) hMotTy
  have hH01 := IsDefEqB.subst hcl (.succ (.succ (.zero hα))) hH0Ty
  have hL3L1 := IsDefEqB.subst hcl (.succ (.succ (.zero hα))) hL3L
  have hL3R1 := IsDefEqB.subst hcl (.succ (.succ (.zero hα))) hL3R
  have hL4L1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hα)))) hL4L
  have hL4R1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hα)))) hL4R
  have hEqAA1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hα)))) hEqAATy
  have hKL1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.zero hα))))) hKL
  have hKR1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.zero hα))))) hKR
  simp [VExpr.apps, VExpr.inst, VExpr.liftN_zero] at hP1 hL2L' hL2R' hMot1 hH01 hL3L1 hL3R1 hL4L1
  simp [VExpr.apps, VExpr.inst, VExpr.liftN_zero] at hL4R1 hEqAA1 hKL1 hKR1
  -- Step 2: peel `ea`
  have hP2 := IsDefEqB.app_lam_congr hBu hP1 hα hL2L' hL2R' ha
  have hMot2 := IsDefEqB.subst0 hcl ha hMot1
  have hH02a := IsDefEqB.subst hcl (.succ (.zero ha)) hH01
  have hL3L' := IsDefEqB.subst hcl (.succ (.zero ha)) hL3L1
  have hL3R' := IsDefEqB.subst hcl (.succ (.zero ha)) hL3R1
  have hL4L2 := IsDefEqB.subst hcl (.succ (.succ (.zero ha))) hL4L1
  have hL4R2 := IsDefEqB.subst hcl (.succ (.succ (.zero ha))) hL4R1
  have hEqAA2 := IsDefEqB.subst hcl (.succ (.succ (.zero ha))) hEqAA1
  have hKL2 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero ha)))) hKL1
  have hKR2 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero ha)))) hKR1
  simp [VExpr.inst, hL1, hL2, hL3, hL4] at hP2 hMot2 hH02a hL3L' hL3R' hL4L2 hL4R2 hEqAA2 hKL2 hKR2
  -- Step 3: peel `emot`
  have hP3 := IsDefEqB.app_lam_congr hBimM hP2 hMot2 hL3L' hL3R' (by simpa [VExpr.apps] using hm)
  have hH02 := IsDefEqB.subst0 hcl (by simpa [VExpr.apps] using hm) hH02a
  have hL4L' := IsDefEqB.subst hcl (.succ (.zero (by simpa [VExpr.apps] using hm))) hL4L2
  have hL4R' := IsDefEqB.subst hcl (.succ (.zero (by simpa [VExpr.apps] using hm))) hL4R2
  have hEqAA3a := IsDefEqB.subst hcl (.succ (.zero (by simpa [VExpr.apps] using hm))) hEqAA2
  have hKL3 := IsDefEqB.subst hcl (.succ (.succ (.zero (by simpa [VExpr.apps] using hm)))) hKL2
  have hKR3 := IsDefEqB.subst hcl (.succ (.succ (.zero (by simpa [VExpr.apps] using hm)))) hKR2
  simp [VExpr.inst, VExpr.liftN_zero, hL1, hL2, hL3] at hP3 hH02 hL4L' hL4R' hEqAA3a hKL3 hKR3
  -- Step 4: peel `eh0`
  have hP4 := IsDefEqB.app_lam_congr hBE hP3 hH02 hL4L' hL4R' (by simpa [VExpr.apps] using hh)
  have hEqAA3 := IsDefEqB.subst0 hcl (by simpa [VExpr.apps] using hh) hEqAA3a
  have hKL' := IsDefEqB.subst hcl (.succ (.zero (by simpa [VExpr.apps] using hh))) hKL3
  have hKR' := IsDefEqB.subst hcl (.succ (.zero (by simpa [VExpr.apps] using hh))) hKR3
  simp [VExpr.inst, hL1, hL2] at hP4 hEqAA3 hKL' hKR'
  -- Step 5: peel `eeq`
  have hP5 := IsDefEqB.app_lam_congr H.inBound_zero hP4 hEqAA3 hKL' hKR'
    (by simpa [VExpr.apps] using hq)
  simpa [VExpr.apps, VExpr.inst, VExpr.liftN_zero, hL1] using hP5

/-- `DefEqsSynInvB` obligations for `df ∈ vEqDecl.allDefEqs` (`eqIotaDfG`, `eqKDfG`)! -/
theorem vEqDecl_defeqs_synInvB
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hcRec : env.constants vNameEq.mkRec = some ⟨2, eqRecTyG⟩)
    (hOk : ∀ df uE u, df ∈ vEqDecl.allDefEqs → bud.okDefEq df [uE, u] →
      InBound (uE + 1) ∧ InBound (u + 1) ∧
      bud.okConst vNameEq [u] ∧ bud.okConst vNameEqRefl [u] ∧
      bud.okConst vNameEq.mkRec [uE, u])
    {df : VDefEq} (hm : df ∈ vEqDecl.allDefEqs) :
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
  rw [vEqDecl_allDefEqs_eq, List.mem_cons, List.mem_singleton] at hm
  have hMk : ∀ (us : List Nat) (hL : us.length = 2) (hO : bud.okDefEq df us)
      (hIn : df ∈ vEqDecl.allDefEqs),
      let v0 := fun i => us.getD i 0
      InBound ((VLevel.succ (.param 1)).eval v0) ∧
      HasTypeB InBound bud env 2 v0 [] (.sort (.param 1)) (.sort (.succ (.param 1))) ∧
      HasTypeB InBound bud env 2 v0 [.sort (.param 1)]
        (if df = eqIotaDfG then
          .lam (.bvar 0) (.lam (.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
            [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
            (.lam (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
              [.bvar 2, .bvar 1]))
              (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1]) [.bvar 3, .bvar 2, .bvar 1,
                .bvar 0, .bvar 2, VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]])))
        else
          .lam (.bvar 0) (.lam (.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
            [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
            (.lam (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
              [.bvar 2, .bvar 1]))
              (.lam (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
                (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
                  [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0])))))
        (if df = eqIotaDfG then
          .forallE (.bvar 0) (.forallE (.forallE (.bvar 1) (.forallE (VExpr.apps
            (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
            (.forallE (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
              [.bvar 2, .bvar 1]))
              (.app (.app (.bvar 1) (.bvar 2))
                (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]))))
        else
          .forallE (.bvar 0) (.forallE (.forallE (.bvar 1) (.forallE (VExpr.apps
            (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
            (.forallE (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
              [.bvar 2, .bvar 1]))
              (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
                (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)))))) ∧
      HasTypeB InBound bud env 2 v0 [.sort (.param 1)]
        (if df = eqIotaDfG then
          .lam (.bvar 0) (.lam (.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
            [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
            (.lam (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
              [.bvar 2, .bvar 1])) (.bvar 0)))
        else
          .lam (.bvar 0) (.lam (.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
            [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
            (.lam (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
              [.bvar 2, .bvar 1]))
              (.lam (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
                (.bvar 1)))))
        (if df = eqIotaDfG then
          .forallE (.bvar 0) (.forallE (.forallE (.bvar 1) (.forallE (VExpr.apps
            (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
            (.forallE (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
              [.bvar 2, .bvar 1]))
              (.app (.app (.bvar 1) (.bvar 2))
                (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]))))
        else
          .forallE (.bvar 0) (.forallE (.forallE (.bvar 1) (.forallE (VExpr.apps
            (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
            (.forallE (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
              [.bvar 2, .bvar 1]))
              (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
                (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)))))) := by
    intro us hL hO hIn v0
    rcases us with _ | ⟨uE, _ | ⟨u, _ | _⟩⟩ <;> simp at hL
    obtain ⟨hBEs, hBus, hokEq, hokRefl, hokRec⟩ := hOk df uE u hIn hO
    have hBu : InBound (VLevel.eval v0 (.param 1)) := by
      simpa [v0, VLevel.eval] using H.inBound_down (Nat.le_succ _) hBus
    have hBE : InBound (VLevel.eval v0 (.param 0)) := by
      simpa [v0, VLevel.eval] using H.inBound_down (Nat.le_succ _) hBEs
    have hBimM : InBound (VLevel.eval v0 (.imax (.param 1) (.imax .zero (.succ (.param 0))))) :=
      inBound_imax H hBu (inBound_imax H H.inBound_zero (by simpa [v0, VLevel.eval] using hBEs))
    obtain ⟨hMotTy, hH0Ty, hEqAATy, hIL, hIR, hKL, hKR⟩ :=
      vEqDecl_bodies_hasTypeB H bud env 2 v0 hcEq hcRefl hcRec
        (uE := .param 0) (u := .param 1) Nat.zero_lt_two Nat.one_lt_two
        (by simpa [v0, VLevel.eval] using hBEs)
        (by simpa [v0, VLevel.eval] using hBus) (by simpa [v0, VLevel.eval] using hokEq)
        (by simpa [v0, VLevel.eval] using hokRefl) (by simpa [v0, VLevel.eval] using hokRec) []
    have hBv0 : HasTypeB InBound bud env 2 v0 [.sort (.param 1)] (.bvar 0) (.sort (.param 1)) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v0)
          (Γ := [.sort (.param 1)]) .zero
    have hB0 : InBound (VLevel.eval v0 .zero) := H.inBound_zero
    refine ⟨by simpa [v0, VLevel.eval] using hBus,
      .sortDF Nat.one_lt_two Nat.one_lt_two (VLevel.equiv_refl _)
        (by simpa [v0, VLevel.eval] using hBus), ?_, ?_⟩
    · split
      · exact .lamDF hBu hBv0 (.lamDF hBimM hMotTy (.lamDF hBE hH0Ty hIL))
      · exact .lamDF hBu hBv0 (.lamDF hBimM hMotTy (.lamDF hBE hH0Ty
          (.lamDF hB0 hEqAATy hKL)))
    · split
      · exact .lamDF hBu hBv0 (.lamDF hBimM hMotTy (.lamDF hBE hH0Ty hIR))
      · exact .lamDF hBu hBv0 (.lamDF hBimM hMotTy (.lamDF hBE hH0Ty
          (.lamDF hB0 hEqAATy hKR)))
  rcases hm with rfl | rfl
  · refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl hok => ?_⟩
    obtain ⟨hB1, hA, hL, hR⟩ := hMk us hl hok (by rw [vEqDecl_allDefEqs_eq]; simp)
    simp only [↓reduceIte] at hL hR
    refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      fun A b h => by injection h with h1 h2; subst h1; subst h2
                      exact ⟨.succ (.param 1), _, Nat.one_lt_two, hB1, rfl, hA, hL⟩,
      fun A b h => by injection h with h1 h2; subst h1; subst h2
                      exact ⟨.succ (.param 1), _, Nat.one_lt_two, hB1, rfl, hA, hR⟩⟩
  · have hne : eqKDfG ≠ eqIotaDfG := fun h => by
      have := congrArg VDefEq.rhs h; cases this
    refine ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, fun us hl hok => ?_⟩
    obtain ⟨hB1, hA, hL, hR⟩ := hMk us hl hok (by rw [vEqDecl_allDefEqs_eq]; simp)
    simp only [hne, ↓reduceIte] at hL hR
    refine ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
      fun A b h => by injection h with h1 h2; subst h1; subst h2
                      exact ⟨.succ (.param 1), _, Nat.one_lt_two, hB1, rfl, hA, hL⟩,
      fun A b h => by injection h with h1 h2; subst h1; subst h2
                      exact ⟨.succ (.param 1), _, Nat.one_lt_two, hB1, rfl, hA, hR⟩⟩

/-- `DefEqsSynInvB.const_ty_equiv` for `vNameEq`, `vNameEqRefl`, and `vNameEq.mkRec`! -/
theorem vEqDecl_const_ty_equiv
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hcRec : env.constants vNameEq.mkRec = some ⟨2, eqRecTyG⟩)
    (hOkEq : ∀ k, bud.okConst vNameEq [k] → InBound (k + 1))
    (hOkRefl : ∀ k, bud.okConst vNameEqRefl [k] → InBound (k + 1) ∧ bud.okConst vNameEq [k])
    (hOkRec : ∀ kE k, bud.okConst vNameEq.mkRec [kE, k] →
      InBound (kE + 1) ∧ InBound (k + 1) ∧ bud.okConst vNameEq [k] ∧ bud.okConst vNameEqRefl [k]) :
    ∀ {c ci ls1 ls2},
      (c = vNameEq ∨ c = vNameEqRefl ∨ c = vNameEq.mkRec) →
      env.constants c = some ci →
      ls1.length = ci.uvars → ls2.length = ci.uvars →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 →
      bud.okConst c (ls1.map (VLevel.eval v)) →
      ∃ u, InBound (u.eval v) ∧
        IsDefEqB InBound bud env U v [] (ci.type.instL ls1) (ci.type.instL ls2) (.sort u) := by
  intro c ci ls1 ls2 hMem hc hl1 hl2 hw1 hw2 hleq hok
  have hMkEqEq : ∀ {Γ0} {u1 u2 : VLevel} {eα ea eb : VExpr},
      u1.WF U → u2.WF U → u1.Equiv u2 → bud.okConst vNameEq [u1.eval v] →
      HasTypeB InBound bud env U v Γ0 eα (.sort u1) →
      HasTypeB InBound bud env U v Γ0 ea eα →
      HasTypeB InBound bud env U v Γ0 eb eα →
      IsDefEqB InBound bud env U v Γ0
        (VExpr.apps (.const vNameEq [u1]) [eα, ea, eb])
        (VExpr.apps (.const vNameEq [u2]) [eα, ea, eb]) (.sort .zero) :=
    fun {Γ0 u1 u2 eα ea eb} h1 h2 heq hok1 hα ha hb => by
      have hC : IsDefEqB InBound bud env U v Γ0 (.const vNameEq [u1]) (.const vNameEq [u2])
          (vEqType.instL [u1]) :=
        .constDF hcEq rfl rfl (by simp [h1]) (by simp [h2]) (.cons heq .nil) (by simpa using hok1)
      have h1a : IsDefEqB InBound bud env U v Γ0 (.app (.const vNameEq [u1]) eα)
          (.app (.const vNameEq [u2]) eα)
          (.forallE eα (.forallE (eα.liftN 1 0) (.sort .zero))) := by
        simpa [vEqType, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
          IsDefEqB.appDF hC hα
      have hL : (eα.liftN 1 0).inst ea 0 = eα := by
        simpa [VExpr.liftN_zero] using VExpr.inst_liftN eα ea 0
      have h2a : IsDefEqB InBound bud env U v Γ0
          (.app (.app (.const vNameEq [u1]) eα) ea) (.app (.app (.const vNameEq [u2]) eα) ea)
          (.forallE eα (.sort .zero)) := by
        simpa [VExpr.inst, hL] using IsDefEqB.appDF h1a ha
      simpa [VExpr.apps, VExpr.inst] using IsDefEqB.appDF h2a hb
  rcases hMem with rfl | rfl | rfl
  · rw [hcEq] at hc; injection hc with hci; subst hci
    rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
    cases hleq with | cons heq _ =>
    have hBs : InBound (VLevel.eval v (.succ u1)) := hOkEq (u1.eval v) (by simpa using hok)
    have hBu : InBound (VLevel.eval v u1) := H.inBound_down (Nat.le_succ _) hBs
    have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
    have hBim2 := inBound_imax H hBu hB1
    have hBim1 := inBound_imax H hBu hBim2
    refine ⟨_, inBound_imax H hBs hBim1, ?_⟩
    simp only [vEqType, VExpr.instL, VLevel.inst, List.getD_cons_zero]
    have hS : IsDefEqB InBound bud env U v [] (.sort u1) (.sort u2) (.sort (.succ u1)) :=
      .sortDF (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq hBs
    have hBv0 : HasTypeB InBound bud env U v [.sort u1] (.bvar 0) (.sort u1) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := [.sort u1]) .zero
    have hBv1 : HasTypeB InBound bud env U v [.bvar 0, .sort u1] (.bvar 1) (.sort u1) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := [.bvar 0, .sort u1]) (.succ .zero)
    exact .forallEDF hBs hBim1 hS (.forallEDF hBu hBim2 hBv0
      (.forallEDF hBu hB1 hBv1 (.sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one)))
  · rw [hcRefl] at hc; injection hc with hci; subst hci
    rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
    cases hleq with | cons heq _ =>
    obtain ⟨hBs0, hokEq1⟩ := hOkRefl (u1.eval v) (by simpa using hok)
    have hBs : InBound (VLevel.eval v (.succ u1)) := hBs0
    have hBu : InBound (VLevel.eval v u1) := H.inBound_down (Nat.le_succ _) hBs
    have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
    have hBim1 := inBound_imax H hBu hB0
    refine ⟨_, inBound_imax H hBs hBim1, ?_⟩
    simp only [vEqReflType, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      List.map_cons, List.map_nil, VLevel.inst, List.getD_cons_zero]
    have hS := IsDefEqB.sortDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
      (Γ := []) (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq hBs
    have hBv0 : HasTypeB InBound bud env U v [.sort u1] (.bvar 0) (.sort u1) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := [.sort u1]) .zero
    have hα2 : HasTypeB InBound bud env U v [.bvar 0, .sort u1] (.bvar 1) (.sort u1) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := [.bvar 0, .sort u1]) (.succ .zero)
    have ha2 : HasTypeB InBound bud env U v [.bvar 0, .sort u1] (.bvar 0) (.bvar 1) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := [.bvar 0, .sort u1]) .zero
    exact .forallEDF hBs hBim1 hS (.forallEDF hBu hB0 hBv0
      (by simpa [VExpr.apps] using hMkEqEq (hw1 u1 (by simp)) (hw2 u2 (by simp))
            heq hokEq1 hα2 ha2 ha2))
  · rw [hcRec] at hc; injection hc with hci; subst hci
    rcases ls1 with _ | ⟨uE1, _ | ⟨u1, _ | _⟩⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨uE2, _ | ⟨u2, _ | _⟩⟩ <;> simp at hl2
    cases hleq with | cons heqE htl =>
    cases htl with | cons hequ _ =>
    obtain ⟨hBEs0, hBus0, hokEq1, hokRefl1⟩ := hOkRec (uE1.eval v) (u1.eval v) (by simpa using hok)
    have hBEs : InBound (VLevel.eval v (.succ uE1)) := hBEs0
    have hBus : InBound (VLevel.eval v (.succ u1)) := hBus0
    have hBu : InBound (VLevel.eval v u1) := H.inBound_down (Nat.le_succ _) hBus
    have hBE : InBound (VLevel.eval v uE1) := H.inBound_down (Nat.le_succ _) hBEs
    have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
    have hwE1 := hw1 uE1 (by simp); have hwu1 := hw1 u1 (by simp)
    have hwE2 := hw2 uE2 (by simp); have hwu2 := hw2 u2 (by simp)
    have hBim0 := inBound_imax H hB0 hBEs
    have hBimM := inBound_imax H hBu hBim0
    have hBim5 := inBound_imax H hB0 hBE
    have hBim4 := inBound_imax H hBu hBim5
    have hBim3 := inBound_imax H hBE hBim4
    have hBim2 := inBound_imax H hBimM hBim3
    have hBim1 := inBound_imax H hBu hBim2
    refine ⟨_, inBound_imax H hBus hBim1, ?_⟩
    simp only [eqRecTyG, VExpr.instL, VLevel.inst, List.getD_cons_zero, List.getD_cons_succ,
      VExpr.apps]
    have hS := IsDefEqB.sortDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
      (Γ := []) hwu1 hwu2 hequ hBus
    have hBv0 : HasTypeB InBound bud env U v [.sort u1] (.bvar 0) (.sort u1) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := [.sort u1]) .zero
    let eMot1 : VExpr := .forallE (.bvar 1)
      (.forallE (VExpr.apps (.const vNameEq [u1]) [.bvar 2, .bvar 1, .bvar 0]) (.sort uE1))
    let eMot2 : VExpr := .forallE (.bvar 1)
      (.forallE (VExpr.apps (.const vNameEq [u2]) [.bvar 2, .bvar 1, .bvar 0]) (.sort uE2))
    let eH01 : VExpr := .app (.app (.bvar 0) (.bvar 1))
      (VExpr.apps (.const vNameEqRefl [u1]) [.bvar 2, .bvar 1])
    let eH02 : VExpr := .app (.app (.bvar 0) (.bvar 1))
      (VExpr.apps (.const vNameEqRefl [u2]) [.bvar 2, .bvar 1])
    have hMotEq : IsDefEqB InBound bud env U v [.bvar 0, .sort u1] eMot1 eMot2
        (.sort (.imax u1 (.imax .zero (.succ uE1)))) := by
      have hα1 : HasTypeB InBound bud env U v [.bvar 0, .sort u1] (.bvar 1) (.sort u1) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := [.bvar 0, .sort u1]) (.succ .zero)
      have hα2 : HasTypeB InBound bud env U v [.bvar 1, .bvar 0, .sort u1] (.bvar 2)
          (.sort u1) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := [.bvar 1, .bvar 0, .sort u1]) (.succ (.succ .zero))
      have ha2 : HasTypeB InBound bud env U v [.bvar 1, .bvar 0, .sort u1] (.bvar 1)
          (.bvar 2) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := [.bvar 1, .bvar 0, .sort u1]) (.succ .zero)
      have hb2 : HasTypeB InBound bud env U v [.bvar 1, .bvar 0, .sort u1] (.bvar 0)
          (.bvar 2) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := [.bvar 1, .bvar 0, .sort u1]) .zero
      exact .forallEDF hBu hBim0 hα1 (.forallEDF H.inBound_zero hBEs
        (hMkEqEq hwu1 hwu2 hequ hokEq1 hα2 ha2 hb2) (.sortDF hwE1 hwE2 heqE hBEs))
    have hH0Eq : IsDefEqB InBound bud env U v [eMot1, .bvar 0, .sort u1] eH01 eH02 (.sort uE1) := by
      have hα : HasTypeB InBound bud env U v [eMot1, .bvar 0, .sort u1] (.bvar 2) (.sort u1) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := [eMot1, .bvar 0, .sort u1]) (.succ (.succ .zero))
      have ha : HasTypeB InBound bud env U v [eMot1, .bvar 0, .sort u1] (.bvar 1) (.bvar 2) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := [eMot1, .bvar 0, .sort u1]) (.succ .zero)
      have hm : HasTypeB InBound bud env U v [eMot1, .bvar 0, .sort u1] (.bvar 0)
          (.forallE (.bvar 2)
            (.forallE (VExpr.apps (.const vNameEq [u1]) [.bvar 3, .bvar 2, .bvar 0])
              (.sort uE1))) := by
        simpa [HasTypeB, eMot1, VExpr.apps, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := [eMot1, .bvar 0, .sort u1]) .zero
      have hma : HasTypeB InBound bud env U v [eMot1, .bvar 0, .sort u1] (.app (.bvar 0) (.bvar 1))
          (.forallE (VExpr.apps (.const vNameEq [u1]) [.bvar 2, .bvar 1,
            .bvar 1]) (.sort uE1)) := by
        simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN_zero] using IsDefEqB.appDF hm ha
      have hRC : IsDefEqB InBound bud env U v [eMot1, .bvar 0, .sort u1]
          (.const vNameEqRefl [u1]) (.const vNameEqRefl [u2]) (vEqReflType.instL [u1]) :=
        .constDF hcRefl rfl rfl (by simp [hwu1]) (by simp [hwu2]) (.cons hequ .nil)
          (by simpa using hokRefl1)
      have hR1 : IsDefEqB InBound bud env U v [eMot1, .bvar 0, .sort u1]
          (.app (.const vNameEqRefl [u1]) (.bvar 2)) (.app (.const vNameEqRefl [u2]) (.bvar 2))
          (.forallE (.bvar 2)
            (VExpr.apps (.const vNameEq [u1]) [.bvar 3, .bvar 0, .bvar 0])) := by
        simpa [vEqReflType, VExpr.instL, VLevel.inst, VExpr.apps, VExpr.inst, VExpr.liftN,
          VExpr.liftN_zero] using IsDefEqB.appDF hRC hα
      have hR2 : IsDefEqB InBound bud env U v [eMot1, .bvar 0, .sort u1]
          (VExpr.apps (.const vNameEqRefl [u1]) [.bvar 2, .bvar 1])
          (VExpr.apps (.const vNameEqRefl [u2]) [.bvar 2, .bvar 1])
          (VExpr.apps (.const vNameEq [u1]) [.bvar 2, .bvar 1, .bvar 1]) := by
        simpa [VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using IsDefEqB.appDF hR1 ha
      simpa [eH01, eH02, VExpr.apps, VExpr.inst] using IsDefEqB.appDF hma hR2
    let Γ4 := [eH01, eMot1, .bvar 0, .sort u1]
    have hα4 : HasTypeB InBound bud env U v Γ4 (.bvar 3) (.sort u1) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4) (.succ (.succ (.succ .zero)))
    let Γ5 := .bvar 3 :: Γ4
    have hα5 : HasTypeB InBound bud env U v Γ5 (.bvar 4) (.sort u1) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ5) (.succ (.succ (.succ (.succ .zero))))
    have ha5 : HasTypeB InBound bud env U v Γ5 (.bvar 3) (.bvar 4) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ5) (.succ (.succ (.succ .zero)))
    have hb5 : HasTypeB InBound bud env U v Γ5 (.bvar 0) (.bvar 4) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ5) .zero
    let Γ6 := VExpr.apps (.const vNameEq [u1]) [.bvar 4, .bvar 3, .bvar 0] :: Γ5
    have hb6 : HasTypeB InBound bud env U v Γ6 (.bvar 1) (.bvar 5) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ6) (.succ .zero)
    have hm6 : HasTypeB InBound bud env U v Γ6 (.bvar 3)
        (.forallE (.bvar 5)
          (.forallE (VExpr.apps (.const vNameEq [u1]) [.bvar 6, .bvar 5, .bvar 0])
            (.sort uE1))) := by
      simpa [HasTypeB, eMot1, VExpr.apps, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ6) (.succ (.succ (.succ .zero)))
    have hq6 : HasTypeB InBound bud env U v Γ6 (.bvar 0)
        (VExpr.apps (.const vNameEq [u1]) [.bvar 5, .bvar 4, .bvar 1]) := by
      simpa [HasTypeB, VExpr.apps, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ6) .zero
    have hmb6 : HasTypeB InBound bud env U v Γ6 (.app (.bvar 3) (.bvar 1))
        (.forallE (VExpr.apps (.const vNameEq [u1]) [.bvar 5, .bvar 4, .bvar 1]) (.sort uE1)) := by
      simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN_zero] using IsDefEqB.appDF hm6 hb6
    have hRes6 : HasTypeB InBound bud env U v Γ6 (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
        (.sort uE1) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hmb6 hq6
    exact .forallEDF hBus hBim1 hS (.forallEDF hBu hBim2 hBv0
      (.forallEDF hBimM hBim3 hMotEq (.forallEDF hBE hBim4 hH0Eq
        (.forallEDF hBu hBim5 hα4 (.forallEDF H.inBound_zero hBE
          (hMkEqEq hwu1 hwu2 hequ hokEq1 hα5 ha5 hb5) hRes6)))))
end EqInvSec

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 vEqDecl_bodies_hasTypeB
#assert_std3 vEqDecl_eqK_beta_red
#assert_std3 vEqDecl_defeqs_synInvB
#assert_std3 vEqDecl_const_ty_equiv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv
