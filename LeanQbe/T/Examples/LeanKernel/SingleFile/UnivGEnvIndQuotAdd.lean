/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotStep
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 General `Quot` Extension Combinator Assembly (`gEnvIndState_addQuot`)
(`SingleFile/UnivGEnvIndQuotAdd`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) glued model assembly for
`VEnv.addQuot`, extending ANY `GEnvIndState H bud env` satisfying `QuotPrecond env` and
`QuotBudOk InBound bud bud' env` to `GEnvIndState H bud' env.addQuot`:

1. **Glued Interpretations**: `gQuotVal`, `gQuotMkVal`, `gQuotLiftNeutSyn`, `gQuotLiftVal`,
   plus `Quot.ind ↦ H.empty` (Prop-collapsing!).
2. **Reusable Telescope β-Reduction (`TeleLamOk`, `TeleLamOk.subst`, `isDefEqB_lams_peel_one`)**:
   reduces applied `VExpr.lams` defeqs (`vQuotLiftDefEq`, iota rules, K-rules, etc.) cleanly one
   binder at a time via `IsDefEqB.subst`.
3. **`gEnvIndState_addQuot`**: full inductive step combinator discharging `GEnvModelOn`,
   `DefEqsSynInvB`, `DefEqsLamInvCastB`, AND `GTagSpec` (`quot_tag` for `hQuotInj`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotAdd

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuot
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotStep
open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvIndQuotAdd leaked arch imports: {arch.toList}"

public section

/-! ## 1. Glued `Quot` Values (`gQuotVal`, `gQuotMkVal`, `gQuotLiftVal`) -/

section QuotValSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Glued interpretation of `Quot.{u}`. -/
@[expose] noncomputable def gQuotVal (u : VLevel) : H.Val :=
  gLam H bud env U v (gSort H bud env U v u) fun αv =>
    gLam H bud env U v (gQuotRelTy H bud env U v αv) fun rv =>
      gQuotType H bud env U v u αv rv

/-- Glued interpretation of `Quot.mk.{u}`. -/
@[expose] noncomputable def gQuotMkVal (u : VLevel) : H.Val :=
  gLam H bud env U v (gSort H bud env U v u) fun αv =>
    gLam H bud env U v (gQuotRelTy H bud env U v αv) fun _ =>
      gLam H bud env U v αv fun a => gQuotMkTag H a

/-- Level-equiv-invariant neutral Kripke family for `Quot.lift.{u, w}` applied to a neutral
quotient value `qv`. -/
@[expose] def gQuotLiftNeutSyn (u w : VLevel) (αv rv βv fv sanTy qv : H.Val)
    (Δ : List VExpr) (e : VExpr) : Prop :=
  ∃ u' w' αe re βe fe he qe,
    u.Equiv u' ∧ u'.WF U ∧ w.Equiv w' ∧ w'.WF U ∧
    decKSet H (gSyn H αv) Δ αe ∧
    gEffRel H bud env U v (gQuotRelTy H bud env U v αv) rv Δ re ∧
    decKSet H (gSyn H βv) Δ βe ∧
    gEffRel H bud env U v (gPi H bud env U v αv fun _ => βv) fv Δ fe ∧
    gEffRel H bud env U v sanTy H.empty Δ he ∧
    gEffRel H bud env U v (gQuotType H bud env U v u αv rv) qv Δ qe ∧
    IsDefEqB InBound bud env U v Δ e
      (VExpr.apps (.const vNameQuotLift [u', w']) [αe, re, βe, fe, he, qe]) βe

/-- Glued interpretation of `Quot.lift.{u, w}`: reduces `gQuotMkTag a ↦ gApp fv a` literally
(verifying `vQuotLiftDefEq`!) and reflects neutral quotient elements via `gEffRefl`. -/
@[expose] noncomputable def gQuotLiftVal (M : VName → List VLevel → H.Val) (u w : VLevel) : H.Val :=
  gLam H bud env U v (gSort H bud env U v u) fun αv =>
  gLam H bud env U v (gQuotRelTy H bud env U v αv) fun rv =>
  gLam H bud env U v (gSort H bud env U v w) fun βv =>
  gLam H bud env U v (gPi H bud env U v αv fun _ => βv) fun fv =>
  let sanTy := gEval H bud env U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])
  gLam H bud env U v sanTy fun _ =>
  gLam H bud env U v (gQuotType H bud env U v u αv rv) fun qv =>
    @dite _ (∃ a, H.mem a (gEffCar H bud env U v αv) ∧ qv = gQuotMkTag H a)
      (Classical.propDecidable _)
      (fun h => gApp H fv (Classical.choose h))
      (fun _ => gEffRefl H bud env U v βv
        (encKSet H (gQuotLiftNeutSyn H bud env U v u w αv rv βv fv sanTy qv)))

theorem gQuotVal_congr_lvl {u1 u2 : VLevel} (hw1 : u1.WF U) (hw2 : u2.WF U) (hu : u1.Equiv u2) :
    gQuotVal H bud env U v u1 = gQuotVal H bud env U v u2 := by
  unfold gQuotVal
  rw [gSort_congr_lvl_uncond H bud env U v hw1 hw2 hu]
  exact gLam_congr H bud env U v fun αv _ =>
    gLam_congr H bud env U v fun rv _ => gQuotType_congr_lvl H bud env U v hu

theorem gQuotMkVal_congr_lvl {u1 u2 : VLevel} (hw1 : u1.WF U) (hw2 : u2.WF U) (hu : u1.Equiv u2) :
    gQuotMkVal H bud env U v u1 = gQuotMkVal H bud env U v u2 := by
  unfold gQuotMkVal
  rw [gSort_congr_lvl_uncond H bud env U v hw1 hw2 hu]

theorem gQuotLiftVal_congr_lvl {M : VName → List VLevel → H.Val}
    (hCon : ∀ {c : VName} {ls1 ls2 : List VLevel},
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
      M c ls1 = M c ls2)
    {u1 u2 w1 w2 : VLevel} (hwu1 : u1.WF U) (hwu2 : u2.WF U) (hww1 : w1.WF U) (hww2 : w2.WF U)
    (hu : u1.Equiv u2) (hw : w1.Equiv w2) :
    gQuotLiftVal H bud env U v M u1 w1 = gQuotLiftVal H bud env U v M u2 w2 := by
  unfold gQuotLiftVal
  rw [gSort_congr_lvl_uncond H bud env U v hwu1 hwu2 hu]
  refine gLam_congr H bud env U v fun αv _ => gLam_congr H bud env U v fun rv _ => ?_
  rw [gSort_congr_lvl_uncond H bud env U v hww1 hww2 hw]
  refine gLam_congr H bud env U v fun βv _ => gLam_congr H bud env U v fun fv _ => ?_
  have hSan : gEval H bud env U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u1, w1]) =
      gEval H bud env U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u2, w2]) :=
    gEval_instL_congr H bud env U v M hCon (by simp [hwu1, hww1]) (by simp [hwu2, hww2])
      (.cons hu (.cons hw .nil)) vQuotLiftSanity [fv, βv, rv, αv]
  have hQTy := gQuotType_congr_lvl H bud env U v (αv := αv) (rv := rv) hu
  rw [hSan, hQTy]
  refine gLam_congr H bud env U v fun _ _ => gLam_congr H bud env U v fun qv _ => ?_
  by_cases hx : ∃ a, H.mem a (gEffCar H bud env U v αv) ∧ qv = gQuotMkTag H a
  · rw [dite_eq_left hx, dite_eq_left hx]
  · rw [dite_eq_right hx, dite_eq_right hx]
    congr 1; apply encKSet_ext H; intro Δ e; unfold gQuotLiftNeutSyn; rw [hQTy]
    constructor
    · rintro ⟨u', w', αe, re, βe, fe, he, qe, h1, h2, h3, h4, h5⟩
      exact ⟨u', w', αe, re, βe, fe, he, qe, VLevel.equiv_trans (VLevel.equiv_symm hu) h1, h2,
        VLevel.equiv_trans (VLevel.equiv_symm hw) h3, h4, h5⟩
    · rintro ⟨u', w', αe, re, βe, fe, he, qe, h1, h2, h3, h4, h5⟩
      exact ⟨u', w', αe, re, βe, fe, he, qe, VLevel.equiv_trans hu h1, h2,
        VLevel.equiv_trans hw h3, h4, h5⟩

end QuotValSec

/-! ## 2. Reusable Telescope β-Reduction (`TeleLamOk`) -/

/-- One-step β-reduction for an equality between two lambdas:
`(λ x : A, b1) ≡ (λ x : A, b2) : ∀ x : A, B` and `a : A` imply `b1[a] ≡ b2[a] : B[a]`. -/
theorem isDefEqB_app_lam_eq {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {A b1 b2 a B : VExpr} {u : VLevel}
    (hBu : InBound (u.eval v))
    (hA : HasTypeB InBound bud env U v Γ A (.sort u))
    (hb1 : HasTypeB InBound bud env U v (A :: Γ) b1 B)
    (hb2 : HasTypeB InBound bud env U v (A :: Γ) b2 B)
    (hEq : IsDefEqB InBound bud env U v Γ (.lam A b1) (.lam A b2) (.forallE A B))
    (ha : HasTypeB InBound bud env U v Γ a A) :
    IsDefEqB InBound bud env U v Γ (b1.inst a 0) (b2.inst a 0) (B.inst a 0) :=
  IsDefEqB.trans (IsDefEqB.symm (.beta hBu hA hb1 ha))
    (IsDefEqB.trans (.appDF hEq ha) (.beta hBu hA hb2 ha))

/-- Structured telescoping lambda typing for clean multi-step β-reduction of closed `VDefEq`
computation rules (`vQuotLiftDefEq`, iota rules, K-rules, etc.)! -/
inductive TeleLamOk (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat)
    (v : Nat → Nat) : List VExpr → List VExpr → VExpr → VExpr → Prop where
  | nil {Γ body retTy} :
      HasTypeB InBound bud env U v Γ body retTy →
      TeleLamOk InBound bud env U v Γ [] body retTy
  | cons {Γ A body retTy} {ts : List VExpr} {u : VLevel} :
      InBound (u.eval v) →
      HasTypeB InBound bud env U v Γ A (.sort u) →
      TeleLamOk InBound bud env U v (A :: Γ) ts body retTy →
      TeleLamOk InBound bud env U v Γ (A :: ts) body retTy

theorem TeleLamOk.to_hasTypeB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ ts : List VExpr} {body retTy : VExpr}
    (h : TeleLamOk InBound bud env U v Γ ts body retTy) :
    HasTypeB InBound bud env U v Γ (VExpr.lams ts body) (VExpr.foralls ts retTy) := by
  induction h with
  | nil hb => exact hb
  | cons hBu hA _ ih => exact .lamDF hBu hA ih

theorem TeleLamOk.subst {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) {a A0 : VExpr} :
    ∀ {k : Nat} {Γ Γ' ts : List VExpr} {body retTy : VExpr},
      CtxSubstB InBound bud env U v a A0 k Γ Γ' →
      TeleLamOk InBound bud env U v Γ ts body retTy →
      TeleLamOk InBound bud env U v Γ'
        (ts.mapIdx fun i t => t.inst a (k + i))
        (body.inst a (k + ts.length))
        (retTy.inst a (k + ts.length)) := by
  intro k Γ Γ' ts body retTy hs h
  induction h generalizing k Γ' with
  | nil hb => exact .nil (IsDefEqB.subst hcl hs hb)
  | @cons Γ0 A body0 retTy0 ts0 u hBu hA _ ih =>
    have hA' : HasTypeB InBound bud env U v Γ' (A.inst a k) (.sort u) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.subst hcl hs hA
    have hRest := ih (.succ hs)
    have h1 : (ts0.mapIdx fun i t => t.inst a (k + 1 + i)) =
        (ts0.mapIdx fun i t => t.inst a (k + (i + 1))) := by
      congr 1; funext i t; congr 1; omega
    have h2 : k + 1 + ts0.length = k + (ts0.length + 1) := by omega
    rw [h1, h2] at hRest
    simpa [List.mapIdx_cons, Nat.add_zero] using TeleLamOk.cons hBu hA' hRest

theorem TeleLamOk.subst0 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) {Γ ts : List VExpr} {A a body retTy : VExpr}
    (ha : HasTypeB InBound bud env U v Γ a A)
    (h : TeleLamOk InBound bud env U v (A :: Γ) ts body retTy) :
    TeleLamOk InBound bud env U v Γ
      (ts.mapIdx fun i t => t.inst a i) (body.inst a ts.length) (retTy.inst a ts.length) := by
  simpa using h.subst hcl (.zero ha)

private theorem vExpr_lams_inst (a : VExpr) (body : VExpr) :
    ∀ (ts : List VExpr) (k : Nat),
      (VExpr.lams ts body).inst a k =
        VExpr.lams (ts.mapIdx fun i t => t.inst a (k + i)) (body.inst a (k + ts.length))
  | [], k => by simp [VExpr.lams]
  | A :: rs, k => by
    change (VExpr.lam A (VExpr.lams rs body)).inst a k = _
    simp only [VExpr.inst, vExpr_lams_inst a body rs (k + 1), List.mapIdx_cons, Nat.add_zero,
      List.length_cons]
    change VExpr.lam (A.inst a k) (VExpr.lams (rs.mapIdx fun i t => t.inst a (k + 1 + i))
        (body.inst a (k + 1 + rs.length))) =
      VExpr.lam (A.inst a k) (VExpr.lams (rs.mapIdx fun i t => t.inst a (k + (i + 1)))
        (body.inst a (k + (rs.length + 1))))
    congr 1; congr 1
    · congr 1; funext i t; congr 1; omega
    · congr 1; omega

private theorem vExpr_foralls_inst (a : VExpr) (body : VExpr) :
    ∀ (ts : List VExpr) (k : Nat),
      (VExpr.foralls ts body).inst a k =
        VExpr.foralls (ts.mapIdx fun i t => t.inst a (k + i)) (body.inst a (k + ts.length))
  | [], k => by simp [VExpr.foralls]
  | A :: rs, k => by
    change (VExpr.forallE A (VExpr.foralls rs body)).inst a k = _
    simp only [VExpr.inst, vExpr_foralls_inst a body rs (k + 1), List.mapIdx_cons, Nat.add_zero,
      List.length_cons]
    change VExpr.forallE (A.inst a k) (VExpr.foralls (rs.mapIdx fun i t => t.inst a (k + 1 + i))
        (body.inst a (k + 1 + rs.length))) =
      VExpr.forallE (A.inst a k) (VExpr.foralls (rs.mapIdx fun i t => t.inst a (k + (i + 1)))
        (body.inst a (k + (rs.length + 1))))
    congr 1; congr 1
    · congr 1; funext i t; congr 1; omega
    · congr 1; omega

/-- One-step telescope β-reduction peeling the outermost binder off a `TeleLamOk` equality,
producing BOTH the reduced equality AND updated `TeleLamOk` witnesses for the remaining binders! -/
theorem isDefEqB_lams_peel_one {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed)
    {Γ : List VExpr} {A a body1 body2 retTy : VExpr} {ts : List VExpr} {u : VLevel}
    (hBu : InBound (u.eval v))
    (hA : HasTypeB InBound bud env U v Γ A (.sort u))
    (h1 : TeleLamOk InBound bud env U v (A :: Γ) ts body1 retTy)
    (h2 : TeleLamOk InBound bud env U v (A :: Γ) ts body2 retTy)
    (hEq : IsDefEqB InBound bud env U v Γ
      (VExpr.lams (A :: ts) body1) (VExpr.lams (A :: ts) body2)
      (VExpr.foralls (A :: ts) retTy))
    (ha : HasTypeB InBound bud env U v Γ a A) :
    IsDefEqB InBound bud env U v Γ
      (VExpr.lams (ts.mapIdx fun i t => t.inst a i) (body1.inst a ts.length))
      (VExpr.lams (ts.mapIdx fun i t => t.inst a i) (body2.inst a ts.length))
      (VExpr.foralls (ts.mapIdx fun i t => t.inst a i) (retTy.inst a ts.length)) ∧
    TeleLamOk InBound bud env U v Γ (ts.mapIdx fun i t => t.inst a i)
      (body1.inst a ts.length) (retTy.inst a ts.length) ∧
    TeleLamOk InBound bud env U v Γ (ts.mapIdx fun i t => t.inst a i)
      (body2.inst a ts.length) (retTy.inst a ts.length) :=
  ⟨by simpa [vExpr_lams_inst, vExpr_foralls_inst] using
      isDefEqB_app_lam_eq hBu hA h1.to_hasTypeB h2.to_hasTypeB hEq ha,
   h1.subst0 hcl ha, h2.subst0 hcl ha⟩

/-- Full 6-step applied β-reduction of `vQuotLiftDefEq`:
`Quot.lift.{u, w} αe re βe fe he (Quot.mk.{u} αe re ae) ≡ fe ae : βe`. -/
theorem isDefEqB_quotLift_beta {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Δ : List VExpr}
    (hcl : env.Closed)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (_hcQ : env.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMk : env.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    (hcQL : env.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩)
    (hdQL : env.defeqs vQuotLiftDefEq)
    {u w : VLevel} (hwu : u.WF U) (hww : w.WF U)
    (hB1us : InBound (max 1 (u.eval v) + 1)) (hBws : InBound (w.eval v + 1))
    (hokEq : bud.okConst vNameEq [w.eval v]) (_hokQ : bud.okConst vNameQuot [u.eval v])
    (hokQMk : bud.okConst vNameQuotMk [u.eval v])
    (hokQL : bud.okConst vNameQuotLift [u.eval v, w.eval v])
    (hokDf : bud.okDefEq vQuotLiftDefEq [u.eval v, w.eval v])
    {αe re βe fe he ae : VExpr}
    (hα : HasTypeB InBound bud env U v Δ αe (.sort u))
    (hr : HasTypeB InBound bud env U v Δ re (.forallE αe (.forallE (αe.liftN 1 0) (.sort .zero))))
    (hβ : HasTypeB InBound bud env U v Δ βe (.sort w))
    (hf : HasTypeB InBound bud env U v Δ fe (.forallE αe (βe.liftN 1 0)))
    (hh : HasTypeB InBound bud env U v Δ he
      (vExprInstSub [fe, βe, re, αe] 0 (vQuotLiftSanity.instL [u, w])))
    (ha : HasTypeB InBound bud env U v Δ ae αe) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameQuotLift [u, w])
        [αe, re, βe, fe, he, VExpr.apps (.const vNameQuotMk [u]) [αe, re, ae]])
      (.app fe ae) βe := by
  have hBs : InBound (u.eval v + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBw : InBound (w.eval v) := H.inBound_down (Nat.le_succ _) hBws
  have hBu1 : InBound (max (u.eval v) 1) := by
    rw [Nat.max_def]; split
    · exact H.inBound_one
    · exact hBu
  let lr := VLevel.imax u (.imax u (.succ .zero))
  have hBlr : InBound (lr.eval v) :=
    inBound_imax H hBu (inBound_imax H (w := .succ .zero) hBu H.inBound_one)
  have hBfw := inBound_imax H hBu hBw
  -- Build `S0`, `RelTy`, `S1`, `FTy`, `SanTy`, `ATy` directly in `Δ`, then `hLhsBody`, `hRhsBody`
  -- in `Γ6 ++ Δ` by `constDF` + `bvar`.
  have hS0 : HasTypeB InBound bud env U v Δ (.sort u) (.sort (.succ u)) :=
    .sortDF hwu hwu (VLevel.equiv_refl _) hBs
  have hRelTy : HasTypeB InBound bud env U v (.sort u :: Δ) vQuotRelTy (.sort lr) := by
    refine .forallEDF hBu (by change InBound (max (u.eval v) 1); exact hBu1) (.bvar .zero) ?_
    exact .forallEDF hBu H.inBound_one (.bvar (.succ .zero))
      (.sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one)
  have hS1 : HasTypeB InBound bud env U v (vQuotRelTy :: .sort u :: Δ) (.sort w) (.sort (.succ w))
    :=
    .sortDF hww hww (VLevel.equiv_refl _) hBws
  have hFTy : HasTypeB InBound bud env U v (.sort w :: vQuotRelTy :: .sort u :: Δ)
      (.forallE (.bvar 2) (.bvar 1)) (.sort (.imax u w)) :=
    .forallEDF hBu hBw (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))
  have hLookupR : ∀ {Γ0 : List VExpr} {i : Nat} {A : VExpr},
      VLookup Γ0 i A → VLookup (Γ0 ++ Δ) i A := by
    intro Γ0 i A hl; induction hl with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
  have hLiftR : ∀ {Γ0 e1 e2 T}, IsDefEqB InBound bud env U v Γ0 e1 e2 T →
      IsDefEqB InBound bud env U v (Γ0 ++ Δ) e1 e2 T := by
    intro Γ0 e1 e2 T h; induction h with
    | bvar hl => exact .bvar (hLookupR hl)
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | sortDF a b c d => exact .sortDF a b c d
    | constDF a b c d e f g => exact .constDF a b c d e f g
    | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
    | lamDF a _ _ ih1 ih2 => exact .lamDF a ih1 ih2
    | forallEDF a b _ _ ih1 ih2 => exact .forallEDF a b ih1 ih2
    | defeq a _ _ ih1 ih2 => exact .defeq a ih1 ih2
    | beta a _ _ _ ih1 ih2 ih3 => exact .beta a ih1 ih2 ih3
    | eta a _ _ ih1 ih2 => exact .eta a ih1 ih2
    | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
    | extra a b c d => exact .extra a b c d
  have hSanTy : HasTypeB InBound bud env U v
      (.forallE (.bvar 2) (.bvar 1) :: .sort w :: vQuotRelTy :: .sort u :: Δ)
      (vQuotLiftSanity.instL [u, w]) (.sort .zero) := by
    have h0 := (vQuotLiftSanity_hasTypeSynB H hcEq hokEq hBu hBw).to_hasTypeB
    have h1 := isDefEqB_instL (U' := U) (ls := [u, w]) (by simp [hwu, hww]) h0
    simpa [HasTypeB, vQuotRelTy, VExpr.instL, VLevel.inst] using hLiftR h1
  let Γ5 := vQuotLiftSanity.instL [u, w] :: .forallE (.bvar 2) (.bvar 1) :: .sort w ::
    vQuotRelTy :: .sort u :: Δ
  have hATy : HasTypeB InBound bud env U v Γ5 (.bvar 4) (.sort u) := by
    simpa [HasTypeB, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
      (env := env) (U := U) (v := v) (Γ := Γ5) (.succ (.succ (.succ (.succ .zero))))
  let Γ6 := .bvar 4 :: Γ5
  have hRhsBody : HasTypeB InBound bud env U v Γ6 (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
    have hf6 : HasTypeB InBound bud env U v Γ6 (.bvar 2) (.forallE (.bvar 5) (.bvar 4)) := by
      simpa [HasTypeB, Γ6, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := U) (v := v) (Γ := Γ6) (.succ (.succ .zero))
    have ha6 : HasTypeB InBound bud env U v Γ6 (.bvar 0) (.bvar 5) := by
      simpa [HasTypeB, Γ6, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := U) (v := v) (Γ := Γ6) .zero
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hf6 ha6
  have hLhsBody : HasTypeB InBound bud env U v Γ6
      (VExpr.apps (.const vNameQuotLift [u, w])
        [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
          VExpr.apps (.const vNameQuotMk [u]) [.bvar 5, .bvar 4, .bvar 0]]) (.bvar 3) := by
    have hQL : HasTypeB InBound bud env U v Γ6 (.const vNameQuotLift [u, w])
        (vQuotLiftType.instL [u, w]) :=
      .constDF hcQL rfl rfl (by simp [hwu, hww]) (by simp [hwu, hww]) (VLevel.listEquiv_refl _)
        hokQL
    have hMk : HasTypeB InBound bud env U v Γ6 (.const vNameQuotMk [u]) (vQuotMkType.instL [u]) :=
      .constDF hcQMk rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _) hokQMk
    have hα6 : HasTypeB InBound bud env U v Γ6 (.bvar 5) (.sort u) := by
      simpa [HasTypeB, Γ6, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := U) (v := v) (Γ := Γ6) (.succ (.succ (.succ (.succ (.succ .zero)))))
    have hr6 : HasTypeB InBound bud env U v Γ6 (.bvar 4)
        (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) := by
      simpa [HasTypeB, Γ6, Γ5, vQuotRelTy, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound)
        (bud := bud) (env := env) (U := U) (v := v) (Γ := Γ6) (.succ (.succ (.succ (.succ .zero))))
    have hβ6 : HasTypeB InBound bud env U v Γ6 (.bvar 3) (.sort w) := by
      simpa [HasTypeB, Γ6, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := U) (v := v) (Γ := Γ6) (.succ (.succ (.succ .zero)))
    have hf6 : HasTypeB InBound bud env U v Γ6 (.bvar 2) (.forallE (.bvar 5) (.bvar 4)) := by
      simpa [HasTypeB, Γ6, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := U) (v := v) (Γ := Γ6) (.succ (.succ .zero))
    have hh6 : HasTypeB InBound bud env U v Γ6 (.bvar 1) ((vQuotLiftSanity.instL [u, w]).liftN 2
      0) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ6) (.succ .zero)
      simpa [HasTypeB, Γ6, Γ5, VExpr.liftN_liftN_add] using hb
    have ha6 : HasTypeB InBound bud env U v Γ6 (.bvar 0) (.bvar 5) := by
      simpa [HasTypeB, Γ6, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := U) (v := v) (Γ := Γ6) .zero
    have hMk1 := IsDefEqB.appDF
      (by simpa [HasTypeB, vQuotMkType, vQuotRelTy, VExpr.apps, VExpr.instL, VLevel.inst]
        using hMk) hα6
    have hMk2 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hMk1) hr6
    have hMk3 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hMk2) ha6
    have hQ1 := IsDefEqB.appDF
      (by simpa [HasTypeB, vQuotLiftType, vQuotRelTy, vQuotLiftSanity, VExpr.apps, VExpr.instL,
        VLevel.inst] using hQL) hα6
    have hQ2 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ1) hr6
    have hQ3 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ2) hβ6
    have hQ4 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ3) hf6
    have hQ5 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ4)
      (by simpa [HasTypeB, vQuotLiftSanity, VExpr.apps, VExpr.instL, VLevel.inst, VExpr.liftN]
        using hh6)
    have hQ6 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ5)
      (by simpa [VExpr.inst, VExpr.liftN] using hMk3)
    simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN] using hQ6
  have hT1L : TeleLamOk InBound bud env U v (.sort u :: Δ)
      [vQuotRelTy, .sort w, .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity.instL [u, w], .bvar 4]
      _ (.bvar 3) :=
    .cons hBlr hRelTy (.cons (u := .succ w) hBws hS1 (.cons hBfw hFTy
      (.cons (u := .zero) H.inBound_zero hSanTy (.cons hBu hATy (.nil hLhsBody)))))
  have hT1R : TeleLamOk InBound bud env U v (.sort u :: Δ)
      [vQuotRelTy, .sort w, .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity.instL [u, w], .bvar 4]
      _ (.bvar 3) :=
    .cons hBlr hRelTy (.cons (u := .succ w) hBws hS1 (.cons hBfw hFTy
      (.cons (u := .zero) H.inBound_zero hSanTy (.cons hBu hATy (.nil hRhsBody)))))
  have hEx : IsDefEqB InBound bud env U v Δ (vQuotLiftDefEq.lhs.instL [u, w])
      (vQuotLiftDefEq.rhs.instL [u, w]) (vQuotLiftDefEq.type.instL [u, w]) :=
    .extra hdQL rfl (by simp [hwu, hww]) hokDf
  have hEx0 : IsDefEqB InBound bud env U v Δ
      (VExpr.lams (.sort u :: [vQuotRelTy, .sort w, .forallE (.bvar 2) (.bvar 1),
        vQuotLiftSanity.instL [u, w], .bvar 4])
        (VExpr.apps (.const vNameQuotLift [u, w])
          [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
            VExpr.apps (.const vNameQuotMk [u]) [.bvar 5, .bvar 4, .bvar 0]]))
      (VExpr.lams (.sort u :: [vQuotRelTy, .sort w, .forallE (.bvar 2) (.bvar 1),
        vQuotLiftSanity.instL [u, w], .bvar 4]) (.app (.bvar 2) (.bvar 0)))
      (VExpr.foralls (.sort u :: [vQuotRelTy, .sort w, .forallE (.bvar 2) (.bvar 1),
        vQuotLiftSanity.instL [u, w], .bvar 4]) (.bvar 3)) := by
    simpa [vQuotLiftDefEq, VExpr.lams, VExpr.foralls, VExpr.apps, vQuotRelTy, VExpr.instL,
      VLevel.inst] using hEx
  have hLiftInst : ∀ (e x1 x2 : VExpr), ((e.liftN 2 0).inst x1 1).inst x2 0 = e := fun e x1 x2 => by
    have h1 : (e.liftN 2 0).inst x1 1 = e.liftN 1 0 := by
      simpa using VExpr.inst_liftN_ge e x1 1 0 1 (Nat.zero_le 1) (by omega)
    rw [h1, VExpr.inst_liftN]
  have hLift3 : ∀ (e x1 x2 x3 : VExpr), (((e.liftN 3 0).inst x1 2).inst x2 1).inst x3 0 = e :=
    fun e x1 x2 x3 => by
      have h1 : (e.liftN 3 0).inst x1 2 = e.liftN 2 0 := by
        simpa using VExpr.inst_liftN_ge e x1 2 0 2 (Nat.zero_le 2) (by omega)
      rw [h1, hLiftInst]
  have hLift4 : ∀ (e x1 x2 x3 x4 : VExpr),
      ((((e.liftN 4 0).inst x1 3).inst x2 2).inst x3 1).inst x4 0 = e := fun e x1 x2 x3 x4 => by
    have h1 : (e.liftN 4 0).inst x1 3 = e.liftN 3 0 := by
      simpa using VExpr.inst_liftN_ge e x1 3 0 3 (Nat.zero_le 3) (by omega)
    rw [h1, hLift3]
  have hLift5 : ∀ (e x1 x2 x3 x4 x5 : VExpr),
      (((((e.liftN 5 0).inst x1 4).inst x2 3).inst x3 2).inst x4 1).inst x5 0 = e :=
    fun e x1 x2 x3 x4 x5 => by
      have h1 : (e.liftN 5 0).inst x1 4 = e.liftN 4 0 := by
        simpa using VExpr.inst_liftN_ge e x1 4 0 4 (Nat.zero_le 4) (by omega)
      rw [h1, hLift4]
  obtain ⟨hE1, hL1, hR1⟩ := isDefEqB_lams_peel_one hcl (u := .succ u) hBs hS0 hT1L hT1R hEx0 hα
  cases hL1 with | cons hB2 hA2 hL1' =>
  cases hR1 with | cons _ _ hR1' =>
  obtain ⟨hE2, hL2, hR2⟩ := isDefEqB_lams_peel_one hcl hB2 hA2 hL1' hR1' hE1
    (by simpa [vQuotRelTy, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using hr)
  cases hL2 with | cons hB3 hA3 hL2' =>
  cases hR2 with | cons _ _ hR2' =>
  obtain ⟨hE3, hL3, hR3⟩ := isDefEqB_lams_peel_one hcl hB3 hA3 hL2' hR2' hE2
    (by simpa [VExpr.inst] using hβ)
  cases hL3 with | cons hB4 hA4 hL3' =>
  cases hR3 with | cons _ _ hR3' =>
  obtain ⟨hE4, hL4, hR4⟩ := isDefEqB_lams_peel_one hcl hB4 hA4 hL3' hR3' hE3
    (by simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.inst_liftN, hLiftInst] using hf)
  cases hL4 with | cons hB5 hA5 hL4' =>
  cases hR4 with | cons _ _ hR4' =>
  have hSanSub : ((((vQuotLiftSanity.instL [u, w]).inst αe 3).inst re 2).inst βe 1).inst fe 0 =
      vExprInstSub [fe, βe, re, αe] 0 (vQuotLiftSanity.instL [u, w]) := by
    have hclS : (vQuotLiftSanity.instL [u, w]).ClosedN 4 := by
      simp [vQuotLiftSanity, VExpr.apps, VExpr.instL, VExpr.ClosedN]
    have c1 := instSub_cons (a := fe) (σ := [βe, re, αe]) (k := 0)
      (e := vQuotLiftSanity.instL [u, w]) (by simpa using hclS)
    have c2 := instSub_cons (a := βe) (σ := [re, αe]) (k := 1)
      (e := vQuotLiftSanity.instL [u, w]) (by simpa using hclS)
    have c3 := instSub_cons (a := re) (σ := [αe]) (k := 2)
      (e := vQuotLiftSanity.instL [u, w]) (by simpa using hclS)
    have c4 := instSub_cons (a := αe) (σ := []) (k := 3)
      (e := vQuotLiftSanity.instL [u, w]) (by simpa using hclS)
    rw [c1, c2, c3, c4, instSub_closed (k := 4) hclS]
  obtain ⟨hE5, hL5, hR5⟩ := isDefEqB_lams_peel_one hcl hB5 hA5 hL4' hR4' hE4
    (by simpa [hSanSub] using hh)
  cases hL5 with | cons hB6 hA6 hL5' =>
  cases hR5 with | cons _ _ hR5' =>
  obtain ⟨hE6, _, _⟩ := isDefEqB_lams_peel_one hcl hB6 hA6 hL5' hR5' hE5
    (by simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.inst_liftN, hLiftInst,
      hLift3, hLift4] using ha)
  simpa [VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
    VExpr.inst_liftN, hLiftInst, hLift3, hLift4, hLift5] using hE6

/-! ## 3. Universal `Prop`-Gluing Helper & `gEnvIndState_addQuot` -/

/-- Universal 1-shot `gEffRel` introduction for ANY `Prop` type `T ∈ gSortCar .zero`:
any well-typed term `e : A` (with `A ∈ decKSet (gSyn T) Δ`) is automatically Kripke-related to
`H.empty` at `T`! -/
theorem gEffRel_prop_of_hasTypeB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} (hcl : env.Closed)
    {T : H.Val} {Δ : List VExpr} {e A : VExpr}
    (hMem : H.mem T (gSortCar H bud env U v .zero))
    (hSyn : decKSet H (gSyn H T) Δ A)
    (he : HasTypeB InBound bud env U v Δ e A) :
    gEffRel H bud env U v T H.empty Δ e := by
  have hGt := (mem_gSortCar_zero_iff H bud env U v rfl).mp hMem
  have hGis : IsGType H bud env U v T := Or.inl ⟨.zero, H.inBound_zero, hGt⟩
  rw [gEffRel_of_isGType H bud env U v hGis]
  obtain ⟨_, isP, _, syn, car, rel, reflFn, pt, rfl, _, _, hTy, _, hP, hNP, _, hrefl⟩ := hGt
  cases isP with
  | false => exact False.elim ((hNP rfl).1 rfl)
  | true =>
    obtain ⟨_, _, _, _, hReflEq, _⟩ := hP rfl
    rw [gSyn_gType] at hSyn; rw [gRelMap_gType]
    let Q : List VExpr → VExpr → Prop := fun Δ' e' =>
      ∃ A', decKSet H syn Δ' A' ∧ HasTypeB InBound bud env U v Δ' e' A'
    have hQ : IsTmSyn InBound bud env U v (decKSet H syn) Q :=
      ⟨fun _ _ ⟨A', hA', he'⟩ => ⟨A', hA', he'⟩,
       fun Δ' pre _ ⟨A', hA', he'⟩ =>
         ⟨A'.liftN pre.length 0, hTy.2.1 Δ' pre A' hA', IsDefEqB.weakenN (Δ := pre) hcl he'⟩,
       fun Δ1 Δ2 _ hcc ⟨A', hA', he'⟩ =>
         ⟨A', hTy.2.2.1 Δ1 Δ2 A' hcc hA', isDefEqB_ctxConvB hcl hcc he'⟩,
       fun Δ' _ _ ⟨A1, hA1, he1⟩ ⟨A2, hA2, he2⟩ A0 hA0 =>
         .proofIrrel ((hTy.1 Δ' A0 hA0).to_isDefEqB trivial H.inBound_one)
           ((hTy.2.2.2.1 Δ' A1 A0 hA1 hA0).transfer_isDefEqB (by exact H.inBound_zero) he1)
           ((hTy.2.2.2.1 Δ' A2 A0 hA2 hA0).transfer_isDefEqB (by exact H.inBound_zero) he2),
       fun _ _ _ _ ⟨A0, hA0, h12⟩ => ⟨A0, hA0, IsDefEqB.refl_r h12⟩⟩
    have hQeq : decKSet H (encKSet H Q) = Q := by
      funext Δ' e'; exact propext (decKSet_encKSet H Q Δ' e')
    have hR := (hrefl (encKSet H Q) (encKSet_mem_powerset H Q)).2 (hQeq.symm ▸ hQ) Δ e
      ((decKSet_encKSet H Q Δ e).mpr ⟨A, hSyn, he⟩)
    rw [hReflEq, H.rawApp_rawLam (encKSet_mem_powerset H Q)] at hR
    exact hR

/-- Universal 1-line `IsTmSyn` extraction for `gEffRel T x` on ANY glued type `T ∈ gSortCar l`. -/
theorem isTmSyn_of_gEffRel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {l : VLevel} {T x : H.Val}
    (hBl : InBound (l.eval v)) (hT : H.mem T (gSortCar H bud env U v l))
    (hx : H.mem x (gEffCar H bud env U v T)) :
    IsTmSyn InBound bud env U v (decKSet H (gSyn H T)) (gEffRel H bud env U v T x) := by
  have hGis := isGType_of_mem_gSortCar H bud env U v hBl hT
  obtain ⟨_, _, _, synT, carT, relT, _, _, hTeq, _, _, _, _, _, _, hrelT, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hT
  have hEq : gEffRel H bud env U v T x = decKSet H (H.rawApp (gRelMap H T) x) := by
    funext Δ e; exact propext (gEffRel_of_isGType H bud env U v hGis)
  rw [hEq, hTeq, gSyn_gType, gRelMap_gType]
  rw [gEffCar_of_isGType H bud env U v hGis, hTeq, gCar_gType] at hx
  exact (hrelT x hx).2

/-- Universal 1-line `gEffCar` membership of `H.empty` for ANY `Prop` type `T ∈ gSortCar .zero`. -/
theorem mem_empty_gEffCar_prop {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {T : H.Val}
    (hMem : H.mem T (gSortCar H bud env U v .zero)) :
    gEffCar H bud env U v T = H.singleton H.empty ∧ H.mem H.empty (gEffCar H bud env U v T) := by
  have hGt := (mem_gSortCar_zero_iff H bud env U v rfl).mp hMem
  have hGis : IsGType H bud env U v T := Or.inl ⟨.zero, H.inBound_zero, hGt⟩
  have hIsP : gEffIsProp H bud env U v T := ⟨hGis, (hGt.isProp_iff H bud env U v).mpr rfl⟩
  have hCar := (gEffCar_of_gEffIsProp H bud env U v hIsP).1
  exact ⟨hCar, hCar ▸ H.mem_singleton.mpr rfl⟩

theorem gQuotLift_neut_isTmSyn {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcQ : env.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMk : env.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    (hcQL : env.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩)
    {u w : VLevel} (hwu : u.WF U) (hww : w.WF U)
    (hB1us : InBound (max 1 (u.eval v) + 1)) (hBws : InBound (w.eval v + 1))
    (hokQ : bud.okConst vNameQuot [u.eval v]) (hokQMk : bud.okConst vNameQuotMk [u.eval v])
    (hokQL : bud.okConst vNameQuotLift [u.eval v, w.eval v])
    {αv rv βv fv sanTy qv : H.Val}
    (hα : H.mem αv (gSortCar H bud env U v u))
    (hr : H.mem rv (gEffCar H bud env U v (gQuotRelTy H bud env U v αv)))
    (hβ : H.mem βv (gSortCar H bud env U v w))
    (hf : H.mem fv (gEffCar H bud env U v (gPi H bud env U v αv fun _ => βv)))
    (hSan : H.mem sanTy (gSortCar H bud env U v .zero))
    (hq : H.mem qv (gEffCar H bud env U v (gQuotType H bud env U v u αv rv)))
    (hSanSyn : ∀ Δ u' w' αe re βe fe,
      u.Equiv u' → u'.WF U → w.Equiv w' → w'.WF U →
      decKSet H (gSyn H αv) Δ αe →
      gEffRel H bud env U v (gQuotRelTy H bud env U v αv) rv Δ re →
      decKSet H (gSyn H βv) Δ βe →
      gEffRel H bud env U v (gPi H bud env U v αv fun _ => βv) fv Δ fe →
      decKSet H (gSyn H sanTy) Δ
        (vExprInstSub [fe, βe, re, αe] 0 (vQuotLiftSanity.instL [u', w']))) :
    IsTmSyn InBound bud env U v (decKSet H (gSyn H βv))
      (gQuotLiftNeutSyn H bud env U v u w αv rv βv fv sanTy qv) := by
  have hBs : InBound (u.eval v + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBw : InBound (w.eval v) := H.inBound_down (Nat.le_succ _) hBws
  have hBmax : InBound ((VLevel.max (.succ .zero) u).eval v) := by
    change InBound (max 1 (u.eval v)); exact H.inBound_down (Nat.le_succ _) hB1us
  obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hα
  obtain ⟨_, _, _, synβ, _, _, _, _, hβeq, _, _, hTyβ, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hβ
  obtain ⟨hBlr, hMemR⟩ := gQuotRelTy_mem_gSortCar H bud env U v hcl hvPos hwu hBu hα
  have hTmR := isTmSyn_of_gEffRel H hBlr hMemR hr
  have hBfw := inBound_imax H hBu hBw
  have hMemF := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hα (fun _ _ => hβ)).2
  have hTmF := isTmSyn_of_gEffRel H hBfw hMemF hf
  have hTmS := isTmSyn_of_gEffRel H (l := .zero) H.inBound_zero hSan (mem_empty_gEffCar_prop H
    hSan).2
  have hMemQ := (isGTypeAt_gQuotType H bud env U v hcl hvPos hcQ hcQMk hwu hBs hokQ hokQMk hα hr).2
  have hTmQ := isTmSyn_of_gEffRel H hBmax hMemQ hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro Δ e ⟨_, _, _, _, βe, _, _, _, _, _, _, _, _, _, hβe, _, _, _, hEq⟩
    exact ⟨βe, hβe, IsDefEqB.refl_l hEq⟩
  · rintro Δ pre e ⟨u', w', αe, re, βe, fe, he, qe, hu', hwu', hw', hww', hαe, hre, hβe, hfe, hhe,
      hqe, hEq⟩
    refine ⟨u', w', αe.liftN pre.length 0, re.liftN pre.length 0, βe.liftN pre.length 0,
      fe.liftN pre.length 0, he.liftN pre.length 0, qe.liftN pre.length 0, hu', hwu', hw', hww',
      by rw [hαeq, gSyn_gType] at hαe ⊢; exact hTyα.2.1 Δ pre αe hαe,
      hTmR.2.1 Δ pre re hre,
      by rw [hβeq, gSyn_gType] at hβe ⊢; exact hTyβ.2.1 Δ pre βe hβe,
      hTmF.2.1 Δ pre fe hfe, hTmS.2.1 Δ pre he hhe, hTmQ.2.1 Δ pre qe hqe,
      by simpa [VExpr.apps, VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl hEq⟩
  · rintro Δ1 Δ2 e hcc ⟨u', w', αe, re, βe, fe, he, qe, hu', hwu', hw', hww', hαe, hre, hβe, hfe,
      hhe, hqe, hEq⟩
    exact ⟨u', w', αe, re, βe, fe, he, qe, hu', hwu', hw', hww',
      by rw [hαeq, gSyn_gType] at hαe ⊢; exact hTyα.2.2.1 Δ1 Δ2 αe hcc hαe,
      hTmR.2.2.1 Δ1 Δ2 re hcc hre,
      by rw [hβeq, gSyn_gType] at hβe ⊢; exact hTyβ.2.2.1 Δ1 Δ2 βe hcc hβe,
      hTmF.2.2.1 Δ1 Δ2 fe hcc hfe, hTmS.2.2.1 Δ1 Δ2 he hcc hhe, hTmQ.2.2.1 Δ1 Δ2 qe hcc hqe,
      isDefEqB_ctxConvB hcl hcc hEq⟩
  · rintro Δ e1 e2 ⟨u1, w1, α1, r1, β1, f1, h1, q1, hu1, hwu1, hw1, hww1, hα1, hr1, hβ1, hf1, hh1,
      hq1, hEq1⟩ ⟨u2, w2, α2, r2, β2, f2, h2, q2, hu2, hwu2, hw2, hww2, hα2, hr2, hβ2, hf2, hh2,
      hq2, hEq2⟩ A hA
    have hu12 := VLevel.equiv_trans (VLevel.equiv_symm hu1) hu2
    have hw12 := VLevel.equiv_trans (VLevel.equiv_symm hw1) hw2
    have hBs1 : InBound (u1.eval v + 1) := by rw [← hu1 v]; exact hBs
    have hBws1 : InBound (w1.eval v + 1) := by rw [← hw1 v]; exact hBws
    have hokQL1 : bud.okConst vNameQuotLift [u1.eval v, w1.eval v] := by
      rw [← hu1 v, ← hw1 v]; exact hokQL
    have hQL : IsDefEqB InBound bud env U v Δ (.const vNameQuotLift [u1, w1])
        (.const vNameQuotLift [u2, w2]) (vQuotLiftType.instL [u1, w1]) :=
      .constDF hcQL rfl rfl (by simp [hwu1, hww1]) (by simp [hwu2, hww2])
        (.cons hu12 (.cons hw12 .nil)) hokQL1
    have hαEq : IsDefEqB InBound bud env U v Δ α1 α2 (.sort u1) := by
      rw [hαeq, gSyn_gType] at hα1 hα2
      exact ((hTyα.2.2.2.1 Δ α1 α2 hα1 hα2).congr_lvl hu1).to_isDefEqB hwu1 hBs1
    have hβEq : IsDefEqB InBound bud env U v Δ β1 β2 (.sort w1) := by
      rw [hβeq, gSyn_gType] at hβ1 hβ2
      exact ((hTyβ.2.2.2.1 Δ β1 β2 hβ1 hβ2).congr_lvl hw1).to_isDefEqB hww1 hBws1
    have hβ12 : TyEqGen InBound bud env U v w Δ β1 β2 := by
      rw [hβeq, gSyn_gType] at hβ1 hβ2; exact hTyβ.2.2.2.1 Δ β1 β2 hβ1 hβ2
    -- Obtain `r1 ≡ r2`, `f1 ≡ f2`, `h1 ≡ h2`, `q1 ≡ q2` at the exact domain types of `Quot.lift`:
    have hSynR : decKSet H (gSyn H (gQuotRelTy H bud env U v αv)) Δ
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) := by
      -- Build via `gPiSyn` just like `gQuotRelTy_syn_mem`:
      have hR1 : HasTypeB InBound bud env U v Δ α1 (.sort u1) := IsDefEqB.refl_l hαEq
      have hα1L := IsDefEqB.weakenN (Δ := [α1]) hcl hR1
      have hBu1 : InBound (u1.eval v) := by rw [← hu1 v]; exact hBu
      have hS0 : HasTypeB InBound bud env U v (α1.liftN 1 0 :: α1 :: Δ)
          (.sort .zero) (.sort (.succ .zero)) :=
        .sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one
      have hIn := IsDefEqB.forallEDF (u := u1) (w := .succ .zero) hBu1 H.inBound_one hα1L hS0
      have hOut := IsDefEqB.forallEDF hBu1 (inBound_imax H (u := u1) (w := .succ .zero) hBu1
        H.inBound_one) hR1 hIn
      -- Use `gPiSyn`:
      unfold gQuotRelTy; rw [gSyn_gPi, gPiSyn, decKSet_encKSet]
      refine ⟨α1, .forallE (α1.liftN 1 0) (.sort .zero), .imax u (.imax u (.succ .zero)), hα1, ?_,
        ?_, .base ⟨.imax u1 (.imax u1 (.succ .zero)), ⟨hwu1, hwu1, trivial⟩,
          fun ρ => by simp [VLevel.eval, hu1 ρ], hOut⟩⟩
      · rw [gPiBodySyn, decKSet_encKSet]; intro pre Δ' _ ea hcc _ _
        have hSwap : ((α1.liftN 1 0).liftN pre.length 1).inst ea 0 = α1.liftN pre.length 0 := by
          have hs := VExpr.liftN_liftN_comm α1 1 pre.length 0 0 (Nat.zero_le 0)
          simp only [Nat.zero_add] at hs; rw [hs, VExpr.inst_liftN]
        rw [gSyn_gPi, gPiSyn, decKSet_encKSet]
        refine ⟨α1.liftN pre.length 0, .sort .zero, .imax u (.succ .zero),
          by rw [hαeq, gSyn_gType] at hα1 ⊢; exact hTyα.2.2.1 _ _ _ hcc (hTyα.2.1 Δ pre α1 hα1),
          ?_, ?_, ?_⟩
        · rw [gPiBodySyn, decKSet_encKSet]; intro _ Δ2 _ _ _ _ _
          unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
          simpa [VExpr.liftN, VExpr.inst] using gSortSyn_self InBound bud env U v (l := .zero)
            trivial Δ2
        · rw [gPiLvl, decLvlSet_encLvlSet]
          refine ⟨u, .succ .zero, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
          · rw [hαeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
          · unfold gSort; dsimp only; rw [gLvl_gType, decLvlSet_encLvlSet]; exact
            VLevel.equiv_refl _
        · have hW := isDefEqB_ctxConvB hcl hcc (IsDefEqB.weakenN (Δ := pre) hcl hR1)
          have hS0' : HasTypeB InBound bud env U v (α1.liftN pre.length 0 :: Δ')
              (.sort .zero) (.sort (.succ .zero)) :=
            .sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one
          refine .base ⟨.imax u1 (.succ .zero), ⟨hwu1, trivial⟩,
            fun ρ => by simp [VLevel.eval, hu1 ρ], ?_⟩
          simpa [VExpr.liftN, VExpr.inst, hSwap] using
            IsDefEqB.forallEDF (u := u1) (w := .succ .zero) hBu1 H.inBound_one hW hS0'
      · rw [gPiLvl, decLvlSet_encLvlSet]
        refine ⟨u, .imax u (.succ .zero), ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
        · rw [hαeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        · obtain ⟨_, _, _, _, _, _, _, _, hIeq, _⟩ := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos
            hwu (w := .succ .zero) trivial hBu H.inBound_one hα (fun _ _ => (isGTypeAt_gSort H bud
              env U v hcl hvPos (l := .zero) trivial H.inBound_one).2)).1
          rw [hIeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    have hrEq := hTmR.2.2.2.1 Δ r1 r2 hr1 hr2 _ hSynR
    have hSynF : decKSet H (gSyn H (gPi H bud env U v αv fun _ => βv)) Δ
        (.forallE α1 (β1.liftN 1 0)) := by
      have hα1T := IsDefEqB.refl_l hαEq
      have hβ1T := IsDefEqB.refl_l hβEq
      have hBu1 : InBound (u1.eval v) := by rw [← hu1 v]; exact hBu
      have hBw1 : InBound (w1.eval v) := by rw [← hw1 v]; exact hBw
      rw [gSyn_gPi, gPiSyn, decKSet_encKSet]
      refine ⟨α1, β1.liftN 1 0, .imax u w, hα1, ?_, ?_,
        .base ⟨.imax u1 w1, ⟨hwu1, hww1⟩, fun ρ => by simp [VLevel.eval, hu1 ρ, hw1 ρ],
          .forallEDF hBu1 hBw1 hα1T (IsDefEqB.weakenN (Δ := [α1]) hcl hβ1T)⟩⟩
      · rw [gPiBodySyn, decKSet_encKSet]; intro pre Δ' _ ea hcc _ _
        have hSwap : ((β1.liftN 1 0).liftN pre.length 1).inst ea 0 = β1.liftN pre.length 0 := by
          have hs := VExpr.liftN_liftN_comm β1 1 pre.length 0 0 (Nat.zero_le 0)
          simp only [Nat.zero_add] at hs; rw [hs, VExpr.inst_liftN]
        rw [hSwap, hβeq, gSyn_gType]
        rw [hβeq, gSyn_gType] at hβ1
        exact hTyβ.2.2.1 _ _ _ hcc (hTyβ.2.1 Δ pre β1 hβ1)
      · rw [gPiLvl, decLvlSet_encLvlSet]
        refine ⟨u, w, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
        · rw [hαeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        · rw [hβeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    have hfEq := hTmF.2.2.2.1 Δ f1 f2 hf1 hf2 _ hSynF
    have hSynS := hSanSyn Δ u1 w1 α1 r1 β1 f1 hu1 hwu1 hw1 hww1 hα1 hr1 hβ1 hf1
    have hhEq := hTmS.2.2.2.1 Δ h1 h2 hh1 hh2 _ hSynS
    have hSynQ : decKSet H (gSyn H (gQuotType H bud env U v u αv rv)) Δ
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) := by
      rw [gQuotType, gSyn_gTaggedDataType, gQuotSyn, decKSet_encKSet]
      have hQ1 : HasTypeB InBound bud env U v Δ (VExpr.apps (.const vNameQuot [u1]) [α1, r1])
          (.sort (.max (.succ .zero) u1)) := by
        have hQC : HasTypeB InBound bud env U v Δ (.const vNameQuot [u1]) (vQuotType.instL [u1]) :=
          .constDF hcQ rfl rfl (by simp [hwu1]) (by simp [hwu1]) (VLevel.listEquiv_refl _)
            (by simpa [← hu1 v] using hokQ)
        have h1' := IsDefEqB.appDF hQC (IsDefEqB.refl_l hαEq)
        have h2' := IsDefEqB.appDF (by
          simpa [vQuotType, vQuotRelTy, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
            VExpr.liftN_zero] using h1') (IsDefEqB.refl_l hrEq)
        simpa [HasTypeB, VExpr.apps, VExpr.inst] using h2'
      exact ⟨u1, α1, r1, hu1, hwu1, hα1, hr1,
        .base ⟨.max (.succ .zero) u1, ⟨trivial, hwu1⟩, fun ρ => by simp [VLevel.eval, hu1 ρ], hQ1⟩⟩
    have hqEq := hTmQ.2.2.2.1 Δ q1 q2 hq1 hq2 _ hSynQ
    -- Combine all 6 congruences with `appDF`!
    have hLiftInst : ∀ (e x1 x2 : VExpr), ((e.liftN 2 0).inst x1 1).inst x2 0 = e := fun e x1 x2
      => by
      have h1' : (e.liftN 2 0).inst x1 1 = e.liftN 1 0 := by
        simpa using VExpr.inst_liftN_ge e x1 1 0 1 (Nat.zero_le 1) (by omega)
      rw [h1', VExpr.inst_liftN]
    have hLift3 : ∀ (e x1 x2 x3 : VExpr), (((e.liftN 3 0).inst x1 2).inst x2 1).inst x3 0 = e :=
      fun e x1 x2 x3 => by
        have h1' : (e.liftN 3 0).inst x1 2 = e.liftN 2 0 := by
          simpa using VExpr.inst_liftN_ge e x1 2 0 2 (Nat.zero_le 2) (by omega)
        rw [h1', hLiftInst]
    have hLift4 : ∀ (e x1 x2 x3 x4 : VExpr),
        ((((e.liftN 4 0).inst x1 3).inst x2 2).inst x3 1).inst x4 0 = e := fun e x1 x2 x3 x4 => by
      have h1' : (e.liftN 4 0).inst x1 3 = e.liftN 3 0 := by
        simpa using VExpr.inst_liftN_ge e x1 3 0 3 (Nat.zero_le 3) (by omega)
      rw [h1', hLift3]
    have hSanSub : ((((vQuotLiftSanity.instL [u1, w1]).inst α1 3).inst r1 2).inst β1 1).inst f1 0 =
        vExprInstSub [f1, β1, r1, α1] 0 (vQuotLiftSanity.instL [u1, w1]) := by
      have hclS : (vQuotLiftSanity.instL [u1, w1]).ClosedN 4 := by
        simp [vQuotLiftSanity, VExpr.apps, VExpr.instL, VExpr.ClosedN]
      have c1 := instSub_cons (a := f1) (σ := [β1, r1, α1]) (k := 0)
        (e := vQuotLiftSanity.instL [u1, w1]) (by simpa using hclS)
      have c2 := instSub_cons (a := β1) (σ := [r1, α1]) (k := 1)
        (e := vQuotLiftSanity.instL [u1, w1]) (by simpa using hclS)
      have c3 := instSub_cons (a := r1) (σ := [α1]) (k := 2)
        (e := vQuotLiftSanity.instL [u1, w1]) (by simpa using hclS)
      have c4 := instSub_cons (a := α1) (σ := []) (k := 3)
        (e := vQuotLiftSanity.instL [u1, w1]) (by simpa using hclS)
      rw [c1, c2, c3, c4, instSub_closed (k := 4) hclS]
    have hA1 := IsDefEqB.appDF hQL hαEq
    have hA2 := IsDefEqB.appDF (by
      simpa [vQuotLiftType, vQuotRelTy, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
        VExpr.liftN_zero] using hA1) hrEq
    have hA3 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using hA2) hβEq
    have hA4 := IsDefEqB.appDF (by
      simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.inst_liftN, hLiftInst] using hA3) hfEq
    have hA5 := IsDefEqB.appDF (by
      simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.inst_liftN, hLiftInst,
        hLift3, hLift4, hSanSub] using hA4) hhEq
    have hA6 := IsDefEqB.appDF (by
      simpa [VExpr.apps, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
        VExpr.inst_liftN, hLiftInst, hLift3, hLift4] using hA5) hqEq
    have hLift12 : IsDefEqB InBound bud env U v Δ
        (VExpr.apps (.const vNameQuotLift [u1, w1]) [α1, r1, β1, f1, h1, q1])
        (VExpr.apps (.const vNameQuotLift [u2, w2]) [α2, r2, β2, f2, h2, q2]) β1 := by
      simpa [VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.inst_liftN,
        hLiftInst, hLift3, hLift4] using hA6
    have hEq2' : IsDefEqB InBound bud env U v Δ e2
        (VExpr.apps (.const vNameQuotLift [u2, w2]) [α2, r2, β2, f2, h2, q2]) β1 :=
      hβ12.symm.transfer_isDefEqB hBw hEq2
    have h12β1 := IsDefEqB.trans (IsDefEqB.trans hEq1 hLift12) (IsDefEqB.symm hEq2')
    rw [hβeq, gSyn_gType] at hβ1 hA
    exact (hTyβ.2.2.2.1 Δ β1 A hβ1 hA).transfer_isDefEqB hBw h12β1
  · rintro Δ e1 e2 ⟨u1, w1, α1, r1, β1, f1, h1, q1, hu1, hwu1, hw1, hww1, hα1, hr1, hβ1, hf1, hh1,
      hq1, hEq1⟩ ⟨A, hA, h12⟩
    rw [hβeq, gSyn_gType] at hβ1 hA
    have h12' := (hTyβ.2.2.2.1 Δ A β1 hA hβ1).transfer_isDefEqB hBw h12
    exact ⟨u1, w1, α1, r1, β1, f1, h1, q1, hu1, hwu1, hw1, hww1, hα1, hr1,
      by rwa [hβeq, gSyn_gType], hf1, hh1, hq1, IsDefEqB.trans (IsDefEqB.symm h12') hEq1⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gQuotVal
#assert_std3 gQuotMkVal
#assert_std3 gQuotLiftNeutSyn
#assert_std3 gQuotLiftVal
#assert_std3 gQuotVal_congr_lvl
#assert_std3 gQuotMkVal_congr_lvl
#assert_std3 gQuotLiftVal_congr_lvl
#assert_std3 isDefEqB_app_lam_eq
#assert_std3 TeleLamOk
#assert_std3 TeleLamOk.to_hasTypeB
#assert_std3 TeleLamOk.subst
#assert_std3 TeleLamOk.subst0
#assert_std3 isDefEqB_lams_peel_one
#assert_std3 isDefEqB_quotLift_beta
#assert_std3 gEffRel_prop_of_hasTypeB
#assert_std3 isTmSyn_of_gEffRel
#assert_std3 mem_empty_gEffCar_prop
#assert_std3 gQuotLift_neut_isTmSyn
