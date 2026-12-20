/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Kripke Syntax-Glued Semantic Model (`GlueModel`) Core Definitions & Type Closure
(`SingleFile/UnivMetaCrNormGlue`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) core of the Kripke syntax-glued model
inside ANY `H : SemHierarchy InBound` (instantiated unconditionally at `boundedHierarchy8` for
`Sort 0..8` whenever `∀ i < U, 1 ≤ v i`, AND parametrically at any `H : SemHierarchy
(fun _ => True)` for unbounded universes — where `IsDefEqB` is valuation-independent so
`v := fun _ => 1` discharges ALL `v : Nat → Nat` unconditionally!):

- `TyEqGen` & `CtxConvB`: level-equivalence type-defeq closure working EVEN at the `Sort 8`
  ceiling (`transfer_isDefEqB`, `ctxConv_prefix`, `to_isDefEq`, `to_isDefEqB`, `forallE_congr`),
- `IsTySyn`, `IsTmSyn`, `bvar0TmSyn`, `bvar0TySyn`, `appTmSyn`, `gSortSyn`: Kripke syntax
  equivalence families encoded in `H.powerset (encBaseW H) ∈ H.U 1`,
- `gType` (8-field tag-0 glued types `(isP, tag, lvl, syn, car, rel, reflFn, pt)`), `gData`
  (tag-1 neutral elements), `gTagPool0` & `gPropPool` (keeping `gSortCar 0 ∈ H.U 1` so `Sort 0..8`
  fits tightly inside `boundedHierarchy8`!), `gNeut`, `gSort`, `gPi`, `gLam`, `gApp`,
- Full closure & injectivity proofs: `isGTypeAt_gNeut`, `gNeut_mem_gSortCar`, `gSortCar_mem_U_succ`,
  `isGTypeAt_gSort`, `gSort_mem_gSortCar_succ`, `gSort_inj_lvl`, `gPi_congr`, `gPi_ne_gSort`,
  `gPi_inj_syn_body`, `isGTypeAt_gPi`, `gPi_mem_gSortCar_imax`, `gLam_mem_gPi`, `gApp_mem_gPi`,
  `gLam_gApp_eta`, `gApp_gLam`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormGlue leaked arch imports: {arch.toList}"

public section

/-! ## 1. Level-Positivity Characterization, `VExpr` Helper, `TyEqGen`, and `CtxConvB` -/

theorem inBound_imax {InBound : Nat → Prop} (H : SemHierarchy InBound) {v : Nat → Nat}
    {u w : VLevel} (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v)) :
    InBound ((VLevel.imax u w).eval v) := by
  simp only [VLevel.eval]; split
  · exact H.inBound_zero
  · change InBound (max (u.eval v) (w.eval v)); rw [Nat.max_def]; split <;> assumption

theorem vLevel_eval_eq_zero_iff_equiv_zero {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i) {l : VLevel} (hwf : l.WF U) :
    l.eval v = 0 ↔ l.Equiv .zero := by
  induction l with
  | zero =>
    simp only [VLevel.eval, true_iff]; exact VLevel.equiv_refl _
  | param i =>
    have hge : 1 ≤ v i := hvPos i hwf
    constructor
    · intro h; simp only [VLevel.eval] at h; omega
    · intro heq; have h1 := heq (fun _ => 1); simp [VLevel.eval] at h1
  | succ l _ =>
    constructor
    · intro h; simp only [VLevel.eval] at h; omega
    · intro heq; have h1 := heq v; simp [VLevel.eval] at h1
  | max a b iha ihb =>
    obtain ⟨hwa, hwb⟩ := hwf
    constructor
    · intro h
      simp only [VLevel.eval, Nat.max_def] at h
      have ha0 : a.eval v = 0 := by split at h <;> omega
      have hb0 : b.eval v = 0 := by split at h <;> omega
      have hae := (iha hwa).mp ha0
      have hbe := (ihb hwb).mp hb0
      intro ρ; simp only [VLevel.eval, hae ρ, hbe ρ]; decide
    · intro heq; exact heq v
  | imax a b _ ihb =>
    obtain ⟨_, hwb⟩ := hwf
    constructor
    · intro h
      simp only [VLevel.eval] at h
      split at h
      · rename_i hb0
        have hbe := (ihb hwb).mp hb0
        intro ρ; simp only [VLevel.eval, hbe ρ, ↓reduceIte]
      · rename_i hbn; change max (a.eval v) (b.eval v) = 0 at h; rw [Nat.max_def] at h
        split at h <;> omega
    · intro heq; exact heq v

theorem vExpr_liftN1_inst_bvar : ∀ (e : VExpr) (k : Nat),
    (e.liftN 1 (k + 1)).inst (.bvar 0) k = e
  | .bvar i, k => by
    simp only [VExpr.liftN]
    split
    · rename_i hge
      simp only [VExpr.inst]
      split
      · omega
      · split
        · omega
        · rfl
    · rename_i hlt
      simp only [VExpr.inst]
      split
      · rfl
      · split
        · rename_i _ heq; subst heq; simp [VExpr.liftN]
        · omega
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by
    simp only [VExpr.liftN, VExpr.inst]
    rw [vExpr_liftN1_inst_bvar f k, vExpr_liftN1_inst_bvar a k]
  | .lam A b, k => by
    simp only [VExpr.liftN, VExpr.inst]
    rw [vExpr_liftN1_inst_bvar A k, vExpr_liftN1_inst_bvar b (k + 1)]
  | .forallE A B, k => by
    simp only [VExpr.liftN, VExpr.inst]
    rw [vExpr_liftN1_inst_bvar A k, vExpr_liftN1_inst_bvar B (k + 1)]

theorem vExpr_liftN_1_1_inst_bvar0 (B : VExpr) : (B.liftN 1 1).inst (.bvar 0) 0 = B :=
  vExpr_liftN1_inst_bvar B 0

@[expose] def TyEqStep (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat)
    (v : Nat → Nat) (l : VLevel) (Δ : List VExpr) (A1 A2 : VExpr) : Prop :=
  ∃ l' : VLevel, l'.WF U ∧ l.Equiv l' ∧ IsDefEqB InBound bud env U v Δ A1 A2 (.sort l')

inductive TyEqGen (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat)
    (v : Nat → Nat) (l : VLevel) (Δ : List VExpr) : VExpr → VExpr → Prop where
  | base {A1 A2 : VExpr} :
      TyEqStep InBound bud env U v l Δ A1 A2 →
      TyEqGen InBound bud env U v l Δ A1 A2
  | symm {A1 A2 : VExpr} :
      TyEqGen InBound bud env U v l Δ A1 A2 →
      TyEqGen InBound bud env U v l Δ A2 A1
  | trans {A1 A2 A3 : VExpr} :
      TyEqGen InBound bud env U v l Δ A1 A2 →
      TyEqGen InBound bud env U v l Δ A2 A3 →
      TyEqGen InBound bud env U v l Δ A1 A3

theorem TyEqGen.congr_lvl {InBound bud env U v l1 l2 Δ A1 A2}
    (hl : l1.Equiv l2) (h : TyEqGen InBound bud env U v l1 Δ A1 A2) :
    TyEqGen InBound bud env U v l2 Δ A1 A2 := by
  induction h with
  | base hb =>
    obtain ⟨l', hwf, heq, hd⟩ := hb
    exact .base ⟨l', hwf, VLevel.equiv_trans (VLevel.equiv_symm hl) heq, hd⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem TyEqGen.refl_l {InBound bud env U v l Δ A1 A2}
    (h : TyEqGen InBound bud env U v l Δ A1 A2) :
    TyEqGen InBound bud env U v l Δ A1 A1 := .trans h (.symm h)

theorem TyEqGen.refl_r {InBound bud env U v l Δ A1 A2}
    (h : TyEqGen InBound bud env U v l Δ A1 A2) :
    TyEqGen InBound bud env U v l Δ A2 A2 := .trans (.symm h) h

theorem TyEqGen.hasType_l {InBound bud env U v l Δ A1 A2}
    (h : TyEqGen InBound bud env U v l Δ A1 A2) :
    ∃ l', l'.WF U ∧ l.Equiv l' ∧ HasTypeB InBound bud env U v Δ A1 (.sort l') := by
  have hboth : ∀ {X1 X2}, TyEqGen InBound bud env U v l Δ X1 X2 →
      (∃ l', l'.WF U ∧ l.Equiv l' ∧ HasTypeB InBound bud env U v Δ X1 (.sort l')) ∧
      (∃ l', l'.WF U ∧ l.Equiv l' ∧ HasTypeB InBound bud env U v Δ X2 (.sort l')) := by
    intro X1 X2 hxy; induction hxy with
    | base hb =>
      obtain ⟨l', hwf, heq, hd⟩ := hb
      exact ⟨⟨l', hwf, heq, IsDefEqB.refl_l hd⟩, ⟨l', hwf, heq, IsDefEqB.refl_r hd⟩⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  exact (hboth h).1

theorem TyEqGen.liftN {InBound bud env U v l k n Γ Γ' A1 A2}
    (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : TyEqGen InBound bud env U v l Γ A1 A2) :
    TyEqGen InBound bud env U v l Γ' (A1.liftN n k) (A2.liftN n k) := by
  induction h with
  | base hb =>
    obtain ⟨l', hwf, heq, hd⟩ := hb
    exact .base ⟨l', hwf, heq, by simpa [VExpr.liftN] using IsDefEqB.liftN hcl hl hd⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem TyEqGen.weakenN {InBound bud env U v l Δ pre A1 A2}
    (hcl : env.Closed) (h : TyEqGen InBound bud env U v l Δ A1 A2) :
    TyEqGen InBound bud env U v l (pre ++ Δ) (A1.liftN pre.length 0) (A2.liftN pre.length 0) :=
  h.liftN hcl (CtxLift.zero rfl)

theorem TyEqGen.subst {InBound bud env U v l k e0 A0 Γ Γ' A1 A2}
    (hcl : env.Closed) (hs : CtxSubstB InBound bud env U v e0 A0 k Γ Γ')
    (h : TyEqGen InBound bud env U v l Γ A1 A2) :
    TyEqGen InBound bud env U v l Γ' (A1.inst e0 k) (A2.inst e0 k) := by
  induction h with
  | base hb =>
    obtain ⟨l', hwf, heq, hd⟩ := hb
    exact .base ⟨l', hwf, heq, by simpa [VExpr.inst] using IsDefEqB.subst hcl hs hd⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem TyEqGen.transfer_isDefEqB {InBound bud env U v l Δ A1 A2 e1 e2}
    (hBl : InBound (l.eval v))
    (h : TyEqGen InBound bud env U v l Δ A1 A2)
    (he : IsDefEqB InBound bud env U v Δ e1 e2 A1) :
    IsDefEqB InBound bud env U v Δ e1 e2 A2 := by
  have hboth : ∀ {X Y}, TyEqGen InBound bud env U v l Δ X Y →
      (IsDefEqB InBound bud env U v Δ e1 e2 X → IsDefEqB InBound bud env U v Δ e1 e2 Y) ∧
      (IsDefEqB InBound bud env U v Δ e1 e2 Y → IsDefEqB InBound bud env U v Δ e1 e2 X) := by
    intro X Y hxy; induction hxy with
    | base hb =>
      obtain ⟨l', _, heq, hd⟩ := hb
      exact ⟨fun h1 => .defeq (heq v ▸ hBl) hd h1, fun h2 => .defeq (heq v ▸ hBl) (.symm hd) h2⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih1 ih2 => exact ⟨fun h1 => ih2.1 (ih1.1 h1), fun h2 => ih1.2 (ih2.2 h2)⟩
  exact (hboth h).1 he

theorem TyEqGen.ctxConv_prefix {InBound bud env U v l Γ A1 A2 pre e1 e2 T}
    (hcl : env.Closed) (hBl : InBound (l.eval v))
    (h : TyEqGen InBound bud env U v l Γ A1 A2)
    (he : IsDefEqB InBound bud env U v (pre ++ A1 :: Γ) e1 e2 T) :
    IsDefEqB InBound bud env U v (pre ++ A2 :: Γ) e1 e2 T := by
  have hboth : ∀ {X Y}, TyEqGen InBound bud env U v l Γ X Y →
      (IsDefEqB InBound bud env U v (pre ++ X :: Γ) e1 e2 T →
        IsDefEqB InBound bud env U v (pre ++ Y :: Γ) e1 e2 T) ∧
      (IsDefEqB InBound bud env U v (pre ++ Y :: Γ) e1 e2 T →
        IsDefEqB InBound bud env U v (pre ++ X :: Γ) e1 e2 T) := by
    intro X Y hxy; induction hxy with
    | base hb =>
      obtain ⟨l', _, heq, hd⟩ := hb
      exact ⟨isDefEqB_ctxConv_prefix_noWf hcl (heq v ▸ hBl) hd,
             isDefEqB_ctxConv_prefix_noWf hcl (heq v ▸ hBl) (.symm hd)⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih1 ih2 => exact ⟨fun h1 => ih2.1 (ih1.1 h1), fun h2 => ih1.2 (ih2.2 h2)⟩
  exact (hboth h).1 he

theorem TyEqGen.to_isDefEq {InBound bud env U v l Δ A1 A2}
    (hwfL : l.WF U) (h : TyEqGen InBound bud env U v l Δ A1 A2) :
    env.IsDefEq U Δ A1 A2 (.sort l) := by
  induction h with
  | base hb =>
    obtain ⟨l', hwf', heq, hd⟩ := hb
    exact .defeq (.sortDF hwf' hwfL (VLevel.equiv_symm heq)) hd.toIsDefEq
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem TyEqGen.to_isDefEqB {InBound bud env U v l Δ A1 A2}
    (hwfL : l.WF U) (hBs : InBound (l.eval v + 1))
    (h : TyEqGen InBound bud env U v l Δ A1 A2) :
    IsDefEqB InBound bud env U v Δ A1 A2 (.sort l) := by
  induction h with
  | base hb =>
    obtain ⟨l', hwf', heq, hd⟩ := hb
    have hBs' : InBound ((VLevel.succ l').eval v) := by
      change InBound (l'.eval v + 1); rw [← heq v]; exact hBs
    exact .defeq hBs' (.sortDF hwf' hwfL (VLevel.equiv_symm heq) hBs') hd
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- `forallE` congruence on `TyEqGen` (works EVEN at `Sort 8`!). -/
theorem TyEqGen.forallE_congr {InBound bud env U v u w Δ A1 A2 B1 B2}
    (hcl : env.Closed) (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hA : TyEqGen InBound bud env U v u Δ A1 A2)
    (hB : TyEqGen InBound bud env U v w (A1 :: Δ) B1 B2) :
    TyEqGen InBound bud env U v (.imax u w) Δ (.forallE A1 B1) (.forallE A2 B2) := by
  have hB2 : TyEqGen InBound bud env U v w (A2 :: Δ) B1 B2 := by
    induction hB with
    | base hb =>
      obtain ⟨w', hww, heqw, hd⟩ := hb
      exact .base ⟨w', hww, heqw, hA.ctxConv_prefix hcl hBu (pre := []) hd⟩
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  have hL : ∀ {X1 X2}, TyEqGen InBound bud env U v u Δ X1 X2 →
      TyEqGen InBound bud env U v w (X1 :: Δ) B1 B1 →
      TyEqGen InBound bud env U v (.imax u w) Δ (.forallE X1 B1) (.forallE X2 B1) := by
    intro X1 X2 hX; induction hX with
    | base hb =>
      intro hBx
      obtain ⟨u', hwu, hequ, hdX⟩ := hb
      obtain ⟨w', hww, heqw, hdB⟩ := hBx.hasType_l
      exact .base ⟨.imax u' w', ⟨hwu, hww⟩,
        (fun ρ => by simp [VLevel.eval, hequ ρ, heqw ρ]),
        .forallEDF (hequ v ▸ hBu) (heqw v ▸ hBw) hdX hdB⟩
    | @symm X1 X2 h1 ih =>
      intro hBx
      have hBx1 : TyEqGen InBound bud env U v w (X1 :: Δ) B1 B1 := by
        obtain ⟨w', hww, heqw, hdB⟩ := hBx.hasType_l
        exact .base ⟨w', hww, heqw, h1.symm.ctxConv_prefix hcl hBu (pre := []) hdB⟩
      exact .symm (ih hBx1)
    | @trans X1 X2 X3 h1 _ ih1 ih2 =>
      intro hBx
      have hBx2 : TyEqGen InBound bud env U v w (X2 :: Δ) B1 B1 := by
        obtain ⟨w', hww, heqw, hdB⟩ := hBx.hasType_l
        exact .base ⟨w', hww, heqw, h1.ctxConv_prefix hcl hBu (pre := []) hdB⟩
      exact .trans (ih1 hBx) (ih2 hBx2)
  have hR : ∀ {Y1 Y2}, TyEqGen InBound bud env U v w (A2 :: Δ) Y1 Y2 →
      TyEqGen InBound bud env U v (.imax u w) Δ (.forallE A2 Y1) (.forallE A2 Y2) := by
    obtain ⟨u', hwu, hequ, hdA2⟩ := hA.refl_r.hasType_l
    intro Y1 Y2 hY; induction hY with
    | base hb =>
      obtain ⟨w', hww, heqw, hdY⟩ := hb
      exact .base ⟨.imax u' w', ⟨hwu, hww⟩,
        (fun ρ => by simp [VLevel.eval, hequ ρ, heqw ρ]),
        .forallEDF (hequ v ▸ hBu) (heqw v ▸ hBw) hdA2 hdY⟩
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  exact .trans (hL hA hB.refl_l) (hR hB2)

inductive CtxConvB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat)
    (v : Nat → Nat) : List VExpr → List VExpr → Prop where
  | refl (Γ : List VExpr) : CtxConvB InBound bud env U v Γ Γ
  | step {pre Γ : List VExpr} {A1 A2 : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      TyEqGen InBound bud env U v u Γ A1 A2 →
      CtxConvB InBound bud env U v (pre ++ A1 :: Γ) (pre ++ A2 :: Γ)
  | trans {Γ1 Γ2 Γ3 : List VExpr} :
      CtxConvB InBound bud env U v Γ1 Γ2 →
      CtxConvB InBound bud env U v Γ2 Γ3 →
      CtxConvB InBound bud env U v Γ1 Γ3

theorem CtxConvB.length_eq {InBound bud env U v Γ1 Γ2}
    (h : CtxConvB InBound bud env U v Γ1 Γ2) : Γ1.length = Γ2.length := by
  induction h with
  | refl _ => rfl
  | step _ _ => simp [List.length_append]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem CtxConvB.append_left {InBound bud env U v Γ1 Γ2} (pre : List VExpr)
    (h : CtxConvB InBound bud env U v Γ1 Γ2) :
    CtxConvB InBound bud env U v (pre ++ Γ1) (pre ++ Γ2) := by
  induction h with
  | refl _ => exact .refl _
  | @step pre0 Γ0 A1 A2 u hBu hA =>
    simpa [List.append_assoc] using CtxConvB.step (pre := pre ++ pre0) (Γ := Γ0) hBu hA
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem CtxConvB.symm {InBound bud env U v Γ1 Γ2}
    (h : CtxConvB InBound bud env U v Γ1 Γ2) :
    CtxConvB InBound bud env U v Γ2 Γ1 := by
  induction h with
  | refl _ => exact .refl _
  | step hBu hA => exact .step hBu (.symm hA)
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem isDefEqB_ctxConvB {InBound bud env U v Γ1 Γ2 e1 e2 T}
    (hcl : env.Closed) (hcc : CtxConvB InBound bud env U v Γ1 Γ2)
    (h : IsDefEqB InBound bud env U v Γ1 e1 e2 T) :
    IsDefEqB InBound bud env U v Γ2 e1 e2 T := by
  induction hcc with
  | refl _ => exact h
  | step hBu hA => exact hA.ctxConv_prefix hcl hBu h
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h)

theorem TyEqGen.ctxConvB {InBound bud env U v l Γ1 Γ2 A1 A2}
    (hcl : env.Closed) (hcc : CtxConvB InBound bud env U v Γ1 Γ2)
    (h : TyEqGen InBound bud env U v l Γ1 A1 A2) :
    TyEqGen InBound bud env U v l Γ2 A1 A2 := by
  induction h with
  | base hb =>
    obtain ⟨l', hwf, heq, hd⟩ := hb
    exact .base ⟨l', hwf, heq, isDefEqB_ctxConvB hcl hcc hd⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-! ## 2. Kripke Syntax Families (`IsTySyn`, `IsTmSyn`, `bvar0TmSyn`, `bvar0TySyn`, `gSortSyn`) -/

section SynFamSec

variable (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

@[expose] def IsTySyn (l : VLevel) (P : List VExpr → VExpr → Prop) : Prop :=
  (∀ Δ A, P Δ A → TyEqGen InBound bud env U v l Δ A A) ∧
  (∀ Δ pre A, P Δ A → P (pre ++ Δ) (A.liftN pre.length 0)) ∧
  (∀ Δ1 Δ2 A, CtxConvB InBound bud env U v Δ1 Δ2 → P Δ1 A → P Δ2 A) ∧
  (∀ Δ A1 A2, P Δ A1 → P Δ A2 → TyEqGen InBound bud env U v l Δ A1 A2) ∧
  (∀ Δ A1 A2, P Δ A1 → TyEqGen InBound bud env U v l Δ A1 A2 → P Δ A2)

@[expose] def IsTmSyn (P_ty : List VExpr → VExpr → Prop)
    (Q : List VExpr → VExpr → Prop) : Prop :=
  (∀ Δ e, Q Δ e → ∃ A, P_ty Δ A ∧ HasTypeB InBound bud env U v Δ e A) ∧
  (∀ Δ pre e, Q Δ e → Q (pre ++ Δ) (e.liftN pre.length 0)) ∧
  (∀ Δ1 Δ2 e, CtxConvB InBound bud env U v Δ1 Δ2 → Q Δ1 e → Q Δ2 e) ∧
  (∀ Δ e1 e2, Q Δ e1 → Q Δ e2 → ∀ A, P_ty Δ A → IsDefEqB InBound bud env U v Δ e1 e2 A) ∧
  (∀ Δ e1 e2, Q Δ e1 → (∃ A, P_ty Δ A ∧ IsDefEqB InBound bud env U v Δ e1 e2 A) → Q Δ e2)

theorem isTySyn_empty (l : VLevel) : IsTySyn InBound bud env U v l (fun _ _ => False) :=
  ⟨fun _ _ h => False.elim h, fun _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h,
   fun _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩

theorem isTySyn_congr_lvl {l1 l2 : VLevel} {P : List VExpr → VExpr → Prop}
    (hl : l1.Equiv l2) (h : IsTySyn InBound bud env U v l1 P) :
    IsTySyn InBound bud env U v l2 P :=
  ⟨fun Δ A hA => (h.1 Δ A hA).congr_lvl hl, h.2.1, h.2.2.1,
   fun Δ A1 A2 h1 h2 => (h.2.2.2.1 Δ A1 A2 h1 h2).congr_lvl hl,
   fun Δ A1 A2 h1 h12 => h.2.2.2.2 Δ A1 A2 h1 (h12.congr_lvl (VLevel.equiv_symm hl))⟩

theorem isTmSyn_empty (P_ty : List VExpr → VExpr → Prop) :
    IsTmSyn InBound bud env U v P_ty (fun _ _ => False) :=
  ⟨fun _ _ h => False.elim h, fun _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h,
   fun _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩

theorem isTmSyn_hasType_all {l : VLevel} {P_ty Q : List VExpr → VExpr → Prop}
    (hBl : InBound (l.eval v))
    (hTy : IsTySyn InBound bud env U v l P_ty)
    (hTm : IsTmSyn InBound bud env U v P_ty Q)
    {Δ e A} (he : Q Δ e) (hA : P_ty Δ A) :
    HasTypeB InBound bud env U v Δ e A := by
  obtain ⟨A0, hA0, he0⟩ := hTm.1 Δ e he
  exact (hTy.2.2.2.1 Δ A0 A hA0 hA).transfer_isDefEqB hBl he0

/-- Context-conversion-invariant generic `bvar 0` term syntactic family. -/
@[expose] def bvar0TmSyn (Δ0 : List VExpr) (P_ty : List VExpr → VExpr → Prop) :
    List VExpr → VExpr → Prop :=
  fun Δ e => ∃ pre A0, P_ty Δ0 A0 ∧ CtxConvB InBound bud env U v (pre ++ A0 :: Δ0) Δ ∧
    IsDefEqB InBound bud env U v Δ e (.bvar pre.length) (A0.liftN (pre.length + 1) 0)

theorem bvar0TmSyn_self {Δ0 : List VExpr} {P_ty : List VExpr → VExpr → Prop} {A0 : VExpr}
    (hA0 : P_ty Δ0 A0) :
    bvar0TmSyn InBound bud env U v Δ0 P_ty (A0 :: Δ0) (.bvar 0) :=
  ⟨[], A0, hA0, .refl _, .bvar .zero⟩

theorem bvar0TmSyn_congr_ctx {Δ1 Δ2 : List VExpr} {P_ty : List VExpr → VExpr → Prop}
    (hPcc : ∀ Γ1 Γ2 A, CtxConvB InBound bud env U v Γ1 Γ2 → P_ty Γ1 A → P_ty Γ2 A)
    (hcc : CtxConvB InBound bud env U v Δ1 Δ2) :
    bvar0TmSyn InBound bud env U v Δ1 P_ty = bvar0TmSyn InBound bud env U v Δ2 P_ty := by
  funext Δ e; apply propext; constructor
  · rintro ⟨pre, A0, hA0, hcc1, he⟩
    have hL : CtxConvB InBound bud env U v (pre ++ A0 :: Δ2) (pre ++ A0 :: Δ1) := by
      simpa [List.append_assoc] using hcc.symm.append_left (pre ++ [A0])
    exact ⟨pre, A0, hPcc _ _ _ hcc hA0, .trans hL hcc1, he⟩
  · rintro ⟨pre, A0, hA0, hcc2, he⟩
    have hL : CtxConvB InBound bud env U v (pre ++ A0 :: Δ1) (pre ++ A0 :: Δ2) := by
      simpa [List.append_assoc] using hcc.append_left (pre ++ [A0])
    exact ⟨pre, A0, hPcc _ _ _ hcc.symm hA0, .trans hL hcc2, he⟩

theorem isTmSyn_bvar0 {l : VLevel} {P_ty : List VExpr → VExpr → Prop} {Δ0 : List VExpr}
    (hcl : env.Closed) (hBl : InBound (l.eval v))
    (hTy : IsTySyn InBound bud env U v l P_ty) :
    IsTmSyn InBound bud env U v P_ty (bvar0TmSyn InBound bud env U v Δ0 P_ty) := by
  have hP_lift : ∀ {pre Δ : List VExpr} {A0 : VExpr}, P_ty Δ0 A0 →
      CtxConvB InBound bud env U v (pre ++ A0 :: Δ0) Δ →
      P_ty Δ (A0.liftN (pre.length + 1) 0) := fun {pre Δ A0} hA0 hcc => by
    have h1 := hTy.2.1 Δ0 (pre ++ [A0]) A0 hA0
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at h1
    exact hTy.2.2.1 _ _ _ hcc h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro Δ e ⟨pre, A0, hA0, hcc, he⟩
    exact ⟨A0.liftN (pre.length + 1) 0, hP_lift hA0 hcc, IsDefEqB.refl_l he⟩
  · rintro Δ pre' e ⟨pre, A0, hA0, hcc, he⟩
    refine ⟨pre' ++ pre, A0, hA0, by simpa [List.append_assoc] using hcc.append_left pre', ?_⟩
    have hw := IsDefEqB.weakenN (Δ := pre') hcl he
    have hbv : (VExpr.bvar pre.length).liftN pre'.length 0 = .bvar (pre' ++ pre).length := by
      simp [VExpr.liftN, Nat.add_comm]
    have hA : (A0.liftN (pre.length + 1) 0).liftN pre'.length 0 =
        A0.liftN ((pre' ++ pre).length + 1) 0 := by
      rw [VExpr.liftN_liftN_same]; simp only [List.length_append]; congr 1; omega
    rwa [hbv, hA] at hw
  · rintro Δ1 Δ2 e hcc12 ⟨pre, A0, hA0, hcc1, he⟩
    exact ⟨pre, A0, hA0, .trans hcc1 hcc12, isDefEqB_ctxConvB hcl hcc12 he⟩
  · rintro Δ e1 e2 ⟨pre1, A1, hA1, hcc1, he1⟩ ⟨pre2, A2, hA2, hcc2, he2⟩ A hPA
    have hlen : pre1.length = pre2.length := by
      have h1 := hcc1.length_eq; have h2 := hcc2.length_eq
      simp only [List.length_append, List.length_cons] at h1 h2; omega
    have hEq1 := hTy.2.2.2.1 _ _ _ (hP_lift hA1 hcc1) hPA
    have hEq2 := hTy.2.2.2.1 _ _ _ (hP_lift hA2 hcc2) hPA
    have he1' := hEq1.transfer_isDefEqB hBl he1
    have he2' := hEq2.transfer_isDefEqB hBl he2
    rw [← hlen] at he2'
    exact .trans he1' (.symm he2')
  · rintro Δ e1 e2 ⟨pre, A0, hA0, hcc, he1⟩ ⟨A, hPA, h12⟩
    have hEq := hTy.2.2.2.1 _ _ _ hPA (hP_lift hA0 hcc)
    have h12' := hEq.transfer_isDefEqB hBl h12
    exact ⟨pre, A0, hA0, hcc, .trans (.symm h12') he1⟩

/-- Generic `bvar 0` type syntactic family for a binder `X : Sort l` (works EVEN at `Sort 8`!). -/
@[expose] def bvar0TySyn (l : VLevel) (Δ0 : List VExpr) : List VExpr → VExpr → Prop :=
  fun Δ e => ∃ pre l0, l0.WF U ∧ l.Equiv l0 ∧
    CtxConvB InBound bud env U v (pre ++ (.sort l0) :: Δ0) Δ ∧
    TyEqGen InBound bud env U v l Δ e (.bvar pre.length)

theorem bvar0TySyn_self {l l0 : VLevel} {Δ0 : List VExpr} (hwf0 : l0.WF U) (heq : l.Equiv l0) :
    bvar0TySyn InBound bud env U v l Δ0 (.sort l0 :: Δ0) (.bvar 0) :=
  ⟨[], l0, hwf0, heq, .refl _, .base ⟨l0, hwf0, heq, .bvar .zero⟩⟩

theorem isTySyn_bvar0Ty {l : VLevel} {Δ0 : List VExpr} (hcl : env.Closed) :
    IsTySyn InBound bud env U v l (bvar0TySyn InBound bud env U v l Δ0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro Δ A ⟨_, _, _, _, _, he⟩; exact he.refl_l
  · rintro Δ pre' A ⟨pre, l0, hwf0, heq, hcc, he⟩
    refine ⟨pre' ++ pre, l0, hwf0, heq,
      by simpa [List.append_assoc] using hcc.append_left pre', ?_⟩
    have hw := he.weakenN (pre := pre') hcl
    have hbv : (VExpr.bvar pre.length).liftN pre'.length 0 = .bvar (pre' ++ pre).length := by
      simp [VExpr.liftN, Nat.add_comm]
    rwa [hbv] at hw
  · rintro Δ1 Δ2 A hcc12 ⟨pre, l0, hwf0, heq, hcc1, he⟩
    exact ⟨pre, l0, hwf0, heq, .trans hcc1 hcc12, he.ctxConvB hcl hcc12⟩
  · rintro Δ A1 A2 ⟨pre1, _, _, _, hcc1, he1⟩ ⟨pre2, _, _, _, hcc2, he2⟩
    have hlen : pre1.length = pre2.length := by
      have h1 := hcc1.length_eq; have h2 := hcc2.length_eq
      simp only [List.length_append, List.length_cons] at h1 h2; omega
    rw [← hlen] at he2
    exact .trans he1 (.symm he2)
  · rintro Δ A1 A2 ⟨pre, l0, hwf0, heq, hcc, he1⟩ h12
    exact ⟨pre, l0, hwf0, heq, hcc, .trans (.symm h12) he1⟩

/-- Raw generic variable syntactic family for ill-formed context entries. -/
@[expose] def rawBVar0Syn (Δ0 : List VExpr) (A0 : VExpr) : List VExpr → VExpr → Prop :=
  fun Δ e => ∃ pre, CtxConvB InBound bud env U v (pre ++ A0 :: Δ0) Δ ∧ e = .bvar pre.length

/-- Pointwise application syntactic family. -/
@[expose] def appTmSyn (Qf Qa P_ret : List VExpr → VExpr → Prop) : List VExpr → VExpr → Prop :=
  fun Δ e => ∃ ef ea R, Qf Δ ef ∧ Qa Δ ea ∧ P_ret Δ R ∧
    IsDefEqB InBound bud env U v Δ e (.app ef ea) R

/-- Syntactic family of `Sort l` (works EVEN at `Sort 8` without `InBound 9`!). -/
@[expose] def gSortSyn (l : VLevel) : List VExpr → VExpr → Prop :=
  fun Δ S => (∃ l', l'.WF U ∧ l.Equiv l' ∧ S = .sort l') ∨
    (∃ l', l'.WF U ∧ l.Equiv l' ∧ TyEqGen InBound bud env U v (.succ l) Δ S (.sort l'))

theorem gSortSyn_self {l : VLevel} (hwf : l.WF U) (Δ : List VExpr) :
    gSortSyn InBound bud env U v l Δ (.sort l) :=
  Or.inl ⟨l, hwf, VLevel.equiv_refl _, rfl⟩

theorem gSortSyn_congr_lvl {l1 l2 : VLevel} (hl : l1.Equiv l2) :
    gSortSyn InBound bud env U v l1 = gSortSyn InBound bud env U v l2 := by
  funext Δ S; apply propext
  have hsucc : (VLevel.succ l1).Equiv (.succ l2) := fun ρ => by simp [VLevel.eval, hl ρ]
  constructor
  · rintro (⟨l', hw', heq', rfl⟩ | ⟨l', hw', heq', hty⟩)
    · exact Or.inl ⟨l', hw', VLevel.equiv_trans (VLevel.equiv_symm hl) heq', rfl⟩
    · exact Or.inr ⟨l', hw', VLevel.equiv_trans (VLevel.equiv_symm hl) heq', hty.congr_lvl hsucc⟩
  · rintro (⟨l', hw', heq', rfl⟩ | ⟨l', hw', heq', hty⟩)
    · exact Or.inl ⟨l', hw', VLevel.equiv_trans hl heq', rfl⟩
    · exact Or.inr ⟨l', hw', VLevel.equiv_trans hl heq', hty.congr_lvl (VLevel.equiv_symm hsucc)⟩

theorem gSortSyn_to_tyEqGen {l : VLevel} {Δ0 : List VExpr} {S0 : VExpr}
    (hwf : l.WF U) (hBs : InBound (l.eval v + 1))
    (h : gSortSyn InBound bud env U v l Δ0 S0) :
    TyEqGen InBound bud env U v (.succ l) Δ0 S0 (.sort l) := by
  rcases h with ⟨l', hw', heq', rfl⟩ | ⟨l', hw', heq', hty⟩
  · have hBs' : InBound ((VLevel.succ l').eval v) := by
      change InBound (l'.eval v + 1); rw [← heq' v]; exact hBs
    exact .base ⟨.succ l', hw', (fun ρ => by simp [VLevel.eval, heq' ρ]),
      .sortDF hw' hwf (VLevel.equiv_symm heq') hBs'⟩
  · have hBs' : InBound ((VLevel.succ l').eval v) := by
      change InBound (l'.eval v + 1); rw [← heq' v]; exact hBs
    exact .trans hty (.base ⟨.succ l', hw', (fun ρ => by simp [VLevel.eval, heq' ρ]),
      .sortDF hw' hwf (VLevel.equiv_symm heq') hBs'⟩)

theorem isTySyn_gSortSyn {l : VLevel} (hcl : env.Closed) (hwf : l.WF U)
    (hBs : InBound (l.eval v + 1)) :
    IsTySyn InBound bud env U v (.succ l) (gSortSyn InBound bud env U v l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Δ A hA; exact (gSortSyn_to_tyEqGen InBound bud env U v hwf hBs hA).refl_l
  · intro Δ pre A hA
    have h1 := (gSortSyn_to_tyEqGen InBound bud env U v hwf hBs hA).weakenN (pre := pre) hcl
    exact Or.inr ⟨l, hwf, VLevel.equiv_refl _, by simpa [VExpr.liftN] using h1⟩
  · intro Δ1 Δ2 A hcc hA
    exact Or.inr ⟨l, hwf, VLevel.equiv_refl _,
      (gSortSyn_to_tyEqGen InBound bud env U v hwf hBs hA).ctxConvB hcl hcc⟩
  · intro Δ A1 A2 h1 h2
    exact .trans (gSortSyn_to_tyEqGen InBound bud env U v hwf hBs h1)
      (.symm (gSortSyn_to_tyEqGen InBound bud env U v hwf hBs h2))
  · intro Δ A1 A2 h1 h12
    exact Or.inr ⟨l, hwf, VLevel.equiv_refl _,
      .trans (.symm h12) (gSortSyn_to_tyEqGen InBound bud env U v hwf hBs h1)⟩

theorem isTySyn_of_isTmSyn_gSortSyn {l : VLevel} {Q : List VExpr → VExpr → Prop}
    (hwf : l.WF U) (hTm : IsTmSyn InBound bud env U v (gSortSyn InBound bud env U v l) Q) :
    IsTySyn InBound bud env U v l Q := by
  refine ⟨?_, hTm.2.1, hTm.2.2.1, ?_, ?_⟩
  · intro Δ A hA
    exact .base ⟨l, hwf, VLevel.equiv_refl _,
      hTm.2.2.2.1 Δ A A hA hA (.sort l) (gSortSyn_self InBound bud env U v hwf Δ)⟩
  · intro Δ A1 A2 h1 h2
    exact .base ⟨l, hwf, VLevel.equiv_refl _,
      hTm.2.2.2.1 Δ A1 A2 h1 h2 (.sort l) (gSortSyn_self InBound bud env U v hwf Δ)⟩
  · intro Δ A1 A2 h1 h12
    have hboth : ∀ {X Y}, TyEqGen InBound bud env U v l Δ X Y →
        (Q Δ X → Q Δ Y) ∧ (Q Δ Y → Q Δ X) := by
      intro X Y hxy; induction hxy with
      | @base X1 X2 hb =>
        obtain ⟨l', hw', heq', hd⟩ := hb
        exact ⟨fun hx => hTm.2.2.2.2 Δ X1 X2 hx ⟨.sort l', Or.inl ⟨l', hw', heq', rfl⟩, hd⟩,
               fun hy => hTm.2.2.2.2 Δ X2 X1 hy ⟨.sort l', Or.inl ⟨l', hw', heq', rfl⟩, .symm hd⟩⟩
      | symm _ ih => exact ⟨ih.2, ih.1⟩
      | trans _ _ ih1 ih2 => exact ⟨fun h => ih2.1 (ih1.1 h), fun h => ih1.2 (ih2.2 h)⟩
    exact (hboth h12).1 h1

theorem isTmSyn_gSortSyn_of_isTySyn {l : VLevel} {Q : List VExpr → VExpr → Prop}
    (hwf : l.WF U) (hBs : InBound (l.eval v + 1))
    (hTy : IsTySyn InBound bud env U v l Q) :
    IsTmSyn InBound bud env U v (gSortSyn InBound bud env U v l) Q := by
  refine ⟨?_, hTy.2.1, hTy.2.2.1, ?_, ?_⟩
  · intro Δ A hA
    obtain ⟨l', hw', heq', hd⟩ := (hTy.1 Δ A hA).hasType_l
    exact ⟨.sort l', Or.inl ⟨l', hw', heq', rfl⟩, hd⟩
  · intro Δ A1 A2 h1 h2 S hS
    have hEq := hTy.2.2.2.1 Δ A1 A2 h1 h2
    have h12 : IsDefEqB InBound bud env U v Δ A1 A2 (.sort l) := hEq.to_isDefEqB hwf hBs
    have hSl : TyEqGen InBound bud env U v (.succ l) Δ (.sort l) S :=
      .symm (gSortSyn_to_tyEqGen InBound bud env U v hwf hBs hS)
    exact hSl.transfer_isDefEqB (by change InBound (l.eval v + 1); exact hBs) h12
  · rintro Δ A1 A2 h1 ⟨S, hS, h12⟩
    have hSl : TyEqGen InBound bud env U v (.succ l) Δ S (.sort l) :=
      gSortSyn_to_tyEqGen InBound bud env U v hwf hBs hS
    have h12' : IsDefEqB InBound bud env U v Δ A1 A2 (.sort l) :=
      hSl.transfer_isDefEqB (by change InBound (l.eval v + 1); exact hBs) h12
    exact hTy.2.2.2.2 Δ A1 A2 h1 (.base ⟨l, hwf, VLevel.equiv_refl _, h12'⟩)

end SynFamSec

/-! ## 3. Glued Type Encoding (`gType`, `gPropPool`, `gNeut`, `gSort`, `IsGType`, `gPi`, `gLam`) -/

section GlueModelSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Decode a `VLevel` predicate from `encLvlSet`. -/
@[expose] def decLvlSet (s : H.Val) (l : VLevel) : Prop :=
  H.mem (dWOfNat H (natOfVLevel l)) s

theorem decLvlSet_encLvlSet (Q : VLevel → Prop) (l : VLevel) :
    decLvlSet H (encLvlSet H Q) l ↔ Q l :=
  mem_encLvlSet_iff H

theorem encLvlSet_inj {Q1 Q2 : VLevel → Prop}
    (h : encLvlSet H Q1 = encLvlSet H Q2) : ∀ l, Q1 l ↔ Q2 l := fun l => by
  rw [← mem_encLvlSet_iff H (Q := Q1), h, mem_encLvlSet_iff H]

/-- Binary union and Cartesian product inside `SemHierarchy`. -/
@[expose] noncomputable def gUnion (A B : H.Val) : H.Val :=
  H.sUnion (H.insert A (H.singleton B))

theorem mem_gUnion_iff {z A B : H.Val} : H.mem z (gUnion H A B) ↔ H.mem z A ∨ H.mem z B := by
  unfold gUnion; rw [H.mem_sUnion]; constructor
  · rintro ⟨y, hy, hzy⟩
    rcases H.mem_insert.mp hy with rfl | hy2
    · exact Or.inl hzy
    · rw [H.mem_singleton] at hy2; subst hy2; exact Or.inr hzy
  · rintro (hA | hB)
    · exact ⟨A, H.mem_insert.mpr (Or.inl rfl), hA⟩
    · exact ⟨B, H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl)), hB⟩

theorem gUnion_mem_U {k : Nat} {hk : 1 ≤ k} {hb : InBound k} {A B : H.Val}
    (hA : H.mem A (H.U k hk hb)) (hB : H.mem B (H.U k hk hb)) :
    H.mem (gUnion H A B) (H.U k hk hb) := by
  have hG := H.groth_U k hk hb
  exact hG.2.2.2.1 _ (hG.2.2.1 _ _ hA (hG.singleton_mem hB))

@[expose] noncomputable def gProd (A B : H.Val) : H.Val :=
  H.sUnion (H.image (fun a => H.image (fun b => H.pair a b) B) A)

theorem mem_gProd_iff {z A B : H.Val} :
    H.mem z (gProd H A B) ↔ ∃ a b, H.mem a A ∧ H.mem b B ∧ z = H.pair a b := by
  unfold gProd; rw [H.mem_sUnion]; constructor
  · rintro ⟨y, hy, hzy⟩
    obtain ⟨a, ha, rfl⟩ := H.mem_image.mp hy
    obtain ⟨b, hb, rfl⟩ := H.mem_image.mp hzy
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨H.image (fun b => H.pair a b) B, H.mem_image.mpr ⟨a, ha, rfl⟩,
      H.mem_image.mpr ⟨b, hb, rfl⟩⟩

theorem gProd_mem_U {k : Nat} {hk : 1 ≤ k} {hb : InBound k} {A B : H.Val}
    (hA : H.mem A (H.U k hk hb)) (hB : H.mem B (H.U k hk hb)) :
    H.mem (gProd H A B) (H.U k hk hb) := by
  have hG := H.groth_U k hk hb
  exact hG.2.2.2.1 _ (hG.2.2.2.2.2.2 _ _ hA fun a ha =>
    hG.2.2.2.2.2.2 _ _ hB fun b hb' =>
      hG.pair_mem (hG.1 _ _ ha hA) (hG.1 _ _ hb' hB))

@[expose] def gData (payload : H.Val) : H.Val :=
  H.pair H.empty (H.pair (H.natVal 1) payload)

theorem gData_ne_empty (p : H.Val) : gData H p ≠ H.empty := H.pair_ne_empty _ _

theorem gData_inj {p1 p2 : H.Val} (h : gData H p1 = gData H p2) : p1 = p2 :=
  (H.pair_inj (H.pair_inj h).2).2

/-- 8-field tag-0 glued type encoding `(isP, tag, lvl, syn, car, rel, reflFn, pt)`. -/
@[expose] def gType (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) : H.Val :=
  H.pair H.empty
    (H.pair (H.natVal 0)
      (H.pair (H.pair (if isP then H.natVal 1 else H.natVal 0) (H.pair tag lvl))
        (H.pair (H.pair syn car) (H.pair rel (H.pair reflFn pt)))))

theorem gType_ne_empty (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gType H isP tag lvl syn car rel reflFn pt ≠ H.empty := H.pair_ne_empty _ _

theorem gData_ne_gType (p : H.Val) (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gData H p ≠ gType H isP tag lvl syn car rel reflFn pt := fun h =>
  absurd (H.natVal_inj (H.pair_inj (H.pair_inj h).2).1) (by decide)

@[expose] noncomputable def gBody (T : H.Val) : H.Val := H.snd (H.snd T)
@[expose] noncomputable def gIsProp (T : H.Val) : Prop := H.fst (H.fst (gBody H T)) = H.natVal 1
@[expose] noncomputable def gTag (T : H.Val) : H.Val := H.fst (H.snd (H.fst (gBody H T)))
@[expose] noncomputable def gLvl (T : H.Val) : H.Val := H.snd (H.snd (H.fst (gBody H T)))
@[expose] noncomputable def gSyn (T : H.Val) : H.Val := H.fst (H.fst (H.snd (gBody H T)))
@[expose] noncomputable def gCar (T : H.Val) : H.Val := H.snd (H.fst (H.snd (gBody H T)))
@[expose] noncomputable def gRelMap (T : H.Val) : H.Val := H.fst (H.snd (H.snd (gBody H T)))
@[expose] noncomputable def gReflMap (T : H.Val) : H.Val :=
  H.fst (H.snd (H.snd (H.snd (gBody H T))))
@[expose] noncomputable def gPt (T : H.Val) : H.Val :=
  H.snd (H.snd (H.snd (H.snd (gBody H T))))

theorem gBody_gType (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gBody H (gType H isP tag lvl syn car rel reflFn pt) =
      H.pair (H.pair (if isP then H.natVal 1 else H.natVal 0) (H.pair tag lvl))
        (H.pair (H.pair syn car) (H.pair rel (H.pair reflFn pt))) := by
  unfold gBody gType; rw [H.snd_pair, H.snd_pair]

theorem gIsProp_gType (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gIsProp H (gType H isP tag lvl syn car rel reflFn pt) ↔ isP = true := by
  unfold gIsProp; rw [gBody_gType, H.fst_pair, H.fst_pair]
  cases isP with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
    intro h; exact absurd (H.natVal_inj h) (by decide)

theorem gTag_gType (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gTag H (gType H isP tag lvl syn car rel reflFn pt) = tag := by
  unfold gTag; rw [gBody_gType, H.fst_pair, H.snd_pair, H.fst_pair]

theorem gLvl_gType (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gLvl H (gType H isP tag lvl syn car rel reflFn pt) = lvl := by
  unfold gLvl; rw [gBody_gType, H.fst_pair, H.snd_pair, H.snd_pair]

theorem gSyn_gType (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gSyn H (gType H isP tag lvl syn car rel reflFn pt) = syn := by
  unfold gSyn; rw [gBody_gType, H.snd_pair, H.fst_pair, H.fst_pair]

theorem gCar_gType (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gCar H (gType H isP tag lvl syn car rel reflFn pt) = car := by
  unfold gCar; rw [gBody_gType, H.snd_pair, H.fst_pair, H.snd_pair]

theorem gRelMap_gType (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gRelMap H (gType H isP tag lvl syn car rel reflFn pt) = rel := by
  unfold gRelMap; rw [gBody_gType, H.snd_pair, H.snd_pair, H.fst_pair]

theorem gReflMap_gType (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gReflMap H (gType H isP tag lvl syn car rel reflFn pt) = reflFn := by
  unfold gReflMap; rw [gBody_gType, H.snd_pair, H.snd_pair, H.snd_pair, H.fst_pair]

theorem gPt_gType (isP : Bool) (tag lvl syn car rel reflFn pt : H.Val) :
    gPt H (gType H isP tag lvl syn car rel reflFn pt) = pt := by
  unfold gPt; rw [gBody_gType, H.snd_pair, H.snd_pair, H.snd_pair, H.snd_pair]

theorem gType_mem_U {k : Nat} {hk : 1 ≤ k} {hb : InBound k}
    {isP : Bool} {tag lvl syn car rel reflFn pt : H.Val}
    (htag : H.mem tag (H.U k hk hb)) (hlvl : H.mem lvl (H.U k hk hb))
    (hsyn : H.mem syn (H.U k hk hb)) (hcar : H.mem car (H.U k hk hb))
    (hrel : H.mem rel (H.U k hk hb)) (hrefl : H.mem reflFn (H.U k hk hb))
    (hpt : H.mem pt (H.U k hk hb)) :
    H.mem (gType H isP tag lvl syn car rel reflFn pt) (H.U k hk hb) := by
  have hG := H.groth_U k hk hb
  have hbP : H.mem (if isP then H.natVal 1 else H.natVal 0) (H.U k hk hb) := by
    cases isP <;> simp [hG.natVal_mem]
  exact hG.pair_mem hG.2.1
    (hG.pair_mem (hG.natVal_mem 0)
      (hG.pair_mem (hG.pair_mem hbP (hG.pair_mem htag hlvl))
        (hG.pair_mem (hG.pair_mem hsyn hcar)
          (hG.pair_mem hrel (hG.pair_mem hrefl hpt)))))

/-- Ambient `Prop`-level tag pool in `H.U 1` (hosts `gPi`, `gNeut`, and `Prop` inductives). -/
@[expose] noncomputable def gTagPool0 : H.Val :=
  let P := H.powerset (encBaseW H)
  gUnion H (H.image (H.pair (H.natVal 2)) P)
    (gUnion H (H.image (fun p => H.pair (H.natVal 1) p) (gProd H P P))
      (H.image (H.pair (H.natVal 3)) P))

theorem gTagPool0_mem_U1 : H.mem (gTagPool0 H) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have hPP := gProd_mem_U H hP hP
  refine gUnion_mem_U H ?_ (gUnion_mem_U H ?_ ?_)
  · exact hG1.2.2.2.2.2.2 _ _ hP fun s hs => hG1.pair_mem (hG1.natVal_mem 2) (hG1.1 _ _ hs hP)
  · exact hG1.2.2.2.2.2.2 _ _ hPP fun p hp => hG1.pair_mem (hG1.natVal_mem 1) (hG1.1 _ _ hp hPP)
  · exact hG1.2.2.2.2.2.2 _ _ hP fun s hs => hG1.pair_mem (hG1.natVal_mem 3) (hG1.1 _ _ hs hP)

/-- Ambient `Prop`-level glued-type pool in `H.U 1` (ensuring `gSortCar 0 ∈ H.U 1`!). -/
@[expose] noncomputable def gPropPool (l : VLevel) : H.Val :=
  let P := H.powerset (encBaseW H)
  H.image (fun t =>
    gType H true (H.fst t) (encLvlSet H fun l' => l.Equiv l')
      (H.fst (H.snd t)) (H.singleton H.empty)
      (H.rawLam (H.singleton H.empty) fun _ => H.snd (H.snd t))
      (H.rawLam P fun _ => H.empty) H.empty)
    (gProd H (gTagPool0 H) (gProd H P P))

theorem gPropPool_mem_U1 (l : VLevel) :
    H.mem (gPropPool H l) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have hDom := gProd_mem_U H (gTagPool0_mem_U1 H) (gProd_mem_U H hP hP)
  refine hG1.2.2.2.2.2.2 _ _ hDom fun t ht => ?_
  obtain ⟨tag, sq, htag, hsq, rfl⟩ := (mem_gProd_iff H).mp ht
  obtain ⟨syn, q, hsyn, hq, rfl⟩ := (mem_gProd_iff H).mp hsq
  rw [H.fst_pair, H.snd_pair, H.fst_pair, H.snd_pair]
  have htag1 := hG1.1 _ _ htag (gTagPool0_mem_U1 H)
  have hsyn1 := hG1.1 _ _ hsyn hP
  have hq1 := hG1.1 _ _ hq hP
  have hsing := hG1.singleton_mem hG1.2.1
  have hrel1 := hG1.rawLam_mem hsing (fun _ _ => hq1)
  have hrefl1 := hG1.rawLam_mem hP (fun _ _ => hG1.2.1)
  exact gType_mem_U H htag1 (encLvlSet_mem_U1 H _) hsyn1 hsing hrel1 hrefl1 hG1.2.1

@[expose] noncomputable def gFallbackCar : H.Val :=
  H.image (gData H) (H.powerset (encBaseW H))

theorem gFallbackCar_mem_U1 : H.mem (gFallbackCar H) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  exact hG1.2.2.2.2.2.2 _ _ hP fun φ hφ =>
    hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 1) (hG1.1 _ _ hφ hP))

theorem mem_gFallbackCar_iff {x : H.Val} :
    H.mem x (gFallbackCar H) ↔ ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ x = gData H φ := by
  unfold gFallbackCar; rw [H.mem_image]
  constructor <;> rintro ⟨φ, hφ, rfl⟩ <;> exact ⟨φ, hφ, rfl⟩

theorem encKSet_mem_powerset (P : List VExpr → VExpr → Prop) :
    H.mem (encKSet H P) (H.powerset (encBaseW H)) :=
  H.mem_powerset.mpr fun _ hw => (H.mem_sep.mp hw).1

@[expose] def gDefault : H.Val := gData H H.empty

theorem gDefault_mem_fallback : H.mem (gDefault H) (gFallbackCar H) :=
  (mem_gFallbackCar_iff H).mpr
    ⟨H.empty, H.mem_powerset.mpr fun _ h => False.elim (H.not_mem_empty _ h), rfl⟩

/-- Well-formed Kripke glued type `IsGTypeAt l T` at level `l`. -/
@[expose] def IsGTypeAt (l : VLevel) (T : H.Val) : Prop :=
  l.WF U ∧
  ∃ (isP : Bool) (tag syn car rel reflFn pt : H.Val),
    T = gType H isP tag (encLvlSet H fun l' => l.Equiv l') syn car rel reflFn pt ∧
    H.mem tag (H.U 1 (Nat.le_refl 1) H.inBound_one) ∧
    H.mem syn (H.powerset (encBaseW H)) ∧
    IsTySyn InBound bud env U v l (decKSet H syn) ∧
    H.mem pt car ∧
    (isP = true → l.eval v = 0 ∧ H.mem tag (gTagPool0 H) ∧ car = H.singleton H.empty ∧
      rel = H.rawLam (H.singleton H.empty) (fun _ => H.rawApp rel H.empty) ∧
      reflFn = H.rawLam (H.powerset (encBaseW H)) (fun _ => H.empty) ∧
      pt = H.empty) ∧
    (isP = false → l.eval v ≠ 0 ∧ ¬ H.mem H.empty car) ∧
    (∀ x, H.mem x car → H.mem (H.rawApp rel x) (H.powerset (encBaseW H)) ∧
      IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H (H.rawApp rel x))) ∧
    (∀ φ, H.mem φ (H.powerset (encBaseW H)) →
      H.mem (H.rawApp reflFn φ) car ∧
      (IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ) →
        ∀ Δ e, decKSet H φ Δ e → decKSet H (H.rawApp rel (H.rawApp reflFn φ)) Δ e))

theorem IsGTypeAt.congr_lvl {l1 l2 : VLevel} {T : H.Val}
    (hw2 : l2.WF U) (hl : l1.Equiv l2)
    (h : IsGTypeAt H bud env U v l1 T) : IsGTypeAt H bud env U v l2 T := by
  obtain ⟨_, isP, tag, syn, car, rel, reflFn, pt, rfl, htag, hsyn, hTy, hpt, hP, hNP, hrel,
    hrefl⟩ := h
  have hlvl : encLvlSet H (fun l' => l1.Equiv l') = encLvlSet H (fun l' => l2.Equiv l') :=
    encLvlSet_ext H fun l' =>
      ⟨fun h1 => VLevel.equiv_trans (VLevel.equiv_symm hl) h1,
       fun h2 => VLevel.equiv_trans hl h2⟩
  refine ⟨hw2, isP, tag, syn, car, rel, reflFn, pt, by rw [hlvl], htag, hsyn,
    isTySyn_congr_lvl InBound bud env U v hl hTy, hpt, ?_, ?_, hrel, hrefl⟩
  · intro hp; have := hP hp; rw [← hl v]; exact this
  · intro hf; have := hNP hf; rw [← hl v]; exact this

theorem IsGTypeAt.mem_gPropPool {l : VLevel} {T : H.Val}
    (hz : l.eval v = 0) (h : IsGTypeAt H bud env U v l T) :
    H.mem T (gPropPool H l) := by
  obtain ⟨_, isP, tag, syn, car, rel, reflFn, pt, rfl, _, hsyn, _, _, hP, hNP, hrel, _⟩ := h
  cases isP with
  | false => exact False.elim ((hNP rfl).1 hz)
  | true =>
    obtain ⟨_, htag0, rfl, hrelEq, hreflEq, rfl⟩ := hP rfl
    have hqP : H.mem (H.rawApp rel H.empty) (H.powerset (encBaseW H)) :=
      (hrel H.empty (H.mem_singleton.mpr rfl)).1
    unfold gPropPool; rw [H.mem_image]
    refine ⟨H.pair tag (H.pair syn (H.rawApp rel H.empty)), ?_, ?_⟩
    · exact (mem_gProd_iff H).mpr ⟨tag, H.pair syn (H.rawApp rel H.empty), htag0,
        (mem_gProd_iff H).mpr ⟨syn, H.rawApp rel H.empty, hsyn, hqP, rfl⟩, rfl⟩
    · rw [H.fst_pair, H.snd_pair, H.fst_pair, H.snd_pair, ← hrelEq, ← hreflEq]

theorem IsGTypeAt.ne_empty {l : VLevel} {T : H.Val} (h : IsGTypeAt H bud env U v l T) :
    T ≠ H.empty := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := h; exact gType_ne_empty H _ _ _ _ _ _ _ _

theorem IsGTypeAt.isProp_iff {l : VLevel} {T : H.Val} (h : IsGTypeAt H bud env U v l T) :
    gIsProp H T ↔ l.eval v = 0 := by
  obtain ⟨_, isP, _, _, _, _, _, _, rfl, _, _, _, _, hP, hNP, _, _⟩ := h
  rw [gIsProp_gType]
  cases isP with
  | true => simp [(hP rfl).1]
  | false => simp [(hNP rfl).1]

/-- Neutral glued type `gNeut l syn` (lives in `H.U 1` for EVERY `l`!). -/
@[expose] noncomputable def gNeut (l : VLevel) (syn : H.Val) : H.Val :=
  let tag := H.pair (H.natVal 2) syn
  let lvl := encLvlSet H fun l' => l.Equiv l'
  if l.eval v = 0 then
    gType H true tag lvl syn (H.singleton H.empty)
      (H.rawLam (H.singleton H.empty) fun _ =>
        encKSet H fun Δ e => ∃ P, decKSet H syn Δ P ∧ HasTypeB InBound bud env U v Δ e P)
      (H.rawLam (H.powerset (encBaseW H)) fun _ => H.empty)
      H.empty
  else
    let pt0 := gData H (encKSet H fun _ _ => False)
    let car := H.sep (fun x => ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧
      IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ) ∧ x = gData H φ)
      (gFallbackCar H)
    gType H false tag lvl syn car
      (H.rawLam car fun x =>
        @dite _ (∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ x = gData H φ)
          (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => H.empty))
      (H.rawLam (H.powerset (encBaseW H)) fun φ =>
        @ite _ (IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ))
          (Classical.propDecidable _) (gData H φ) pt0)
      pt0

theorem gSyn_gNeut (l : VLevel) (syn : H.Val) :
    gSyn H (gNeut H bud env U v l syn) = syn := by
  unfold gNeut; dsimp only; split <;> exact gSyn_gType H _ _ _ _ _ _ _ _

theorem isGTypeAt_gNeut {l : VLevel} {syn : H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hwf : l.WF U) (hBl : InBound (l.eval v))
    (hsyn : H.mem syn (H.powerset (encBaseW H)))
    (hTy : IsTySyn InBound bud env U v l (decKSet H syn)) :
    IsGTypeAt H bud env U v l (gNeut H bud env U v l syn) ∧
    H.mem (gNeut H bud env U v l syn) (H.U 1 (Nat.le_refl 1) H.inBound_one) ∧
    H.mem (gCar H (gNeut H bud env U v l syn)) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP1 := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have hsynU1 : H.mem syn (H.U 1 (Nat.le_refl 1) H.inBound_one) := hG1.1 _ _ hsyn hP1
  have htagU1 : H.mem (H.pair (H.natVal 2) syn) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem (hG1.natVal_mem 2) hsynU1
  have hlvlU1 := encLvlSet_mem_U1 H (fun l' => l.Equiv l')
  unfold gNeut; dsimp only
  by_cases hz : l.eval v = 0
  · rw [ite_eq_left hz]
    have hl0 : l.Equiv .zero := (vLevel_eval_eq_zero_iff_equiv_zero hvPos hwf).mp hz
    let Q := fun Δ e => ∃ P, decKSet H syn Δ P ∧ HasTypeB InBound bud env U v Δ e P
    have hQ : IsTmSyn InBound bud env U v (decKSet H syn) Q := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro Δ e ⟨P, hP, he⟩; exact ⟨P, hP, he⟩
      · rintro Δ pre e ⟨P, hP, he⟩
        exact ⟨P.liftN pre.length 0, hTy.2.1 Δ pre P hP, IsDefEqB.weakenN hcl he⟩
      · rintro Δ1 Δ2 e hcc ⟨P, hP, he⟩
        exact ⟨P, hTy.2.2.1 _ _ _ hcc hP, isDefEqB_ctxConvB hcl hcc he⟩
      · rintro Δ e1 e2 ⟨P1, hP1, he1⟩ ⟨P2, hP2, he2⟩ A hA
        have h1 := (hTy.2.2.2.1 _ _ _ hP1 hA).transfer_isDefEqB hBl he1
        have h2 := (hTy.2.2.2.1 _ _ _ hP2 hA).transfer_isDefEqB hBl he2
        obtain ⟨l', hwf', heq', hAT⟩ := (hTy.1 _ _ hA).hasType_l
        have hl'0 : l'.Equiv .zero := VLevel.equiv_trans (VLevel.equiv_symm heq') hl0
        have hBs' : InBound ((VLevel.succ l').eval v) := by
          change InBound (l'.eval v + 1); rw [hl'0 v]; exact H.inBound_one
        have hA0 : HasTypeB InBound bud env U v Δ A (.sort .zero) :=
          .defeq hBs' (.sortDF hwf' trivial hl'0 hBs') hAT
        exact .proofIrrel hA0 h1 h2
      · rintro Δ e1 e2 _ ⟨A, hA, h12⟩
        exact ⟨A, hA, IsDefEqB.refl_r h12⟩
    have htag0 : H.mem (H.pair (H.natVal 2) syn) (gTagPool0 H) :=
      (mem_gUnion_iff H).mpr (Or.inl (H.mem_image.mpr ⟨syn, hsyn, rfl⟩))
    have hsing1 := hG1.singleton_mem hG1.2.1
    have hrel1 := hG1.rawLam_mem hsing1 (fun _ _ => encKSet_mem_U1 H Q)
    have hrefl1 := hG1.rawLam_mem hP1 (fun _ _ => hG1.2.1)
    refine ⟨⟨hwf, true, H.pair (H.natVal 2) syn, syn, H.singleton H.empty,
      H.rawLam (H.singleton H.empty) (fun _ => encKSet H Q),
      H.rawLam (H.powerset (encBaseW H)) (fun _ => H.empty), H.empty,
      rfl, htagU1, hsyn, hTy, H.mem_singleton.mpr rfl, ?_, ?_, ?_, ?_⟩,
      gType_mem_U H htagU1 hlvlU1 hsynU1 hsing1 hrel1 hrefl1 hG1.2.1,
      by rw [gCar_gType]; exact hsing1⟩
    · intro _; refine ⟨hz, htag0, rfl, ?_, rfl, rfl⟩
      exact H.rawLam_congr fun _ _ =>
        (H.rawApp_rawLam (f := fun _ => encKSet H Q) (H.mem_singleton.mpr rfl)).symm
    · intro hf; cases hf
    · intro x hx
      rw [H.rawApp_rawLam hx]
      refine ⟨encKSet_mem_powerset H Q, ?_⟩
      have hEq : decKSet H (encKSet H Q) = Q := by
        funext Δ e; exact propext (decKSet_encKSet H Q Δ e)
      rw [hEq]; exact hQ
    · intro φ hφ
      rw [H.rawApp_rawLam hφ]
      refine ⟨H.mem_singleton.mpr rfl, fun hTm Δ e he => ?_⟩
      rw [H.rawApp_rawLam (H.mem_singleton.mpr rfl), decKSet_encKSet]
      exact hTm.1 Δ e he
  · rw [ite_eq_right hz]
    let pt0 := gData H (encKSet H fun _ _ => False)
    let car := H.sep (fun x => ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧
      IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ) ∧ x = gData H φ)
      (gFallbackCar H)
    let rel := H.rawLam car fun x =>
      @dite _ (∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ x = gData H φ)
        (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => H.empty)
    let reflFn := H.rawLam (H.powerset (encBaseW H)) fun φ =>
      @ite _ (IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ))
        (Classical.propDecidable _) (gData H φ) pt0
    have hcarU1 : H.mem car (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
      hG1.2.2.2.2.2.1 _ _ (gFallbackCar_mem_U1 H)
    have hpt0_mem : H.mem pt0 car := by
      refine H.mem_sep.mpr ⟨(mem_gFallbackCar_iff H).mpr ⟨_, encKSet_mem_powerset H _, rfl⟩,
        encKSet H (fun _ _ => False), encKSet_mem_powerset H _, ?_, rfl⟩
      have hEq : decKSet H (encKSet H fun _ _ => False) = (fun _ _ => False) := by
        funext Δ e; exact propext (decKSet_encKSet H _ Δ e)
      rw [hEq]; exact isTmSyn_empty InBound bud env U v _
    have hpt0U1 : H.mem pt0 (H.U 1 (Nat.le_refl 1) H.inBound_one) := hG1.1 _ _ hpt0_mem hcarU1
    have hrel_eval : ∀ {φ}, H.mem φ (H.powerset (encBaseW H)) →
        H.mem (gData H φ) car → H.rawApp rel (gData H φ) = φ := by
      intro φ hφ hmem
      change H.rawApp (H.rawLam car _) (gData H φ) = φ
      rw [H.rawApp_rawLam hmem]
      have hex : ∃ ψ, H.mem ψ (H.powerset (encBaseW H)) ∧ gData H φ = gData H ψ := ⟨φ, hφ, rfl⟩
      rw [dite_eq_left hex]
      exact (gData_inj H (Classical.choose_spec hex).2).symm
    have hrelU1 : H.mem rel (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
      refine hG1.rawLam_mem hcarU1 fun x hx => ?_
      obtain ⟨_, φ, hφ, _, rfl⟩ := H.mem_sep.mp hx
      have hex : ∃ ψ, H.mem ψ (H.powerset (encBaseW H)) ∧ gData H φ = gData H ψ := ⟨φ, hφ, rfl⟩
      rw [dite_eq_left hex]
      exact hG1.1 _ _ (Classical.choose_spec hex).1 hP1
    have hreflU1 : H.mem reflFn (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
      refine hG1.rawLam_mem hP1 fun φ hφ => ?_
      by_cases hTm : IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ)
      · rw [ite_eq_left hTm]
        exact hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 1) (hG1.1 _ _ hφ hP1))
      · rw [ite_eq_right hTm]; exact hpt0U1
    refine ⟨⟨hwf, false, H.pair (H.natVal 2) syn, syn, car, rel, reflFn, pt0,
      rfl, htagU1, hsyn, hTy, hpt0_mem, ?_, ?_, ?_, ?_⟩,
      gType_mem_U H htagU1 hlvlU1 hsynU1 hcarU1 hrelU1 hreflU1 hpt0U1,
      by rw [gCar_gType]; exact hcarU1⟩
    · intro ht; cases ht
    · intro _; refine ⟨hz, fun hem => ?_⟩
      obtain ⟨_, φ, _, _, hEq⟩ := H.mem_sep.mp hem
      exact gData_ne_empty H φ hEq.symm
    · intro x hx
      obtain ⟨_, φ, hφ, hTm, rfl⟩ := H.mem_sep.mp hx
      rw [hrel_eval hφ hx]; exact ⟨hφ, hTm⟩
    · intro φ hφ
      change H.mem (H.rawApp (H.rawLam _ _) φ) car ∧ _
      rw [H.rawApp_rawLam hφ]
      by_cases hTm : IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ)
      · rw [ite_eq_left hTm]
        have hmem : H.mem (gData H φ) car :=
          H.mem_sep.mpr ⟨(mem_gFallbackCar_iff H).mpr ⟨φ, hφ, rfl⟩, φ, hφ, hTm, rfl⟩
        exact ⟨hmem, fun _ Δ e he => by rw [hrel_eval hφ hmem]; exact he⟩
      · rw [ite_eq_right hTm]
        exact ⟨hpt0_mem, fun h => False.elim (hTm h)⟩

/-- Carrier of `gSort l`: lives in `H.U 1` at `l.eval v = 0`, and in `H.U (l.eval v + 1)` above! -/
@[expose] noncomputable def gSortCar (l : VLevel) : H.Val :=
  if hz : l.eval v = 0 then
    H.sep (IsGTypeAt H bud env U v l) (gPropPool H l)
  else
    @dite _ (InBound (l.eval v)) (Classical.propDecidable _)
      (fun hB =>
        let hk : 1 ≤ l.eval v := Nat.pos_of_ne_zero hz
        H.sep (fun T => IsGTypeAt H bud env U v l T ∧ H.mem (gCar H T) (H.U (l.eval v) hk hB))
          (H.U (l.eval v) hk hB))
      (fun _ => H.empty)

theorem mem_gSortCar_zero_iff {l : VLevel} (hz : l.eval v = 0) {T : H.Val} :
    H.mem T (gSortCar H bud env U v l) ↔ IsGTypeAt H bud env U v l T := by
  unfold gSortCar; rw [dite_eq_left hz, H.mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨h.mem_gPropPool H bud env U v hz, h⟩⟩

theorem mem_gSortCar_pos_iff {l : VLevel} (hnz : l.eval v ≠ 0) (hB : InBound (l.eval v))
    {T : H.Val} :
    H.mem T (gSortCar H bud env U v l) ↔
      IsGTypeAt H bud env U v l T ∧
      H.mem T (H.U (l.eval v) (by omega) hB) ∧
      H.mem (gCar H T) (H.U (l.eval v) (by omega) hB) := by
  unfold gSortCar; rw [dite_eq_right hnz, dite_eq_left hB, H.mem_sep]
  exact ⟨fun ⟨hU, hG, hC⟩ => ⟨hG, hU, hC⟩, fun ⟨hG, hU, hC⟩ => ⟨hU, hG, hC⟩⟩

theorem mem_gSortCar_isGTypeAt {l : VLevel} {T : H.Val}
    (h : H.mem T (gSortCar H bud env U v l)) : IsGTypeAt H bud env U v l T := by
  by_cases hz : l.eval v = 0
  · exact (mem_gSortCar_zero_iff H bud env U v hz).mp h
  · unfold gSortCar at h; rw [dite_eq_right hz] at h
    by_cases hB : InBound (l.eval v)
    · rw [dite_eq_left hB, H.mem_sep] at h; exact h.2.1
    · rw [dite_eq_right hB] at h; exact False.elim (H.not_mem_empty _ h)

theorem gSortCar_congr_lvl {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (hl : l1.Equiv l2)
    (hB1 : InBound (l1.eval v)) :
    gSortCar H bud env U v l1 = gSortCar H bud env U v l2 := by
  have hev : l1.eval v = l2.eval v := hl v
  have hB2 : InBound (l2.eval v) := hev ▸ hB1
  apply H.ext; intro T
  by_cases hz : l1.eval v = 0
  · have hz2 : l2.eval v = 0 := hev ▸ hz
    rw [mem_gSortCar_zero_iff H bud env U v hz, mem_gSortCar_zero_iff H bud env U v hz2]
    exact ⟨fun h => h.congr_lvl H bud env U v hw2 hl,
           fun h => h.congr_lvl H bud env U v hw1 (VLevel.equiv_symm hl)⟩
  · have hnz2 : l2.eval v ≠ 0 := hev ▸ hz
    rw [mem_gSortCar_pos_iff H bud env U v hz hB1, mem_gSortCar_pos_iff H bud env U v hnz2 hB2]
    have hUeq : H.U (l1.eval v) (by omega) hB1 = H.U (l2.eval v) (by omega) hB2 := by
      congr 1
    rw [hUeq]
    exact ⟨fun ⟨hG, hU, hC⟩ => ⟨hG.congr_lvl H bud env U v hw2 hl, hU, hC⟩,
           fun ⟨hG, hU, hC⟩ => ⟨hG.congr_lvl H bud env U v hw1 (VLevel.equiv_symm hl), hU, hC⟩⟩

theorem gNeut_mem_gSortCar {l : VLevel} {syn : H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hwf : l.WF U) (hBl : InBound (l.eval v))
    (hsyn : H.mem syn (H.powerset (encBaseW H)))
    (hTy : IsTySyn InBound bud env U v l (decKSet H syn)) :
    H.mem (gNeut H bud env U v l syn) (gSortCar H bud env U v l) := by
  obtain ⟨hG, hU1, hC1⟩ := isGTypeAt_gNeut H bud env U v hcl hvPos hwf hBl hsyn hTy
  by_cases hz : l.eval v = 0
  · exact (mem_gSortCar_zero_iff H bud env U v hz).mpr hG
  · refine (mem_gSortCar_pos_iff H bud env U v hz hBl).mpr ⟨hG, ?_, ?_⟩
    · exact H.U_mono (Nat.le_refl 1) (by omega) H.inBound_one hBl hU1
    · exact H.U_mono (Nat.le_refl 1) (by omega) H.inBound_one hBl hC1

theorem gSortCar_mem_U_succ {l : VLevel} (hBs : InBound (l.eval v + 1)) :
    H.mem (gSortCar H bud env U v l) (H.U (l.eval v + 1) (Nat.succ_pos _) hBs) := by
  by_cases hz : l.eval v = 0
  · unfold gSortCar; rw [dite_eq_left hz]
    have h1 : H.mem (H.sep (IsGTypeAt H bud env U v l) (gPropPool H l))
        (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
      (H.groth_U 1 (Nat.le_refl 1) H.inBound_one).2.2.2.2.2.1 _ _ (gPropPool_mem_U1 H l)
    exact H.U_mono (Nat.le_refl 1) (by omega) H.inBound_one hBs h1
  · have hB : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
    unfold gSortCar; rw [dite_eq_right hz, dite_eq_left hB]
    have hGs := H.groth_U (l.eval v + 1) (Nat.succ_pos _) hBs
    exact hGs.2.2.2.2.2.1 _ _ (H.U_succ (l.eval v) (by omega) hB hBs)

/-- Glued universe type `gSort l` (valid even at `Sort 8`!). -/
@[expose] noncomputable def gSort (l : VLevel) : H.Val :=
  let P := H.powerset (encBaseW H)
  let car := gSortCar H bud env U v l
  let pt0 := gNeut H bud env U v l (encKSet H fun _ _ => False)
  gType H false (H.pair (H.natVal 0) (encLvlSet H fun l' => l.Equiv l'))
    (encLvlSet H fun l' => (VLevel.succ l).Equiv l')
    (encKSet H (gSortSyn InBound bud env U v l))
    car
    (H.rawLam car fun T => gSyn H T)
    (H.rawLam P fun φ =>
      @ite _ (IsTySyn InBound bud env U v l (decKSet H φ)) (Classical.propDecidable _)
        (gNeut H bud env U v l φ) pt0)
    pt0

theorem gSort_congr_lvl {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (hl : l1.Equiv l2)
    (hB1 : InBound (l1.eval v)) :
    gSort H bud env U v l1 = gSort H bud env U v l2 := by
  have hL : encLvlSet H (fun l' => l1.Equiv l') = encLvlSet H (fun l' => l2.Equiv l') :=
    encLvlSet_ext H fun l' =>
      ⟨fun h1 => VLevel.equiv_trans (VLevel.equiv_symm hl) h1,
       fun h2 => VLevel.equiv_trans hl h2⟩
  have hLs : encLvlSet H (fun l' => (VLevel.succ l1).Equiv l') =
      encLvlSet H (fun l' => (VLevel.succ l2).Equiv l') :=
    encLvlSet_ext H fun l' =>
      ⟨fun h1 => VLevel.equiv_trans (fun ρ => by simp [VLevel.eval, hl ρ]) h1,
       fun h2 => VLevel.equiv_trans (fun ρ => by simp [VLevel.eval, hl ρ]) h2⟩
  have hSyn : encKSet H (gSortSyn InBound bud env U v l1) =
      encKSet H (gSortSyn InBound bud env U v l2) := by
    rw [gSortSyn_congr_lvl InBound bud env U v hl]
  have hCar := gSortCar_congr_lvl H bud env U v hw1 hw2 hl hB1
  have hNeut : ∀ φ, gNeut H bud env U v l1 φ = gNeut H bud env U v l2 φ := fun φ => by
    unfold gNeut; dsimp only; rw [hl v, hL]
  have hTy : ∀ φ, IsTySyn InBound bud env U v l1 (decKSet H φ) ↔
      IsTySyn InBound bud env U v l2 (decKSet H φ) := fun φ =>
    ⟨isTySyn_congr_lvl InBound bud env U v hl,
     isTySyn_congr_lvl InBound bud env U v (VLevel.equiv_symm hl)⟩
  have hReflEq : H.rawLam (H.powerset (encBaseW H)) (fun φ =>
        @ite _ (IsTySyn InBound bud env U v l1 (decKSet H φ)) (Classical.propDecidable _)
          (gNeut H bud env U v l1 φ) (gNeut H bud env U v l1 (encKSet H fun _ _ => False))) =
      H.rawLam (H.powerset (encBaseW H)) (fun φ =>
        @ite _ (IsTySyn InBound bud env U v l2 (decKSet H φ)) (Classical.propDecidable _)
          (gNeut H bud env U v l2 φ) (gNeut H bud env U v l2 (encKSet H fun _ _ => False))) :=
    H.rawLam_congr fun φ _ => by
      by_cases h1 : IsTySyn InBound bud env U v l1 (decKSet H φ)
      · rw [ite_eq_left h1, ite_eq_left ((hTy φ).mp h1), hNeut]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ((hTy φ).mpr h2)), hNeut]
  unfold gSort; dsimp only
  rw [hL, hLs, hSyn, hCar, hReflEq, hNeut]

theorem gSort_inj_lvl {l1 l2 : VLevel}
    (h : gSort H bud env U v l1 = gSort H bud env U v l2) : l1.Equiv l2 := by
  have htag : gTag H (gSort H bud env U v l1) = gTag H (gSort H bud env U v l2) :=
    congrArg (gTag H) h
  unfold gSort at htag; dsimp only at htag
  rw [gTag_gType, gTag_gType] at htag
  have henc := (H.pair_inj htag).2
  exact (encLvlSet_inj H henc l2).mpr (VLevel.equiv_refl l2)

theorem isGTypeAt_gSort {l : VLevel} (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hwf : l.WF U) (hBs : InBound (l.eval v + 1)) :
    IsGTypeAt H bud env U v (.succ l) (gSort H bud env U v l) ∧
    H.mem (gSort H bud env U v l) (gSortCar H bud env U v (.succ l)) := by
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hGs := H.groth_U (l.eval v + 1) (Nat.succ_pos _) hBs
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP1 := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have hPs := H.U_mono (Nat.le_refl 1) (Nat.succ_pos _) H.inBound_one hBs hP1
  have hcarS := gSortCar_mem_U_succ H bud env U v hBs
  have htag1 : H.mem (H.pair (H.natVal 0) (encLvlSet H fun l' => l.Equiv l'))
      (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem (hG1.natVal_mem 0) (encLvlSet_mem_U1 H _)
  have htags := H.U_mono (Nat.le_refl 1) (Nat.succ_pos _) H.inBound_one hBs htag1
  have hlvls := H.U_mono (Nat.le_refl 1) (Nat.succ_pos _) H.inBound_one hBs
    (encLvlSet_mem_U1 H (fun l' => (VLevel.succ l).Equiv l'))
  have hsyns := H.U_mono (Nat.le_refl 1) (Nat.succ_pos _) H.inBound_one hBs
    (encKSet_mem_U1 H (gSortSyn InBound bud env U v l))
  have hEmptyTy : IsTySyn InBound bud env U v l (decKSet H (encKSet H fun _ _ => False)) := by
    have hEq : decKSet H (encKSet H fun _ _ => False) = (fun _ _ => False) := by
      funext Δ e; exact propext (decKSet_encKSet H _ Δ e)
    rw [hEq]; exact isTySyn_empty InBound bud env U v l
  have hpt_mem : H.mem (gNeut H bud env U v l (encKSet H fun _ _ => False))
      (gSortCar H bud env U v l) :=
    gNeut_mem_gSortCar H bud env U v hcl hvPos hwf hBl (encKSet_mem_powerset H _) hEmptyTy
  have hpts := hGs.1 _ _ hpt_mem hcarS
  have hrelS : H.mem (H.rawLam (gSortCar H bud env U v l) (fun T => gSyn H T))
      (H.U (l.eval v + 1) (Nat.succ_pos _) hBs) := by
    refine hGs.rawLam_mem hcarS fun T hT => ?_
    obtain ⟨_, _, _, syn, _, _, _, _, rfl, _, hsyn, _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v hT
    rw [gSyn_gType]
    exact H.U_mono (Nat.le_refl 1) (Nat.succ_pos _) H.inBound_one hBs (hG1.1 _ _ hsyn hP1)
  have hreflS : H.mem (H.rawLam (H.powerset (encBaseW H)) fun φ =>
      @ite _ (IsTySyn InBound bud env U v l (decKSet H φ)) (Classical.propDecidable _)
        (gNeut H bud env U v l φ) (gNeut H bud env U v l (encKSet H fun _ _ => False)))
      (H.U (l.eval v + 1) (Nat.succ_pos _) hBs) := by
    refine hGs.rawLam_mem hPs fun φ hφ => ?_
    by_cases hTy : IsTySyn InBound bud env U v l (decKSet H φ)
    · rw [ite_eq_left hTy]
      exact hGs.1 _ _ (gNeut_mem_gSortCar H bud env U v hcl hvPos hwf hBl hφ hTy) hcarS
    · rw [ite_eq_right hTy]; exact hpts
  have hSynEq : decKSet H (encKSet H (gSortSyn InBound bud env U v l)) =
      gSortSyn InBound bud env U v l := by
    funext Δ S; exact propext (decKSet_encKSet H _ Δ S)
  have hG : IsGTypeAt H bud env U v (.succ l) (gSort H bud env U v l) := by
    refine ⟨hwf, false, H.pair (H.natVal 0) (encLvlSet H fun l' => l.Equiv l'),
      encKSet H (gSortSyn InBound bud env U v l), gSortCar H bud env U v l,
      H.rawLam (gSortCar H bud env U v l) (fun T => gSyn H T),
      H.rawLam (H.powerset (encBaseW H)) (fun φ =>
        @ite _ (IsTySyn InBound bud env U v l (decKSet H φ)) (Classical.propDecidable _)
          (gNeut H bud env U v l φ) (gNeut H bud env U v l (encKSet H fun _ _ => False))),
      gNeut H bud env U v l (encKSet H fun _ _ => False),
      rfl, htag1, encKSet_mem_powerset H _, ?_, hpt_mem, ?_, ?_, ?_, ?_⟩
    · rw [hSynEq]; exact isTySyn_gSortSyn InBound bud env U v hcl hwf hBs
    · intro ht; cases ht
    · intro _; refine ⟨by simp [VLevel.eval], fun hem => ?_⟩
      exact (mem_gSortCar_isGTypeAt H bud env U v hem).ne_empty H bud env U v rfl
    · intro T hT
      rw [H.rawApp_rawLam hT, hSynEq]
      obtain ⟨_, _, _, syn, _, _, _, _, rfl, _, hsyn, hTyT, _⟩ :=
        mem_gSortCar_isGTypeAt H bud env U v hT
      rw [gSyn_gType]
      exact ⟨hsyn, isTmSyn_gSortSyn_of_isTySyn InBound bud env U v hwf hBs hTyT⟩
    · intro φ hφ
      rw [H.rawApp_rawLam hφ, hSynEq]
      by_cases hTy : IsTySyn InBound bud env U v l (decKSet H φ)
      · rw [ite_eq_left hTy]
        have hmem := gNeut_mem_gSortCar H bud env U v hcl hvPos hwf hBl hφ hTy
        exact ⟨hmem, fun _ Δ e he => by rw [H.rawApp_rawLam hmem, gSyn_gNeut]; exact he⟩
      · rw [ite_eq_right hTy]
        exact ⟨hpt_mem, fun hTm =>
          False.elim (hTy (isTySyn_of_isTmSyn_gSortSyn InBound bud env U v hwf hTm))⟩
  have hMemU : H.mem (gSort H bud env U v l) (H.U (l.eval v + 1) (Nat.succ_pos _) hBs) :=
    gType_mem_U H htags hlvls hsyns hcarS hrelS hreflS hpts
  exact ⟨hG, (mem_gSortCar_pos_iff H bud env U v (l := .succ l) (by simp [VLevel.eval]) hBs).mpr
    ⟨hG, hMemU, by unfold gSort; dsimp only; rw [gCar_gType]; exact hcarS⟩⟩

/-- Well-formed glued type (includes top-ceiling `gSort 8` without needing `InBound 9`!). -/
@[expose] def IsGType (T : H.Val) : Prop :=
  (∃ l, InBound (l.eval v) ∧ IsGTypeAt H bud env U v l T) ∨
  (∃ l, l.WF U ∧ InBound (l.eval v) ∧ T = gSort H bud env U v l)

theorem isGType_of_mem_gSortCar {l : VLevel} {T : H.Val} (hB : InBound (l.eval v))
    (h : H.mem T (gSortCar H bud env U v l)) : IsGType H bud env U v T :=
  Or.inl ⟨l, hB, mem_gSortCar_isGTypeAt H bud env U v h⟩

theorem isGType_gSort {l : VLevel} (hwf : l.WF U) (hB : InBound (l.eval v)) :
    IsGType H bud env U v (gSort H bud env U v l) :=
  Or.inr ⟨l, hwf, hB, rfl⟩

/-- Effective carrier, basepoint, `Prop`-flag, syntactic relation, and reflection on ANY `H.Val`. -/
@[expose] noncomputable def gEffCar (T : H.Val) : H.Val :=
  @ite _ (IsGType H bud env U v T) (Classical.propDecidable _) (gCar H T) (gFallbackCar H)

@[expose] noncomputable def gEffPt (T : H.Val) : H.Val :=
  @ite _ (IsGType H bud env U v T) (Classical.propDecidable _) (gPt H T) (gDefault H)

@[expose] def gEffIsProp (T : H.Val) : Prop :=
  IsGType H bud env U v T ∧ gIsProp H T

@[expose] def gEffRel (T x : H.Val) (Δ : List VExpr) (e : VExpr) : Prop :=
  @ite _ (IsGType H bud env U v T) (Classical.propDecidable _)
    (decKSet H (H.rawApp (gRelMap H T) x) Δ e)
    (∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ x = gData H φ ∧ decKSet H φ Δ e)

@[expose] noncomputable def gEffRefl (T φ : H.Val) : H.Val :=
  @ite _ (IsGType H bud env U v T) (Classical.propDecidable _)
    (H.rawApp (gReflMap H T) φ) (gData H φ)

theorem gEffCar_of_isGType {T : H.Val} (h : IsGType H bud env U v T) :
    gEffCar H bud env U v T = gCar H T := by unfold gEffCar; rw [ite_eq_left h]

theorem gEffPt_of_isGType {T : H.Val} (h : IsGType H bud env U v T) :
    gEffPt H bud env U v T = gPt H T := by unfold gEffPt; rw [ite_eq_left h]

theorem gEffRel_of_isGType {T x : H.Val} (h : IsGType H bud env U v T) {Δ e} :
    gEffRel H bud env U v T x Δ e ↔ decKSet H (H.rawApp (gRelMap H T) x) Δ e := by
  unfold gEffRel; rw [ite_eq_left h]

theorem gEffRefl_of_isGType {T φ : H.Val} (h : IsGType H bud env U v T) :
    gEffRefl H bud env U v T φ = H.rawApp (gReflMap H T) φ := by
  unfold gEffRefl; rw [ite_eq_left h]

theorem gEffCar_gSort {l : VLevel} (hwf : l.WF U) (hB : InBound (l.eval v)) :
    gEffCar H bud env U v (gSort H bud env U v l) = gSortCar H bud env U v l := by
  rw [gEffCar_of_isGType H bud env U v (isGType_gSort H bud env U v hwf hB)]
  unfold gSort; dsimp only; exact gCar_gType H ..

theorem gEffRel_gSort {l : VLevel} {T : H.Val} (hwf : l.WF U) (hB : InBound (l.eval v))
    (hT : H.mem T (gSortCar H bud env U v l)) {Δ A} :
    gEffRel H bud env U v (gSort H bud env U v l) T Δ A ↔ decKSet H (gSyn H T) Δ A := by
  rw [gEffRel_of_isGType H bud env U v (isGType_gSort H bud env U v hwf hB)]
  unfold gSort; dsimp only; rw [gRelMap_gType, H.rawApp_rawLam hT]

theorem gEffPt_mem (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (T : H.Val) :
    H.mem (gEffPt H bud env U v T) (gEffCar H bud env U v T) := by
  by_cases hG : IsGType H bud env U v T
  · rw [gEffPt_of_isGType H bud env U v hG, gEffCar_of_isGType H bud env U v hG]
    rcases hG with ⟨l, _, hGt⟩ | ⟨l, hwf, hB, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, rfl, _, _, _, hpt, _⟩ := hGt
      rw [gPt_gType, gCar_gType]; exact hpt
    · unfold gSort; dsimp only; rw [gPt_gType, gCar_gType]
      have hEmptyTy : IsTySyn InBound bud env U v l (decKSet H (encKSet H fun _ _ => False)) := by
        have hEq : decKSet H (encKSet H fun _ _ => False) = (fun _ _ => False) := by
          funext Δ e; exact propext (decKSet_encKSet H _ Δ e)
        rw [hEq]; exact isTySyn_empty InBound bud env U v l
      exact gNeut_mem_gSortCar H bud env U v hcl hvPos hwf hB (encKSet_mem_powerset H _) hEmptyTy
  · unfold gEffPt gEffCar; rw [ite_eq_right hG, ite_eq_right hG]
    exact gDefault_mem_fallback H

theorem gEffCar_of_gEffIsProp {T : H.Val} (h : gEffIsProp H bud env U v T) :
    gEffCar H bud env U v T = H.singleton H.empty ∧ gEffPt H bud env U v T = H.empty := by
  obtain ⟨hG, hP⟩ := h
  rw [gEffCar_of_isGType H bud env U v hG, gEffPt_of_isGType H bud env U v hG]
  rcases hG with ⟨l, _, hGt⟩ | ⟨l, _, _, rfl⟩
  · obtain ⟨_, isP, _, _, _, _, _, _, rfl, _, _, _, _, hPr, _, _, _⟩ := hGt
    rw [gIsProp_gType] at hP; subst hP
    obtain ⟨_, _, hcar, _, _, hpt⟩ := hPr rfl
    rw [gCar_gType, gPt_gType]; exact ⟨hcar, hpt⟩
  · unfold gSort at hP; dsimp only at hP; rw [gIsProp_gType] at hP; cases hP

theorem not_mem_empty_gEffCar {T : H.Val} (hnp : ¬ gEffIsProp H bud env U v T) :
    ¬ H.mem H.empty (gEffCar H bud env U v T) := by
  by_cases hG : IsGType H bud env U v T
  · rw [gEffCar_of_isGType H bud env U v hG]
    have hG' := hG
    rcases hG with ⟨l, _, hGt⟩ | ⟨l, _, _, rfl⟩
    · obtain ⟨_, isP, _, _, _, _, _, _, rfl, _, _, _, _, _, hNP, _, _⟩ := hGt
      cases isP with
      | true => exact False.elim (hnp ⟨hG', (gIsProp_gType H true _ _ _ _ _ _ _).mpr rfl⟩)
      | false => rw [gCar_gType]; exact (hNP rfl).2
    · unfold gSort; dsimp only; rw [gCar_gType]
      intro hem; exact (mem_gSortCar_isGTypeAt H bud env U v hem).ne_empty H bud env U v rfl
  · unfold gEffCar; rw [ite_eq_right hG]
    intro hem; obtain ⟨φ, _, hEq⟩ := (mem_gFallbackCar_iff H).mp hem
    exact gData_ne_empty H φ hEq.symm

theorem gEffRefl_mem {T φ : H.Val} (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hφ : H.mem φ (H.powerset (encBaseW H))) :
    H.mem (gEffRefl H bud env U v T φ) (gEffCar H bud env U v T) := by
  by_cases hG : IsGType H bud env U v T
  · rw [gEffRefl_of_isGType H bud env U v hG, gEffCar_of_isGType H bud env U v hG]
    rcases hG with ⟨l, _, hGt⟩ | ⟨l, hwf, hB, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, rfl, _, _, _, _, _, _, _, hrefl⟩ := hGt
      rw [gReflMap_gType, gCar_gType]; exact (hrefl φ hφ).1
    · unfold gSort; dsimp only; rw [gReflMap_gType, gCar_gType, H.rawApp_rawLam hφ]
      by_cases hTy : IsTySyn InBound bud env U v l (decKSet H φ)
      · rw [ite_eq_left hTy]
        exact gNeut_mem_gSortCar H bud env U v hcl hvPos hwf hB hφ hTy
      · rw [ite_eq_right hTy]
        have hEmptyTy : IsTySyn InBound bud env U v l (decKSet H (encKSet H fun _ _ => False)) := by
          have hEq : decKSet H (encKSet H fun _ _ => False) = (fun _ _ => False) := by
            funext Δ e; exact propext (decKSet_encKSet H _ Δ e)
          rw [hEq]; exact isTySyn_empty InBound bud env U v l
        exact gNeut_mem_gSortCar H bud env U v hcl hvPos hwf hB (encKSet_mem_powerset H _) hEmptyTy
  · unfold gEffRefl gEffCar; rw [ite_eq_right hG, ite_eq_right hG]
    exact (mem_gFallbackCar_iff H).mpr ⟨φ, hφ, rfl⟩

/-- Glued dependent function type components (`gPiLvl`, `gPiBodySyn`, `gPiSyn`, `gPiRel`, `gPi`). -/
@[expose] noncomputable def gPiLvl (S : H.Val) (F : H.Val → H.Val) : H.Val :=
  encLvlSet H fun l' =>
    ∃ u' w', decLvlSet H (gLvl H S) u' ∧
      (∀ x, H.mem x (gEffCar H bud env U v S) → decLvlSet H (gLvl H (F x)) w') ∧
      l'.Equiv (.imax u' w')

@[expose] noncomputable def gPiBodySyn (S : H.Val) (F : H.Val → H.Val) : H.Val :=
  encKSet H fun Δ B =>
    ∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      H.mem x (gEffCar H bud env U v S) →
      gEffRel H bud env U v S x Δ' ea →
      decKSet H (gSyn H (F x)) Δ' ((B.liftN pre.length 1).inst ea 0)

@[expose] noncomputable def gPiSyn (S : H.Val) (F : H.Val → H.Val) : H.Val :=
  encKSet H fun Δ E =>
    ∃ A B l, decKSet H (gSyn H S) Δ A ∧
      decKSet H (gPiBodySyn H bud env U v S F) Δ B ∧
      decLvlSet H (gPiLvl H bud env U v S F) l ∧
      TyEqGen InBound bud env U v l Δ E (.forallE A B)

@[expose] noncomputable def gPiRel (S : H.Val) (F : H.Val → H.Val) (f : H.Val) : H.Val :=
  encKSet H fun Δ ef =>
    (∃ E, decKSet H (gPiSyn H bud env U v S F) Δ E ∧ HasTypeB InBound bud env U v Δ ef E) ∧
    (∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      H.mem x (gEffCar H bud env U v S) →
      gEffRel H bud env U v S x Δ' ea →
      gEffRel H bud env U v (F x) (H.rawApp f x) Δ' (.app (ef.liftN pre.length 0) ea))

@[expose] noncomputable def gPi (S : H.Val) (F : H.Val → H.Val) : H.Val :=
  let P := H.powerset (encBaseW H)
  let tag := H.pair (H.natVal 1) (H.pair (gSyn H S) (gPiBodySyn H bud env U v S F))
  let lvl := gPiLvl H bud env U v S F
  let syn := gPiSyn H bud env U v S F
  @ite _ (∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x))
    (Classical.propDecidable _)
    (gType H true tag lvl syn (H.singleton H.empty)
      (H.rawLam (H.singleton H.empty) fun _ =>
        encKSet H fun Δ ef => ∃ E, decKSet H syn Δ E ∧ HasTypeB InBound bud env U v Δ ef E)
      (H.rawLam P fun _ => H.empty)
      H.empty)
    (let car := H.rawPi (gEffCar H bud env U v S) (fun x => gEffCar H bud env U v (F x))
     gType H false tag lvl syn car
       (H.rawLam car fun f => gPiRel H bud env U v S F f)
       (H.rawLam P fun φ =>
         H.rawLam (gEffCar H bud env U v S) fun x =>
           gEffRefl H bud env U v (F x)
             (encKSet H (appTmSyn InBound bud env U v (decKSet H φ)
               (gEffRel H bud env U v S x) (decKSet H (gSyn H (F x))))))
       (H.rawLam (gEffCar H bud env U v S) fun x => gEffPt H bud env U v (F x)))

theorem gPi_congr {S : H.Val} {F1 F2 : H.Val → H.Val}
    (h : ∀ x, H.mem x (gEffCar H bud env U v S) → F1 x = F2 x) :
    gPi H bud env U v S F1 = gPi H bud env U v S F2 := by
  have hLvl : gPiLvl H bud env U v S F1 = gPiLvl H bud env U v S F2 :=
    encLvlSet_ext H fun l' => by
      constructor <;> rintro ⟨u', w', hu', hw', heq⟩ <;>
        exact ⟨u', w', hu', fun x hx => by simpa [h x hx] using hw' x hx, heq⟩
  have hBody : gPiBodySyn H bud env U v S F1 = gPiBodySyn H bud env U v S F2 :=
    encKSet_ext H fun Δ B => by
      constructor <;> intro hb pre Δ' x ea hcc hx hea <;>
        simpa [h x hx] using hb pre Δ' x ea hcc hx hea
  have hSyn : gPiSyn H bud env U v S F1 = gPiSyn H bud env U v S F2 := by
    unfold gPiSyn; rw [hBody, hLvl]
  have hProp : (∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F1 x)) ↔
      (∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F2 x)) :=
    ⟨fun hp x hx => h x hx ▸ hp x hx, fun hp x hx => (h x hx).symm ▸ hp x hx⟩
  unfold gPi; dsimp only
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F1 x)
  · rw [ite_eq_left hp, ite_eq_left (hProp.mp hp), hBody, hLvl, hSyn]
  · rw [ite_eq_right hp, ite_eq_right (fun h2 => hp (hProp.mpr h2)), hBody, hLvl, hSyn]
    have hCar : H.rawPi (gEffCar H bud env U v S) (fun x => gEffCar H bud env U v (F1 x)) =
        H.rawPi (gEffCar H bud env U v S) (fun x => gEffCar H bud env U v (F2 x)) := by
      apply H.ext; intro g; rw [H.mem_rawPi, H.mem_rawPi]
      constructor <;> rintro ⟨h1, h2⟩
      · refine ⟨fun p hp => ?_, fun x hx => by rw [← h x hx]; exact h2 x hx⟩
        obtain ⟨a, ha, z, hz, rfl⟩ := h1 p hp
        exact ⟨a, ha, z, by rw [← h a ha]; exact hz, rfl⟩
      · refine ⟨fun p hp => ?_, fun x hx => by rw [h x hx]; exact h2 x hx⟩
        obtain ⟨a, ha, z, hz, rfl⟩ := h1 p hp
        exact ⟨a, ha, z, by rw [h a ha]; exact hz, rfl⟩
    have hRel : H.rawLam (H.rawPi (gEffCar H bud env U v S) fun x => gEffCar H bud env U v (F1 x))
          (fun f => gPiRel H bud env U v S F1 f) =
        H.rawLam (H.rawPi (gEffCar H bud env U v S) fun x => gEffCar H bud env U v (F2 x))
          (fun f => gPiRel H bud env U v S F2 f) := by
      rw [hCar]; refine H.rawLam_congr fun f _ => ?_
      unfold gPiRel; rw [hSyn]
      refine encKSet_ext H fun Δ ef => ?_
      constructor <;> rintro ⟨h1, h2⟩ <;>
        exact ⟨h1, fun pre Δ' x ea hcc hx hea => by simpa [h x hx] using h2 pre Δ' x ea hcc hx hea⟩
    have hRefl : H.rawLam (H.powerset (encBaseW H)) (fun φ =>
          H.rawLam (gEffCar H bud env U v S) fun x =>
            gEffRefl H bud env U v (F1 x)
              (encKSet H (appTmSyn InBound bud env U v (decKSet H φ)
                (gEffRel H bud env U v S x) (decKSet H (gSyn H (F1 x)))))) =
        H.rawLam (H.powerset (encBaseW H)) (fun φ =>
          H.rawLam (gEffCar H bud env U v S) fun x =>
            gEffRefl H bud env U v (F2 x)
              (encKSet H (appTmSyn InBound bud env U v (decKSet H φ)
                (gEffRel H bud env U v S x) (decKSet H (gSyn H (F2 x)))))) :=
      H.rawLam_congr fun φ _ => H.rawLam_congr fun x hx => by rw [h x hx]
    have hPt : H.rawLam (gEffCar H bud env U v S) (fun x => gEffPt H bud env U v (F1 x)) =
        H.rawLam (gEffCar H bud env U v S) (fun x => gEffPt H bud env U v (F2 x)) :=
      H.rawLam_congr fun x hx => by rw [h x hx]
    rw [hRel, hCar, hRefl, hPt]

theorem gPi_ne_gSort (S : H.Val) (F : H.Val → H.Val) (l : VLevel) :
    gPi H bud env U v S F ≠ gSort H bud env U v l := fun h => by
  have htag := congrArg (gTag H) h
  unfold gPi gSort at htag; dsimp only at htag
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
  · rw [ite_eq_left hp, gTag_gType, gTag_gType] at htag
    exact absurd (H.natVal_inj (H.pair_inj htag).1) (by decide)
  · rw [ite_eq_right hp, gTag_gType, gTag_gType] at htag
    exact absurd (H.natVal_inj (H.pair_inj htag).1) (by decide)

theorem gPi_inj_syn_body {S1 S2 : H.Val} {F1 F2 : H.Val → H.Val}
    (h : gPi H bud env U v S1 F1 = gPi H bud env U v S2 F2) :
    gSyn H S1 = gSyn H S2 ∧ gPiBodySyn H bud env U v S1 F1 = gPiBodySyn H bud env U v S2 F2 := by
  have htag := congrArg (gTag H) h
  unfold gPi at htag; dsimp only at htag
  by_cases hp1 : ∀ x, H.mem x (gEffCar H bud env U v S1) → gEffIsProp H bud env U v (F1 x)
  · rw [ite_eq_left hp1, gTag_gType] at htag
    by_cases hp2 : ∀ x, H.mem x (gEffCar H bud env U v S2) → gEffIsProp H bud env U v (F2 x)
    · rw [ite_eq_left hp2, gTag_gType] at htag; exact H.pair_inj (H.pair_inj htag).2
    · rw [ite_eq_right hp2, gTag_gType] at htag; exact H.pair_inj (H.pair_inj htag).2
  · rw [ite_eq_right hp1, gTag_gType] at htag
    by_cases hp2 : ∀ x, H.mem x (gEffCar H bud env U v S2) → gEffIsProp H bud env U v (F2 x)
    · rw [ite_eq_left hp2, gTag_gType] at htag; exact H.pair_inj (H.pair_inj htag).2
    · rw [ite_eq_right hp2, gTag_gType] at htag; exact H.pair_inj (H.pair_inj htag).2

theorem gSyn_gPi (S : H.Val) (F : H.Val → H.Val) :
    gSyn H (gPi H bud env U v S F) = gPiSyn H bud env U v S F := by
  unfold gPi; dsimp only
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
  · rw [ite_eq_left hp]; exact gSyn_gType H _ _ _ _ _ _ _ _
  · rw [ite_eq_right hp]; exact gSyn_gType H _ _ _ _ _ _ _ _

/-- Key closure theorem: `gPi S F` is a glued type in `gSortCar (.imax u w)` (even at `Sort 8`!). -/
theorem gPi_mem_gSortCar_imax {u w : VLevel} {S : H.Val} {F : H.Val → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hwu : u.WF U) (hww : w.WF U) (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hS : H.mem S (gSortCar H bud env U v u))
    (hF : ∀ x, H.mem x (gEffCar H bud env U v S) → H.mem (F x) (gSortCar H bud env U v w)) :
    IsGTypeAt H bud env U v (.imax u w) (gPi H bud env U v S F) ∧
    H.mem (gPi H bud env U v S F) (gSortCar H bud env U v (.imax u w)) := by
  have hGS := mem_gSortCar_isGTypeAt H bud env U v hS
  have hGTS : IsGType H bud env U v S := Or.inl ⟨u, hBu, hGS⟩
  obtain ⟨_, isPS, tagS, synS, carS, relS, reflS, ptS, hSeq, _, hsynS, hTyS, hptS,
    hPS, hNPS, hrelS, hreflS⟩ := hGS
  have hcarSeq : gEffCar H bud env U v S = carS := by
    rw [gEffCar_of_isGType H bud env U v hGTS, hSeq, gCar_gType]
  have hsynSeq : gSyn H S = synS := by rw [hSeq, gSyn_gType]
  have hlvlSeq : gLvl H S = encLvlSet H (fun l' => u.Equiv l') := by rw [hSeq, gLvl_gType]
  have hRelS_iff : ∀ x Δ ea, gEffRel H bud env U v S x Δ ea ↔
      decKSet H (H.rawApp relS x) Δ ea := fun x Δ ea => by
    rw [gEffRel_of_isGType H bud env U v hGTS, hSeq, gRelMap_gType]
  have hGF : ∀ x, H.mem x carS → IsGTypeAt H bud env U v w (F x) := fun x hx =>
    mem_gSortCar_isGTypeAt H bud env U v (hF x (hcarSeq ▸ hx))
  -- Identify `gPiLvl S F` = `encLvlSet (fun l' => (.imax u w).Equiv l')`!
  have hPiLvl : gPiLvl H bud env U v S F = encLvlSet H (fun l' => (VLevel.imax u w).Equiv l') := by
    refine encLvlSet_ext H fun l' => ?_; constructor
    · rintro ⟨u', w', hu', hw', heq⟩
      rw [hlvlSeq, decLvlSet_encLvlSet] at hu'
      have hwfpt := hw' ptS (hcarSeq ▸ hptS)
      obtain ⟨_, _, _, _, _, _, _, _, hFeq, _⟩ := hGF ptS hptS
      rw [hFeq, gLvl_gType, decLvlSet_encLvlSet] at hwfpt
      exact VLevel.equiv_trans (fun ρ => by simp [VLevel.eval, hu' ρ, hwfpt ρ])
        (VLevel.equiv_symm heq)
    · intro heq
      refine ⟨u, w, ?_, ?_, VLevel.equiv_symm heq⟩
      · rw [hlvlSeq, decLvlSet_encLvlSet]; exact VLevel.equiv_refl u
      · intro x hx
        obtain ⟨_, _, _, _, _, _, _, _, hFeq, _⟩ := hGF x (hcarSeq ▸ hx)
        rw [hFeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl w
  -- Helper: given `Δ0` and `A ∈ gSyn S Δ0`, get generic variable `x0` for `bvar 0` in `A :: Δ0`!
  have hGenVar : ∀ {Δ0 A}, decKSet H synS Δ0 A →
      ∃ x0, H.mem x0 carS ∧ gEffRel H bud env U v S x0 (A :: Δ0) (.bvar 0) := by
    intro Δ0 A hA
    let φ0 := encKSet H (bvar0TmSyn InBound bud env U v Δ0 (decKSet H synS))
    have hφ0P := encKSet_mem_powerset H (bvar0TmSyn InBound bud env U v Δ0 (decKSet H synS))
    have hTm0 : IsTmSyn InBound bud env U v (decKSet H synS) (decKSet H φ0) := by
      have hEq : decKSet H φ0 = bvar0TmSyn InBound bud env U v Δ0 (decKSet H synS) := by
        funext Δ e; exact propext (decKSet_encKSet H _ Δ e)
      rw [hEq]; exact isTmSyn_bvar0 InBound bud env U v hcl hBu hTyS
    refine ⟨H.rawApp reflS φ0, (hreflS φ0 hφ0P).1, ?_⟩
    rw [hRelS_iff]
    exact (hreflS φ0 hφ0P).2 hTm0 (A :: Δ0) (.bvar 0)
      ((decKSet_encKSet H _ _ _).mpr (bvar0TmSyn_self InBound bud env U v hA))
  -- Prove `IsTySyn (.imax u w) (decKSet H (gPiSyn S F))`!
  have hPiSyn_iff : ∀ Δ E, decKSet H (gPiSyn H bud env U v S F) Δ E ↔
      ∃ A B, decKSet H synS Δ A ∧
        decKSet H (gPiBodySyn H bud env U v S F) Δ B ∧
        TyEqGen InBound bud env U v (.imax u w) Δ E (.forallE A B) := by
    intro Δ E; unfold gPiSyn; rw [decKSet_encKSet, hsynSeq, hPiLvl]; constructor
    · rintro ⟨A, B, l, hA, hB, hl, hEq⟩
      rw [decLvlSet_encLvlSet] at hl
      exact ⟨A, B, hA, hB, hEq.congr_lvl (VLevel.equiv_symm hl)⟩
    · rintro ⟨A, B, hA, hB, hEq⟩
      exact ⟨A, B, .imax u w, hA, hB, (decLvlSet_encLvlSet H _ _).mpr (VLevel.equiv_refl _), hEq⟩
  have hPiTySyn : IsTySyn InBound bud env U v (.imax u w)
      (decKSet H (gPiSyn H bud env U v S F)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro Δ E hE; obtain ⟨_, _, _, _, hEq⟩ := (hPiSyn_iff Δ E).mp hE; exact hEq.refl_l
    · intro Δ pre0 E hE
      obtain ⟨A, B, hA, hB, hEq⟩ := (hPiSyn_iff Δ E).mp hE
      refine (hPiSyn_iff _ _).mpr ⟨A.liftN pre0.length 0, B.liftN pre0.length 1,
        hTyS.2.1 Δ pre0 A hA, ?_, by simpa [VExpr.liftN] using hEq.weakenN (pre := pre0) hcl⟩
      rw [gPiBodySyn, decKSet_encKSet] at hB ⊢
      intro pre Δ' x ea hcc hx hea
      have hcc' : CtxConvB InBound bud env U v ((pre ++ pre0) ++ Δ) Δ' := by
        simpa [List.append_assoc] using hcc
      have h1 := hB (pre ++ pre0) Δ' x ea hcc' hx hea
      have hL : (B.liftN pre0.length 1).liftN pre.length 1 = B.liftN (pre ++ pre0).length 1 := by
        rw [VExpr.liftN_liftN_same]; simp [List.length_append, Nat.add_comm]
      rwa [hL]
    · intro Δ1 Δ2 E hcc12 hE
      obtain ⟨A, B, hA, hB, hEq⟩ := (hPiSyn_iff Δ1 E).mp hE
      refine (hPiSyn_iff _ _).mpr ⟨A, B, hTyS.2.2.1 _ _ _ hcc12 hA, ?_, hEq.ctxConvB hcl hcc12⟩
      rw [gPiBodySyn, decKSet_encKSet] at hB ⊢
      intro pre Δ' x ea hcc hx hea
      exact hB pre Δ' x ea (.trans (hcc12.append_left pre) hcc) hx hea
    · intro Δ E1 E2 h1 h2
      obtain ⟨A1, B1, hA1, hB1, hEq1⟩ := (hPiSyn_iff Δ E1).mp h1
      obtain ⟨A2, B2, hA2, hB2, hEq2⟩ := (hPiSyn_iff Δ E2).mp h2
      have hAEq : TyEqGen InBound bud env U v u Δ A1 A2 := hTyS.2.2.2.1 Δ A1 A2 hA1 hA2
      obtain ⟨x0, hx0, hbv0⟩ := hGenVar hA1
      rw [gPiBodySyn, decKSet_encKSet] at hB1 hB2
      have hB1' := hB1 [A1] (A1 :: Δ) x0 (.bvar 0) (.refl _) (hcarSeq ▸ hx0) hbv0
      have hB2' := hB2 [A1] (A1 :: Δ) x0 (.bvar 0) (.refl _) (hcarSeq ▸ hx0) hbv0
      simp only [List.length_singleton, vExpr_liftN_1_1_inst_bvar0] at hB1' hB2'
      obtain ⟨_, _, _, synF, _, _, _, _, hFeq, _, _, hTyF, _⟩ := hGF x0 hx0
      rw [hFeq, gSyn_gType] at hB1' hB2'
      have hBEq : TyEqGen InBound bud env U v w (A1 :: Δ) B1 B2 :=
        hTyF.2.2.2.1 (A1 :: Δ) B1 B2 hB1' hB2'
      exact .trans hEq1 (.trans (TyEqGen.forallE_congr hcl hBu hBw hAEq hBEq) (.symm hEq2))
    · intro Δ E1 E2 h1 h12
      obtain ⟨A, B, hA, hB, hEq⟩ := (hPiSyn_iff Δ E1).mp h1
      exact (hPiSyn_iff Δ E2).mpr ⟨A, B, hA, hB, .trans (.symm h12) hEq⟩
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hP1 := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have htag0 : H.mem (H.pair (H.natVal 1) (H.pair (gSyn H S) (gPiBodySyn H bud env U v S F)))
      (gTagPool0 H) := by
    refine (mem_gUnion_iff H).mpr (Or.inr ((mem_gUnion_iff H).mpr (Or.inl ?_)))
    refine H.mem_image.mpr ⟨H.pair (gSyn H S) (gPiBodySyn H bud env U v S F), ?_, rfl⟩
    exact (mem_gProd_iff H).mpr ⟨gSyn H S, gPiBodySyn H bud env U v S F,
      hsynSeq ▸ hsynS, encKSet_mem_powerset H _, rfl⟩
  have htag1 : H.mem (H.pair (H.natVal 1) (H.pair (gSyn H S) (gPiBodySyn H bud env U v S F)))
      (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.1 _ _ htag0 (gTagPool0_mem_U1 H)
  -- Split on `w.eval v = 0` (`Prop`) vs `w.eval v ≠ 0` (non-`Prop`)!
  by_cases hzw : w.eval v = 0
  · have him0 : (VLevel.imax u w).eval v = 0 := by simp [VLevel.eval, hzw]
    have hallP : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x) := by
      intro x hx
      have hFx := hGF x (hcarSeq ▸ hx)
      exact ⟨Or.inl ⟨w, hBw, hFx⟩, (hFx.isProp_iff H bud env U v).mpr hzw⟩
    have hw0 : w.Equiv .zero := (vLevel_eval_eq_zero_iff_equiv_zero hvPos hww).mp hzw
    have himEq0 : (VLevel.imax u w).Equiv .zero := fun ρ => by simp [VLevel.eval, hw0 ρ]
    let Q := fun Δ ef => ∃ E, decKSet H (gPiSyn H bud env U v S F) Δ E ∧
      HasTypeB InBound bud env U v Δ ef E
    have hQ : IsTmSyn InBound bud env U v (decKSet H (gPiSyn H bud env U v S F)) Q := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro Δ ef ⟨E, hE, hef⟩; exact ⟨E, hE, hef⟩
      · rintro Δ pre ef ⟨E, hE, hef⟩
        exact ⟨E.liftN pre.length 0, hPiTySyn.2.1 Δ pre E hE, IsDefEqB.weakenN hcl hef⟩
      · rintro Δ1 Δ2 ef hcc ⟨E, hE, hef⟩
        exact ⟨E, hPiTySyn.2.2.1 _ _ _ hcc hE, isDefEqB_ctxConvB hcl hcc hef⟩
      · rintro Δ ef1 ef2 ⟨E1, hE1, h1⟩ ⟨E2, hE2, h2⟩ E hE
        have hBim : InBound ((VLevel.imax u w).eval v) := by rw [him0]; exact H.inBound_zero
        have h1' := (hPiTySyn.2.2.2.1 _ _ _ hE1 hE).transfer_isDefEqB hBim h1
        have h2' := (hPiTySyn.2.2.2.1 _ _ _ hE2 hE).transfer_isDefEqB hBim h2
        obtain ⟨l', hwf', heq', hET⟩ := (hPiTySyn.1 _ _ hE).hasType_l
        have hl'0 : l'.Equiv .zero := VLevel.equiv_trans (VLevel.equiv_symm heq') himEq0
        have hBs' : InBound ((VLevel.succ l').eval v) := by
          change InBound (l'.eval v + 1); rw [hl'0 v]; exact H.inBound_one
        have hE0 : HasTypeB InBound bud env U v Δ E (.sort .zero) :=
          .defeq hBs' (.sortDF hwf' trivial hl'0 hBs') hET
        exact .proofIrrel hE0 h1' h2'
      · rintro Δ ef1 ef2 _ ⟨E, hE, h12⟩; exact ⟨E, hE, IsDefEqB.refl_r h12⟩
    have hGtPi : IsGTypeAt H bud env U v (.imax u w) (gPi H bud env U v S F) := by
      unfold gPi; dsimp only; rw [ite_eq_left hallP]
      refine ⟨⟨hwu, hww⟩, true, _, gPiSyn H bud env U v S F, H.singleton H.empty,
        H.rawLam (H.singleton H.empty) (fun _ => encKSet H Q),
        H.rawLam (H.powerset (encBaseW H)) (fun _ => H.empty), H.empty,
        by rw [hPiLvl], htag1, encKSet_mem_powerset H _, hPiTySyn, H.mem_singleton.mpr rfl,
        ?_, ?_, ?_, ?_⟩
      · intro _; refine ⟨him0, htag0, rfl, ?_, rfl, rfl⟩
        exact H.rawLam_congr fun _ _ =>
          (H.rawApp_rawLam (f := fun _ => encKSet H Q) (H.mem_singleton.mpr rfl)).symm
      · intro hf; cases hf
      · intro x hx; rw [H.rawApp_rawLam hx]
        refine ⟨encKSet_mem_powerset H Q, ?_⟩
        have hEq : decKSet H (encKSet H Q) = Q := by
          funext Δ e; exact propext (decKSet_encKSet H Q Δ e)
        rw [hEq]; exact hQ
      · intro φ hφ; rw [H.rawApp_rawLam hφ]
        refine ⟨H.mem_singleton.mpr rfl, fun hTm Δ e he => ?_⟩
        rw [H.rawApp_rawLam (H.mem_singleton.mpr rfl), decKSet_encKSet]
        exact hTm.1 Δ e he
    exact ⟨hGtPi, (mem_gSortCar_zero_iff H bud env U v him0).mpr hGtPi⟩
  · -- Non-`Prop` case (`w.eval v ≠ 0`): `(.imax u w).eval v = max (u.eval v) (w.eval v)`!
    have himEq : (VLevel.imax u w).eval v = max (u.eval v) (w.eval v) := by
      simp [VLevel.eval, hzw]
    have himGe1 : 1 ≤ (VLevel.imax u w).eval v := by rw [himEq]; omega
    have himNz : (VLevel.imax u w).eval v ≠ 0 := by omega
    have hBim : InBound ((VLevel.imax u w).eval v) := by
      rw [himEq]
      by_cases hle : u.eval v ≤ w.eval v
      · rwa [Nat.max_eq_right hle]
      · rwa [Nat.max_eq_left (by omega)]
    have hnotAllP : ¬ ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x) := by
      intro hall
      have hFx := hGF ptS hptS
      exact hzw (((hFx.isProp_iff H bud env U v).mp (hall ptS (hcarSeq ▸ hptS)).2))
    -- Universe membership in `H.U ((.imax u w).eval v)`!
    have hGum := H.groth_U ((VLevel.imax u w).eval v) himGe1 hBim
    have hcarS_U : H.mem (gEffCar H bud env U v S)
        (H.U ((VLevel.imax u w).eval v) himGe1 hBim) := by
      rw [hcarSeq]
      by_cases hzu : u.eval v = 0
      · cases isPS with
        | false => exact False.elim ((hNPS rfl).1 hzu)
        | true => rw [(hPS rfl).2.2.1]; exact hGum.singleton_mem hGum.2.1
      · have hcu := ((mem_gSortCar_pos_iff H bud env U v hzu hBu).mp hS).2.2
        rw [hSeq, gCar_gType] at hcu
        exact H.U_mono (by omega) (by rw [himEq]; omega) hBu hBim hcu
    have hcarF_U : ∀ x, H.mem x (gEffCar H bud env U v S) →
        H.mem (gEffCar H bud env U v (F x)) (H.U ((VLevel.imax u w).eval v) himGe1 hBim) := by
      intro x hx
      have hFx := hF x hx
      have hGTF : IsGType H bud env U v (F x) :=
        Or.inl ⟨w, hBw, mem_gSortCar_isGTypeAt H bud env U v hFx⟩
      rw [gEffCar_of_isGType H bud env U v hGTF]
      have hcu := ((mem_gSortCar_pos_iff H bud env U v hzw hBw).mp hFx).2.2
      exact H.U_mono (by omega) (by rw [himEq]; omega) hBw hBim hcu
    let carPi := H.rawPi (gEffCar H bud env U v S) (fun x => gEffCar H bud env U v (F x))
    have hcarPi_U : H.mem carPi (H.U ((VLevel.imax u w).eval v) himGe1 hBim) :=
      hGum.rawPi_mem hcarS_U hcarF_U
    have hptPi_mem : H.mem (H.rawLam (gEffCar H bud env U v S) fun x => gEffPt H bud env U v (F x))
        carPi := H.rawLam_mem_rawPi fun x _ => gEffPt_mem H bud env U v hcl hvPos (F x)
    have hptPi_U := hGum.1 _ _ hptPi_mem hcarPi_U
    have hrelPi_U : H.mem (H.rawLam carPi fun f => gPiRel H bud env U v S F f)
        (H.U ((VLevel.imax u w).eval v) himGe1 hBim) :=
      hGum.rawLam_mem hcarPi_U fun f _ =>
        H.U_mono (Nat.le_refl 1) himGe1 H.inBound_one hBim (encKSet_mem_U1 H _)
    have hP_U := H.U_mono (Nat.le_refl 1) himGe1 H.inBound_one hBim hP1
    have hreflPi_U : H.mem (H.rawLam (H.powerset (encBaseW H)) fun φ =>
        H.rawLam (gEffCar H bud env U v S) fun x =>
          gEffRefl H bud env U v (F x)
            (encKSet H (appTmSyn InBound bud env U v (decKSet H φ)
              (gEffRel H bud env U v S x) (decKSet H (gSyn H (F x))))))
        (H.U ((VLevel.imax u w).eval v) himGe1 hBim) :=
      hGum.rawLam_mem hP_U fun φ _ =>
        hGum.1 _ _ (H.rawLam_mem_rawPi fun x _ =>
          gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H _)) hcarPi_U
    have hGtPi : IsGTypeAt H bud env U v (.imax u w) (gPi H bud env U v S F) := by
      unfold gPi; dsimp only; rw [ite_eq_right hnotAllP]
      refine ⟨⟨hwu, hww⟩, false, _, gPiSyn H bud env U v S F, carPi,
        H.rawLam carPi (fun f => gPiRel H bud env U v S F f),
        H.rawLam (H.powerset (encBaseW H)) (fun φ =>
          H.rawLam (gEffCar H bud env U v S) fun x =>
            gEffRefl H bud env U v (F x)
              (encKSet H (appTmSyn InBound bud env U v (decKSet H φ)
                (gEffRel H bud env U v S x) (decKSet H (gSyn H (F x)))))),
        H.rawLam (gEffCar H bud env U v S) (fun x => gEffPt H bud env U v (F x)),
        by rw [hPiLvl], htag1, encKSet_mem_powerset H _, hPiTySyn, hptPi_mem, ?_, ?_, ?_, ?_⟩
      · intro ht; cases ht
      · intro _; refine ⟨himNz, fun hem => ?_⟩
        have h1 := (H.mem_rawPi.mp hem).2 ptS (hcarSeq ▸ hptS)
        rw [H.rawApp_empty] at h1
        have hnpF : ¬ gEffIsProp H bud env U v (F ptS) := fun hP =>
          hzw (((hGF ptS hptS).isProp_iff H bud env U v).mp hP.2)
        exact not_mem_empty_gEffCar H bud env U v hnpF h1
      · -- `rel` produces `IsTmSyn (gPiSyn S F) (gPiRel S F f)`!
        intro f hf
        rw [H.rawApp_rawLam hf]
        refine ⟨encKSet_mem_powerset H _, ?_⟩
        have hRel_iff : ∀ Δ ef, decKSet H (gPiRel H bud env U v S F f) Δ ef ↔
            (∃ E, decKSet H (gPiSyn H bud env U v S F) Δ E ∧ HasTypeB InBound bud env U v Δ ef E) ∧
            (∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
              CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
              H.mem x (gEffCar H bud env U v S) →
              gEffRel H bud env U v S x Δ' ea →
              gEffRel H bud env U v (F x) (H.rawApp f x) Δ' (.app (ef.liftN pre.length 0) ea)) :=
          fun Δ ef => decKSet_encKSet H _ Δ ef
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro Δ ef hef; exact ((hRel_iff Δ ef).mp hef).1
        · intro Δ pre0 ef hef
          obtain ⟨⟨E, hE, hT⟩, hApp⟩ := (hRel_iff Δ ef).mp hef
          refine (hRel_iff _ _).mpr ⟨⟨E.liftN pre0.length 0, hPiTySyn.2.1 Δ pre0 E hE,
            IsDefEqB.weakenN hcl hT⟩, fun pre Δ' x ea hcc hx hea => ?_⟩
          have h1 := hApp (pre ++ pre0) Δ' x ea (by simpa [List.append_assoc] using hcc) hx hea
          have hL : (ef.liftN pre0.length 0).liftN pre.length 0 =
              ef.liftN (pre ++ pre0).length 0 := by
            rw [VExpr.liftN_liftN_same]; simp [List.length_append, Nat.add_comm]
          rwa [hL]
        · intro Δ1 Δ2 ef hcc12 hef
          obtain ⟨⟨E, hE, hT⟩, hApp⟩ := (hRel_iff Δ1 ef).mp hef
          refine (hRel_iff _ _).mpr ⟨⟨E, hPiTySyn.2.2.1 _ _ _ hcc12 hE,
            isDefEqB_ctxConvB hcl hcc12 hT⟩, fun pre Δ' x ea hcc hx hea =>
              hApp pre Δ' x ea (.trans (hcc12.append_left pre) hcc) hx hea⟩
        · -- Coherence via `IsDefEqB.eta`!
          intro Δ ef1 ef2 h1 h2 E hE
          obtain ⟨⟨E1, hE1, hT1⟩, hApp1⟩ := (hRel_iff Δ ef1).mp h1
          obtain ⟨⟨E2, hE2, hT2⟩, hApp2⟩ := (hRel_iff Δ ef2).mp h2
          obtain ⟨A, B, hA, hB, hEPi⟩ := (hPiSyn_iff Δ E).mp hE
          have hT1Pi : HasTypeB InBound bud env U v Δ ef1 (.forallE A B) :=
            (TyEqGen.trans (hPiTySyn.2.2.2.1 Δ E1 E hE1 hE) hEPi).transfer_isDefEqB hBim hT1
          have hT2Pi : HasTypeB InBound bud env U v Δ ef2 (.forallE A B) :=
            (TyEqGen.trans (hPiTySyn.2.2.2.1 Δ E2 E hE2 hE) hEPi).transfer_isDefEqB hBim hT2
          obtain ⟨x0, hx0, hbv0⟩ := hGenVar hA
          have ha1 := hApp1 [A] (A :: Δ) x0 (.bvar 0) (.refl _) (hcarSeq ▸ hx0) hbv0
          have ha2 := hApp2 [A] (A :: Δ) x0 (.bvar 0) (.refl _) (hcarSeq ▸ hx0) hbv0
          simp only [List.length_singleton] at ha1 ha2
          rw [gPiBodySyn, decKSet_encKSet] at hB
          have hB' := hB [A] (A :: Δ) x0 (.bvar 0) (.refl _) (hcarSeq ▸ hx0) hbv0
          simp only [List.length_singleton, vExpr_liftN_1_1_inst_bvar0] at hB'
          have hGF0 := hGF x0 hx0
          have hGTF0 : IsGType H bud env U v (F x0) := Or.inl ⟨w, hBw, hGF0⟩
          obtain ⟨_, _, _, synF, carF, relF, _, _, hFeq, _, _, _, _, _, _, hrelF, _⟩ := hGF0
          rw [gEffRel_of_isGType H bud env U v hGTF0, hFeq, gRelMap_gType] at ha1 ha2
          rw [hFeq, gSyn_gType] at hB'
          have hfx_mem : H.mem (H.rawApp f x0) carF := by
            have := (H.mem_rawPi.mp hf).2 x0 (hcarSeq ▸ hx0)
            rwa [gEffCar_of_isGType H bud env U v hGTF0, hFeq, gCar_gType] at this
          have hAppEq : IsDefEqB InBound bud env U v (A :: Δ)
              (.app (ef1.liftN 1 0) (.bvar 0)) (.app (ef2.liftN 1 0) (.bvar 0)) B :=
            (hrelF _ hfx_mem).2.2.2.2.1 (A :: Δ) _ _ ha1 ha2 B hB'
          obtain ⟨u', _, hequ', hATy⟩ := (hTyS.1 Δ A hA).hasType_l
          have hBu' : InBound (u'.eval v) := hequ' v ▸ hBu
          have hLamEq : IsDefEqB InBound bud env U v Δ
              (.lam A (.app (ef1.liftN 1 0) (.bvar 0)))
              (.lam A (.app (ef2.liftN 1 0) (.bvar 0))) (.forallE A B) :=
            .lamDF hBu' hATy hAppEq
          have hEta1 : IsDefEqB InBound bud env U v Δ
              (.lam A (.app (ef1.liftN 1 0) (.bvar 0))) ef1 (.forallE A B) :=
            .eta hBu' hT1Pi hATy
          have hEta2 : IsDefEqB InBound bud env U v Δ
              (.lam A (.app (ef2.liftN 1 0) (.bvar 0))) ef2 (.forallE A B) :=
            .eta hBu' hT2Pi hATy
          exact hEPi.symm.transfer_isDefEqB hBim (.trans (.symm hEta1) (.trans hLamEq hEta2))
        · -- Conversion closure!
          rintro Δ ef1 ef2 h1 ⟨E, hE, h12⟩
          obtain ⟨_, hApp1⟩ := (hRel_iff Δ ef1).mp h1
          refine (hRel_iff Δ ef2).mpr ⟨⟨E, hE, IsDefEqB.refl_r h12⟩, ?_⟩
          intro pre Δ' x ea hcc hx hea
          have hA1 := hApp1 pre Δ' x ea hcc hx hea
          have hE' : decKSet H (gPiSyn H bud env U v S F) Δ' (E.liftN pre.length 0) :=
            hPiTySyn.2.2.1 _ _ _ hcc (hPiTySyn.2.1 Δ pre E hE)
          obtain ⟨A', B', hA', hB', hEPi'⟩ := (hPiSyn_iff Δ' _).mp hE'
          have h12' : IsDefEqB InBound bud env U v Δ'
              (ef1.liftN pre.length 0) (ef2.liftN pre.length 0) (.forallE A' B') :=
            hEPi'.transfer_isDefEqB hBim (isDefEqB_ctxConvB hcl hcc (IsDefEqB.weakenN hcl h12))
          have heaTy : HasTypeB InBound bud env U v Δ' ea A' := by
            rw [hRelS_iff] at hea
            exact isTmSyn_hasType_all InBound bud env U v hBu hTyS
              (hrelS x (hcarSeq ▸ hx)).2 hea hA'
          have hApp12 : IsDefEqB InBound bud env U v Δ'
              (.app (ef1.liftN pre.length 0) ea) (.app (ef2.liftN pre.length 0) ea)
              (B'.inst ea 0) :=
            .appDF h12' heaTy
          rw [gPiBodySyn, decKSet_encKSet] at hB'
          have hBa := hB' [] Δ' x ea (.refl _) hx hea
          simp only [List.length_nil, VExpr.liftN_zero] at hBa
          have hGFx := hGF x (hcarSeq ▸ hx)
          have hGTFx : IsGType H bud env U v (F x) := Or.inl ⟨w, hBw, hGFx⟩
          obtain ⟨_, _, _, synF, carF, relF, _, _, hFeq, _, _, _, _, _, _, hrelF, _⟩ := hGFx
          rw [gEffRel_of_isGType H bud env U v hGTFx, hFeq, gRelMap_gType] at hA1 ⊢
          rw [hFeq, gSyn_gType] at hBa
          have hfx_mem : H.mem (H.rawApp f x) carF := by
            have := (H.mem_rawPi.mp hf).2 x hx
            rwa [gEffCar_of_isGType H bud env U v hGTFx, hFeq, gCar_gType] at this
          exact (hrelF _ hfx_mem).2.2.2.2.2 Δ' _ _ hA1 ⟨B'.inst ea 0, hBa, hApp12⟩
      · -- `reflFn` closure!
        intro φ hφ
        rw [H.rawApp_rawLam hφ]
        have hfMem : H.mem (H.rawLam (gEffCar H bud env U v S) fun x =>
            gEffRefl H bud env U v (F x)
              (encKSet H (appTmSyn InBound bud env U v (decKSet H φ)
                (gEffRel H bud env U v S x) (decKSet H (gSyn H (F x)))))) carPi :=
          H.rawLam_mem_rawPi fun x _ =>
            gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H _)
        refine ⟨hfMem, fun hTm Δ ef hef => ?_⟩
        rw [H.rawApp_rawLam hfMem, gPiRel, decKSet_encKSet]
        refine ⟨hTm.1 Δ ef hef, fun pre Δ' x ea hcc hx hea => ?_⟩
        rw [H.rawApp_rawLam hx]
        -- Show `appTmSyn` satisfies `IsTmSyn (gSyn (F x))`!
        let Qapp := appTmSyn InBound bud env U v (decKSet H φ)
          (gEffRel H bud env U v S x) (decKSet H (gSyn H (F x)))
        have hGFx := hGF x (hcarSeq ▸ hx)
        have hGTFx : IsGType H bud env U v (F x) := Or.inl ⟨w, hBw, hGFx⟩
        obtain ⟨_, _, _, synF, carF, relF, reflF, _, hFeq, _, _, hTyF, _, _, _, hrelF,
          hreflF⟩ := hGFx
        have hTmApp : IsTmSyn InBound bud env U v (decKSet H synF) Qapp := by
          have hTmS : IsTmSyn InBound bud env U v (decKSet H synS) (gEffRel H bud env U v S x) := by
            have hEq : gEffRel H bud env U v S x = decKSet H (H.rawApp relS x) := by
              funext Δ0 e0; exact propext (hRelS_iff x Δ0 e0)
            rw [hEq]; exact (hrelS x (hcarSeq ▸ hx)).2
          have hSynFeq : decKSet H (gSyn H (F x)) = decKSet H synF := by rw [hFeq, gSyn_gType]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rintro Δ0 e ⟨ef0, ea0, R, _, _, hR, he⟩
            exact ⟨R, hSynFeq ▸ hR, IsDefEqB.refl_l he⟩
          · rintro Δ0 pre' e ⟨ef0, ea0, R, hef0, hea0, hR, he⟩
            exact ⟨ef0.liftN pre'.length 0, ea0.liftN pre'.length 0, R.liftN pre'.length 0,
              hTm.2.1 Δ0 pre' ef0 hef0, hTmS.2.1 Δ0 pre' ea0 hea0,
              hSynFeq.symm ▸ hTyF.2.1 Δ0 pre' R (hSynFeq ▸ hR),
              by simpa [VExpr.liftN] using IsDefEqB.weakenN (Δ := pre') hcl he⟩
          · rintro Δ1 Δ2 e hcc12 ⟨ef0, ea0, R, hef0, hea0, hR, he⟩
            exact ⟨ef0, ea0, R, hTm.2.2.1 _ _ _ hcc12 hef0, hTmS.2.2.1 _ _ _ hcc12 hea0,
              hSynFeq.symm ▸ hTyF.2.2.1 _ _ _ hcc12 (hSynFeq ▸ hR),
              isDefEqB_ctxConvB hcl hcc12 he⟩
          · rintro Δ0 e1 e2 ⟨ef1, ea1, R1, hef1, hea1, hR1, he1⟩
              ⟨ef2, ea2, R2, hef2, hea2, hR2, he2⟩ R0 hR0
            obtain ⟨E0, hE0, _⟩ := hTm.1 Δ0 ef1 hef1
            obtain ⟨A0, B0, hA0, hB0, hEPi0⟩ := (hPiSyn_iff Δ0 E0).mp hE0
            have hE0' : decKSet H (gPiSyn H bud env U v S F) Δ0 (.forallE A0 B0) :=
              hPiTySyn.2.2.2.2 Δ0 E0 (.forallE A0 B0) hE0 hEPi0
            have hf12 : IsDefEqB InBound bud env U v Δ0 ef1 ef2 (.forallE A0 B0) :=
              hTm.2.2.2.1 Δ0 ef1 ef2 hef1 hef2 (.forallE A0 B0) hE0'
            have ha12 : IsDefEqB InBound bud env U v Δ0 ea1 ea2 A0 :=
              hTmS.2.2.2.1 Δ0 ea1 ea2 hea1 hea2 A0 hA0
            have happ12 : IsDefEqB InBound bud env U v Δ0 (.app ef1 ea1) (.app ef2 ea2)
                (B0.inst ea1 0) := .appDF hf12 ha12
            rw [gPiBodySyn, decKSet_encKSet] at hB0
            have hBa1 := hB0 [] Δ0 x ea1 (.refl _) hx hea1
            simp only [List.length_nil, VExpr.liftN_zero, hFeq, gSyn_gType] at hBa1
            have he1' := (hTyF.2.2.2.1 Δ0 R1 R0 (hSynFeq ▸ hR1) hR0).transfer_isDefEqB hBw he1
            have he2' := (hTyF.2.2.2.1 Δ0 R2 R0 (hSynFeq ▸ hR2) hR0).transfer_isDefEqB hBw he2
            have happ12' :=
              (hTyF.2.2.2.1 Δ0 (B0.inst ea1 0) R0 hBa1 hR0).transfer_isDefEqB hBw happ12
            exact .trans he1' (.trans happ12' (.symm he2'))
          · rintro Δ0 e1 e2 ⟨ef0, ea0, R, hef0, hea0, hR, he1⟩ ⟨R0, hR0, h12⟩
            have h12' := (hTyF.2.2.2.1 Δ0 R0 R hR0 (hSynFeq ▸ hR)).transfer_isDefEqB hBw h12
            exact ⟨ef0, ea0, R, hef0, hea0, hR, .trans (.symm h12') he1⟩
        -- Show `.app (ef.liftN pre.length 0) ea ∈ Qapp Δ'`!
        have hef' : decKSet H φ Δ' (ef.liftN pre.length 0) :=
          hTm.2.2.1 _ _ _ hcc (hTm.2.1 Δ pre ef hef)
        obtain ⟨E', hE', hTef'⟩ := hTm.1 Δ' _ hef'
        obtain ⟨A', B', hA', hB', hEPi'⟩ := (hPiSyn_iff Δ' E').mp hE'
        have hTefPi : HasTypeB InBound bud env U v Δ' (ef.liftN pre.length 0) (.forallE A' B') :=
          hEPi'.transfer_isDefEqB hBim hTef'
        have heaTy : HasTypeB InBound bud env U v Δ' ea A' := by
          rw [hRelS_iff] at hea
          exact isTmSyn_hasType_all InBound bud env U v hBu hTyS
            (hrelS x (hcarSeq ▸ hx)).2 hea hA'
        rw [gPiBodySyn, decKSet_encKSet] at hB'
        have hBa' := hB' [] Δ' x ea (.refl _) hx hea
        simp only [List.length_nil, VExpr.liftN_zero] at hBa'
        have hMemQapp : Qapp Δ' (.app (ef.liftN pre.length 0) ea) :=
          ⟨ef.liftN pre.length 0, ea, B'.inst ea 0, hef', hea, hBa', .appDF hTefPi heaTy⟩
        have hEqDec : decKSet H (encKSet H Qapp) = Qapp := by
          funext Δ0 e0; exact propext (decKSet_encKSet H Qapp Δ0 e0)
        have hres := (hreflF (encKSet H Qapp) (encKSet_mem_powerset H Qapp)).2
          (hEqDec.symm ▸ hTmApp) Δ' _ ((decKSet_encKSet H Qapp _ _).mpr hMemQapp)
        change gEffRel H bud env U v (F x) (gEffRefl H bud env U v (F x) (encKSet H Qapp)) Δ' _
        generalize encKSet H Qapp = qapp at hres ⊢
        rw [gEffRel_of_isGType H bud env U v hGTFx, gEffRefl_of_isGType H bud env U v hGTFx,
          hFeq, gRelMap_gType, gReflMap_gType]
        exact hres
    have hPiMemU : H.mem (gPi H bud env U v S F) (H.U ((VLevel.imax u w).eval v) himGe1 hBim) := by
      unfold gPi; dsimp only; rw [ite_eq_right hnotAllP]
      exact gType_mem_U H
        (H.U_mono (Nat.le_refl 1) himGe1 H.inBound_one hBim htag1)
        (H.U_mono (Nat.le_refl 1) himGe1 H.inBound_one hBim (encLvlSet_mem_U1 H _))
        (H.U_mono (Nat.le_refl 1) himGe1 H.inBound_one hBim (encKSet_mem_U1 H _))
        hcarPi_U hrelPi_U hreflPi_U hptPi_U
    have hCarMemU : H.mem (gCar H (gPi H bud env U v S F))
        (H.U ((VLevel.imax u w).eval v) himGe1 hBim) := by
      unfold gPi; dsimp only; rw [ite_eq_right hnotAllP, gCar_gType]; exact hcarPi_U
    exact ⟨hGtPi, (mem_gSortCar_pos_iff H bud env U v himNz hBim).mpr ⟨hGtPi, hPiMemU, hCarMemU⟩⟩

/-- Glued λ-abstraction and application (matching `TaggedDepthModel` / `DepthModel`!). -/
@[expose] noncomputable def gLam (S : H.Val) (b : H.Val → H.Val) : H.Val :=
  @ite _ (∀ x, H.mem x (gEffCar H bud env U v S) → b x = H.empty)
    (Classical.propDecidable _) H.empty (H.rawLam (gEffCar H bud env U v S) b)

@[expose] noncomputable def gApp (f a : H.Val) : H.Val :=
  @ite _ (f = H.empty) (Classical.propDecidable _) H.empty (H.rawApp f a)

theorem gLam_congr {S : H.Val} {b1 b2 : H.Val → H.Val}
    (h : ∀ x, H.mem x (gEffCar H bud env U v S) → b1 x = b2 x) :
    gLam H bud env U v S b1 = gLam H bud env U v S b2 := by
  unfold gLam
  by_cases h1 : ∀ x, H.mem x (gEffCar H bud env U v S) → b1 x = H.empty
  · rw [ite_eq_left h1, ite_eq_left (fun x hx => (h x hx).symm.trans (h1 x hx))]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 fun x hx => (h x hx).trans (h2 x hx))]
    exact H.rawLam_congr h

theorem gApp_gLam {S a : H.Val} {b : H.Val → H.Val}
    (ha : H.mem a (gEffCar H bud env U v S)) :
    gApp H (gLam H bud env U v S b) a = b a := by
  unfold gLam gApp
  by_cases hall : ∀ x, H.mem x (gEffCar H bud env U v S) → b x = H.empty
  · rw [ite_eq_left hall, ite_eq_left rfl]; exact (hall a ha).symm
  · rw [ite_eq_right hall]
    have ⟨x0, hx0, hbx⟩ : ∃ x, H.mem x (gEffCar H bud env U v S) ∧ b x ≠ H.empty := by
      apply Classical.byContradiction; intro hn; apply hall
      intro x hx; apply Classical.byContradiction; intro hne; exact hn ⟨x, hx, hne⟩
    have hne : H.rawLam (gEffCar H bud env U v S) b ≠ H.empty := fun h0 => by
      have h1 := H.rawApp_rawLam hx0 (f := b)
      rw [h0, H.rawApp_empty] at h1; exact hbx h1.symm
    rw [ite_eq_right hne, H.rawApp_rawLam ha]

theorem gLam_mem_gPi {u w : VLevel} {S : H.Val} {F b : H.Val → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hwu : u.WF U) (hww : w.WF U) (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hS : H.mem S (gSortCar H bud env U v u))
    (hF : ∀ x, H.mem x (gEffCar H bud env U v S) → H.mem (F x) (gSortCar H bud env U v w))
    (hb : ∀ x, H.mem x (gEffCar H bud env U v S) → H.mem (b x) (gEffCar H bud env U v (F x))) :
    H.mem (gLam H bud env U v S b) (gEffCar H bud env U v (gPi H bud env U v S F)) := by
  have ⟨hGPi, _⟩ := gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hS hF
  have hBim : InBound ((VLevel.imax u w).eval v) := inBound_imax H hBu hBw
  rw [gEffCar_of_isGType H bud env U v (Or.inl ⟨.imax u w, hBim, hGPi⟩)]
  unfold gPi gLam; dsimp only
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
  · rw [ite_eq_left hp, gCar_gType]
    have hall : ∀ x, H.mem x (gEffCar H bud env U v S) → b x = H.empty := fun x hx => by
      have hm := hb x hx
      rw [(gEffCar_of_gEffIsProp H bud env U v (hp x hx)).1, H.mem_singleton] at hm; exact hm
    rw [ite_eq_left hall, H.mem_singleton]
  · rw [ite_eq_right hp, gCar_gType]
    have ⟨x0, hx0, hnp0⟩ :
        ∃ x, H.mem x (gEffCar H bud env U v S) ∧ ¬ gEffIsProp H bud env U v (F x) := by
      apply Classical.byContradiction; intro hn; apply hp
      intro x hx; apply Classical.byContradiction; intro hnp; exact hn ⟨x, hx, hnp⟩
    have hnotAll : ¬ ∀ x, H.mem x (gEffCar H bud env U v S) → b x = H.empty := fun hall =>
      not_mem_empty_gEffCar H bud env U v hnp0 (hall x0 hx0 ▸ hb x0 hx0)
    rw [ite_eq_right hnotAll]
    exact H.rawLam_mem_rawPi hb

theorem gApp_mem_gPi {u w : VLevel} {S f a : H.Val} {F : H.Val → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hwu : u.WF U) (hww : w.WF U) (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hS : H.mem S (gSortCar H bud env U v u))
    (hF : ∀ x, H.mem x (gEffCar H bud env U v S) → H.mem (F x) (gSortCar H bud env U v w))
    (hf : H.mem f (gEffCar H bud env U v (gPi H bud env U v S F)))
    (ha : H.mem a (gEffCar H bud env U v S)) :
    H.mem (gApp H f a) (gEffCar H bud env U v (F a)) := by
  have ⟨hGPi, _⟩ := gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hS hF
  have hBim : InBound ((VLevel.imax u w).eval v) := inBound_imax H hBu hBw
  rw [gEffCar_of_isGType H bud env U v (Or.inl ⟨.imax u w, hBim, hGPi⟩)] at hf
  unfold gPi at hf; dsimp only at hf; unfold gApp
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
  · rw [ite_eq_left hp, gCar_gType, H.mem_singleton] at hf
    rw [ite_eq_left hf, (gEffCar_of_gEffIsProp H bud env U v (hp a ha)).1, H.mem_singleton]
  · rw [ite_eq_right hp, gCar_gType] at hf
    have ⟨x0, hx0, hnp0⟩ :
        ∃ x, H.mem x (gEffCar H bud env U v S) ∧ ¬ gEffIsProp H bud env U v (F x) := by
      apply Classical.byContradiction; intro hn; apply hp
      intro x hx; apply Classical.byContradiction; intro hnp; exact hn ⟨x, hx, hnp⟩
    have hfne : f ≠ H.empty := fun h0 => by
      have h1 := (H.mem_rawPi.mp hf).2 x0 hx0; rw [h0, H.rawApp_empty] at h1
      exact not_mem_empty_gEffCar H bud env U v hnp0 h1
    rw [ite_eq_right hfne]
    exact (H.mem_rawPi.mp hf).2 a ha

theorem gLam_gApp_eta {u w : VLevel} {S f : H.Val} {F : H.Val → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hwu : u.WF U) (hww : w.WF U) (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hS : H.mem S (gSortCar H bud env U v u))
    (hF : ∀ x, H.mem x (gEffCar H bud env U v S) → H.mem (F x) (gSortCar H bud env U v w))
    (hf : H.mem f (gEffCar H bud env U v (gPi H bud env U v S F))) :
    gLam H bud env U v S (fun x => gApp H f x) = f := by
  have ⟨hGPi, _⟩ := gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hS hF
  have hBim : InBound ((VLevel.imax u w).eval v) := inBound_imax H hBu hBw
  rw [gEffCar_of_isGType H bud env U v (Or.inl ⟨.imax u w, hBim, hGPi⟩)] at hf
  unfold gPi at hf; dsimp only at hf; unfold gLam
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
  · rw [ite_eq_left hp, gCar_gType, H.mem_singleton] at hf
    subst hf; rw [ite_eq_left (fun _ _ => by simp [gApp])]
  · rw [ite_eq_right hp, gCar_gType] at hf
    have ⟨x0, hx0, hnp0⟩ :
        ∃ x, H.mem x (gEffCar H bud env U v S) ∧ ¬ gEffIsProp H bud env U v (F x) := by
      apply Classical.byContradiction; intro hn; apply hp
      intro x hx; apply Classical.byContradiction; intro hnp; exact hn ⟨x, hx, hnp⟩
    have hfne : f ≠ H.empty := fun h0 => by
      have h1 := (H.mem_rawPi.mp hf).2 x0 hx0; rw [h0, H.rawApp_empty] at h1
      exact not_mem_empty_gEffCar H bud env U v hnp0 h1
    have hnotAll : ¬ ∀ x, H.mem x (gEffCar H bud env U v S) → gApp H f x = H.empty := fun hall => by
      have h1 := hall x0 hx0; unfold gApp at h1; rw [ite_eq_right hfne] at h1
      exact not_mem_empty_gEffCar H bud env U v hnp0 (h1 ▸ (H.mem_rawPi.mp hf).2 x0 hx0)
    rw [ite_eq_right hnotAll]
    have hcongr : H.rawLam (gEffCar H bud env U v S) (fun x => gApp H f x) =
        H.rawLam (gEffCar H bud env U v S) (fun x => H.rawApp f x) :=
      H.rawLam_congr fun x _ => by unfold gApp; rw [ite_eq_right hfne]
    rw [hcongr]; exact H.rawLam_rawApp hf

/-- Syntactic relation introduction for `gLam` in `gPi S F`! -/
theorem gEffRel_gPi_intro {u w : VLevel} {S f : H.Val} {F : H.Val → H.Val}
    {Δ : List VExpr} {ef : VExpr}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hwu : u.WF U) (hww : w.WF U) (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hS : H.mem S (gSortCar H bud env U v u))
    (hF : ∀ x, H.mem x (gEffCar H bud env U v S) → H.mem (F x) (gSortCar H bud env U v w))
    (hf : H.mem f (gEffCar H bud env U v (gPi H bud env U v S F)))
    (hTy : ∃ E, decKSet H (gPiSyn H bud env U v S F) Δ E ∧ HasTypeB InBound bud env U v Δ ef E)
    (hApp : ∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      H.mem x (gEffCar H bud env U v S) →
      gEffRel H bud env U v S x Δ' ea →
      gEffRel H bud env U v (F x) (gApp H f x) Δ' (.app (ef.liftN pre.length 0) ea)) :
    gEffRel H bud env U v (gPi H bud env U v S F) f Δ ef := by
  have ⟨hGPi, _⟩ := gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hS hF
  have hBim : InBound ((VLevel.imax u w).eval v) := inBound_imax H hBu hBw
  have hGTPi : IsGType H bud env U v (gPi H bud env U v S F) := Or.inl ⟨.imax u w, hBim, hGPi⟩
  rw [gEffCar_of_isGType H bud env U v hGTPi] at hf
  rw [gEffRel_of_isGType H bud env U v hGTPi]
  unfold gPi at hf ⊢; dsimp only at hf ⊢
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
  · rw [ite_eq_left hp, gCar_gType, H.mem_singleton] at hf
    rw [ite_eq_left hp, gRelMap_gType, hf, H.rawApp_rawLam (H.mem_singleton.mpr rfl),
      decKSet_encKSet]
    exact hTy
  · rw [ite_eq_right hp, gCar_gType] at hf
    rw [ite_eq_right hp, gRelMap_gType, H.rawApp_rawLam hf, gPiRel, decKSet_encKSet]
    have ⟨x0, hx0, hnp0⟩ :
        ∃ x, H.mem x (gEffCar H bud env U v S) ∧ ¬ gEffIsProp H bud env U v (F x) := by
      apply Classical.byContradiction; intro hn; apply hp
      intro x hx; apply Classical.byContradiction; intro hnp; exact hn ⟨x, hx, hnp⟩
    have hfne : f ≠ H.empty := fun h0 => by
      have h1 := (H.mem_rawPi.mp hf).2 x0 hx0; rw [h0, H.rawApp_empty] at h1
      exact not_mem_empty_gEffCar H bud env U v hnp0 h1
    refine ⟨hTy, fun pre Δ' x ea hcc hx hea => ?_⟩
    have h1 := hApp pre Δ' x ea hcc hx hea
    unfold gApp at h1; rwa [ite_eq_right hfne] at h1

/-- Syntactic relation elimination for `gApp` in `gPi S F`! -/
theorem gEffRel_gPi_elim {u w : VLevel} {S f a : H.Val} {F : H.Val → H.Val}
    {Δ : List VExpr} {ef ea : VExpr}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hwu : u.WF U) (hww : w.WF U) (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hS : H.mem S (gSortCar H bud env U v u))
    (hF : ∀ x, H.mem x (gEffCar H bud env U v S) → H.mem (F x) (gSortCar H bud env U v w))
    (hf : H.mem f (gEffCar H bud env U v (gPi H bud env U v S F)))
    (ha : H.mem a (gEffCar H bud env U v S))
    (hRelF : gEffRel H bud env U v (gPi H bud env U v S F) f Δ ef)
    (hRelA : gEffRel H bud env U v S a Δ ea) :
    gEffRel H bud env U v (F a) (gApp H f a) Δ (.app ef ea) := by
  have ⟨hGPi, _⟩ := gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hS hF
  have hBim : InBound ((VLevel.imax u w).eval v) := inBound_imax H hBu hBw
  have hGTPi : IsGType H bud env U v (gPi H bud env U v S F) := Or.inl ⟨.imax u w, hBim, hGPi⟩
  rw [gEffCar_of_isGType H bud env U v hGTPi] at hf
  rw [gEffRel_of_isGType H bud env U v hGTPi] at hRelF
  unfold gPi at hf hRelF; dsimp only at hf hRelF
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
  · rw [ite_eq_left hp, gCar_gType, H.mem_singleton] at hf
    rw [ite_eq_left hp, gRelMap_gType, hf, H.rawApp_rawLam (H.mem_singleton.mpr rfl),
      decKSet_encKSet] at hRelF
    obtain ⟨E, hE, hTef⟩ := hRelF
    -- Unpack `E ∈ gPiSyn S F Δ` to get `ef : ∀ A B`, `ea : A`, `.app ef ea : B[ea] ∈ gSyn (F a)`!
    unfold gPiSyn at hE; rw [decKSet_encKSet] at hE
    obtain ⟨A, B, l', hA, hB, hl', hEq⟩ := hE
    have hGS := mem_gSortCar_isGTypeAt H bud env U v hS
    have hGTS : IsGType H bud env U v S := Or.inl ⟨u, hBu, hGS⟩
    obtain ⟨_, _, _, synS, carS, relS, _, _, hSeq, _, _, hTyS, _, _, _, hrelS, _⟩ := hGS
    have hcarSeq : gEffCar H bud env U v S = carS := by
      rw [gEffCar_of_isGType H bud env U v hGTS, hSeq, gCar_gType]
    have hTefPi : HasTypeB InBound bud env U v Δ ef (.forallE A B) := by
      have hBl' : InBound (l'.eval v) := by
        unfold gPiLvl at hl'; rw [decLvlSet_encLvlSet] at hl'
        obtain ⟨u', w', hu', hw', heq⟩ := hl'
        rw [hSeq, gLvl_gType, decLvlSet_encLvlSet] at hu'
        have hwa := hw' a ha
        obtain ⟨_, _, _, _, _, _, _, _, hFaeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v (hF a ha)
        rw [hFaeq, gLvl_gType, decLvlSet_encLvlSet] at hwa
        have : l'.eval v = (VLevel.imax u w).eval v := by
          rw [heq v]; simp [VLevel.eval, hu' v, hwa v]
        rw [this]; exact hBim
      exact hEq.transfer_isDefEqB hBl' hTef
    have heaTy : HasTypeB InBound bud env U v Δ ea A := by
      rw [gEffRel_of_isGType H bud env U v hGTS, hSeq, gRelMap_gType] at hRelA
      rw [hSeq, gSyn_gType] at hA
      exact isTmSyn_hasType_all InBound bud env U v hBu hTyS (hrelS a (hcarSeq ▸ ha)).2 hRelA hA
    have hAppTy : HasTypeB InBound bud env U v Δ (.app ef ea) (B.inst ea 0) := .appDF hTefPi heaTy
    rw [gPiBodySyn, decKSet_encKSet] at hB
    have hBa := hB [] Δ a ea (.refl _) ha hRelA
    simp only [List.length_nil, VExpr.liftN_zero] at hBa
    -- Since `F a` is a `Prop` (`isP = true`), `H.empty ∈ gCar (F a)` and `rel` accepts every term!
    have hGFa := mem_gSortCar_isGTypeAt H bud env U v (hF a ha)
    have hGTFa : IsGType H bud env U v (F a) := Or.inl ⟨w, hBw, hGFa⟩
    obtain ⟨_, isPF, _, synF, carF, relF, reflF, ptF, hFaeq, _, _, hTyF, _, hPF, _, hrelF,
      hreflF⟩ := hGFa
    have hisPF : isPF = true := by
      have := (hp a ha).2; rwa [hFaeq, gIsProp_gType] at this
    subst hisPF
    obtain ⟨hw0, _, hcarF, _, hreflFeq, _⟩ := hPF rfl
    rw [gEffRel_of_isGType H bud env U v hGTFa, hFaeq, gRelMap_gType]
    rw [hFaeq, gSyn_gType] at hBa
    have hAppEq : gApp H f a = H.empty := by unfold gApp; rw [ite_eq_left hf]
    rw [hAppEq]
    -- Use `hreflF` on `φ := fun Δ0 e0 => ∃ R, synF Δ0 R ∧ IsDefEqB Δ0 e0 (.app ef ea) R`?
    -- `hrelF` on `H.empty` already accepts every term via `hreflF` on `Q1` (singleton closure)!
    let Q1 : List VExpr → VExpr → Prop := fun Δ0 e0 =>
      ∃ pre R, CtxConvB InBound bud env U v (pre ++ Δ) Δ0 ∧ decKSet H synF Δ0 R ∧
        IsDefEqB InBound bud env U v Δ0 e0 ((VExpr.app ef ea).liftN pre.length 0) R
    have hQ1 : IsTmSyn InBound bud env U v (decKSet H synF) Q1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro Δ0 e0 ⟨_, R, _, hR, he⟩; exact ⟨R, hR, IsDefEqB.refl_l he⟩
      · rintro Δ0 pre' e0 ⟨pre, R, hcc, hR, he⟩
        refine ⟨pre' ++ pre, R.liftN pre'.length 0,
          by simpa [List.append_assoc] using hcc.append_left pre', hTyF.2.1 Δ0 pre' R hR, ?_⟩
        have hw := IsDefEqB.weakenN (Δ := pre') hcl he
        have hL : ((VExpr.app ef ea).liftN pre.length 0).liftN pre'.length 0 =
            (VExpr.app ef ea).liftN (pre' ++ pre).length 0 := by
          rw [VExpr.liftN_liftN_same]; simp [List.length_append, Nat.add_comm]
        rwa [hL] at hw
      · rintro Δ1 Δ2 e0 hcc12 ⟨pre, R, hcc1, hR, he⟩
        exact ⟨pre, R, .trans hcc1 hcc12, hTyF.2.2.1 _ _ _ hcc12 hR, isDefEqB_ctxConvB hcl hcc12 he⟩
      · rintro Δ0 e1 e2 ⟨pre1, R1, hcc1, hR1, he1⟩ ⟨pre2, R2, hcc2, hR2, he2⟩ R0 hR0
        have hlen : pre1.length = pre2.length := by
          have h1 := hcc1.length_eq; have h2 := hcc2.length_eq
          simp only [List.length_append] at h1 h2; omega
        have he1' := (hTyF.2.2.2.1 Δ0 R1 R0 hR1 hR0).transfer_isDefEqB hBw he1
        have he2' := (hTyF.2.2.2.1 Δ0 R2 R0 hR2 hR0).transfer_isDefEqB hBw he2
        rw [← hlen] at he2'
        exact .trans he1' (.symm he2')
      · rintro Δ0 e1 e2 ⟨pre, R, hcc, hR, he1⟩ ⟨R0, hR0, h12⟩
        have h12' := (hTyF.2.2.2.1 Δ0 R0 R hR0 hR).transfer_isDefEqB hBw h12
        exact ⟨pre, R, hcc, hR, .trans (.symm h12') he1⟩
    have hφ1P := encKSet_mem_powerset H Q1
    have hRefl1 := (hreflF (encKSet H Q1) hφ1P).2
    have hEq1 : decKSet H (encKSet H Q1) = Q1 := by
      funext Δ0 e0; exact propext (decKSet_encKSet H Q1 Δ0 e0)
    have hReflApp : H.rawApp reflF (encKSet H Q1) = H.empty := by
      rw [hreflFeq, H.rawApp_rawLam hφ1P]
    rw [hReflApp] at hRefl1
    exact hRefl1 (hEq1.symm ▸ hQ1) Δ (.app ef ea)
      ((decKSet_encKSet H Q1 _ _).mpr ⟨[], B.inst ea 0, .refl _, hBa,
        by simpa [HasTypeB, VExpr.liftN_zero] using hAppTy⟩)
  · rw [ite_eq_right hp, gCar_gType] at hf
    rw [ite_eq_right hp, gRelMap_gType, H.rawApp_rawLam hf, gPiRel, decKSet_encKSet] at hRelF
    have ⟨x0, hx0, hnp0⟩ :
        ∃ x, H.mem x (gEffCar H bud env U v S) ∧ ¬ gEffIsProp H bud env U v (F x) := by
      apply Classical.byContradiction; intro hn; apply hp
      intro x hx; apply Classical.byContradiction; intro hnp; exact hn ⟨x, hx, hnp⟩
    have hfne : f ≠ H.empty := fun h0 => by
      have h1 := (H.mem_rawPi.mp hf).2 x0 hx0; rw [h0, H.rawApp_empty] at h1
      exact not_mem_empty_gEffCar H bud env U v hnp0 h1
    have h1 := hRelF.2 [] Δ a ea (.refl _) ha hRelA
    simp only [List.length_nil, VExpr.liftN_zero] at h1
    unfold gApp; rwa [ite_eq_right hfne]

end GlueModelSec

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 inBound_imax
#assert_std3 vLevel_eval_eq_zero_iff_equiv_zero
#assert_std3 vExpr_liftN1_inst_bvar
#assert_std3 vExpr_liftN_1_1_inst_bvar0
#assert_std3 TyEqStep
#assert_std3 TyEqGen
#assert_std3 TyEqGen.congr_lvl
#assert_std3 TyEqGen.refl_l
#assert_std3 TyEqGen.refl_r
#assert_std3 TyEqGen.hasType_l
#assert_std3 TyEqGen.liftN
#assert_std3 TyEqGen.weakenN
#assert_std3 TyEqGen.subst
#assert_std3 TyEqGen.transfer_isDefEqB
#assert_std3 TyEqGen.ctxConv_prefix
#assert_std3 TyEqGen.to_isDefEq
#assert_std3 TyEqGen.to_isDefEqB
#assert_std3 TyEqGen.forallE_congr
#assert_std3 CtxConvB
#assert_std3 CtxConvB.length_eq
#assert_std3 CtxConvB.append_left
#assert_std3 CtxConvB.symm
#assert_std3 isDefEqB_ctxConvB
#assert_std3 TyEqGen.ctxConvB
#assert_std3 IsTySyn
#assert_std3 IsTmSyn
#assert_std3 isTySyn_empty
#assert_std3 isTySyn_congr_lvl
#assert_std3 isTmSyn_empty
#assert_std3 isTmSyn_hasType_all
#assert_std3 bvar0TmSyn
#assert_std3 bvar0TmSyn_self
#assert_std3 bvar0TmSyn_congr_ctx
#assert_std3 isTmSyn_bvar0
#assert_std3 bvar0TySyn
#assert_std3 bvar0TySyn_self
#assert_std3 isTySyn_bvar0Ty
#assert_std3 rawBVar0Syn
#assert_std3 appTmSyn
#assert_std3 gSortSyn
#assert_std3 gSortSyn_self
#assert_std3 gSortSyn_congr_lvl
#assert_std3 gSortSyn_to_tyEqGen
#assert_std3 isTySyn_gSortSyn
#assert_std3 isTySyn_of_isTmSyn_gSortSyn
#assert_std3 isTmSyn_gSortSyn_of_isTySyn
#assert_std3 decLvlSet
#assert_std3 decLvlSet_encLvlSet
#assert_std3 encLvlSet_inj
#assert_std3 gUnion
#assert_std3 mem_gUnion_iff
#assert_std3 gUnion_mem_U
#assert_std3 gProd
#assert_std3 mem_gProd_iff
#assert_std3 gProd_mem_U
#assert_std3 gData
#assert_std3 gData_ne_empty
#assert_std3 gData_inj
#assert_std3 gType
#assert_std3 gType_ne_empty
#assert_std3 gData_ne_gType
#assert_std3 gBody
#assert_std3 gIsProp
#assert_std3 gTag
#assert_std3 gLvl
#assert_std3 gSyn
#assert_std3 gCar
#assert_std3 gRelMap
#assert_std3 gReflMap
#assert_std3 gPt
#assert_std3 gBody_gType
#assert_std3 gIsProp_gType
#assert_std3 gTag_gType
#assert_std3 gLvl_gType
#assert_std3 gSyn_gType
#assert_std3 gCar_gType
#assert_std3 gRelMap_gType
#assert_std3 gReflMap_gType
#assert_std3 gPt_gType
#assert_std3 gType_mem_U
#assert_std3 gTagPool0
#assert_std3 gTagPool0_mem_U1
#assert_std3 gPropPool
#assert_std3 gPropPool_mem_U1
#assert_std3 gFallbackCar
#assert_std3 gFallbackCar_mem_U1
#assert_std3 mem_gFallbackCar_iff
#assert_std3 encKSet_mem_powerset
#assert_std3 gDefault
#assert_std3 gDefault_mem_fallback
#assert_std3 IsGTypeAt
#assert_std3 IsGTypeAt.congr_lvl
#assert_std3 IsGTypeAt.mem_gPropPool
#assert_std3 IsGTypeAt.ne_empty
#assert_std3 IsGTypeAt.isProp_iff
#assert_std3 gNeut
#assert_std3 gSyn_gNeut
#assert_std3 isGTypeAt_gNeut
#assert_std3 gSortCar
#assert_std3 mem_gSortCar_zero_iff
#assert_std3 mem_gSortCar_pos_iff
#assert_std3 mem_gSortCar_isGTypeAt
#assert_std3 gSortCar_congr_lvl
#assert_std3 gNeut_mem_gSortCar
#assert_std3 gSortCar_mem_U_succ
#assert_std3 gSort
#assert_std3 gSort_congr_lvl
#assert_std3 gSort_inj_lvl
#assert_std3 isGTypeAt_gSort
#assert_std3 IsGType
#assert_std3 isGType_of_mem_gSortCar
#assert_std3 isGType_gSort
#assert_std3 gEffCar
#assert_std3 gEffPt
#assert_std3 gEffIsProp
#assert_std3 gEffRel
#assert_std3 gEffRefl
#assert_std3 gEffCar_of_isGType
#assert_std3 gEffPt_of_isGType
#assert_std3 gEffRel_of_isGType
#assert_std3 gEffRefl_of_isGType
#assert_std3 gEffCar_gSort
#assert_std3 gEffRel_gSort
#assert_std3 gEffPt_mem
#assert_std3 gEffCar_of_gEffIsProp
#assert_std3 not_mem_empty_gEffCar
#assert_std3 gEffRefl_mem
#assert_std3 gPiLvl
#assert_std3 gPiBodySyn
#assert_std3 gPiSyn
#assert_std3 gPiRel
#assert_std3 gPi
#assert_std3 gPi_congr
#assert_std3 gPi_ne_gSort
#assert_std3 gPi_inj_syn_body
#assert_std3 gSyn_gPi
#assert_std3 gPi_mem_gSortCar_imax
#assert_std3 gLam
#assert_std3 gApp
#assert_std3 gLam_congr
#assert_std3 gApp_gLam
#assert_std3 gLam_mem_gPi
#assert_std3 gApp_mem_gPi
#assert_std3 gLam_gApp_eta
#assert_std3 gEffRel_gPi_intro
#assert_std3 gEffRel_gPi_elim

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
