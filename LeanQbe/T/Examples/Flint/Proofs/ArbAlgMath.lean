/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Proofs.MagMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Pure Algebraic Ball-Inclusion & Spatial Helpers for `ArfOom` / `Arb` (`Proofs/ArbAlgMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) mathematical soundness and separation-logic bridge library
supporting `Proofs/ArbArfOomCore.lean`, `Proofs/ArfOom.lean`, `Proofs/ArbCore.lean`,
`Proofs/ArbArith.lean`, and `Proofs/ArbTrans.lean`:
1. Exact `cRealPow`, `ArbVal`, `MagWord`, and predicate (`contains_zero`, `is_zero`, `is_positive`,
   `is_negative`, `overlaps`, `gt`, `lt`, `get_unique_fmpz`, `mul_2exp_si`, `abs`, `neg`) lemmas.
2. Certified ball-inclusion theorems for `set_fmpq`, `set_round`, `add_error_mag`, `add`, `sub`,
   `mul`, `sqr`, `div`, `sqrt`, and `pow_ui`.
3. Monotonicity, read-snapshot extraction, aliasing-bundle splitting/rejoining (`ArfUnaryPre`,
   `ArfBinPre`, `ArbUnaryPre`, `ArbBinPre`, `ArbSinCosPre`), `ArbCtxPtrs`, and contiguous
   `mag_t` / `arb_t` scratch-array carving/merging helpers.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

public section

theorem creal_add_le_add {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)

theorem creal_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  have h := creal_add_le_add h1 (CReal.neg_le_neg h2)
  simpa [CReal.sub_eq_add_neg] using h

theorem creal_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun heq => h2.2 (CReal.le_antisymm h2.1 (heq ▸ h1))⟩

theorem creal_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩

theorem creal_lt_trans {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c :=
  creal_lt_of_lt_of_le h1 h2.1

theorem creal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have h := CReal.mul_lt_mul_of_pos_left hb ha; rwa [CReal.mul_zero] at h

/-! ## 1. `cRealPow`, `CReal` Order/Ball Helpers, & `MagWord` Range Lemmas -/

theorem cRealPow_eq_pow (x : CReal) (n : Nat) : cRealPow x n = CReal.pow x n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [cRealPow, CReal.pow, ih]

theorem cRealPow_zero (x : CReal) : cRealPow x 0 = 1 := rfl

theorem cRealPow_succ (x : CReal) (n : Nat) : cRealPow x (n + 1) = x * cRealPow x n := rfl

theorem cRealPow_add (x : CReal) (m n : Nat) :
    cRealPow x (m + n) = cRealPow x m * cRealPow x n := by
  rw [cRealPow_eq_pow, cRealPow_eq_pow, cRealPow_eq_pow]; exact CReal.pow_add x m n

theorem cRealPow_mul (x : CReal) (m n : Nat) :
    cRealPow (cRealPow x m) n = cRealPow x (m * n) := by
  induction n with
  | zero => simp [cRealPow]
  | succ k ih =>
    rw [cRealPow_succ, ih, ← cRealPow_add, Nat.mul_succ, Nat.add_comm]

theorem cRealPow_two (x : CReal) : cRealPow x 2 = x * x := by
  simp [cRealPow, CReal.mul_one]

theorem cRealPow_step_odd (x : CReal) (k : Nat) :
    cRealPow x (2 * k + 1) = x * cRealPow (x * x) k := by
  rw [← cRealPow_two, cRealPow_mul, ← cRealPow_succ, Nat.add_comm]

theorem cRealPow_step_even (x : CReal) (k : Nat) :
    cRealPow x (2 * k) = cRealPow (x * x) k := by
  rw [← cRealPow_two, cRealPow_mul]

theorem CReal.inBall_point (q : Rat) : CReal.inBall (CReal.ofRat q) (RatBall.point q) :=
  CReal.inBall_ofRat.mpr (Ref.inBall_point q)

theorem ArbVal.contains_indet (x : CReal) : ArbVal.indet.contains x := trivial

theorem ArbVal.isFinite_iff (v : ArbVal) : v.isFinite = true ↔ ∃ b, v = .ball b := by
  cases v with
  | ball b => simp [ArbVal.isFinite]
  | indet => simp [ArbVal.isFinite]

theorem ArbVal.isFinite_false_iff (v : ArbVal) : v.isFinite = false ↔ v = .indet := by
  cases v with
  | ball b => simp [ArbVal.isFinite]
  | indet => simp [ArbVal.isFinite]

theorem ArbVal.contains_of_indet {v : ArbVal} (h : v = .indet) (x : CReal) : v.contains x := by
  subst h; trivial

theorem arbVal_contains_neg {vx : ArbVal} {r : CReal} (h : vx.contains r) :
    vx.neg.contains (-r) := by
  cases vx with
  | indet => trivial
  | ball b => exact CReal.inBall_neg h

theorem ArbVal.contains_abs {b : RatBall} {r : CReal} (h : CReal.inBall r b) :
    let b' : RatBall := ⟨b.mid.abs, b.rad, b.rad_nonneg⟩
    (0 ≤ r → CReal.inBall r b') ∧ (r ≤ 0 → CReal.inBall (-r) b') := by
  dsimp only
  obtain ⟨hlo, hhi⟩ := h
  have hrad := b.rad_nonneg
  constructor
  · intro hr0
    unfold CReal.inBall; dsimp only
    by_cases hm : 0 ≤ b.mid
    · rw [Rat.abs_of_nonneg hm]; exact ⟨hlo, hhi⟩
    · have hmN : b.mid ≤ 0 := by grind
      rw [Rat.abs_of_nonpos hmN]
      have h1 : CReal.ofRat (-b.mid - b.rad) ≤ 0 := by
        have : CReal.ofRat (b.mid + b.rad) ≥ 0 := CReal.le_trans hr0 hhi
        have hq : 0 ≤ b.mid + b.rad := (CReal.ofRat_le_iff 0 _).mp this
        exact (CReal.ofRat_le_iff _ 0).mpr (by grind)
      have h2 : CReal.ofRat (b.mid + b.rad) ≤ CReal.ofRat (-b.mid + b.rad) :=
        (CReal.ofRat_le_iff _ _).mpr (by grind)
      exact ⟨CReal.le_trans h1 hr0, CReal.le_trans hhi h2⟩
  · intro hr0
    unfold CReal.inBall; dsimp only
    by_cases hm : 0 ≤ b.mid
    · rw [Rat.abs_of_nonneg hm]
      have h1 : CReal.ofRat (b.mid - b.rad) ≤ 0 := CReal.le_trans hlo hr0
      have h2 : -r ≤ CReal.ofRat (b.rad - b.mid) := by
        have := CReal.neg_le_neg hlo
        rw [← CReal.ofRat_neg] at this
        have heq : -(b.mid - b.rad) = b.rad - b.mid := by grind
        rwa [heq] at this
      have h3 : CReal.ofRat (b.rad - b.mid) ≤ CReal.ofRat (b.mid + b.rad) :=
        (CReal.ofRat_le_iff _ _).mpr (by grind)
      have hrNeg : 0 ≤ -r := by have := CReal.neg_le_neg hr0; rwa [CReal.neg_zero] at this
      exact ⟨CReal.le_trans h1 hrNeg, CReal.le_trans h2 h3⟩
    · have hmN : b.mid ≤ 0 := by grind
      rw [Rat.abs_of_nonpos hmN]
      have hlo' := CReal.neg_le_neg hhi
      have hhi' := CReal.neg_le_neg hlo
      rw [← CReal.ofRat_neg] at hlo' hhi'
      have e1 : -(b.mid + b.rad) = -b.mid - b.rad := by grind
      have e2 : -(b.mid - b.rad) = -b.mid + b.rad := by grind
      rw [e1] at hlo'; rw [e2] at hhi'
      exact ⟨hlo', hhi'⟩

theorem ArbVal.contains_zero_ball_iff (b : RatBall) :
    (ArbVal.ball b).contains 0 ↔ b.mid.abs ≤ b.rad := by
  change CReal.inBall (CReal.ofRat 0) b ↔ b.mid.abs ≤ b.rad
  rw [CReal.inBall_ofRat, inBall_iff_abs]
  have : (0 - b.mid).abs = b.mid.abs := by
    rw [show (0 : Rat) - b.mid = -b.mid by grind, Rat.abs_neg]
  rw [this]

theorem ArbVal.isZero_eq_zero {vx : ArbVal} {b : RatBall}
    (hv : vx = .ball b) (hm : b.mid = 0) (hr : b.rad = 0) {r : CReal} (hc : vx.contains r) :
    r = 0 := by
  subst hv; obtain ⟨hlo, hhi⟩ := hc
  rw [hm, hr] at hlo hhi
  have h1 : (0 : Rat) - 0 = 0 := by grind
  have h2 : (0 : Rat) + 0 = 0 := by grind
  rw [h1] at hlo; rw [h2] at hhi
  exact CReal.le_antisymm hhi hlo

theorem ArbVal.isPositive_sound {vx : ArbVal} {b : RatBall}
    (hv : vx = .ball b) (hpos : b.rad < b.mid) {r : CReal} (hc : vx.contains r) :
    (0 : CReal) < r := by
  subst hv; obtain ⟨hlo, _⟩ := hc
  have h0 : (0 : CReal) < CReal.ofRat (b.mid - b.rad) :=
    (CReal.ofRat_lt_iff 0 _).mpr (by grind)
  grind

theorem ArbVal.isNegative_sound {vx : ArbVal} {b : RatBall}
    (hv : vx = .ball b) (hneg : b.mid < -b.rad) {r : CReal} (hc : vx.contains r) :
    r < (0 : CReal) := by
  subst hv; obtain ⟨_, hhi⟩ := hc
  have h0 : CReal.ofRat (b.mid + b.rad) < (0 : CReal) :=
    (CReal.ofRat_lt_iff _ 0).mpr (by grind)
  grind

theorem ArbVal.isPositive_ball_iff (b : RatBall) :
    (0 < b.mid ∧ b.rad < b.mid.abs) ↔ b.rad < b.mid := by
  have hr := b.rad_nonneg
  constructor
  · rintro ⟨hm, ha⟩; rwa [Rat.abs_of_nonneg (Rat.le_of_lt hm)] at ha
  · intro h; have hm : 0 < b.mid := by grind
    exact ⟨hm, by rwa [Rat.abs_of_nonneg (Rat.le_of_lt hm)]⟩

theorem ArbVal.isNegative_ball_iff (b : RatBall) :
    (b.mid < 0 ∧ b.rad < b.mid.abs) ↔ b.mid < -b.rad := by
  have hr := b.rad_nonneg
  constructor
  · rintro ⟨hm, ha⟩; rw [Rat.abs_of_nonpos (Rat.le_of_lt hm)] at ha; grind
  · intro h; have hm : b.mid < 0 := by grind
    exact ⟨hm, by rw [Rat.abs_of_nonpos (Rat.le_of_lt hm)]; grind⟩

theorem ArbVal.contains_mul_2exp {b : RatBall} {e : Int} {r' : Rat}
    (hr'nn : 0 ≤ r') (hr' : b.rad * dyadicVal 1 e ≤ r')
    {x : CReal} (hx : CReal.inBall x b) :
    CReal.inBall (x * CReal.ofRat (dyadicVal 1 e))
      ⟨b.mid * dyadicVal 1 e, r', hr'nn⟩ := by
  obtain ⟨hlo, hhi⟩ := hx
  have h2pos : (0 : Rat) ≤ dyadicVal 1 e := dyadicVal_nonneg (by omega) e
  have h2R : (0 : CReal) ≤ CReal.ofRat (dyadicVal 1 e) := (CReal.ofRat_le_iff 0 _).mpr h2pos
  have h1 := CReal.mul_le_mul_of_nonneg_right hlo h2R
  have h2 := CReal.mul_le_mul_of_nonneg_right hhi h2R
  rw [← CReal.ofRat_mul] at h1 h2
  have hlo' : b.mid * dyadicVal 1 e - r' ≤ (b.mid - b.rad) * dyadicVal 1 e := by grind
  have hhi' : (b.mid + b.rad) * dyadicVal 1 e ≤ b.mid * dyadicVal 1 e + r' := by grind
  exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hlo') h1,
    CReal.le_trans h2 ((CReal.ofRat_le_iff _ _).mpr hhi')⟩

theorem ArbVal.widen_contains_add {vx vx' : ArbVal} {ve : Option Rat}
    (hw : ∀ (b : RatBall) (e : Rat), vx = .ball b → ve = some e →
      match vx' with
      | .indet => True
      | .ball b' => b'.mid = b.mid ∧ b.rad + e ≤ b'.rad)
    (hind : vx = .indet → vx' = .indet)
    (hinf : ve = none → vx' = .indet)
    {r0 δ : CReal} (hr0 : vx.contains r0)
    (hδ : ∀ e : Rat, ve = some e → CReal.ofRat (-e) ≤ δ ∧ δ ≤ CReal.ofRat e) :
    vx'.contains (r0 + δ) := by
  cases vx with
  | indet => rw [hind rfl]; trivial
  | ball b =>
    cases ve with
    | none => rw [hinf rfl]; trivial
    | some e =>
      have hstep := hw b e rfl rfl
      cases vx' with
      | indet => trivial
      | ball b' =>
        obtain ⟨hmid, hrad⟩ := hstep
        obtain ⟨hlo, hhi⟩ := hr0
        obtain ⟨hdlo, hdhi⟩ := hδ e rfl
        change CReal.ofRat (b'.mid - b'.rad) ≤ r0 + δ ∧ r0 + δ ≤ CReal.ofRat (b'.mid + b'.rad)
        rw [hmid]
        have hlo1 : CReal.ofRat (b.mid - b'.rad) ≤ CReal.ofRat (b.mid - b.rad) + CReal.ofRat (-e) :=
          by
          rw [← CReal.ofRat_add, CReal.ofRat_le_iff]; grind
        have hhi1 : CReal.ofRat (b.mid + b.rad) + CReal.ofRat e ≤ CReal.ofRat (b.mid + b'.rad) := by
          rw [← CReal.ofRat_add, CReal.ofRat_le_iff]; grind
        have hsumLo := CReal.le_trans (CReal.add_le_add_right _ hlo) (CReal.add_le_add_left r0 hdlo)
        have hsumHi := CReal.le_trans (CReal.add_le_add_right _ hhi) (CReal.add_le_add_left _ hdhi)
        exact ⟨CReal.le_trans hlo1 hsumLo, CReal.le_trans hsumHi hhi1⟩

theorem ArbVal.overlaps_false_of_sub_nonzero {vx vy vdiff : ArbVal}
    (hsub : ∀ rx ry : CReal, vx.contains rx → vy.contains ry → vdiff.contains (rx - ry))
    (hnz : ¬ vdiff.contains 0) :
    ∀ r : CReal, ¬ (vx.contains r ∧ vy.contains r) := by
  rintro r ⟨hx, hy⟩
  have h0 := hsub r r hx hy
  rw [CReal.sub_self] at h0
  exact hnz h0

theorem ArbVal.gt_of_sub_positive {vx vy vdiff : ArbVal}
    (hsub : ∀ rx ry : CReal, vx.contains rx → vy.contains ry → vdiff.contains (rx - ry))
    (hpos : ∀ d : CReal, vdiff.contains d → (0 : CReal) < d) :
    ∀ rx ry : CReal, vx.contains rx → vy.contains ry → ry < rx := by
  intro rx ry hx hy
  have hd := hpos (rx - ry) (hsub rx ry hx hy)
  grind

theorem ArbVal.unique_int_of_rad_lt_half {b : RatBall} (hrad : b.rad < 1 / 2)
    {k : Int} (hk : CReal.inBall (CReal.ofRat (k : Rat)) b) :
    ∀ k' : Int, CReal.inBall (CReal.ofRat (k' : Rat)) b → k' = k := by
  intro k' hk'
  have h1 := CReal.inBall_ofRat.mp hk
  have h2 := CReal.inBall_ofRat.mp hk'
  unfold Ref.inBall at h1 h2
  have hlt1 : (k' : Rat) - (k : Rat) < 1 := by grind
  have hgt1 : (-1 : Rat) < (k' : Rat) - (k : Rat) := by grind
  rw [← Rat.intCast_sub] at hlt1 hgt1
  have h1i : k' - k < 1 := Rat.intCast_lt_intCast.mp hlt1
  have h2i : -1 < k' - k := Rat.intCast_lt_intCast.mp hgt1
  omega

theorem magWord_lt_half_of_exp_neg {man exp : BitVec 64} (hwf : MagWord.Wf man exp)
    (hfin : man ≠ magInfMan) (hcond : man = 0#64 ∨ exp.toInt < 0)
    {r : Rat} (hval : MagWord.val man exp = some r) : r < 1 / 2 := by
  rcases hwf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, _, _⟩
  · rw [magWord_val_zero] at hval; cases hval; grind
  · exact absurd rfl hfin
  · rcases hcond with h0 | hexp
    · exfalso; have := congrArg BitVec.toNat h0; unfold magLimbMin at hlo; simp at this; omega
    · have hnz : man ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h; unfold magLimbMin at hlo; simp at this; omega
      unfold MagWord.val at hval; simp only [hfin, hnz, ↓reduceIte, Option.some.injEq] at hval
      subst hval
      have h1 : dyadicVal (man.toNat : Int) (exp.toInt - 30) <
          dyadicVal (magLimbTop : Int) (exp.toInt - 30) := by
        rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
        exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega))
          (Rat.zpow_pos (by decide))
      have h2 : dyadicVal (magLimbTop : Int) (exp.toInt - 30) = dyadicVal 1 exp.toInt := by
        have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := by decide
        rw [ht, show exp.toInt - 30 = exp.toInt - (30 : Nat) by omega]
        exact dyadicVal_shift_left 1 30 exp.toInt
      have h3 : dyadicVal 1 exp.toInt ≤ dyadicVal 1 (-1) := dyadicVal_mono_exp (by omega) (by omega)
      have h4 : dyadicVal 1 (-1) = (1 / 2 : Rat) := by
        rw [dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul]; grind
      grind

theorem magWord_eq_none_of_ge_expBound {man exp : BitVec 64} (hwf : MagWord.Wf man exp)
    (hge : magLe (some (dyadicVal 1 magExpBound)) (MagWord.val man exp)) :
    MagWord.val man exp = none := by
  rcases hwf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, _, hehi⟩
  · rw [magWord_val_zero] at hge; simp only [magLe] at hge
    have hp := dyadicVal_pos (m := 1) (by omega) magExpBound; grind
  · exact magWord_val_inf
  · exfalso
    have hni : man ≠ magInfMan := fun h => by
      have := congrArg BitVec.toNat h; unfold magLimbTop magInfMan at *; simp at this; omega
    have hnz : man ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; unfold magLimbMin at *; simp at this; omega
    unfold MagWord.val at hge; simp only [hni, hnz, ↓reduceIte, magLe] at hge
    have h1 : dyadicVal (man.toNat : Int) (exp.toInt - 30) <
        dyadicVal (magLimbTop : Int) (exp.toInt - 30) := by
      rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
      exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega))
        (Rat.zpow_pos (by decide))
    have h2 : dyadicVal (magLimbTop : Int) (exp.toInt - 30) = dyadicVal 1 exp.toInt := by
      have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := by decide
      rw [ht, show exp.toInt - 30 = exp.toInt - (30 : Nat) by omega]
      exact dyadicVal_shift_left 1 30 exp.toInt
    have h3 : dyadicVal 1 exp.toInt ≤ dyadicVal 1 magExpBound :=
      dyadicVal_mono_exp (by omega) hehi
    grind

theorem magWord_le_half_of_check {man exp : BitVec 64} (hwf : MagWord.Wf man exp)
    (hcond : man = 0#64 ∨ exp.toInt < 0 ∨ (exp.toInt = 0 ∧ man.toNat ≤ magLimbMin)) :
    ∃ r : Rat, MagWord.val man exp = some r ∧ r ≤ 1 / 2 := by
  rcases hwf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, _, _⟩
  · exact ⟨0, magWord_val_zero, by grind⟩
  · exfalso
    rcases hcond with h | h | ⟨_, hm⟩
    · exact absurd h (by decide)
    · have : (0#64 : BitVec 64).toInt = 0 := by decide
      omega
    · unfold magInfMan magLimbMin at hm; simp at hm
  · have hni : man ≠ magInfMan := fun h => by
      have := congrArg BitVec.toNat h; unfold magLimbTop magInfMan at *; simp at this; omega
    have hnz : man ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; unfold magLimbMin at *; simp at this; omega
    refine ⟨dyadicVal (man.toNat : Int) (exp.toInt - 30),
      by unfold MagWord.val; simp only [hni, hnz, ↓reduceIte], ?_⟩
    rcases hcond with h0 | hexp | ⟨he0, hmle⟩
    · exact absurd h0 hnz
    · exact Rat.le_of_lt (magWord_lt_half_of_exp_neg
        (Or.inr (Or.inr ⟨hlo, hhi, by omega, by omega⟩)) hni (Or.inr hexp)
        (by unfold MagWord.val; simp only [hni, hnz, ↓reduceIte]))
    · rw [he0]
      have h1 : dyadicVal (man.toNat : Int) (0 - 30) ≤ dyadicVal (magLimbMin : Int) (0 - 30) :=
        dyadicVal_mono_mant (by omega) _
      have h2 : dyadicVal (magLimbMin : Int) (0 - 30) = (1 / 2 : Rat) := by
        have ht : (magLimbMin : Int) = ((1 * 2 ^ 29 : Nat) : Int) := by decide
        rw [ht, show (0 : Int) - 30 = (-1 : Int) - (29 : Nat) by omega,
          dyadicVal_shift_left 1 29 (-1)]
        rw [dyadicVal_eq_mul_zpow]; grind
      grind

theorem magWord_lt_one_of_exp_le_zero {man exp : BitVec 64} (hwf : MagWord.Wf man exp)
    (hfin : man ≠ magInfMan) (hcond : man = 0#64 ∨ exp.toInt ≤ 0)
    {r : Rat} (hval : MagWord.val man exp = some r) : r < 1 := by
  rcases hwf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, _, _⟩
  · rw [magWord_val_zero] at hval; cases hval; grind
  · exact absurd rfl hfin
  · rcases hcond with h0 | hexp
    · exfalso; have := congrArg BitVec.toNat h0; unfold magLimbMin at hlo; simp at this; omega
    · have hnz : man ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h; unfold magLimbMin at hlo; simp at this; omega
      unfold MagWord.val at hval; simp only [hfin, hnz, ↓reduceIte, Option.some.injEq] at hval
      subst hval
      exact (mag_lt_one_iff_exp_le_zero hlo hhi).mpr hexp

/-! ## 2. Certified Ball-Inclusion Lemmas (`add`, `sub`, `mul`, `sqr`, `div`, `sqrt`, `round`) -/

theorem arb_rat_err_covers_ball {q : Rat} {vr : ArfVal} {er : Option Rat}
    (hcov : ArfRatErrCovers q vr er) {v : ArbVal}
    (hv : match v with
      | .ball b => vr = .finite b.mid ∧ er = some b.rad
      | .indet => (∀ m, vr ≠ .finite m) ∨ er = none) :
    v.contains (CReal.ofRat q) := by
  cases v with
  | indet => trivial
  | ball b =>
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨_, hlo, hhi⟩ := hcov
    exact CReal.inBall_ofRat.mpr ⟨hlo, hhi⟩

theorem arb_set_round_ball_sound {bx : RatBall} {vr : ArfVal} {err radRes : Option Rat}
    (hcov : ArfRatErrCovers bx.mid vr err)
    (hadd : magLe (magAddOpt (some bx.rad) err) radRes)
    {vres : ArbVal}
    (hv : match vres with
      | .ball b => vr = .finite b.mid ∧ radRes = some b.rad
      | .indet => (∀ m, vr ≠ .finite m) ∨ radRes = none)
    {r : CReal} (hr : CReal.inBall r bx) : vres.contains r := by
  cases vres with
  | indet => trivial
  | ball b =>
    obtain ⟨rfl, rfl⟩ := hv
    cases err with
    | none => simp [magAddOpt, magLe] at hadd
    | some e =>
      simp only [magAddOpt, magLe] at hadd
      obtain ⟨_, hmlo, hmhi⟩ := hcov
      obtain ⟨hrlo, hrhi⟩ := hr
      unfold ArbVal.contains CReal.inBall
      have h1 : CReal.ofRat (b.mid - b.rad) ≤ CReal.ofRat (bx.mid - bx.rad) :=
        (CReal.ofRat_le_iff _ _).mpr (by grind)
      have h2 : CReal.ofRat (bx.mid + bx.rad) ≤ CReal.ofRat (b.mid + b.rad) :=
        (CReal.ofRat_le_iff _ _).mpr (by grind)
      exact ⟨CReal.le_trans h1 hrlo, CReal.le_trans hrhi h2⟩

theorem arb_add_ball_sound {bx by_ : RatBall} {vr : ArfVal} {rxy err radRes : Option Rat}
    (hcov : ArfRatErrCovers (bx.mid + by_.mid) vr err)
    (hrxy : magLe (magAddOpt (some bx.rad) (some by_.rad)) rxy)
    (hadd : magLe (magAddOpt rxy err) radRes)
    {vres : ArbVal}
    (hv : match vres with
      | .ball b => vr = .finite b.mid ∧ radRes = some b.rad
      | .indet => (∀ m, vr ≠ .finite m) ∨ radRes = none)
    {rx ry : CReal} (hx : CReal.inBall rx bx) (hy : CReal.inBall ry by_) :
    vres.contains (rx + ry) := by
  have hsum : CReal.inBall (rx + ry) (bx.add by_) := CReal.inBall_add hx hy
  cases vres with
  | indet => trivial
  | ball b =>
    obtain ⟨rfl, rfl⟩ := hv
    cases rxy with
    | none => cases err <;> simp [magAddOpt, magLe] at hadd
    | some r1 =>
      cases err with
      | none => simp [magAddOpt, magLe] at hadd
      | some e =>
        simp only [magAddOpt, magLe] at hrxy hadd
        obtain ⟨_, hmlo, hmhi⟩ := hcov
        obtain ⟨hslo, hshi⟩ := hsum
        dsimp only [RatBall.add] at hslo hshi
        unfold ArbVal.contains CReal.inBall
        have h1 : CReal.ofRat (b.mid - b.rad) ≤
            CReal.ofRat (bx.mid + by_.mid - (bx.rad + by_.rad)) :=
          (CReal.ofRat_le_iff _ _).mpr (by grind)
        have h2 : CReal.ofRat (bx.mid + by_.mid + (bx.rad + by_.rad)) ≤
            CReal.ofRat (b.mid + b.rad) :=
          (CReal.ofRat_le_iff _ _).mpr (by grind)
        exact ⟨CReal.le_trans h1 hslo, CReal.le_trans hshi h2⟩

theorem arb_sub_ball_sound {bx by_ : RatBall} {vr : ArfVal} {rxy err radRes : Option Rat}
    (hcov : ArfRatErrCovers (bx.mid - by_.mid) vr err)
    (hrxy : magLe (magAddOpt (some bx.rad) (some by_.rad)) rxy)
    (hadd : magLe (magAddOpt rxy err) radRes)
    {vres : ArbVal}
    (hv : match vres with
      | .ball b => vr = .finite b.mid ∧ radRes = some b.rad
      | .indet => (∀ m, vr ≠ .finite m) ∨ radRes = none)
    {rx ry : CReal} (hx : CReal.inBall rx bx) (hy : CReal.inBall ry by_) :
    vres.contains (rx - ry) := by
  have hdiff : CReal.inBall (rx - ry) (bx.sub by_) := CReal.inBall_sub hx hy
  cases vres with
  | indet => trivial
  | ball b =>
    obtain ⟨rfl, rfl⟩ := hv
    cases rxy with
    | none => cases err <;> simp [magAddOpt, magLe] at hadd
    | some r1 =>
      cases err with
      | none => simp [magAddOpt, magLe] at hadd
      | some e =>
        simp only [magAddOpt, magLe] at hrxy hadd
        obtain ⟨_, hmlo, hmhi⟩ := hcov
        obtain ⟨hslo, hshi⟩ := hdiff
        dsimp only [RatBall.sub] at hslo hshi
        unfold ArbVal.contains CReal.inBall
        have h1 : CReal.ofRat (b.mid - b.rad) ≤
            CReal.ofRat (bx.mid - by_.mid - (bx.rad + by_.rad)) :=
          (CReal.ofRat_le_iff _ _).mpr (by grind)
        have h2 : CReal.ofRat (bx.mid - by_.mid + (bx.rad + by_.rad)) ≤
            CReal.ofRat (b.mid + b.rad) :=
          (CReal.ofRat_le_iff _ _).mpr (by grind)
        exact ⟨CReal.le_trans h1 hslo, CReal.le_trans hshi h2⟩

theorem arb_mul_ball_sound {bx by_ : RatBall} {vr : ArfVal}
    {ax ay t1 t2 t3 s12 s123 err radRes : Option Rat}
    (hax : magLe (some bx.mid.abs) ax) (hay : magLe (some by_.mid.abs) ay)
    (ht1 : magLe (magMulOpt ax (some by_.rad)) t1)
    (ht2 : magLe (magMulOpt ay (some bx.rad)) t2)
    (ht3 : magLe (magMulOpt (some bx.rad) (some by_.rad)) t3)
    (hs12 : magLe (magAddOpt t1 t2) s12)
    (hs123 : magLe (magAddOpt s12 t3) s123)
    (hcov : ArfRatErrCovers (bx.mid * by_.mid) vr err)
    (hadd : magLe (magAddOpt s123 err) radRes)
    {vres : ArbVal}
    (hv : match vres with
      | .ball b => vr = .finite b.mid ∧ radRes = some b.rad
      | .indet => (∀ m, vr ≠ .finite m) ∨ radRes = none)
    {rx ry : CReal} (hx : CReal.inBall rx bx) (hy : CReal.inBall ry by_) :
    vres.contains (rx * ry) := by
  have hprod : CReal.inBall (rx * ry) (bx.mul by_) := CReal.inBall_mul hx hy
  cases vres with
  | indet => trivial
  | ball b =>
    obtain ⟨rfl, rfl⟩ := hv
    cases s123 with
    | none => cases err <;> simp [magAddOpt, magLe] at hadd
    | some rs =>
      cases err with
      | none => simp [magAddOpt, magLe] at hadd
      | some e =>
        cases s12 with
        | none => cases t3 <;> simp [magAddOpt, magLe] at hs123
        | some r12 =>
          cases t3 with
          | none => simp [magAddOpt, magLe] at hs123
          | some r3 =>
            cases t1 with
            | none => cases t2 <;> simp [magAddOpt, magLe] at hs12
            | some r1 =>
              cases t2 with
              | none => simp [magAddOpt, magLe] at hs12
              | some r2 =>
                have hr1 : bx.mid.abs * by_.rad ≤ r1 := by
                  cases ax with
                  | none =>
                    by_cases h0 : by_.rad = 0
                    · rw [h0, Rat.mul_zero]; simp only [magMulOpt, h0, ↓reduceIte, magLe] at ht1
                      exact ht1
                    · simp [magMulOpt, h0, magLe] at ht1
                  | some qx =>
                    simp only [magLe, magMulOpt] at hax ht1
                    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hax by_.rad_nonneg) ht1
                have hr2 : by_.mid.abs * bx.rad ≤ r2 := by
                  cases ay with
                  | none =>
                    by_cases h0 : bx.rad = 0
                    · rw [h0, Rat.mul_zero]; simp only [magMulOpt, h0, ↓reduceIte, magLe] at ht2
                      exact ht2
                    · simp [magMulOpt, h0, magLe] at ht2
                  | some qy =>
                    simp only [magLe, magMulOpt] at hay ht2
                    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hay bx.rad_nonneg) ht2
                simp only [magMulOpt, magAddOpt, magLe] at ht3 hs12 hs123 hadd
                obtain ⟨_, hmlo, hmhi⟩ := hcov
                obtain ⟨hplo, hphi⟩ := hprod
                dsimp only [RatBall.mul] at hplo hphi
                unfold ArbVal.contains CReal.inBall
                have h1 : CReal.ofRat (b.mid - b.rad) ≤
                    CReal.ofRat (bx.mid * by_.mid -
                      (bx.mid.abs * by_.rad + by_.mid.abs * bx.rad + bx.rad * by_.rad)) :=
                  (CReal.ofRat_le_iff _ _).mpr (by grind)
                have h2 : CReal.ofRat (bx.mid * by_.mid +
                      (bx.mid.abs * by_.rad + by_.mid.abs * bx.rad + bx.rad * by_.rad)) ≤
                    CReal.ofRat (b.mid + b.rad) :=
                  (CReal.ofRat_le_iff _ _).mpr (by grind)
                exact ⟨CReal.le_trans h1 hplo, CReal.le_trans hphi h2⟩

theorem arb_sqr_fallback_sound {bx : RatBall} {b bsq b2 : Rat}
    (hb : bx.mid.abs + bx.rad ≤ b) (hbsq : b * b ≤ bsq)
    (hb2 : bsq * dyadicVal 1 (-1) ≤ b2) (hb2nn : 0 ≤ b2)
    {rx : CReal} (hx : CReal.inBall rx bx) :
    CReal.inBall (rx * rx) ⟨b2, b2, hb2nn⟩ := by
  have h1 : CReal.ofRat (-b) ≤ rx ∧ rx ≤ CReal.ofRat b := by
    obtain ⟨hlo, hhi⟩ := hx
    have hlo' : CReal.ofRat (-b) ≤ CReal.ofRat (bx.mid - bx.rad) :=
      (CReal.ofRat_le_iff _ _).mpr (by unfold Rat.abs at hb; split at hb <;> grind)
    have hhi' : CReal.ofRat (bx.mid + bx.rad) ≤ CReal.ofRat b :=
      (CReal.ofRat_le_iff _ _).mpr (by unfold Rat.abs at hb; split at hb <;> grind)
    exact ⟨CReal.le_trans hlo' hlo, CReal.le_trans hhi hhi'⟩
  have hsqLe : rx * rx ≤ CReal.ofRat (b * b) := by
    rw [CReal.ofRat_mul]
    rcases CReal.le_total 0 rx with hp | hn
    · exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1.2 hp)
        (CReal.mul_le_mul_of_nonneg_right h1.2 (CReal.le_trans hp h1.2))
    · have hnr : 0 ≤ -rx := by have := CReal.neg_le_neg hn; rwa [CReal.neg_zero] at this
      have hnb : -rx ≤ CReal.ofRat b := by
        have := CReal.neg_le_neg h1.1; rwa [← CReal.ofRat_neg, Rat.neg_neg] at this
      have hprod := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hnb hnr)
        (CReal.mul_le_mul_of_nonneg_right hnb (CReal.le_trans hnr hnb))
      rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at hprod
  have h2b2 : b * b ≤ b2 + b2 := by
    have hd : dyadicVal 1 (-1) = (1 / 2 : Rat) := by
      rw [dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul]; grind
    rw [hd] at hb2; grind
  unfold CReal.inBall; dsimp only
  have hsub0 : b2 - b2 = 0 := by grind
  rw [hsub0]
  exact ⟨CReal.sq_nonneg rx, CReal.le_trans hsqLe ((CReal.ofRat_le_iff _ _).mpr h2b2)⟩

theorem arb_div_ball_sound {bx by_ : RatBall} {vr : ArfVal}
    {ayLo denLo axHi t1 q1 q2 t2 rprop err radRes : Option Rat}
    (hayLo : magLe ayLo (some by_.mid.abs))
    (hdenLo : magLe denLo (magSubLowerOpt ayLo (some by_.rad)))
    (hdenNz : denLo ≠ some 0)
    (haxHi : magLe (some bx.mid.abs) axHi)
    (ht1 : magLe (magDivOpt (some bx.rad) denLo) t1)
    (hq1 : magLe (magDivOpt axHi ayLo) q1)
    (hq2 : magLe (magMulOpt q1 (some by_.rad)) q2)
    (ht2 : magLe (magDivOpt q2 denLo) t2)
    (hrprop : magLe (magAddOpt t1 t2) rprop)
    (hcov : by_.mid ≠ 0 → ArfRatErrCovers (bx.mid / by_.mid) vr err)
    (hadd : magLe (magAddOpt rprop err) radRes)
    {vres : ArbVal}
    (hv : match vres with
      | .ball b => vr = .finite b.mid ∧ radRes = some b.rad
      | .indet => (∀ m, vr ≠ .finite m) ∨ radRes = none)
    (hdenNn : ∀ q, denLo = some q → 0 ≤ q) (hayNn : ∀ q, ayLo = some q → 0 ≤ q)
    {rx ry : CReal} (hx : CReal.inBall rx bx) (hy : CReal.inBall ry by_) :
    vres.contains (rx / ry) := by
  cases vres with
  | indet => trivial
  | ball b =>
    obtain ⟨rfl, rfl⟩ := hv
    cases ayLo with
    | none => simp [magLe] at hayLo
    | some qAy =>
      cases denLo with
      | none => simp [magSubLowerOpt, magLe] at hdenLo
      | some qDen =>
        have hqDenPos : 0 < qDen := Rat.lt_of_le_of_ne (hdenNn qDen rfl)
          (Ne.symm fun h0 => hdenNz (by rw [h0]))
        simp only [magLe, magSubLowerOpt] at hayLo hdenLo
        have hqAyPos : 0 < qAy := by
          have := by_.rad_nonneg; grind
        have hbyMidNe : by_.mid ≠ 0 := by
          intro h0; rw [h0, Rat.abs_zero] at hayLo; grind
        have hcov' := hcov hbyMidNe
        cases rprop with
        | none => cases err <;> simp [magAddOpt, magLe] at hadd
        | some rP =>
          cases err with
          | none => simp [magAddOpt, magLe] at hadd
          | some e =>
            cases t1 with
            | none => cases t2 <;> simp [magAddOpt, magLe] at hrprop
            | some rt1 =>
              cases t2 with
              | none => simp [magAddOpt, magLe] at hrprop
              | some rt2 =>
                simp only [magDivOpt, Rat.ne_of_gt hqDenPos, ↓reduceIte, magLe] at ht1
                simp only [magAddOpt, magLe] at hrprop hadd
                have hrt2 : bx.mid.abs / by_.mid.abs * by_.rad / qDen ≤ rt2 := by
                  cases q2 with
                  | none => simp [magDivOpt, magLe] at ht2
                  | some qq2 =>
                    simp only [magDivOpt, Rat.ne_of_gt hqDenPos, ↓reduceIte, magLe] at ht2
                    have hqq2 : bx.mid.abs / by_.mid.abs * by_.rad ≤ qq2 := by
                      cases q1 with
                      | none =>
                        by_cases h0 : by_.rad = 0
                        · rw [h0, Rat.mul_zero]
                          simp only [magMulOpt, h0, ↓reduceIte, magLe] at hq2; exact hq2
                        · simp [magMulOpt, h0, magLe] at hq2
                      | some qq1 =>
                        cases axHi with
                        | none => simp [magDivOpt, magLe] at hq1
                        | some qAx =>
                          simp only [magLe] at haxHi
                          simp only [magDivOpt, Rat.ne_of_gt hqAyPos, ↓reduceIte, magLe] at hq1
                          simp only [magMulOpt, magLe] at hq2
                          have hdiv1 : bx.mid.abs / by_.mid.abs ≤ qAx / qAy := by
                            have hbyPos : 0 < by_.mid.abs := by grind
                            rw [Rat.div_def, Rat.div_def]
                            have hinvLe : by_.mid.abs⁻¹ ≤ qAy⁻¹ := by
                              have := Rat.mul_le_mul_of_nonneg_left hayLo
                                (Rat.le_of_lt (Rat.inv_pos.mpr hqAyPos))
                              rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hqAyPos)] at this
                              have h2 := Rat.mul_le_mul_of_nonneg_right this
                                (Rat.le_of_lt (Rat.inv_pos.mpr hbyPos))
                              rw [Rat.one_mul, Rat.mul_assoc,
                                Rat.mul_inv_cancel _ (Rat.ne_of_gt hbyPos), Rat.mul_one] at h2
                              exact h2
                            exact Rat.le_trans
                              (Rat.mul_le_mul_of_nonneg_right haxHi
                                (Rat.le_of_lt (Rat.inv_pos.mpr hbyPos)))
                              (Rat.mul_le_mul_of_nonneg_left hinvLe
                                (Rat.le_trans Rat.abs_nonneg haxHi))
                          exact Rat.le_trans
                            (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hdiv1 hq1) by_.rad_nonneg)
                            hq2
                    have hdiv2 : bx.mid.abs / by_.mid.abs * by_.rad / qDen ≤ qq2 / qDen := by
                      rw [Rat.div_def, Rat.div_def]
                      exact Rat.mul_le_mul_of_nonneg_right hqq2
                        (Rat.le_of_lt (Rat.inv_pos.mpr hqDenPos))
                    exact Rat.le_trans hdiv2 ht2
                -- Now bound `|rx / ry - bx.mid / by_.mid| <= rt1 + rt2` in `CReal`
                obtain ⟨_, hmlo, hmhi⟩ := hcov'
                obtain ⟨hxlo, hxhi⟩ := hx
                obtain ⟨hylo, hyhi⟩ := hy
                have hqDenR : (0 : CReal) < CReal.ofRat qDen :=
                  (CReal.ofRat_lt_iff 0 _).mpr hqDenPos
                have hryAbs : CReal.ofRat qDen ≤ ry ∨ CReal.ofRat qDen ≤ -ry := by
                  by_cases hys : 0 ≤ by_.mid
                  · left
                    have h1 : qDen ≤ by_.mid - by_.rad := by
                      rw [Rat.abs_of_nonneg hys] at hayLo; grind
                    exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) hylo
                  · right
                    have h1 : qDen ≤ -(by_.mid + by_.rad) := by
                      rw [Rat.abs_of_nonpos (by grind)] at hayLo; grind
                    have h2 := CReal.neg_le_neg hyhi
                    rw [← CReal.ofRat_neg] at h2
                    exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) h2
                have hryNe : ry ≠ 0 := by
                  rcases hryAbs with h | h <;> grind
                have hqByNe : CReal.ofRat by_.mid ≠ 0 := fun h => hbyMidNe (CReal.ofRat_inj.mp h)
                have hident : (rx / ry - CReal.ofRat (bx.mid / by_.mid)) * ry =
                    (rx - CReal.ofRat bx.mid) +
                    CReal.ofRat (bx.mid / by_.mid) * (CReal.ofRat by_.mid - ry) := by
                  grind
                have hdx : CReal.ofRat (-bx.rad) ≤ rx - CReal.ofRat bx.mid ∧
                    rx - CReal.ofRat bx.mid ≤ CReal.ofRat bx.rad := by grind
                have hdy : CReal.ofRat (-by_.rad) ≤ CReal.ofRat by_.mid - ry ∧
                    CReal.ofRat by_.mid - ry ≤ CReal.ofRat by_.rad := by grind
                have hnumBnd :
                    CReal.ofRat (-(bx.rad + bx.mid.abs / by_.mid.abs * by_.rad)) ≤
                      (rx / ry - CReal.ofRat (bx.mid / by_.mid)) * ry ∧
                    (rx / ry - CReal.ofRat (bx.mid / by_.mid)) * ry ≤
                      CReal.ofRat (bx.rad + bx.mid.abs / by_.mid.abs * by_.rad) := by
                  rw [hident]
                  have habsQ : (bx.mid / by_.mid).abs = bx.mid.abs / by_.mid.abs := by
                    have h1 : (bx.mid * by_.mid⁻¹).abs = bx.mid.abs * by_.mid⁻¹.abs := by
                      by_cases ha : 0 ≤ bx.mid <;> by_cases hb : 0 ≤ by_.mid⁻¹
                      · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb,
                          Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
                      · have hp : bx.mid * by_.mid⁻¹ ≤ 0 := by
                          have := Rat.mul_nonneg ha (show 0 ≤ -by_.mid⁻¹ by grind); grind
                        rw [Rat.abs_of_nonpos hp, Rat.abs_of_nonneg ha,
                          Rat.abs_of_nonpos (by grind)]; grind
                      · have hp : bx.mid * by_.mid⁻¹ ≤ 0 := by
                          have := Rat.mul_nonneg (show 0 ≤ -bx.mid by grind) hb; grind
                        rw [Rat.abs_of_nonpos hp, Rat.abs_of_nonpos (by grind),
                          Rat.abs_of_nonneg hb]; grind
                      · have hp : 0 ≤ bx.mid * by_.mid⁻¹ := by
                          have := Rat.mul_nonneg (show 0 ≤ -bx.mid by grind)
                            (show 0 ≤ -by_.mid⁻¹ by grind); grind
                        rw [Rat.abs_of_nonneg hp, Rat.abs_of_nonpos (by grind),
                          Rat.abs_of_nonpos (by grind)]; grind
                    have h2 : by_.mid⁻¹.abs = by_.mid.abs⁻¹ := by
                      by_cases hb : 0 ≤ by_.mid
                      · have hbp : 0 < by_.mid := Rat.lt_of_le_of_ne hb (Ne.symm hbyMidNe)
                        rw [Rat.abs_of_nonneg hb,
                          Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hbp))]
                      · have hbn : by_.mid < 0 := by grind
                        have hi : (-by_.mid)⁻¹ = -by_.mid⁻¹ := by
                          apply Rat.inv_eq_of_mul_eq_one
                          have := Rat.mul_inv_cancel by_.mid hbyMidNe; grind
                        have hinvN : by_.mid⁻¹ ≤ 0 := by
                          have := Rat.inv_pos.mpr (show 0 < -by_.mid by grind)
                          rw [hi] at this; grind
                        rw [Rat.abs_of_nonpos hinvN, Rat.abs_of_nonpos (Rat.le_of_lt hbn), hi]
                    rw [Rat.div_def, Rat.div_def, h1, h2]
                  have hterm2 :
                      CReal.ofRat (-(bx.mid.abs / by_.mid.abs * by_.rad)) ≤
                        CReal.ofRat (bx.mid / by_.mid) * (CReal.ofRat by_.mid - ry) ∧
                      CReal.ofRat (bx.mid / by_.mid) * (CReal.ofRat by_.mid - ry) ≤
                        CReal.ofRat (bx.mid.abs / by_.mid.abs * by_.rad) := by
                    by_cases hq : 0 ≤ bx.mid / by_.mid
                    · have heq : bx.mid.abs / by_.mid.abs = bx.mid / by_.mid := by
                        rw [← habsQ, Rat.abs_of_nonneg hq]
                      rw [heq]
                      have hqR : (0 : CReal) ≤ CReal.ofRat (bx.mid / by_.mid) :=
                        (CReal.ofRat_le_iff 0 _).mpr hq
                      have hL := CReal.mul_le_mul_of_nonneg_left hdy.1 hqR
                      have hR := CReal.mul_le_mul_of_nonneg_left hdy.2 hqR
                      rw [← CReal.ofRat_mul] at hL hR
                      have hn : (bx.mid / by_.mid) * (-by_.rad) = -(bx.mid / by_.mid * by_.rad) :=
                        by grind
                      rw [hn] at hL; exact ⟨hL, hR⟩
                    · have hqn : bx.mid / by_.mid ≤ 0 := by grind
                      have heq : bx.mid.abs / by_.mid.abs = -(bx.mid / by_.mid) := by
                        rw [← habsQ, Rat.abs_of_nonpos hqn]
                      rw [heq]
                      have hqR : (0 : CReal) ≤ CReal.ofRat (-(bx.mid / by_.mid)) :=
                        (CReal.ofRat_le_iff 0 _).mpr (by grind)
                      have hL := CReal.mul_le_mul_of_nonneg_left hdy.2 hqR
                      have hR := CReal.mul_le_mul_of_nonneg_left hdy.1 hqR
                      rw [← CReal.ofRat_mul] at hL hR
                      have hL' := CReal.neg_le_neg hL
                      have hR' := CReal.neg_le_neg hR
                      rw [← CReal.ofRat_neg, ← CReal.neg_mul, ← CReal.ofRat_neg,
                        Rat.neg_neg] at hL' hR'
                      have hpos :
                        -(-(bx.mid / by_.mid) * (-by_.rad)) = -(bx.mid / by_.mid) * by_.rad := by
                          grind
                      rw [hpos] at hR'
                      exact ⟨hL', hR'⟩
                  have haddL := creal_add_le_add hdx.1 hterm2.1
                  have haddR := creal_add_le_add hdx.2 hterm2.2
                  rw [← CReal.ofRat_add] at haddL haddR
                  have hnegS : -bx.rad + -(bx.mid.abs / by_.mid.abs * by_.rad) =
                      -(bx.rad + bx.mid.abs / by_.mid.abs * by_.rad) := by grind
                  rw [hnegS] at haddL; exact ⟨haddL, haddR⟩
                have hdiffBnd :
                    CReal.ofRat (-rP) ≤ rx / ry - CReal.ofRat (bx.mid / by_.mid) ∧
                    rx / ry - CReal.ofRat (bx.mid / by_.mid) ≤ CReal.ofRat rP := by
                  let B : Rat := bx.rad + bx.mid.abs / by_.mid.abs * by_.rad
                  have hBnn : 0 ≤ B := by
                    have hbyPos : 0 < by_.mid.abs := by grind
                    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.abs_nonneg (x := bx.mid))
                      (Rat.le_of_lt (Rat.inv_pos.mpr hbyPos))) by_.rad_nonneg
                    have := bx.rad_nonneg; dsimp only [B]; rw [Rat.div_def]; grind
                  have hBdiv : B / qDen ≤ rP := by
                    have heq : B / qDen =
                        bx.rad / qDen + bx.mid.abs / by_.mid.abs * by_.rad / qDen := by
                      dsimp only [B]; rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
                    rw [heq]; grind
                  have hBr : CReal.ofRat B ≤ CReal.ofRat rP * CReal.ofRat qDen := by
                    rw [← CReal.ofRat_mul, CReal.ofRat_le_iff]
                    have := Rat.mul_le_mul_of_nonneg_right hBdiv (Rat.le_of_lt hqDenPos)
                    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hqDenPos)] at this
                  have hrPnn : (0 : CReal) ≤ CReal.ofRat rP :=
                    (CReal.ofRat_le_iff 0 _).mpr (by
                      have := Rat.mul_nonneg hBnn (Rat.le_of_lt (Rat.inv_pos.mpr hqDenPos))
                      rw [← Rat.div_def] at this; grind)
                  rcases hryAbs with hryPos | hryNeg
                  · have h1 := CReal.mul_le_mul_of_nonneg_left hryPos hrPnn
                    have hlo' :
                      (-CReal.ofRat rP) * ry ≤ (rx / ry - CReal.ofRat (bx.mid / by_.mid)) * ry := by
                      grind
                    have hhi' :
                      (rx / ry - CReal.ofRat (bx.mid / by_.mid)) * ry ≤ CReal.ofRat rP * ry := by
                      grind
                    have hryInvPos : (0 : CReal) < ry⁻¹ := by
                      have hp : (0 : CReal) < ry := by grind
                      rcases CReal.le_total 0 ry⁻¹ with hle | hge
                      · refine ⟨hle, fun h0 => ?_⟩
                        have := CReal.mul_inv_cancel hryNe; rw [← h0, CReal.mul_zero] at this
                        exact CReal.one_ne_zero this.symm
                      · exfalso
                        have := CReal.mul_le_mul_of_nonneg_left hge hp.1
                        rw [CReal.mul_inv_cancel hryNe, CReal.mul_zero] at this
                        have := CReal.zero_lt_one; grind
                    have hL := CReal.mul_le_mul_of_nonneg_right hlo' hryInvPos.1
                    have hR := CReal.mul_le_mul_of_nonneg_right hhi' hryInvPos.1
                    rw [CReal.mul_assoc, CReal.mul_assoc, CReal.mul_inv_cancel hryNe,
                      CReal.mul_one, CReal.mul_one] at hL hR
                    grind
                  · have h1 := CReal.mul_le_mul_of_nonneg_left hryNeg hrPnn
                    have hlo' : (-CReal.ofRat rP) * (-ry) ≤
                        (-(rx / ry - CReal.ofRat (bx.mid / by_.mid))) * (-ry) := by grind
                    have hhi' : (-(rx / ry - CReal.ofRat (bx.mid / by_.mid))) * (-ry) ≤
                        CReal.ofRat rP * (-ry) := by grind
                    have hnyNe : -ry ≠ 0 := by grind
                    have hnyInvPos : (0 : CReal) < (-ry)⁻¹ := by
                      have hp : (0 : CReal) < -ry := by grind
                      rcases CReal.le_total 0 (-ry)⁻¹ with hle | hge
                      · refine ⟨hle, fun h0 => ?_⟩
                        have := CReal.mul_inv_cancel hnyNe; rw [← h0, CReal.mul_zero] at this
                        exact CReal.one_ne_zero this.symm
                      · exfalso
                        have := CReal.mul_le_mul_of_nonneg_left hge hp.1
                        rw [CReal.mul_inv_cancel hnyNe, CReal.mul_zero] at this
                        have := CReal.zero_lt_one; grind
                    have hL := CReal.mul_le_mul_of_nonneg_right hlo' hnyInvPos.1
                    have hR := CReal.mul_le_mul_of_nonneg_right hhi' hnyInvPos.1
                    rw [CReal.mul_assoc, CReal.mul_assoc, CReal.mul_inv_cancel hnyNe,
                      CReal.mul_one, CReal.mul_one] at hL hR
                    grind
                have hfinL : CReal.ofRat (b.mid - b.rad) ≤ rx / ry := by
                  have h1 : CReal.ofRat (b.mid - b.rad) ≤ CReal.ofRat (bx.mid / by_.mid - rP) :=
                    (CReal.ofRat_le_iff _ _).mpr (by grind)
                  have h2 := CReal.add_le_add_left (CReal.ofRat (bx.mid / by_.mid)) hdiffBnd.1
                  rw [← CReal.ofRat_add] at h2
                  have hs1 : bx.mid / by_.mid + -rP = bx.mid / by_.mid - rP := by grind
                  have hs2 : CReal.ofRat (bx.mid / by_.mid) +
                      (rx / ry - CReal.ofRat (bx.mid / by_.mid)) = rx / ry := by grind
                  rw [hs1, hs2] at h2; exact CReal.le_trans h1 h2
                have hfinR : rx / ry ≤ CReal.ofRat (b.mid + b.rad) := by
                  have h1 : CReal.ofRat (bx.mid / by_.mid + rP) ≤ CReal.ofRat (b.mid + b.rad) :=
                    (CReal.ofRat_le_iff _ _).mpr (by grind)
                  have h2 := CReal.add_le_add_left (CReal.ofRat (bx.mid / by_.mid)) hdiffBnd.2
                  rw [← CReal.ofRat_add] at h2
                  have hs2 : CReal.ofRat (bx.mid / by_.mid) +
                      (rx / ry - CReal.ofRat (bx.mid / by_.mid)) = rx / ry := by grind
                  rw [hs2] at h2; exact CReal.le_trans h2 h1
                exact ⟨hfinL, hfinR⟩

theorem arb_sqrt_ball_sound {bx : RatBall} {vr : ArfVal}
    {err zloLo zlo rprop xhi radRes : Option Rat}
    (hmidPos : 0 < bx.mid) (hradLe : bx.rad ≤ bx.mid)
    (hxhi : magLe (magAddOpt (some bx.mid.abs) (some bx.rad)) xhi)
    (hcov : ArfRealErrCovers (cSqrt (CReal.ofRat bx.mid)) vr err)
    (hzloLo : magLe zloLo vr.absMagOpt)
    (hzlo : magLe zlo (magSubLowerOpt zloLo err))
    (hrprop :
      (bx.rad = 0 ∧ rprop = some 0) ∨
      (bx.rad ≠ 0 ∧ zlo ≠ some 0 ∧ magLe (magDivOpt (some bx.rad) zlo) rprop) ∨
      (bx.rad ≠ 0 ∧ zlo = some 0 ∧ magSqrtUpper xhi rprop))
    (hadd : magLe (magAddOpt rprop err) radRes)
    (hzloNn : ∀ q, zlo = some q → 0 ≤ q)
    (hrpNn : ∀ q, rprop = some q → 0 ≤ q)
    {vres : ArbVal}
    (hv : match vres with
      | .ball b => vr = .finite b.mid ∧ radRes = some b.rad
      | .indet => (∀ m, vr ≠ .finite m) ∨ radRes = none)
    {rx : CReal} (hx : CReal.inBall rx bx) :
    vres.contains (cSqrt rx) := by
  cases vres with
  | indet => trivial
  | ball b =>
    obtain ⟨rfl, rfl⟩ := hv
    cases rprop with
    | none => cases err <;> simp [magAddOpt, magLe] at hadd
    | some rP =>
      cases err with
      | none => simp [magAddOpt, magLe] at hadd
      | some e =>
        simp only [magAddOpt, magLe] at hadd
        obtain ⟨heNn, hmlo, hmhi⟩ := hcov
        have hrxNn : (0 : CReal) ≤ rx := by
          obtain ⟨hlo, _⟩ := hx
          exact CReal.le_trans ((CReal.ofRat_le_iff 0 _).mpr (by grind)) hlo
        have hmidNn : (0 : CReal) ≤ CReal.ofRat bx.mid :=
          (CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt hmidPos)
        have hsrNn := cSqrt_nonneg rx
        have hsmNn := cSqrt_nonneg (CReal.ofRat bx.mid)
        have hprop : CReal.ofRat (-rP) ≤ cSqrt rx - cSqrt (CReal.ofRat bx.mid) ∧
            cSqrt rx - cSqrt (CReal.ofRat bx.mid) ≤ CReal.ofRat rP := by
          rcases hrprop with ⟨hr0, hrp0⟩ | ⟨_, hzloNz, hdiv⟩ | ⟨_, _, hsqUp⟩
          · cases hrp0
            obtain ⟨hlo, hhi⟩ := hx
            rw [hr0] at hlo hhi
            have heq : rx = CReal.ofRat bx.mid := by
              have h1 : bx.mid - 0 = bx.mid := by grind
              have h2 : bx.mid + 0 = bx.mid := by grind
              rw [h1] at hlo; rw [h2] at hhi
              exact CReal.le_antisymm hhi hlo
            rw [heq, CReal.sub_self]; grind
          · cases zlo with
            | none =>
              cases zloLo with
              | none => simp [ArfVal.absMagOpt, magLe] at hzloLo
              | some _ => simp [magSubLowerOpt, magLe] at hzlo
            | some qZ =>
              have hqZPos : 0 < qZ := Rat.lt_of_le_of_ne (hzloNn qZ rfl)
                (Ne.symm fun h0 => hzloNz (by rw [h0]))
              simp only [magDivOpt, Rat.ne_of_gt hqZPos, ↓reduceIte, magLe] at hdiv
              have hqZLeSm : CReal.ofRat qZ ≤ cSqrt (CReal.ofRat bx.mid) := by
                cases zloLo with
                | none => simp [ArfVal.absMagOpt, magLe] at hzloLo
                | some qZl =>
                  simp only [ArfVal.absMagOpt, magSubLowerOpt, magLe] at hzloLo hzlo
                  have h1 : qZ ≤ b.mid.abs - e := by grind
                  by_cases hbm : 0 ≤ b.mid
                  · rw [Rat.abs_of_nonneg hbm] at h1
                    exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) hmlo
                  · rw [Rat.abs_of_nonpos (by grind)] at h1
                    have hle0 : -b.mid - e ≤ 0 := by
                      have := CReal.le_trans hsmNn hmhi
                      have hq : 0 ≤ b.mid + e := (CReal.ofRat_le_iff 0 _).mp this
                      grind
                    exact CReal.le_trans ((CReal.ofRat_le_iff _ 0).mpr (by grind)) hsmNn
              have hsumGe : CReal.ofRat qZ ≤ cSqrt rx + cSqrt (CReal.ofRat bx.mid) := by grind
              have hsumPos : (0 : CReal) < cSqrt rx + cSqrt (CReal.ofRat bx.mid) := by
                have := (CReal.ofRat_lt_iff 0 qZ).mpr hqZPos; grind
              have hsqDiff : (cSqrt rx - cSqrt (CReal.ofRat bx.mid)) *
                  (cSqrt rx + cSqrt (CReal.ofRat bx.mid)) = rx - CReal.ofRat bx.mid := by
                have e1 := cSqrt_mul_self hrxNn
                have e2 := cSqrt_mul_self hmidNn
                grind
              have hradLeP : bx.rad ≤ rP * qZ := by
                have := Rat.mul_le_mul_of_nonneg_right hdiv (Rat.le_of_lt hqZPos)
                rwa [Rat.div_mul_cancel (Rat.ne_of_gt hqZPos)] at this
              have hrPnn : (0 : Rat) ≤ rP := by
                have := Rat.mul_nonneg bx.rad_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hqZPos))
                rw [← Rat.div_def] at this; grind
              have hBnd : CReal.ofRat bx.rad ≤
                  CReal.ofRat rP * (cSqrt rx + cSqrt (CReal.ofRat bx.mid)) := by
                have h1 : CReal.ofRat bx.rad ≤ CReal.ofRat rP * CReal.ofRat qZ := by
                  rw [← CReal.ofRat_mul, CReal.ofRat_le_iff]; exact hradLeP
                exact CReal.le_trans h1
                  (CReal.mul_le_mul_of_nonneg_left hsumGe ((CReal.ofRat_le_iff 0 _).mpr hrPnn))
              have hinvPos : (0 : CReal) < (cSqrt rx + cSqrt (CReal.ofRat bx.mid))⁻¹ := by
                have hne : cSqrt rx + cSqrt (CReal.ofRat bx.mid) ≠ 0 := hsumPos.2.symm
                rcases CReal.le_total 0 (cSqrt rx + cSqrt (CReal.ofRat bx.mid))⁻¹ with hle | hge
                · refine ⟨hle, fun h0 => ?_⟩
                  have := CReal.mul_inv_cancel hne; rw [← h0, CReal.mul_zero] at this
                  exact CReal.one_ne_zero this.symm
                · exfalso
                  have := CReal.mul_le_mul_of_nonneg_left hge hsumPos.1
                  rw [CReal.mul_inv_cancel hne, CReal.mul_zero] at this
                  have := CReal.zero_lt_one; grind
              have hloMul : (-CReal.ofRat rP) * (cSqrt rx + cSqrt (CReal.ofRat bx.mid)) ≤
                  (cSqrt rx - cSqrt (CReal.ofRat bx.mid)) *
                    (cSqrt rx + cSqrt (CReal.ofRat bx.mid)) := by
                rw [hsqDiff]; obtain ⟨hlo, _⟩ := hx; grind
              have hhiMul : (cSqrt rx - cSqrt (CReal.ofRat bx.mid)) *
                  (cSqrt rx + cSqrt (CReal.ofRat bx.mid)) ≤
                  CReal.ofRat rP * (cSqrt rx + cSqrt (CReal.ofRat bx.mid)) := by
                rw [hsqDiff]; obtain ⟨_, hhi⟩ := hx; grind
              have hL := CReal.mul_le_mul_of_nonneg_right hloMul hinvPos.1
              have hR := CReal.mul_le_mul_of_nonneg_right hhiMul hinvPos.1
              rw [CReal.mul_assoc, CReal.mul_assoc, CReal.mul_inv_cancel hsumPos.2.symm,
                CReal.mul_one, CReal.mul_one] at hL hR
              grind
          · cases xhi with
            | none => simp [magSqrtUpper] at hsqUp
            | some qHi =>
              simp only [magAddOpt, magLe] at hxhi
              simp only [magSqrtUpper] at hsqUp
              have hhiGe : bx.mid + bx.rad ≤ qHi := by
                rwa [Rat.abs_of_nonneg (Rat.le_of_lt hmidPos)] at hxhi
              have hrPnn : (0 : Rat) ≤ rP := hrpNn rP rfl
              have hleSq : ∀ y : CReal, 0 ≤ y → y ≤ CReal.ofRat qHi → cSqrt y ≤ CReal.ofRat rP := by
                intro y hy0 hyHi
                rcases CReal.le_total (cSqrt y) (CReal.ofRat rP) with h | h
                · exact h
                · by_cases heq : cSqrt y = CReal.ofRat rP
                  · rw [heq]; exact CReal.le_refl _
                  · exfalso
                    have hlt : CReal.ofRat rP < cSqrt y :=
                      (CReal.lt_iff _ _).mpr ⟨h, fun hle => heq (CReal.le_antisymm hle h)⟩
                    have hposS : (0 : CReal) < cSqrt y :=
                      creal_lt_of_le_of_lt ((CReal.ofRat_le_iff 0 _).mpr hrPnn) hlt
                    have h1 := CReal.mul_le_mul_of_nonneg_right h
                      ((CReal.ofRat_le_iff 0 _).mpr hrPnn)
                    have h2 := CReal.mul_lt_mul_of_pos_left hlt hposS
                    have h3 : CReal.ofRat (rP * rP) < y := by
                      rw [CReal.ofRat_mul, ← cSqrt_mul_self hy0]
                      exact creal_lt_of_le_of_lt h1 h2
                    have h4 : y ≤ CReal.ofRat (rP * rP) :=
                      CReal.le_trans hyHi ((CReal.ofRat_le_iff _ _).mpr hsqUp)
                    grind
              have hsrLe : cSqrt rx ≤ CReal.ofRat rP :=
                hleSq rx hrxNn (CReal.le_trans hx.2 ((CReal.ofRat_le_iff _ _).mpr hhiGe))
              have hsmLe : cSqrt (CReal.ofRat bx.mid) ≤ CReal.ofRat rP :=
                hleSq _ hmidNn ((CReal.ofRat_le_iff _ _).mpr (by have := bx.rad_nonneg; grind))
              have hsrNn := cSqrt_nonneg rx
              have hsmNn := cSqrt_nonneg (CReal.ofRat bx.mid)
              exact ⟨by have := creal_sub_le_sub hsrNn hsmLe; rw [CReal.zero_sub,
                ← CReal.ofRat_neg] at this; exact this,
                by have := creal_sub_le_sub hsrLe hsmNn; rwa [CReal.sub_zero] at this⟩
        have hfinL : CReal.ofRat (b.mid - b.rad) ≤ cSqrt rx := by
          have h1 : CReal.ofRat (b.mid - b.rad) ≤ CReal.ofRat (b.mid - e) + CReal.ofRat (-rP) := by
            rw [← CReal.ofRat_add]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
          have h2 := creal_add_le_add hmlo hprop.1
          have hs : cSqrt (CReal.ofRat bx.mid) +
              (cSqrt rx - cSqrt (CReal.ofRat bx.mid)) = cSqrt rx := by grind
          rw [hs] at h2; exact CReal.le_trans h1 h2
        have hfinR : cSqrt rx ≤ CReal.ofRat (b.mid + b.rad) := by
          have h1 : CReal.ofRat (b.mid + e) + CReal.ofRat rP ≤ CReal.ofRat (b.mid + b.rad) := by
            rw [← CReal.ofRat_add]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
          have h2 := creal_add_le_add hmhi hprop.2
          have hs : cSqrt (CReal.ofRat bx.mid) +
              (cSqrt rx - cSqrt (CReal.ofRat bx.mid)) = cSqrt rx := by grind
          rw [hs] at h2; exact CReal.le_trans h2 h1
        exact ⟨hfinL, hfinR⟩

/-! ## 3. Monotonicity, Read Snapshots, & Aliasing-Bundle Spatial Lemmas -/

theorem MagReads.of_magAt {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagAt p v ⋆ R) m) : MagReads m p v :=
  ⟨R, hm⟩

theorem MagReads.load_pair {p : BitVec 64} {v : Option Rat} {m : Mem 64}
    (hr : MagReads m p v) :
    ∃ man exp : BitVec 64,
      MagWord.Wf man exp ∧ MagWord.val man exp = v ∧
      loadVal m i64 p = some man ∧ loadVal m i64 (p + 8#64) = some exp := by
  obtain ⟨R, hm⟩ := hr
  obtain ⟨m1, m2, hu, hd, ⟨man, exp, hwf, hval, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p man ⋆ cell64 (p + 8#64) exp) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨man, exp, hwf, hval, loadVal_cell64 (by framecalc using h0),
    loadVal_cell64 (by framecalc using h0)⟩

theorem ArfReads.mono {st st' : PoolState} {m : Mem 64} {p : BitVec 64} {v : ArfVal}
    (hExt : st.Extends st') (h : ArfReads st m p v) : ArfReads st' m p v := by
  obtain ⟨mant, exp, spec, hwf, h0, h1, h2⟩ := h
  exact ⟨mant, exp, spec, ArfWord.Wf.mono hExt hwf, h0, h1, h2⟩

theorem ArfReads.of_arfAt {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) : ArfReads st m p v := by
  obtain ⟨mant, exp, spec, hwf, h0, h1, h2, _⟩ := arfAt_load_triple hm
  exact ⟨mant, exp, spec, hwf, h0, h1, h2⟩

theorem ArbReads.mono {st st' : PoolState} {m : Mem 64} {p : BitVec 64} {v : ArbVal}
    (hExt : st.Extends st') (h : ArbReads st m p v) : ArbReads st' m p v := by
  obtain ⟨mv, rv, hrel, hrf, hrm⟩ := h
  exact ⟨mv, rv, hrel, ArfReads.mono hExt hrf, hrm⟩

theorem ArbReads.of_arbAt {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : ArbReads st m p v := by
  obtain ⟨m1, m2, hu, hd, ⟨mv, rv, hrel, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((ArfAt st p mv ⋆ MagAt (p + 24#64) rv) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨mv, rv, hrel, ArfReads.of_arfAt (by framecalc using h0),
    MagReads.of_magAt (by framecalc using h0)⟩

theorem ArfUnaryRest.mono {st st' : PoolState} {resPtr xPtr : BitVec 64} {vx : ArfVal}
    {m : Mem 64} (hExt : st.Extends st') (h : ArfUnaryRest st resPtr xPtr vx m) :
    ArfUnaryRest st' resPtr xPtr vx m := by
  unfold ArfUnaryRest at h ⊢
  by_cases heq : resPtr = xPtr
  · simp only [heq, ↓reduceIte] at h ⊢; exact h
  · simp only [heq, ↓reduceIte] at h ⊢; exact ArfAt.mono hExt h

theorem ArfBinRest.mono {st st' : PoolState} {resPtr xPtr yPtr : BitVec 64} {vx vy : ArfVal}
    {m : Mem 64} (hExt : st.Extends st') (h : ArfBinRest st resPtr xPtr yPtr vx vy m) :
    ArfBinRest st' resPtr xPtr yPtr vx vy m := by
  unfold ArfBinRest at h ⊢
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at h ⊢
    by_cases h2 : resPtr = yPtr
    · simp only [h2, ↓reduceIte] at h ⊢; exact h
    · simp only [h2, ↓reduceIte] at h ⊢; exact ArfAt.mono hExt h
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : resPtr = yPtr
    · simp only [h2, ↓reduceIte] at h ⊢; exact ArfAt.mono hExt h
    · simp only [h2, ↓reduceIte] at h ⊢
      by_cases h3 : xPtr = yPtr
      · simp only [h3, ↓reduceIte] at h ⊢; exact ArfAt.mono hExt h
      · simp only [h3, ↓reduceIte] at h ⊢
        have h' := sep_mono (fun _ ha => ArfAt.mono hExt ha) h
        rw [sep_comm] at h' ⊢; exact sep_mono (fun _ hb => ArfAt.mono hExt hb) h'

theorem ArbUnaryRest.mono {st st' : PoolState} {resPtr xPtr : BitVec 64} {vx : ArbVal}
    {m : Mem 64} (hExt : st.Extends st') (h : ArbUnaryRest st resPtr xPtr vx m) :
    ArbUnaryRest st' resPtr xPtr vx m := by
  unfold ArbUnaryRest at h ⊢
  by_cases heq : resPtr = xPtr
  · simp only [heq, ↓reduceIte] at h ⊢; exact h
  · simp only [heq, ↓reduceIte] at h ⊢; exact ArbAt.mono hExt h

theorem ArbBinRest.mono {st st' : PoolState} {resPtr xPtr yPtr : BitVec 64} {vx vy : ArbVal}
    {m : Mem 64} (hExt : st.Extends st') (h : ArbBinRest st resPtr xPtr yPtr vx vy m) :
    ArbBinRest st' resPtr xPtr yPtr vx vy m := by
  unfold ArbBinRest at h ⊢
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at h ⊢
    by_cases h2 : resPtr = yPtr
    · simp only [h2, ↓reduceIte] at h ⊢; exact h
    · simp only [h2, ↓reduceIte] at h ⊢; exact ArbAt.mono hExt h
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : resPtr = yPtr
    · simp only [h2, ↓reduceIte] at h ⊢; exact ArbAt.mono hExt h
    · simp only [h2, ↓reduceIte] at h ⊢
      by_cases h3 : xPtr = yPtr
      · simp only [h3, ↓reduceIte] at h ⊢; exact ArbAt.mono hExt h
      · simp only [h3, ↓reduceIte] at h ⊢
        have h' := sep_mono (fun _ ha => ArbAt.mono hExt ha) h
        rw [sep_comm] at h' ⊢; exact sep_mono (fun _ hb => ArbAt.mono hExt hb) h'

theorem OptArbAt.mono {st st' : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hExt : st.Extends st') (h : OptArbAt st p v m) : OptArbAt st' p v m := by
  unfold OptArbAt at h ⊢
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at h ⊢; exact h
  · simp only [hp, ↓reduceIte] at h ⊢; exact ArbAt.mono hExt h

theorem ArbSinCosRest.mono {st st' : PoolState} {sPtr cPtr xPtr : BitVec 64} {vx : ArbVal}
    {m : Mem 64} (hExt : st.Extends st') (h : ArbSinCosRest st sPtr cPtr xPtr vx m) :
    ArbSinCosRest st' sPtr cPtr xPtr vx m := by
  unfold ArbSinCosRest at h ⊢
  by_cases hp : xPtr = sPtr ∨ xPtr = cPtr
  · simp only [hp, ↓reduceIte] at h ⊢
    by_cases h0 : xPtr = 0#64
    · simp only [h0, ↓reduceIte] at h ⊢; exact ArbAt.mono hExt h
    · simp only [h0, ↓reduceIte] at h ⊢; exact h
  · simp only [hp, ↓reduceIte] at h ⊢; exact ArbAt.mono hExt h

theorem arfUnaryPre_extract {st : PoolState} {resPtr xPtr : BitVec 64} {vx : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfUnaryPre st resPtr xPtr vx ⋆ R) m) :
    ArfReads st m xPtr vx ∧ (ArfSlot resPtr ⋆ ArfUnaryRest st resPtr xPtr vx ⋆ R) m := by
  unfold ArfUnaryPre at hm; unfold ArfUnaryRest
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    have hslot := sep_mono (P' := ArfSlot resPtr) (fun _ h => arfAt_to_slot h) hm
    exact ⟨ArfReads.of_arfAt hm, by framecalc using hslot⟩
  · simp only [heq, ↓reduceIte] at hm ⊢
    exact ⟨ArfReads.of_arfAt (by framecalc using hm), hm⟩

theorem arfUnaryPre_of_disj {st : PoolState} {resPtr xPtr : BitVec 64} {vx : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : resPtr ≠ xPtr)
    (hm : (ArfSlot resPtr ⋆ ArfAt st xPtr vx ⋆ R) m) :
    (ArfUnaryPre st resPtr xPtr vx ⋆ R) m := by
  unfold ArfUnaryPre; simp only [hne, ↓reduceIte]; framecalc using hm

theorem arfUnaryPre_of_eq {st : PoolState} {p : BitVec 64} {vx : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p vx ⋆ R) m) :
    (ArfUnaryPre st p p vx ⋆ R) m := by
  unfold ArfUnaryPre; simp only [↓reduceIte]; exact hm

theorem arfBinPre_extract {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {vx vy : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfBinPre st resPtr xPtr yPtr vx vy ⋆ R) m) :
    ArfReads st m xPtr vx ∧ ArfReads st m yPtr vy ∧
    (ArfSlot resPtr ⋆ ArfBinRest st resPtr xPtr yPtr vx vy ⋆ R) m := by
  unfold ArfBinPre at hm; unfold ArfBinRest
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (ArfAt st resPtr vx ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      have hr := ArfReads.of_arfAt h0
      have hslot := sep_mono (P' := ArfSlot resPtr) (fun _ h => arfAt_to_slot h) h0
      exact ⟨hr, hr, by framecalc using hslot⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      have hrx := ArfReads.of_arfAt (by framecalc using hm : (ArfAt st resPtr vx ⋆ _) m)
      have hry := ArfReads.of_arfAt (by framecalc using hm : (ArfAt st yPtr vy ⋆ _) m)
      have hslot := sep_mono (P' := ArfSlot resPtr) (fun _ h => arfAt_to_slot h)
        (by framecalc using hm : (ArfAt st resPtr vx ⋆ _) m)
      exact ⟨hrx, hry, by framecalc using hslot⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      have hry := ArfReads.of_arfAt (by framecalc using hm : (ArfAt st resPtr vy ⋆ _) m)
      have hrx := ArfReads.of_arfAt (by framecalc using hm : (ArfAt st xPtr vx ⋆ _) m)
      have hslot := sep_mono (P' := ArfSlot resPtr) (fun _ h => arfAt_to_slot h)
        (by framecalc using hm : (ArfAt st resPtr vy ⋆ _) m)
      exact ⟨hrx, hry, by framecalc using hslot⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢
        obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((ArfSlot resPtr ⋆ ArfAt st xPtr vx) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        have hr := ArfReads.of_arfAt (by framecalc using h0 : (ArfAt st xPtr vx ⋆ _) m)
        exact ⟨hr, hr, by framecalc using h0⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact ⟨ArfReads.of_arfAt (by framecalc using hm),
          ArfReads.of_arfAt (by framecalc using hm), by framecalc using hm⟩

theorem arfBinPre_to_add_fresh_y {st : PoolState} {resPtr xPtr yPtr nyPtr : BitVec 64}
    {vx vy vny : ArfVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hnyRes : nyPtr ≠ resPtr) (hnyX : nyPtr ≠ xPtr)
    (hm : (ArfBinPre st resPtr xPtr yPtr vx vy ⋆ ArfAt st nyPtr vny ⋆ R) m) :
    ∃ Extra : PoolState → Mem 64 → Prop,
      (∀ st1 st2 m', st1.Extends st2 → Extra st1 m' → Extra st2 m') ∧
      (ArfBinPre st resPtr xPtr nyPtr vx vny ⋆ Extra st ⋆ R) m ∧
      (∀ st' m' P, (ArfBinRest st' resPtr xPtr nyPtr vx vny ⋆ Extra st' ⋆ P) m' →
        (ArfBinRest st' resPtr xPtr yPtr vx vy ⋆ ArfAt st' nyPtr vny ⋆ P) m') := by
  have hResNy : resPtr ≠ nyPtr := hnyRes.symm
  have hXNy : xPtr ≠ nyPtr := hnyX.symm
  unfold ArfBinPre at hm ⊢; unfold ArfBinRest
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [hResNy, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      rw [sep_assoc] at hm
      obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (ArfAt st resPtr vx ⋆ (ArfAt st nyPtr vny ⋆ R)) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      refine ⟨fun _ => emp, fun _ _ _ _ h => h, by dsimp only; framecalc using h0,
        fun st' m' P hm' => by dsimp only at hm'; framecalc using hm'⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      refine ⟨fun st' => ArfAt st' yPtr vy, fun _ _ _ hE h => ArfAt.mono hE h,
        by dsimp only; framecalc using hm, fun st' m' P hm' => by
          dsimp only at hm'; framecalc using hm'⟩
  · simp only [h1, hResNy, hXNy, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      have hslot := sep_mono (P' := ArfSlot resPtr) (fun _ h => arfAt_to_slot h)
        (by framecalc using hm : (ArfAt st resPtr vy ⋆ _) m)
      refine ⟨fun _ => emp, fun _ _ _ _ h => h, by dsimp only; framecalc using hslot,
        fun st' m' P hm' => by dsimp only at hm'; framecalc using hm'⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢
        rw [sep_assoc] at hm
        obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((ArfSlot resPtr ⋆ ArfAt st xPtr vx) ⋆ (ArfAt st nyPtr vny ⋆ R)) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        refine ⟨fun _ => emp, fun _ _ _ _ h => h, by dsimp only; framecalc using h0,
          fun st' m' P hm' => by dsimp only at hm'; framecalc using hm'⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        refine ⟨fun st' => ArfAt st' yPtr vy, fun _ _ _ hE h => ArfAt.mono hE h,
          by dsimp only; framecalc using hm, fun st' m' P hm' => by
            dsimp only at hm'; framecalc using hm'⟩

theorem arb_at_unpack {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) :
    ∃ (mv : ArfVal) (rv : Option Rat),
      (match v with
       | .ball b => mv = .finite b.mid ∧ rv = some b.rad
       | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none) ∧
      (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨mv, rv, hrel, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((ArfAt st p mv ⋆ MagAt (p + 24#64) rv) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨mv, rv, by cases v <;> exact hrel, by framecalc using h0⟩

theorem arb_at_pack {st : PoolState} {p : BitVec 64} {mv : ArfVal} {rv : Option Rat}
    {v : ArbVal}
    (hrel : match v with
      | .ball b => mv = .finite b.mid ∧ rv = some b.rad
      | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ R) m) :
    (ArbAt st p v ⋆ R) m := by
  have h0 : ((ArfAt st p mv ⋆ MagAt (p + 24#64) rv) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨mv, rv, hrel, hm1⟩, hm2⟩

theorem arbAt_pack_auto {st : PoolState} {p : BitVec 64} {mv : ArfVal} {rv : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ R) m) :
    ∃ v : ArbVal,
      (match v with
       | .ball b => mv = .finite b.mid ∧ rv = some b.rad
       | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none) ∧
      (ArbAt st p v ⋆ R) m := by
  obtain ⟨man, exp, hwfM, hvalM, _, _⟩ :=
    MagReads.load_pair (MagReads.of_magAt (by framecalc using hm : (MagAt (p + 24#64) rv ⋆ _) m))
  cases mv with
  | finite q =>
    cases rv with
    | none => exact ⟨.indet, Or.inr rfl, arb_at_pack (v := .indet) (Or.inr rfl) hm⟩
    | some r =>
      have hrnn : 0 ≤ r := magVal_nonneg hwfM hvalM
      exact ⟨.ball ⟨q, r, hrnn⟩, ⟨rfl, rfl⟩, arb_at_pack (v := .ball ⟨q, r, hrnn⟩) ⟨rfl, rfl⟩ hm⟩
  | posInf => exact ⟨.indet, Or.inl (fun _ h => by
    cases h), arb_at_pack (v := .indet) (Or.inl (fun _ h => by cases h)) hm⟩
  | negInf => exact ⟨.indet, Or.inl (fun _ h => by
    cases h), arb_at_pack (v := .indet) (Or.inl (fun _ h => by cases h)) hm⟩
  | nan => exact ⟨.indet, Or.inl (fun _ h => by
    cases h), arb_at_pack (v := .indet) (Or.inl (fun _ h => by cases h)) hm⟩

theorem arb_at_to_slot {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : ArbSlot p m := by
  unfold ArbSlot
  obtain ⟨mv, rv, _, h⟩ := hm
  have h1 := sep_mono (fun _ ha => arfAt_to_slot ha) h
  rw [sep_comm] at h1 ⊢
  exact sep_mono (fun _ hb => magAt_to_slot hb) h1

theorem arb_slot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ R) m) : (ArfSlot p ⋆ MagSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  have h0 : ((ArfSlot p ⋆ MagSlot (p + 24#64)) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h0

theorem arb_slot_pack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot p ⋆ MagSlot (p + 24#64) ⋆ R) m) : (ArbSlot p ⋆ R) m := by
  have h0 : ((ArfSlot p ⋆ MagSlot (p + 24#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩

theorem arbUnaryPre_extract {st : PoolState} {resPtr xPtr : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbUnaryPre st resPtr xPtr vx ⋆ R) m) :
    ArbReads st m xPtr vx ∧ (ArbSlot resPtr ⋆ ArbUnaryRest st resPtr xPtr vx ⋆ R) m := by
  unfold ArbUnaryPre at hm; unfold ArbUnaryRest
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    have hslot := sep_mono (P' := ArbSlot resPtr) (fun _ h => arb_at_to_slot h) hm
    exact ⟨ArbReads.of_arbAt hm, by framecalc using hslot⟩
  · simp only [heq, ↓reduceIte] at hm ⊢
    exact ⟨ArbReads.of_arbAt (by framecalc using hm), hm⟩

theorem arbUnaryPre_of_disj {st : PoolState} {resPtr xPtr : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : resPtr ≠ xPtr)
    (hm : (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ R) m) :
    (ArbUnaryPre st resPtr xPtr vx ⋆ R) m := by
  unfold ArbUnaryPre; simp only [hne, ↓reduceIte]; framecalc using hm

theorem arbUnaryPre_of_eq {st : PoolState} {p : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p vx ⋆ R) m) :
    (ArbUnaryPre st p p vx ⋆ R) m := by
  unfold ArbUnaryPre; simp only [↓reduceIte]; exact hm

/-- Aliasing-safe unary `mag_t` precondition bundle (`res = x` in-place or disjoint). -/
def MagUnaryPre (resPtr xPtr : BitVec 64) (vx : Option Rat) : Mem 64 → Prop :=
  if resPtr = xPtr then MagAt resPtr vx else MagSlot resPtr ⋆ MagAt xPtr vx

theorem magUnaryPre_extract {resPtr xPtr : BitVec 64} {vx : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (MagUnaryPre resPtr xPtr vx ⋆ R) m) :
    MagReads m xPtr vx ∧ (MagSlot resPtr ⋆ MagUnaryRest resPtr xPtr vx ⋆ R) m := by
  unfold MagUnaryPre at hm; unfold MagUnaryRest
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    have hslot := sep_mono (P' := MagSlot resPtr) (fun _ h => magAt_to_slot h) hm
    exact ⟨MagReads.of_magAt hm, by framecalc using hslot⟩
  · simp only [heq, ↓reduceIte] at hm ⊢
    exact ⟨MagReads.of_magAt (by framecalc using hm), hm⟩

theorem arbUnaryPre_split_arf_mag {st : PoolState} {resPtr xPtr : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbUnaryPre st resPtr xPtr vx ⋆ R) m) :
    ∃ (mv : ArfVal) (rv : Option Rat),
      (match vx with
       | .ball b => mv = .finite b.mid ∧ rv = some b.rad
       | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none) ∧
      (ArfUnaryPre st resPtr xPtr mv ⋆ MagUnaryPre (resPtr + 24#64) (xPtr + 24#64) rv ⋆ R) m := by
  unfold ArbUnaryPre at hm; unfold ArfUnaryPre MagUnaryPre
  have hiff : (resPtr + 24#64 = xPtr + 24#64) ↔ resPtr = xPtr := by
    constructor
    · intro h; have := congrArg (· - 24#64) h; simpa [BitVec.add_sub_cancel] using this
    · intro h; rw [h]
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    obtain ⟨mv, rv, hrel, hmu⟩ := arb_at_unpack hm
    exact ⟨mv, rv, by cases vx <;> exact hrel, by framecalc using hmu⟩
  · have hne24 : resPtr + 24#64 ≠ xPtr + 24#64 := fun h => heq (hiff.mp h)
    simp only [heq, hne24, ↓reduceIte] at hm ⊢
    obtain ⟨mv, rv, hrel, hmu⟩ := arb_at_unpack (by framecalc using hm : (ArbAt st xPtr vx ⋆ _) m)
    have hms := arb_slot_unpack (by framecalc using hmu : (ArbSlot resPtr ⋆ _) m)
    exact ⟨mv, rv, by cases vx <;> exact hrel, by framecalc using hms⟩

theorem arbUnaryPre_split_arf {st : PoolState} {resPtr xPtr : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbUnaryPre st resPtr xPtr vx ⋆ R) m) :
    ∃ (mv : ArfVal) (rv : Option Rat),
      (match vx with
       | .ball b => mv = .finite b.mid ∧ rv = some b.rad
       | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none) ∧
      (ArfUnaryPre st resPtr xPtr mv ⋆ MagSlot (resPtr + 24#64) ⋆
        MagUnaryRest (resPtr + 24#64) (xPtr + 24#64) rv ⋆ R) m := by
  unfold ArbUnaryPre at hm; unfold ArfUnaryPre MagUnaryRest
  have hiff : (resPtr + 24#64 = xPtr + 24#64) ↔ resPtr = xPtr := by
    constructor
    · intro h; have := congrArg (· - 24#64) h; simpa [BitVec.add_sub_cancel] using this
    · intro h; rw [h]
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    obtain ⟨mv, rv, hrel, hmu⟩ := arb_at_unpack hm
    have hms := sep_mono (P' := MagSlot (resPtr + 24#64)) (fun _ h => magAt_to_slot h)
      (by framecalc using hmu : (MagAt (resPtr + 24#64) rv ⋆ _) m)
    exact ⟨mv, rv, by cases vx <;> exact hrel, by framecalc using hms⟩
  · have hne24 : resPtr + 24#64 ≠ xPtr + 24#64 := fun h => heq (hiff.mp h)
    simp only [heq, hne24, ↓reduceIte] at hm ⊢
    obtain ⟨mv, rv, hrel, hmu⟩ := arb_at_unpack (by framecalc using hm : (ArbAt st xPtr vx ⋆ _) m)
    have hms := arb_slot_unpack (by framecalc using hmu : (ArbSlot resPtr ⋆ _) m)
    exact ⟨mv, rv, by cases vx <;> exact hrel, by framecalc using hms⟩

theorem arbUnaryRest_join_arf {st : PoolState} {resPtr xPtr : BitVec 64} {vx : ArbVal}
    {mv : ArfVal} {rv : Option Rat}
    (hrel : match vx with
      | .ball b => mv = .finite b.mid ∧ rv = some b.rad
      | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfUnaryRest st resPtr xPtr mv ⋆
      MagUnaryRest (resPtr + 24#64) (xPtr + 24#64) rv ⋆ R) m) :
    (ArbUnaryRest st resPtr xPtr vx ⋆ R) m := by
  unfold ArfUnaryRest MagUnaryRest at hm; unfold ArbUnaryRest
  have hiff : (resPtr + 24#64 = xPtr + 24#64) ↔ resPtr = xPtr := by
    constructor
    · intro h; have := congrArg (· - 24#64) h; simpa [BitVec.add_sub_cancel] using this
    · intro h; rw [h]
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢; framecalc using hm
  · have hne24 : resPtr + 24#64 ≠ xPtr + 24#64 := fun h => heq (hiff.mp h)
    simp only [heq, hne24, ↓reduceIte] at hm ⊢
    exact arb_at_pack hrel (by framecalc using hm)

theorem arbUnaryPre_to_binPre_self {st : PoolState} {resPtr xPtr : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbUnaryPre st resPtr xPtr vx ⋆ R) m) :
    (ArbBinPre st resPtr xPtr xPtr vx vx ⋆ R) m := by
  unfold ArbUnaryPre at hm; unfold ArbBinPre
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, hm1⟩, hm2⟩
  · simp only [heq, ↓reduceIte] at hm ⊢
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, hm1⟩, hm2⟩

theorem arbBinRest_self_eq_unaryRest (st : PoolState) (resPtr xPtr : BitVec 64) (vx : ArbVal) :
    ArbBinRest st resPtr xPtr xPtr vx vx = ArbUnaryRest st resPtr xPtr vx := by
  funext m; unfold ArbBinRest ArbUnaryRest
  by_cases heq : resPtr = xPtr <;> simp [heq]

theorem arbBinPre_extract {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbBinPre st resPtr xPtr yPtr vx vy ⋆ R) m) :
    ArbReads st m xPtr vx ∧ ArbReads st m yPtr vy ∧
    (ArbSlot resPtr ⋆ ArbBinRest st resPtr xPtr yPtr vx vy ⋆ R) m := by
  unfold ArbBinPre at hm; unfold ArbBinRest
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (ArbAt st resPtr vx ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      have hr := ArbReads.of_arbAt h0
      have hslot := sep_mono (P' := ArbSlot resPtr) (fun _ h => arb_at_to_slot h) h0
      exact ⟨hr, hr, by framecalc using hslot⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      have hrx := ArbReads.of_arbAt (by framecalc using hm : (ArbAt st resPtr vx ⋆ _) m)
      have hry := ArbReads.of_arbAt (by framecalc using hm : (ArbAt st yPtr vy ⋆ _) m)
      have hslot := sep_mono (P' := ArbSlot resPtr) (fun _ h => arb_at_to_slot h)
        (by framecalc using hm : (ArbAt st resPtr vx ⋆ _) m)
      exact ⟨hrx, hry, by framecalc using hslot⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      have hry := ArbReads.of_arbAt (by framecalc using hm : (ArbAt st resPtr vy ⋆ _) m)
      have hrx := ArbReads.of_arbAt (by framecalc using hm : (ArbAt st xPtr vx ⋆ _) m)
      have hslot := sep_mono (P' := ArbSlot resPtr) (fun _ h => arb_at_to_slot h)
        (by framecalc using hm : (ArbAt st resPtr vy ⋆ _) m)
      exact ⟨hrx, hry, by framecalc using hslot⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢
        obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((ArbSlot resPtr ⋆ ArbAt st xPtr vx) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        have hr := ArbReads.of_arbAt (by framecalc using h0 : (ArbAt st xPtr vx ⋆ _) m)
        exact ⟨hr, hr, by framecalc using h0⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact ⟨ArbReads.of_arbAt (by framecalc using hm),
          ArbReads.of_arbAt (by framecalc using hm), by framecalc using hm⟩

private theorem add24_inj_iff (a b : BitVec 64) : (a + 24#64 = b + 24#64) ↔ a = b := by
  constructor
  · intro h; have := congrArg (· - 24#64) h; simpa [BitVec.add_sub_cancel] using this
  · intro h; rw [h]

theorem arbBinPre_split_arf {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbBinPre st resPtr xPtr yPtr vx vy ⋆ R) m) :
    ∃ (mvx mvy : ArfVal) (rvx rvy : Option Rat),
      (match vx with
       | .ball b => mvx = .finite b.mid ∧ rvx = some b.rad
       | .indet => (∀ q, mvx ≠ .finite q) ∨ rvx = none) ∧
      (match vy with
       | .ball b => mvy = .finite b.mid ∧ rvy = some b.rad
       | .indet => (∀ q, mvy ≠ .finite q) ∨ rvy = none) ∧
      (ArfBinPre st resPtr xPtr yPtr mvx mvy ⋆ MagSlot (resPtr + 24#64) ⋆
        MagBinRest (resPtr + 24#64) (xPtr + 24#64) (yPtr + 24#64) rvx rvy ⋆ R) m := by
  unfold ArbBinPre at hm; unfold ArfBinPre MagBinRest
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (ArbAt st resPtr vx ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      obtain ⟨mv, rv, hrel, hmu⟩ := arb_at_unpack h0
      have hms := sep_mono (P' := MagSlot (resPtr + 24#64)) (fun _ h => magAt_to_slot h)
        (by framecalc using hmu : (MagAt (resPtr + 24#64) rv ⋆ _) m)
      have hfin : ((fun m =>
        mv = mv ∧ ArfAt st resPtr mv m) ⋆ (MagSlot (resPtr + 24#64) ⋆ emp ⋆ R)) m := by
        obtain ⟨ma, mb, hua, hda, hma, hmb⟩ :=
          sep_iff.mp (by framecalc using hms : (ArfAt st resPtr mv ⋆ (MagSlot (resPtr + 24#64) ⋆
            emp ⋆ R)) m)
        exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, hma⟩, hmb⟩
      refine ⟨mv, mv, rv, rv, by cases vx <;> exact hrel, by cases vx <;> exact hrel, ?_⟩
      simpa [sep_assoc] using hfin
    · have h2' : resPtr + 24#64 ≠ yPtr + 24#64 := fun h => h2 ((add24_inj_iff _ _).mp h)
      simp only [h2, h2', ↓reduceIte] at hm ⊢
      obtain ⟨mvx, rvx, hrx, hmu1⟩ :=
        arb_at_unpack (by framecalc using hm : (ArbAt st resPtr vx ⋆ _) m)
      obtain ⟨mvy, rvy, hry, hmu2⟩ :=
        arb_at_unpack (by framecalc using hmu1 : (ArbAt st yPtr vy ⋆ _) m)
      have hms := sep_mono (P' := MagSlot (resPtr + 24#64)) (fun _ h => magAt_to_slot h)
        (by framecalc using hmu2 : (MagAt (resPtr + 24#64) rvx ⋆ _) m)
      exact ⟨mvx, mvy, rvx, rvy, by cases vx <;> exact hrx, by cases vy <;> exact hry,
        by framecalc using hms⟩
  · have h1' : resPtr + 24#64 ≠ xPtr + 24#64 := fun h => h1 ((add24_inj_iff _ _).mp h)
    simp only [h1, h1', ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      obtain ⟨mvy, rvy, hry, hmu1⟩ :=
        arb_at_unpack (by framecalc using hm : (ArbAt st resPtr vy ⋆ _) m)
      obtain ⟨mvx, rvx, hrx, hmu2⟩ :=
        arb_at_unpack (by framecalc using hmu1 : (ArbAt st xPtr vx ⋆ _) m)
      have hms := sep_mono (P' := MagSlot (resPtr + 24#64)) (fun _ h => magAt_to_slot h)
        (by framecalc using hmu2 : (MagAt (resPtr + 24#64) rvy ⋆ _) m)
      exact ⟨mvx, mvy, rvx, rvy, by cases vx <;> exact hrx, by cases vy <;> exact hry,
        by framecalc using hms⟩
    · have h2' : resPtr + 24#64 ≠ yPtr + 24#64 := fun h => h2 ((add24_inj_iff _ _).mp h)
      simp only [h2, h2', ↓reduceIte] at hm ⊢
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢
        obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((ArbSlot resPtr ⋆ ArbAt st xPtr vx) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        obtain ⟨mv, rv, hrel, hmu⟩ :=
          arb_at_unpack (by framecalc using h0 : (ArbAt st xPtr vx ⋆ _) m)
        have hms := arb_slot_unpack (by framecalc using hmu : (ArbSlot resPtr ⋆ _) m)
        have hfin : ((fun m => mv = mv ∧ (ArfSlot resPtr ⋆ ArfAt st xPtr mv) m) ⋆
            (MagSlot (resPtr + 24#64) ⋆ MagAt (xPtr + 24#64) rv ⋆ R)) m := by
          obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp
            (by framecalc using hms :
              ((ArfSlot resPtr ⋆ ArfAt st xPtr mv) ⋆
                (MagSlot (resPtr + 24#64) ⋆ MagAt (xPtr + 24#64) rv ⋆ R)) m)
          exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, hma⟩, hmb⟩
        refine ⟨mv, mv, rv, rv, by cases vx <;> exact hrel, by cases vx <;> exact hrel, ?_⟩
        simpa [sep_assoc] using hfin
      · have h3' : xPtr + 24#64 ≠ yPtr + 24#64 := fun h => h3 ((add24_inj_iff _ _).mp h)
        simp only [h3, h3', ↓reduceIte] at hm ⊢
        obtain ⟨mvx, rvx, hrx, hmu1⟩ :=
          arb_at_unpack (by framecalc using hm : (ArbAt st xPtr vx ⋆ _) m)
        obtain ⟨mvy, rvy, hry, hmu2⟩ :=
          arb_at_unpack (by framecalc using hmu1 : (ArbAt st yPtr vy ⋆ _) m)
        have hms := arb_slot_unpack (by framecalc using hmu2 : (ArbSlot resPtr ⋆ _) m)
        exact ⟨mvx, mvy, rvx, rvy, by cases vx <;> exact hrx, by cases vy <;> exact hry,
          by framecalc using hms⟩

theorem arbBinRest_join_arf {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {vx vy : ArbVal}
    {mvx mvy : ArfVal} {rvx rvy : Option Rat}
    (hrx : match vx with
      | .ball b => mvx = .finite b.mid ∧ rvx = some b.rad
      | .indet => (∀ q, mvx ≠ .finite q) ∨ rvx = none)
    (hry : match vy with
      | .ball b => mvy = .finite b.mid ∧ rvy = some b.rad
      | .indet => (∀ q, mvy ≠ .finite q) ∨ rvy = none)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfBinRest st resPtr xPtr yPtr mvx mvy ⋆
      MagBinRest (resPtr + 24#64) (xPtr + 24#64) (yPtr + 24#64) rvx rvy ⋆ R) m) :
    (ArbBinRest st resPtr xPtr yPtr vx vy ⋆ R) m := by
  unfold ArfBinRest MagBinRest at hm; unfold ArbBinRest
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢; framecalc using hm
    · have h2' : resPtr + 24#64 ≠ yPtr + 24#64 := fun h => h2 ((add24_inj_iff _ _).mp h)
      simp only [h2, h2', ↓reduceIte] at hm ⊢; exact arb_at_pack hry (by framecalc using hm)
  · have h1' : resPtr + 24#64 ≠ xPtr + 24#64 := fun h => h1 ((add24_inj_iff _ _).mp h)
    simp only [h1, h1', ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢; exact arb_at_pack hrx (by framecalc using hm)
    · have h2' : resPtr + 24#64 ≠ yPtr + 24#64 := fun h => h2 ((add24_inj_iff _ _).mp h)
      simp only [h2, h2', ↓reduceIte] at hm ⊢
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢; exact arb_at_pack hrx (by framecalc using hm)
      · have h3' : xPtr + 24#64 ≠ yPtr + 24#64 := fun h => h3 ((add24_inj_iff _ _).mp h)
        simp only [h3, h3', ↓reduceIte] at hm ⊢
        have hpx := arb_at_pack hrx (by framecalc using hm :
          (ArfAt st xPtr mvx ⋆ MagAt (xPtr + 24#64) rvx ⋆ _) m)
        have hpy := arb_at_pack hry (by framecalc using hpx :
          (ArfAt st yPtr mvy ⋆ MagAt (yPtr + 24#64) rvy ⋆ _) m)
        framecalc using hpy

theorem arbSinCosPre_extract {st : PoolState} {sPtr cPtr xPtr : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSinCosPre st sPtr cPtr xPtr vx ⋆ R) m) :
    ArbReads st m xPtr vx ∧
    (OptArbSlot sPtr ⋆ OptArbSlot cPtr ⋆ ArbSinCosRest st sPtr cPtr xPtr vx ⋆ R) m := by
  unfold ArbSinCosPre at hm; unfold ArbSinCosRest
  by_cases hs : sPtr = xPtr
  · subst hs; simp only [true_or, ↓reduceIte] at hm ⊢
    by_cases h0 : sPtr = 0#64
    · subst h0; simp only [↓reduceIte] at hm ⊢
      have hsEq : OptArbSlot 0#64 = emp := by unfold OptArbSlot; simp
      rw [hsEq]
      exact ⟨ArbReads.of_arbAt (by framecalc using hm), by framecalc using hm⟩
    · simp only [h0, ↓reduceIte] at hm ⊢
      have hr := ArbReads.of_arbAt (by framecalc using hm : (ArbAt st sPtr vx ⋆ _) m)
      have hslot := sep_mono (P' := ArbSlot sPtr) (fun _ h => arb_at_to_slot h)
        (by framecalc using hm : (ArbAt st sPtr vx ⋆ _) m)
      have hsEq : OptArbSlot sPtr = ArbSlot sPtr := by unfold OptArbSlot; simp only [h0, ↓reduceIte]
      rw [hsEq]; exact ⟨hr, by framecalc using hslot⟩
  · simp only [hs, ↓reduceIte] at hm ⊢
    by_cases hc : cPtr = xPtr
    · subst hc; simp only [or_true, ↓reduceIte] at hm ⊢
      by_cases h0 : cPtr = 0#64
      · subst h0; simp only [↓reduceIte] at hm ⊢
        have hcEq : OptArbSlot 0#64 = emp := by unfold OptArbSlot; simp
        rw [hcEq]
        exact ⟨ArbReads.of_arbAt (by framecalc using hm), by framecalc using hm⟩
      · simp only [h0, ↓reduceIte] at hm ⊢
        have hr := ArbReads.of_arbAt (by framecalc using hm : (ArbAt st cPtr vx ⋆ _) m)
        have hslot := sep_mono (P' := ArbSlot cPtr) (fun _ h => arb_at_to_slot h)
          (by framecalc using hm : (ArbAt st cPtr vx ⋆ _) m)
        have hcEq : OptArbSlot cPtr = ArbSlot cPtr := by
          unfold OptArbSlot; simp only [h0, ↓reduceIte]
        rw [hcEq]; exact ⟨hr, by framecalc using hslot⟩
    · have hne : ¬ (xPtr = sPtr ∨ xPtr = cPtr) := fun h => h.elim (fun h1 => hs h1.symm) (fun h2 =>
        hc h2.symm)
      simp only [hc, hne, ↓reduceIte] at hm ⊢
      exact ⟨ArbReads.of_arbAt (by framecalc using hm), by framecalc using hm⟩

/-! ## 4. `ArbCtxPtrs`, `region` Carving, & Contiguous Scratch Slot Helpers -/

/-- Contiguous array of `n` writable 16-byte `mag_t` slots starting at `p`. -/
def MagSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => MagSlot p ⋆ MagSlotsAt (p + 16#64) n

/-- Contiguous array of `n` writable 40-byte `arb_t` slots starting at `p`. -/
def ArbSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => ArbSlot p ⋆ ArbSlotsAt (p + 40#64) n

theorem arb_region40_to_slot {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) : ArbSlot p m := by
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, region24_to_arfSlot h1, region16_to_magSlot h2⟩

theorem arb_slot_to_region40 {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) : region p 40 m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, arfSlot_to_region24 h1, magSlot_to_region16 h2⟩

theorem arbAt_to_region40 {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : region p 40 m :=
  arb_slot_to_region40 (arb_at_to_slot hm)

theorem region_to_magSlotsAt : ∀ (n : Nat) (p : BitVec 64) (m : Mem 64),
    n * 16 < 2 ^ 64 → region p (n * 16) m → MagSlotsAt p n m
  | 0, _, _, _, hm => by simpa [MagSlotsAt, region_zero] using hm
  | n + 1, p, m, hlt, hm => by
    have hsp : (n + 1) * 16 = 16 + n * 16 := by omega
    rw [hsp, region_split (by omega)] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, region16_to_magSlot h1,
      region_to_magSlotsAt n (p + 16#64) m2 (by omega) h2⟩

theorem magSlotsAt_to_region : ∀ (n : Nat) (p : BitVec 64) (m : Mem 64),
    n * 16 < 2 ^ 64 → MagSlotsAt p n m → region p (n * 16) m
  | 0, _, _, _, hm => by simpa [MagSlotsAt, region_zero] using hm
  | n + 1, p, m, hlt, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    have hsp : (n + 1) * 16 = 16 + n * 16 := by omega
    rw [hsp, region_split (by omega)]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, magSlot_to_region16 h1,
      magSlotsAt_to_region n (p + 16#64) m2 (by omega) h2⟩

theorem region_to_arbSlotsAt : ∀ (n : Nat) (p : BitVec 64) (m : Mem 64),
    n * 40 < 2 ^ 64 → region p (n * 40) m → ArbSlotsAt p n m
  | 0, _, _, _, hm => by simpa [ArbSlotsAt, region_zero] using hm
  | n + 1, p, m, hlt, hm => by
    have hsp : (n + 1) * 40 = 40 + n * 40 := by omega
    rw [hsp, region_split (by omega)] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, arb_region40_to_slot h1,
      region_to_arbSlotsAt n (p + 40#64) m2 (by omega) h2⟩

theorem arbSlotsAt_to_region : ∀ (n : Nat) (p : BitVec 64) (m : Mem 64),
    n * 40 < 2 ^ 64 → ArbSlotsAt p n m → region p (n * 40) m
  | 0, _, _, _, hm => by simpa [ArbSlotsAt, region_zero] using hm
  | n + 1, p, m, hlt, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    have hsp : (n + 1) * 40 = 40 + n * 40 := by omega
    rw [hsp, region_split (by omega)]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, arb_slot_to_region40 h1,
      arbSlotsAt_to_region n (p + 40#64) m2 (by omega) h2⟩

theorem arbCtxPtrs_unpack {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    cap < 2 ^ 58 ∧ 0 < scr.toNat ∧ scr.toNat + cap < 2 ^ 64 ∧
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr ⋆
     cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆
     BiPool.At pool st ⋆ region scr cap ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hcap, hpos, hfit, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆
      BiPool.At pool st ⋆ region scr cap) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨hcap, hpos, hfit, by framecalc using h0⟩

theorem arbCtxPtrs_pack {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    (hcap : cap < 2 ^ 58) (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr ⋆
     cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆
     BiPool.At pool st ⋆ region scr cap ⋆ R) m) :
    (ArbCtxPtrs ctx pool st scr cap ⋆ R) m := by
  have h0 : ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆
      BiPool.At pool st ⋆ region scr cap) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hcap, hpos, hfit, hm1⟩, hm2⟩

theorem arbCtxPtrs_restore_hdr {ctx pool scr sCur cCur : BitVec 64} {st : PoolState} {cap : Nat}
    (hcap : cap < 2 ^ 58) (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
     BiPool.At pool st ⋆ region scr cap ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
    (ArbCtxPtrs ctx pool st scr cap ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap)) := by
  obtain ⟨hok1, hm1⟩ := store_cell64 scr
    (by framecalc using hm : (cell64 (ctx + 8#64) sCur ⋆ _) m)
  obtain ⟨hok2, hm2⟩ := store_cell64 (BitVec.ofNat 64 cap)
    (by framecalc using hm1 : (cell64 (ctx + 16#64) cCur ⋆ _) (storeMem m i64 (ctx + 8#64) scr))
  exact ⟨hok1, hok2, arbCtxPtrs_pack hcap hpos hfit (by framecalc using hm2)⟩

theorem arb_ctxPtrs_sub_bounds {scr : BitVec 64} {cap sz : Nat}
    (hcap : cap < 2 ^ 58) (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hle : sz ≤ cap) :
    cap - sz < 2 ^ 58 ∧ 0 < (scr + BitVec.ofNat 64 sz).toNat ∧
    (scr + BitVec.ofNat 64 sz).toNat + (cap - sz) < 2 ^ 64 := by
  have hadd : (scr + BitVec.ofNat 64 sz).toNat = scr.toNat + sz := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega⟩

theorem arbCtxPtrs_restore_after_sub {ctx pool scr : BitVec 64} {st : PoolState} {cap sz : Nat}
    (hcap : cap < 2 ^ 58) (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hle : sz ≤ cap) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs ctx pool st (scr + BitVec.ofNat 64 sz) (cap - sz) ⋆
      region scr sz ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
    (ArbCtxPtrs ctx pool st scr cap ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap)) := by
  obtain ⟨_, _, _, hmU⟩ := arbCtxPtrs_unpack
    (by framecalc using hm : (ArbCtxPtrs ctx pool st (scr + BitVec.ofNat 64 sz) (cap - sz) ⋆
      (region scr sz ⋆ R)) m)
  have hmerge := region_merge_eq (a := scr) (n1 := sz) (n2 := cap - sz) (n :=
    cap) (by omega) (by omega)
  have hmReg : ((region scr sz ⋆ region (scr + BitVec.ofNat 64 sz) (cap - sz)) ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) (scr + BitVec.ofNat 64 sz) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (cap - sz)) ⋆ BiPool.At pool st ⋆ R)) m := by
    framecalc using hmU
  rw [hmerge] at hmReg
  exact arbCtxPtrs_restore_hdr hcap hpos hfit (by framecalc using hmReg)

theorem arbCtxPtrs_to_ctxAt {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {m : Mem 64} (hm : ArbCtxPtrs ctx pool st scr cap m) :
    ArbCtxAt ctx st scr cap m :=
  ⟨pool, hm.1, hm.2.2.2⟩

end

end LeanQbe.T.Examples.Flint.Proofs
