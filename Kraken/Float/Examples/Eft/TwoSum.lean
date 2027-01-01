/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.Examples.Eft.Basic
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# Eft.TwoSum: Knuth's `TwoSum` & Dekker's `FastTwoSum` Across Faithful vs. Nearest Rounding

Complete formalization of `FastTwoSum` and Knuth's `TwoSum` separating all-6-modes faithful
rounding (`NondetFloat`) from round-to-nearest (`NearestRounds`, RNE & RNA).
-/

namespace Eft

open Float.Model UnpackedFloat
open NondetFloatCore hiding Format

/-! ## `FastTwoSum` & `TwoSum` Program Definitions -/

def fastTwoSumNondet {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (NondetFloat.add a b) fun s =>
  wpBind (NondetFloat.sub s a) fun z =>
  wpBind (NondetFloat.sub b z) fun e =>
  wpPure (s, e)

def twoSumNondet {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (NondetFloat.add a b) fun s =>
  wpBind (NondetFloat.sub s a) fun b' =>
  wpBind (NondetFloat.sub s b') fun a' =>
  wpBind (NondetFloat.sub a a') fun da =>
  wpBind (NondetFloat.sub b b') fun db =>
  wpBind (NondetFloat.add da db) fun e =>
  wpPure (s, e)

def fastTwoSumNearest {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (Nearest.add a b) fun s =>
  wpBind (Nearest.sub s a) fun z =>
  wpBind (Nearest.sub b z) fun e =>
  wpPure (s, e)

def twoSumNearest {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (Nearest.add a b) fun s =>
  wpBind (Nearest.sub s a) fun b' =>
  wpBind (Nearest.sub s b') fun a' =>
  wpBind (Nearest.sub a a') fun da =>
  wpBind (Nearest.sub b b') fun db =>
  wpBind (Nearest.add da db) fun e =>
  wpPure (s, e)

/-! ## Shared Grid, Bracketing, & Scaled-Integer Helpers -/

section Helpers
variable {f : Format}

private theorem toVal {a : Bits f} {x : Rat} (h : a.toRat? = some x) : a.val = .fin a.sign x :=
  NondetFloat.Bits.toRat?_eq_some_iff.mp h

private theorem zpow_mul_two_pow (n : Nat) (e : Int) :
    ((2 ^ n : Nat) : Rat) * (2 : Rat) ^ e = (2 : Rat) ^ (e + n) := by
  rw [nat_two_pow_eq_zpow, ← zpow_add_two]; congr 1; omega

private theorem zpow_succ_eq (e : Int) : (2 : Rat) ^ (e + 1) = 2 * (2 : Rat) ^ e := by
  rw [zpow_add_two, Rat.zpow_one, Rat.mul_comm]

private theorem zpow_p_eq_two_m (f : Format) (e : Int) :
    (2 : Rat) ^ (e + f.mantissaBits) = 2 * (2 : Rat) ^ (e + f.mantissaBitsWithoutImplicit) := by
  rw [show e + f.mantissaBits = (e + f.mantissaBitsWithoutImplicit) + 1 by
    unfold Format.mantissaBits; omega, zpow_succ_eq]

private theorem two_pow_m_ge_two (f : Format) : 2 ≤ 2 ^ f.mantissaBitsWithoutImplicit :=
  Nat.one_lt_two_pow (by have := f.hm; omega)

private theorem two_pow_p_ge_four (f : Format) : 4 ≤ 2 ^ f.mantissaBits := by
  have := two_pow_m_ge_two f; rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]; omega

private theorem rat_abs_scaled (k e : Int) :
    ((k : Rat) * (2 : Rat) ^ e).abs = (k.natAbs : Rat) * (2 : Rat) ^ e := by
  rw [rat_abs_mul, rat_abs_intCast, Rat.abs_of_nonneg (zpow_nonneg e)]

private theorem scaled_natAbs_lt {k e : Int} {B : Nat}
    (h : ((k : Rat) * (2 : Rat) ^ e).abs < (B : Rat) * (2 : Rat) ^ e) : k.natAbs < B := by
  rw [rat_abs_scaled] at h
  exact Classical.byContradiction fun hge => by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : B ≤ k.natAbs)) (zpow_nonneg e)
    grind

private theorem scaled_natAbs_le {k e : Int} {B : Nat}
    (h : ((k : Rat) * (2 : Rat) ^ e).abs ≤ (B : Rat) * (2 : Rat) ^ e) : k.natAbs ≤ B := by
  rw [rat_abs_scaled] at h
  exact Classical.byContradiction fun hgt => by
    have := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by omega : B < k.natAbs)) (zpow_pos e)
    grind

private theorem mul_zpow_of_ge_exp {q : Rat} {e1 e2 : Int}
    (hq : ∃ k : Int, q = (k : Rat) * (2 : Rat) ^ e2) (hle : e1 ≤ e2) :
    ∃ k : Int, q = (k : Rat) * (2 : Rat) ^ e1 := by
  obtain ⟨k, rfl⟩ := hq
  refine ⟨k * (2 ^ (e2 - e1).toNat : Nat), ?_⟩
  rw [Rat.intCast_mul, Rat.intCast_natCast, nat_two_pow_eq_zpow, Rat.mul_assoc, ← zpow_add_two]
  congr 2; omega

private theorem scaled_sub {u v : Rat} {e : Int}
    (hu : ∃ k : Int, u = (k : Rat) * (2 : Rat) ^ e)
    (hv : ∃ k : Int, v = (k : Rat) * (2 : Rat) ^ e) :
    ∃ k : Int, u - v = (k : Rat) * (2 : Rat) ^ e := by
  obtain ⟨ku, rfl⟩ := hu; obtain ⟨kv, rfl⟩ := hv
  exact ⟨ku - kv, by rw [Rat.intCast_sub]; grind⟩

private theorem scaled_add_sub {u v w : Rat} {e : Int}
    (hu : ∃ k : Int, u = (k : Rat) * (2 : Rat) ^ e)
    (hv : ∃ k : Int, v = (k : Rat) * (2 : Rat) ^ e)
    (hw : ∃ k : Int, w = (k : Rat) * (2 : Rat) ^ e) :
    ∃ k : Int, u + v - w = (k : Rat) * (2 : Rat) ^ e := by
  obtain ⟨ku, rfl⟩ := hu; obtain ⟨kv, rfl⟩ := hv; obtain ⟨kw, rfl⟩ := hw
  exact ⟨ku + kv - kw, by rw [Rat.intCast_sub, Rat.intCast_add]; grind⟩

private theorem eq_of_scaled_lt_one {u v : Rat} {e : Int}
    (h : ∃ k : Int, u - v = (k : Rat) * (2 : Rat) ^ e) (hlt : (u - v).abs < (2 : Rat) ^ e) :
    u = v := by
  obtain ⟨k, hk⟩ := h
  have hk0 : k.natAbs < 1 := scaled_natAbs_lt (by simpa [hk] using hlt)
  have : k = 0 := by omega
  have : u - v = 0 := by rw [hk, this]; simp
  grind

private theorem scaled_abs_lt_p {q : Rat} {k e : Int}
    (hq : q = (k : Rat) * (2 : Rat) ^ e) (hk : k.natAbs < 2 ^ f.mantissaBits) :
    q.abs < (2 : Rat) ^ (e + f.mantissaBits) := by
  rw [hq, rat_abs_scaled, ← zpow_mul_two_pow]
  exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hk) (zpow_pos e)

private theorem scaled_abs_le_top {q : Rat} {k e : Int}
    (hq : q = (k : Rat) * (2 : Rat) ^ e) (hk : k.natAbs < 2 ^ f.mantissaBits) :
    q.abs ≤ ((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ e := by
  rw [hq, rat_abs_scaled]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg e)

private theorem top_add_one (f : Format) (e : Int) :
    ((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ e + (2 : Rat) ^ e =
      (2 : Rat) ^ (e + f.mantissaBits) := by
  have := Nat.one_le_two_pow (n := f.mantissaBits)
  have h1 : ((2 ^ f.mantissaBits - 1 : Nat) : Rat) + 1 = ((2 ^ f.mantissaBits : Nat) : Rat) := by
    rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add]; congr 1; omega
  rw [← zpow_mul_two_pow, ← h1, Rat.add_mul, Rat.one_mul]

private theorem rep_of_scaled_lt {q : Rat} {e : Int}
    (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int))
    (hq : ∃ k : Int, q = (k : Rat) * (2 : Rat) ^ e)
    (hlt : q.abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ e) :
    Representable f q := by
  obtain ⟨k, rfl⟩ := hq
  have hk := scaled_natAbs_lt hlt
  refine representable_of_scaled he_lo hk ?_
  rw [rat_abs_scaled, maxFinite]
  exact Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg e))
    (Rat.mul_le_mul_of_nonneg_left (zpow_mono he_hi) Rat.natCast_nonneg)

private theorem rep_of_scaled_le {q : Rat} {e : Int}
    (he_lo : f.minExponent ≤ e) (hq : ∃ k : Int, q = (k : Rat) * (2 : Rat) ^ e)
    (hle : q.abs ≤ ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ e)
    (hmax : q.abs ≤ maxFinite f) :
    Representable f q := by
  obtain ⟨k, rfl⟩ := hq
  exact representable_of_scaled_le he_lo (scaled_natAbs_le hle) hmax

private theorem zpow_le_maxFinite {e : Int}
    (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f) : (2 : Rat) ^ e ≤ maxFinite f := by
  have h1 := NondetFloat.Representable.abs_le_maxFinite (representable_zpow he_lo he_hi)
  rwa [Rat.abs_of_nonneg (zpow_nonneg e)] at h1

private theorem representable_maxFinite (f : Format) : Representable f (maxFinite f) := by
  have h1 : maxFinite f = (((2 ^ f.mantissaBits - 1 : Nat) : Int) : Rat) *
      (2 : Rat) ^ (emax f - (f.mantissaBitsWithoutImplicit : Int)) := by
    rw [maxFinite, Rat.intCast_natCast]
  have := Nat.one_le_two_pow (n := f.mantissaBits)
  exact h1 ▸ representable_of_scaled (minExponent_le_maxUlpExp f) (by simp; omega)
    (by rw [← h1, Rat.abs_of_nonneg (Rat.le_of_lt (maxFinite_pos f))]; exact Rat.le_refl)

private theorem rounds_abs_ge_of_rep {q b : Rat} {zs : Option Bool} {r : Bits f}
    (hb : Representable f b) (hb0 : 0 ≤ b) (hle : b ≤ q.abs)
    (hmax : q.abs ≤ maxFinite f) (hr : NondetFloat.Rounds f q zs r) :
    ∀ rv, r.toRat? = some rv → b ≤ rv.abs := fun rv hrv => by
  rcases Rat.le_total (a := 0) (b := q) with hq0 | hq0
  · obtain ⟨rv', hrv', h1, _⟩ := NondetFloat.Rounds.mem_Icc hb (representable_maxFinite f)
      (by grind [Rat.abs]) (by grind [Rat.abs]) hr
    rw [hrv] at hrv'; cases hrv'; grind [Rat.abs]
  · obtain ⟨rv', hrv', _, h2⟩ := NondetFloat.Rounds.mem_Icc
      (representable_neg (representable_maxFinite f)) (representable_neg hb)
      (by grind [Rat.abs]) (by grind [Rat.abs]) hr
    rw [hrv] at hrv'; cases hrv'; grind [Rat.abs]

private theorem rounds_abs_le_of_rep {q b : Rat} {zs : Option Bool} {r : Bits f}
    (hb : Representable f b) (hb0 : 0 ≤ b) (hle : q.abs ≤ b)
    (hr : NondetFloat.Rounds f q zs r) :
    ∀ rv, r.toRat? = some rv → rv.abs ≤ b := fun rv hrv => by
  obtain ⟨rv', hrv', h1, h2⟩ := NondetFloat.Rounds.mem_Icc (representable_neg hb) hb
    (by grind [Rat.abs]) (by grind [Rat.abs]) hr
  rw [hrv] at hrv'; cases hrv'; grind [Rat.abs]

private theorem rounds_between_zero_and {q b : Rat} {zs : Option Bool} {r : Bits f}
    (hb : Representable f b) (hbet : (0 ≤ q ∧ q ≤ b) ∨ (b ≤ q ∧ q ≤ 0))
    (hr : NondetFloat.Rounds f q zs r) :
    ∀ rv, r.toRat? = some rv → (0 ≤ rv ∧ rv ≤ b) ∨ (b ≤ rv ∧ rv ≤ 0) := fun rv hrv => by
  rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rv', hrv', ha, hb'⟩ := NondetFloat.Rounds.mem_Icc (representable_zero f) hb h1 h2 hr
    rw [hrv] at hrv'; cases hrv'; exact Or.inl ⟨ha, hb'⟩
  · obtain ⟨rv', hrv', ha, hb'⟩ := NondetFloat.Rounds.mem_Icc hb (representable_zero f) h1 h2 hr
    rw [hrv] at hrv'; cases hrv'; exact Or.inr ⟨ha, hb'⟩

private theorem rounds_same_sign_ge {q b : Rat} {zs : Option Bool} {r : Bits f}
    (hb : Representable f b) (hmax : q.abs ≤ maxFinite f)
    (hge : (0 ≤ b ∧ b ≤ q) ∨ (q ≤ b ∧ b ≤ 0))
    (hr : NondetFloat.Rounds f q zs r) :
    ∀ rv, r.toRat? = some rv → (0 ≤ b ∧ b ≤ rv) ∨ (rv ≤ b ∧ b ≤ 0) := fun rv hrv => by
  rcases hge with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rv', hrv', ha, _⟩ := NondetFloat.Rounds.mem_Icc hb (representable_maxFinite f) h2 (by grind [Rat.abs]) hr
    rw [hrv] at hrv'; cases hrv'; exact Or.inl ⟨h1, ha⟩
  · obtain ⟨rv', hrv', _, hb'⟩ := NondetFloat.Rounds.mem_Icc
      (representable_neg (representable_maxFinite f)) hb (by grind [Rat.abs]) h1 hr
    rw [hrv] at hrv'; cases hrv'; exact Or.inr ⟨hb', h2⟩

private theorem rounds_same_sign_zero {q y : Rat} {zs : Option Bool} {r : Bits f}
    (hmax : q.abs ≤ maxFinite f) (hsame : (0 ≤ y ∧ 0 ≤ q) ∨ (y ≤ 0 ∧ q ≤ 0))
    (hr : NondetFloat.Rounds f q zs r) :
    ∀ rv, r.toRat? = some rv → (0 ≤ y ∧ 0 ≤ rv) ∨ (y ≤ 0 ∧ rv ≤ 0) := fun rv hrv => by
  rcases hsame with ⟨hy0, h0⟩ | ⟨hy0, h0⟩
  · obtain ⟨rv', hrv', hlo, _⟩ := NondetFloat.Rounds.mem_Icc (representable_zero f)
      (representable_maxFinite f) h0 (by grind [Rat.abs]) hr
    rw [hrv] at hrv'; cases hrv'; exact Or.inl ⟨hy0, hlo⟩
  · obtain ⟨rv', hrv', _, hhi⟩ := NondetFloat.Rounds.mem_Icc
      (representable_neg (representable_maxFinite f)) (representable_zero f) (by grind [Rat.abs]) h0 hr
    rw [hrv] at hrv'; cases hrv'; exact Or.inr ⟨hy0, hhi⟩

private theorem rounds_add_err_eps {x y : Rat} {zs : Option Bool} {r : Bits f}
    (hx : Representable f x) (hy : Representable f y)
    (hmax : (x + y).abs ≤ maxFinite f) (hr : NondetFloat.Rounds f (x + y) zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ (rv - (x + y)).abs ≤ eps f * (x + y).abs := by
  obtain ⟨kx, hkx⟩ := representable_mul_eta hx; obtain ⟨ky, hky⟩ := representable_mul_eta hy
  have hq : x + y = ((kx + ky : Int) : Rat) * eta f := by rw [hkx, hky, Rat.intCast_add, Rat.add_mul]
  obtain ⟨rv, hrv, herr⟩ := rounds_err_le_eps_of_quantum (hq ▸ hmax) (hq ▸ hr)
  exact ⟨rv, hrv, by rwa [← hq] at herr⟩

private theorem nearest_add_err_u {x y : Rat} {zs : Option Bool} {r : Bits f}
    (hx : Representable f x) (hy : Representable f y)
    (hmax : (x + y).abs ≤ maxFinite f) (hr : NearestRounds f (x + y) zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ (rv - (x + y)).abs ≤ u f * (x + y).abs := by
  obtain ⟨kx, hkx⟩ := representable_mul_eta hx; obtain ⟨ky, hky⟩ := representable_mul_eta hy
  have hq : x + y = ((kx + ky : Int) : Rat) * eta f := by rw [hkx, hky, Rat.intCast_add, Rat.add_mul]
  obtain ⟨rv, hrv, herr⟩ := Nearest.rounds_err_le_u_of_quantum (hq ▸ hmax) (hq ▸ hr)
  exact ⟨rv, hrv, by rwa [← hq] at herr⟩

private theorem twoSumNondet_exact_tail {a b s : Bits f} {x y : Rat}
    {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hs : s.toRat? = some (x + y))
    (k : ∀ e : Bits f, e.toRat? = some 0 → Q e) :
    NondetFloat.sub s a (fun b' => NondetFloat.sub s b' fun a' =>
      NondetFloat.sub a a' fun da => NondetFloat.sub b b' fun db =>
      NondetFloat.add da db Q) := by
  refine nondet_sub_exact hs ha (show x + y - x = y by grind) ⟨b, hb⟩ fun _ hb' => ?_
  refine nondet_sub_exact hs hb' (show x + y - y = x by grind) ⟨a, ha⟩ fun _ ha' => ?_
  refine nondet_sub_exact ha ha' (show x - x = 0 by grind) (representable_zero f) fun _ hda => ?_
  refine nondet_sub_exact hb hb' (show y - y = 0 by grind) (representable_zero f) fun _ hdb => ?_
  exact NondetFloat.add_exact hda hdb (show (0 : Rat) + 0 = 0 by grind) (representable_zero f) k

private theorem twoSumNearest_exact_tail {a b s : Bits f} {x y : Rat}
    {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hs : s.toRat? = some (x + y))
    (k : ∀ e : Bits f, e.toRat? = some 0 → Q e) :
    Nearest.sub s a (fun b' => Nearest.sub s b' fun a' =>
      Nearest.sub a a' fun da => Nearest.sub b b' fun db =>
      Nearest.add da db Q) := by
  refine Nearest.sub_exact hs ha (show x + y - x = y by grind) ⟨b, hb⟩ fun _ hb' => ?_
  refine Nearest.sub_exact hs hb' (show x + y - y = x by grind) ⟨a, ha⟩ fun _ ha' => ?_
  refine Nearest.sub_exact ha ha' (show x - x = 0 by grind) (representable_zero f) fun _ hda => ?_
  refine Nearest.sub_exact hb hb' (show y - y = 0 by grind) (representable_zero f) fun _ hdb => ?_
  exact Nearest.add_exact hda hdb (show (0 : Rat) + 0 = 0 by grind) (representable_zero f) k

end Helpers

/-! ## Core Structural Lemma: `s - a` Is Unconditionally Exact When `|a| ≥ |b|` -/

section Main
variable {f : Format}

/-- Core structural theorem for `FastTwoSum` (and `TwoSum` when `|a| ≥ |b|`):
Across **all 6 rounding modes** (`NondetFloat`), when `|y| ≤ |x|` and `|x + y| ≤ maxFinite f`:
1. `sv - x` is **unconditionally representable** (so `z := sub s a` is ALWAYS exact!);
2. `|sv - (x + y)| ≤ eps f * |x + y|` (zero underflow error);
3. Either `sv = x + y` OR there exists `e_s ∈ {ex - 1, ex, ex + 1}` (the ULP exponent of `x + y`)
   such that `sv` is a multiple of `2^e_s`, `|sv - (x + y)| < 2^e_s`, `(x + y).abs ≤ 2^(e_s + p)`,
   `2^(ex + m) ≤ x.abs`, and if `e_s = ex + 1` then `2^ex < y.abs`. -/
theorem add_major_spec {a b s : Bits f} {x y : Rat} {zs : Option Bool}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hle : y.abs ≤ x.abs) (hmax : (x + y).abs ≤ maxFinite f)
    (hs : NondetFloat.Rounds f (x + y) zs s) :
    ∃ (sv : Rat) (kx ex : Int),
      s.toRat? = some sv ∧
      x = (kx : Rat) * (2 : Rat) ^ ex ∧
      f.minExponent ≤ ex ∧ ex ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) ∧
      kx.natAbs < 2 ^ f.mantissaBits ∧
      Representable f (sv - x) ∧
      (sv - (x + y)).abs ≤ eps f * (x + y).abs ∧
      (sv = x + y ∨
        ∃ e_s : Int,
          minNormal f ≤ x.abs ∧
          (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ≤ x.abs ∧
          f.minExponent ≤ e_s ∧ e_s ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) ∧
          (x + y).abs ≤ (2 : Rat) ^ (e_s + f.mantissaBits) ∧
          (∃ ksv : Int, sv = (ksv : Rat) * (2 : Rat) ^ e_s) ∧
          (sv - (x + y)).abs < (2 : Rat) ^ e_s ∧
          (e_s = ex - 1 ∧ (x + y).abs < (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ∧ y.abs < x.abs / 2 ∨
           e_s = ex ∧ (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ≤ (x + y).abs ∧ (x + y).abs < (2 : Rat) ^ (ex + f.mantissaBits) ∨
           e_s = ex + 1 ∧ (2 : Rat) ^ (ex + f.mantissaBits) ≤ (x + y).abs ∧ (2 : Rat) ^ ex < y.abs)) := by
  obtain ⟨kx, ex, hqx, hex_lo, hex_hi, hkx_lt, hkx_norm, hkx_sub⟩ := bits_toRat?_tight ha
  obtain ⟨ky, ey, hqy, hey_lo, _, hky_lt, _, hky_sub⟩ := bits_toRat?_tight hb
  obtain ⟨sv, hsv, herr_eps⟩ := rounds_add_err_eps ⟨a, ha⟩ ⟨b, hb⟩ hmax hs
  let Goal : Prop := Representable f (sv - x) ∧
      (sv = x + y ∨
        ∃ e_s : Int,
          minNormal f ≤ x.abs ∧ (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ≤ x.abs ∧
          f.minExponent ≤ e_s ∧ e_s ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) ∧
          (x + y).abs ≤ (2 : Rat) ^ (e_s + f.mantissaBits) ∧
          (∃ ksv : Int, sv = (ksv : Rat) * (2 : Rat) ^ e_s) ∧
          (sv - (x + y)).abs < (2 : Rat) ^ e_s ∧
          (e_s = ex - 1 ∧ (x + y).abs < (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ∧ y.abs < x.abs / 2 ∨
           e_s = ex ∧ (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ≤ (x + y).abs ∧ (x + y).abs < (2 : Rat) ^ (ex + f.mantissaBits) ∨
           e_s = ex + 1 ∧ (2 : Rat) ^ (ex + f.mantissaBits) ≤ (x + y).abs ∧ (2 : Rat) ^ ex < y.abs))
  suffices Goal by exact ⟨sv, kx, ex, hsv, hqx, hex_lo, hex_hi, hkx_lt, this.1, herr_eps, this.2⟩
  have hExact (hrep : Representable f (x + y)) : Goal := by
    have hEq := NondetFloat.Rounds.exact hrep hs; rw [hsv] at hEq; cases hEq
    exact ⟨by rw [show x + y - x = y by grind]; exact ⟨b, hb⟩, Or.inl rfl⟩
  by_cases hx_sub : x.abs < minNormal f
  · have ⟨hex0, hkx_m⟩ := hkx_sub hx_sub; have ⟨hey0, hky_m⟩ := hky_sub (by grind)
    have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
      rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
    have hsum : x + y = ((kx + ky : Int) : Rat) * (2 : Rat) ^ f.minExponent := by
      rw [hqx, hqy, hex0, hey0, Rat.intCast_add, Rat.add_mul]
    exact hExact (hsum ▸ representable_of_scaled (Int.le_refl _) (by omega) (by rwa [← hsum]))
  have hx_norm : minNormal f ≤ x.abs := by grind
  have hx_ge : (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ≤ x.abs := by
    rw [hqx, rat_abs_scaled, ← zpow_mul_two_pow]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hkx_norm hx_norm)) (zpow_nonneg ex)
  have hx_le_top := scaled_abs_le_top hqx hkx_lt
  have hx_lt := scaled_abs_lt_p hqx hkx_lt
  -- Case 1: `(x + y).abs < 2^(ex + m)` (cancellation)
  by_cases hlow : (x + y).abs < (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit)
  · by_cases hster : x.abs / 2 ≤ y.abs
    · apply hExact
      rcases Rat.le_total (a := 0) (b := x) with hx0 | hx0 <;>
      rcases Rat.le_total (a := 0) (b := y) with hy0 | hy0
      · exfalso; grind [Rat.abs]
      · simpa [show x - (-y) = x + y by grind] using
          sterbenz_representable ⟨a, ha⟩ (representable_neg ⟨b, hb⟩) (by grind [Rat.abs]) (by grind [Rat.abs])
      · simpa [show -((-x) - y) = x + y by grind] using representable_neg
          (sterbenz_representable (representable_neg ⟨a, ha⟩) ⟨b, hb⟩ (by grind [Rat.abs]) (by grind [Rat.abs]))
      · exfalso; grind [Rat.abs]
    · by_cases hex0 : ex = f.minExponent
      · obtain ⟨qkx, hqkx⟩ := representable_mul_eta ⟨a, ha⟩
        obtain ⟨qky, hqky⟩ := representable_mul_eta ⟨b, hb⟩
        have hsum : x + y = ((qkx + qky : Int) : Rat) * eta f := by rw [hqkx, hqky, Rat.intCast_add, Rat.add_mul]
        rw [hex0, minExponent_eq, show emin f - f.mantissaBitsWithoutImplicit + f.mantissaBitsWithoutImplicit = emin f by omega] at hlow
        exact hExact (hsum ▸ representable_of_subnormal_quantum (by rwa [← hsum]))
      · have hes_lo : f.minExponent ≤ ex - 1 := by omega
        have hbin : (x + y).abs ≤ (2 : Rat) ^ ((ex - 1) + f.mantissaBits) := by
          rw [show (ex - 1) + f.mantissaBits = ex + f.mantissaBitsWithoutImplicit by unfold Format.mantissaBits; omega]
          exact Rat.le_of_lt hlow
        obtain ⟨sv', hsv', _, _, herr_es⟩ := rounds_bracket_zpow hes_lo (by omega) hmax hbin hs
        rw [hsv] at hsv'; cases hsv'
        have hsum_ge : (2 : Rat) ^ ((ex - 1) + f.mantissaBitsWithoutImplicit) ≤ (x + y).abs := by
          have := two_mul_zpow_sub_one (ex + f.mantissaBitsWithoutImplicit)
          rw [show ex + f.mantissaBitsWithoutImplicit - 1 = (ex - 1) + f.mantissaBitsWithoutImplicit by omega] at this
          grind [Rat.abs]
        have hsv_ge := rounds_abs_ge_of_rep (representable_zpow (by omega) (by omega))
          (zpow_nonneg _) hsum_ge hmax hs sv hsv
        have hqsv := representable_mul_zpow_of_ge ⟨s, hsv⟩ hes_lo (Or.inr (Or.inr hsv_ge))
        have hsv_bet := rounds_between_zero_and ⟨a, ha⟩ (by grind [Rat.abs]) hs sv hsv
        have hdiff_le : (sv - x).abs ≤ ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (ex - 1) := by
          have := zpow_p_eq_two_m f ex
          have hsc := scaled_sub hqsv (mul_zpow_of_ge_exp (e1 := ex - 1) ⟨kx, hqx⟩ (by omega))
          obtain ⟨kd, hkd⟩ := hsc
          have hlt : (sv - x).abs < ((2 ^ f.mantissaBits + 1 : Nat) : Rat) * (2 : Rat) ^ (ex - 1) := by
            rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, zpow_mul_two_pow,
              show (ex - 1) + f.mantissaBits = ex + f.mantissaBitsWithoutImplicit by unfold Format.mantissaBits; omega]
            grind [Rat.abs]
          have := scaled_natAbs_lt (hkd ▸ hlt)
          rw [hkd, rat_abs_scaled]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg _)
        have hrep_diff := rep_of_scaled_le hes_lo
          (scaled_sub hqsv (mul_zpow_of_ge_exp (e1 := ex - 1) ⟨kx, hqx⟩ (by omega))) hdiff_le
          (Rat.le_trans (by grind [Rat.abs]) (NondetFloat.Representable.abs_le_maxFinite ⟨a, ha⟩))
        exact ⟨hrep_diff, Or.inr ⟨ex - 1, hx_norm, hx_ge, hes_lo, by omega, hbin, hqsv, herr_es,
          Or.inl ⟨rfl, hlow, by grind⟩⟩⟩
  have hge_m : (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ≤ (x + y).abs := by grind
  -- Case 2: `(x + y).abs < 2^(ex + p)` (`e_s = ex`)
  by_cases hmid : (x + y).abs < (2 : Rat) ^ (ex + f.mantissaBits)
  · obtain ⟨sv', hsv', _, _, herr_ex⟩ := rounds_bracket_zpow hex_lo hex_hi hmax (Rat.le_of_lt hmid) hs
    rw [hsv] at hsv'; cases hsv'
    have hsv_ge := rounds_abs_ge_of_rep (representable_zpow (by omega) (by omega))
      (zpow_nonneg _) hge_m hmax hs sv hsv
    have hqsv := representable_mul_zpow_of_ge ⟨s, hsv⟩ hex_lo (Or.inr (Or.inr hsv_ge))
    have hdiff_lt : (sv - x).abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ ex := by
      have := top_add_one f ex; rw [zpow_mul_two_pow]; grind [Rat.abs]
    exact ⟨rep_of_scaled_lt hex_lo hex_hi (scaled_sub hqsv ⟨kx, hqx⟩) hdiff_lt,
      Or.inr ⟨ex, hx_norm, hx_ge, hex_lo, hex_hi, Rat.le_of_lt hmid, hqsv, herr_ex,
        Or.inr (Or.inl ⟨rfl, hge_m, hmid⟩)⟩⟩
  -- Case 3: `2^(ex + p) ≤ (x + y).abs` (`e_s = ex + 1`)
  · have hge_p : (2 : Rat) ^ (ex + f.mantissaBits) ≤ (x + y).abs := by grind
    have hex1_hi : ex + 1 ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) :=
      Classical.byContradiction fun hgt => by
        have := zpow_mono (show emax f + 1 ≤ ex + f.mantissaBits by unfold Format.mantissaBits; omega)
        have := maxFinite_lt_zpow f; grind
    have hbin1 : (x + y).abs ≤ (2 : Rat) ^ ((ex + 1) + f.mantissaBits) := by
      rw [show (ex + 1) + f.mantissaBits = (ex + f.mantissaBits) + 1 by omega, zpow_succ_eq]; grind [Rat.abs]
    obtain ⟨sv', hsv', _, _, herr_ex1⟩ := rounds_bracket_zpow (by omega) hex1_hi hmax hbin1 hs
    rw [hsv] at hsv'; cases hsv'
    have hge_p' : (2 : Rat) ^ ((ex + 1) + f.mantissaBitsWithoutImplicit) ≤ (x + y).abs := by
      rwa [show (ex + 1) + f.mantissaBitsWithoutImplicit = ex + f.mantissaBits by unfold Format.mantissaBits; omega]
    have hsv_ge := rounds_abs_ge_of_rep (representable_zpow (by omega) (by omega))
      (zpow_nonneg _) hge_p' hmax hs sv hsv
    have hqsv1 := representable_mul_zpow_of_ge ⟨s, hsv⟩ (by omega) (Or.inr (Or.inr hsv_ge))
    have hsc := scaled_sub (mul_zpow_of_ge_exp (e1 := ex) hqsv1 (by omega)) ⟨kx, hqx⟩
    have hdiff_le : (sv - x).abs ≤ ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ ex := by
      obtain ⟨kd, hkd⟩ := hsc
      have hlt : (sv - x).abs < ((2 ^ f.mantissaBits + 1 : Nat) : Rat) * (2 : Rat) ^ ex := by
        have := top_add_one f ex; have := zpow_succ_eq ex
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, zpow_mul_two_pow]
        grind [Rat.abs]
      have := scaled_natAbs_lt (hkd ▸ hlt)
      rw [hkd, rat_abs_scaled]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg _)
    have hsv_ge_x := rounds_same_sign_ge ⟨a, ha⟩ hmax (by grind [Rat.abs]) hs sv hsv
    have hrep_diff := rep_of_scaled_le hex_lo hsc hdiff_le
      (Rat.le_trans (by grind [Rat.abs]) (NondetFloat.Representable.abs_le_maxFinite ⟨s, hsv⟩))
    by_cases hy_le : y.abs ≤ (2 : Rat) ^ ex
    · have := top_add_one f ex
      have habs_eq : (x + y).abs = (2 : Rat) ^ (ex + f.mantissaBits) := by grind [Rat.abs]
      exact hExact (representable_abs_iff.mp (habs_eq ▸ representable_zpow
        (by unfold Format.mantissaBits; omega) (by unfold Format.mantissaBits; omega)))
    · exact ⟨hrep_diff, Or.inr ⟨ex + 1, hx_norm, hx_ge, by omega, hex1_hi, hbin1, hqsv1, herr_ex1,
        Or.inr (Or.inr ⟨rfl, hge_p, by grind⟩)⟩⟩

/-! ## `FastTwoSum`: All-6-Modes Quadratic Accuracy, Bounded-Gap Exactness, & Nearest Exactness -/

/-- **Unconditional faithful-rounding `FastTwoSum` theorem (`NondetFloat`, all 6 modes):**
For ALL finite `a, b` with `|b| ≤ |a|` and `|a + b| ≤ maxFinite f`, across all 6 rounding modes:
- `|s - (a + b)| ≤ eps f * |a + b|`
- `|e| ≤ (1 + eps f) * eps f * |a + b|`
- `|(s + e) - (a + b)| ≤ (eps f)^2 * |a + b|` (full quadratic double-word accuracy, zero underflow floor!). -/
theorem fastTwoSum_approx_nondet {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hle : y.abs ≤ x.abs) (hmax : (x + y).abs ≤ maxFinite f) :
    fastTwoSumNondet a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        (sv - (x + y)).abs ≤ eps f * (x + y).abs ∧
        ev.abs ≤ (1 + eps f) * eps f * (x + y).abs ∧
        ((sv + ev) - (x + y)).abs ≤ eps f * eps f * (x + y).abs := by
  have := toVal ha; have := toVal hb
  dsimp only [fastTwoSumNondet, wpBind, wpPure]; wp_step
  obtain ⟨sv, _, _, hsv, _, _, _, _, hrep_z, herr_s, _⟩ := add_major_spec ha hb hle hmax hr_
  refine nondet_sub_exact hsv ha rfl hrep_z fun z hz => ?_
  have := bits_val_neg_fin (toVal hz)
  dsimp only [NondetFloat.sub]; wp_step
  have heps_le : eps f ≤ 1 := by have := eps_le_half f; grind
  have hmax_rem : (y + -(sv - x)).abs ≤ maxFinite f := by
    have := Rat.mul_le_mul_of_nonneg_right heps_le (show 0 ≤ (x + y).abs by grind [Rat.abs])
    grind [Rat.abs]
  obtain ⟨ev, hev, herr_e⟩ := rounds_add_err_eps ⟨b, hb⟩ (representable_neg ⟨z, hz⟩) hmax_rem hr_
  have hquad : ((sv + ev) - (x + y)).abs ≤ eps f * eps f * (x + y).abs := by
    have h1 := Rat.mul_le_mul_of_nonneg_left herr_s (Rat.le_of_lt (eps_pos f))
    rw [show y + -(sv - x) = (x + y) - sv by grind] at herr_e
    have : ((x + y) - sv).abs = (sv - (x + y)).abs := by grind [Rat.abs]
    rw [this] at herr_e; rw [show (sv + ev) - (x + y) = ev - ((x + y) - sv) by grind, Rat.mul_assoc]
    exact Rat.le_trans herr_e h1
  have hev_le : ev.abs ≤ (1 + eps f) * eps f * (x + y).abs := by
    rw [show y + -(sv - x) = (x + y) - sv by grind] at herr_e
    have h3 : ev.abs ≤ (1 + eps f) * (sv - (x + y)).abs := by grind [Rat.abs]
    have h5 := Rat.mul_le_mul_of_nonneg_left herr_s (show 0 ≤ 1 + eps f by have := eps_pos f; grind)
    rw [Rat.mul_assoc]; exact Rat.le_trans h3 h5
  exact ⟨sv, ev, hsv, hev, herr_s, hev_le, hquad⟩

/-- Helper: representability of `(x + y) - sv` from `add_major_spec` under bounded exponent gap. -/
private theorem rem_rep_of_bounded_gap {x y sv : Rat} {kx ex ky ey e_s : Int}
    (hqx : x = (kx : Rat) * (2 : Rat) ^ ex) (hex_lo : f.minExponent ≤ ex)
    (hx_ge : (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ≤ x.abs)
    (hy_sc : y = (ky : Rat) * (2 : Rat) ^ ey) (hey_lo : f.minExponent ≤ ey)
    (hky_lt : ky.natAbs < 2 ^ f.mantissaBits)
    (hes_lo : f.minExponent ≤ e_s) (hes_hi : e_s ≤ emax f - (f.mantissaBitsWithoutImplicit : Int))
    (hqsv : ∃ ksv : Int, sv = (ksv : Rat) * (2 : Rat) ^ e_s)
    (herr : (sv - (x + y)).abs < (2 : Rat) ^ e_s)
    (hes_cases : e_s = ex - 1 ∧ (x + y).abs < (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ∧ y.abs < x.abs / 2 ∨
      e_s = ex ∧ (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) ≤ (x + y).abs ∧ (x + y).abs < (2 : Rat) ^ (ex + f.mantissaBits) ∨
      e_s = ex + 1 ∧ (2 : Rat) ^ (ex + f.mantissaBits) ≤ (x + y).abs ∧ (2 : Rat) ^ ex < y.abs)
    (hgap : x.abs < (2 : Rat) ^ (ey + 2 * (f.mantissaBits : Int))) :
    Representable f ((x + y) - sv) := by
  have hmax_rem : ((x + y) - sv).abs ≤ maxFinite f := by
    have := zpow_le_maxFinite hes_lo (by omega); grind [Rat.abs]
  by_cases hes_le_ey : e_s ≤ ey
  · rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, _⟩
    · have hsc := scaled_add_sub (mul_zpow_of_ge_exp (e1 := ex - 1) ⟨kx, hqx⟩ (by omega))
        (mul_zpow_of_ge_exp ⟨ky, hy_sc⟩ hes_le_ey) hqsv
      rw [eq_of_scaled_lt_one hsc (by grind [Rat.abs]), show sv - sv = 0 by grind]
      exact representable_zero f
    · subst hes2
      have hsc := scaled_add_sub ⟨kx, hqx⟩ (mul_zpow_of_ge_exp ⟨ky, hy_sc⟩ hes_le_ey) hqsv
      rw [eq_of_scaled_lt_one hsc (by grind [Rat.abs]), show sv - sv = 0 by grind]
      exact representable_zero f
    · have hsc := scaled_add_sub ⟨kx, hqx⟩ (mul_zpow_of_ge_exp (e1 := ex) ⟨ky, hy_sc⟩ (by omega))
        (mul_zpow_of_ge_exp (e1 := ex) hqsv (by omega))
      have h4 := two_pow_p_ge_four f; have := zpow_succ_eq ex
      obtain ⟨kr, hkr⟩ := hsc
      have hlt2 : kr.natAbs < 2 := scaled_natAbs_lt (B := 2) (hkr ▸ show ((x + y) - sv).abs < ((2 : Nat) : Rat) * (2 : Rat) ^ ex by grind [Rat.abs])
      exact hkr ▸ representable_of_scaled hex_lo (by omega) (by rwa [← hkr])
  · have hsc := scaled_add_sub (mul_zpow_of_ge_exp (e1 := ey) ⟨kx, hqx⟩ (by omega))
      ⟨ky, hy_sc⟩ (mul_zpow_of_ge_exp (e1 := ey) hqsv (by omega))
    have hes_gap : e_s - ey ≤ f.mantissaBits := by
      rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, hy_gt⟩
      · have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) <
          (2 : Rat) ^ (ey + 2 * (f.mantissaBits : Int)) by grind)
        unfold Format.mantissaBits at this ⊢; omega
      · have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) <
          (2 : Rat) ^ (ey + 2 * (f.mantissaBits : Int)) by grind)
        unfold Format.mantissaBits at this ⊢; omega
      · have := scaled_abs_lt_p hy_sc hky_lt
        have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ ex < (2 : Rat) ^ (ey + f.mantissaBits) by grind); omega
    obtain ⟨kr, hkr⟩ := hsc
    have hlt_p : ((x + y) - sv).abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ ey := by
      rw [zpow_mul_two_pow]; have := zpow_mono (show e_s ≤ ey + f.mantissaBits by omega); grind [Rat.abs]
    exact hkr ▸ representable_of_scaled hey_lo (scaled_natAbs_lt (hkr ▸ hlt_p)) (by rwa [← hkr])

/-- **Sharp bounded-exponent-gap exactness of `FastTwoSum` (`NondetFloat`, all 6 rounding modes):**
Whenever `|b| ≤ |a|`, `|a + b| ≤ maxFinite f`, and `e_a - e_b ≤ f.mantissaBits` (expressed cleanly
as `|a| < 2^(e_b + 2 * f.mantissaBits)`), `FastTwoSum` is **100% exact (`s + e = a + b`)** across
all 6 rounding modes! -/
theorem fastTwoSum_exact_bounded_gap {a b : Bits f} {x y : Rat} {ky ey : Int}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hle : y.abs ≤ x.abs) (hmax : (x + y).abs ≤ maxFinite f)
    (hy_sc : y = (ky : Rat) * (2 : Rat) ^ ey) (hey_lo : f.minExponent ≤ ey)
    (hky_lt : ky.natAbs < 2 ^ f.mantissaBits)
    (hgap : x.abs < (2 : Rat) ^ (ey + 2 * (f.mantissaBits : Int))) :
    fastTwoSumNondet a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧ sv + ev = x + y := by
  have := toVal ha; have := toVal hb
  dsimp only [fastTwoSumNondet, wpBind, wpPure]; wp_step
  obtain ⟨sv, kx, ex, hsv, hqx, hex_lo, _, _, hrep_z, _, hcases⟩ := add_major_spec ha hb hle hmax hr_
  refine nondet_sub_exact hsv ha rfl hrep_z fun z hz => ?_
  have hrep_rem : Representable f (y - (sv - x)) := by
    rw [show y - (sv - x) = (x + y) - sv by grind]
    rcases hcases with rfl | ⟨_, _, hx_ge, hes_lo, hes_hi, _, hqsv, herr, hes_cases⟩
    · rw [show x + y - (x + y) = 0 by grind]; exact representable_zero f
    · exact rem_rep_of_bounded_gap hqx hex_lo hx_ge hy_sc hey_lo hky_lt hes_lo hes_hi hqsv herr hes_cases hgap
  exact nondet_sub_exact hb hz rfl hrep_rem fun e he => ⟨sv, y - (sv - x), hsv, he, by grind⟩

/-- Helper: under `NearestRounds`, when `|y| ≤ |x|` and `|x + y| ≤ maxFinite f`,
the residual `(x + y) - sv` is unconditionally representable (core of Dekker & Knuth EFTs). -/
private theorem rem_rep_nearest_major {a b s : Bits f} {x y sv : Rat} {zs : Option Bool}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hle : y.abs ≤ x.abs) (hmax : (x + y).abs ≤ maxFinite f)
    (hs : NearestRounds f (x + y) zs s) (hsv : s.toRat? = some sv) :
    Representable f ((x + y) - sv) := by
  obtain ⟨sv0, kx, ex, hsv0, hqx, hex_lo, _, hkx_lt, _, _, hcases⟩ := add_major_spec ha hb hle hmax hs.1
  rw [hsv] at hsv0; cases hsv0
  rcases hcases with rfl | ⟨e_s, _, hx_ge, hes_lo, hes_hi, hbin, hqsv, herr, hes_cases⟩
  · rw [show x + y - (x + y) = 0 by grind]; exact representable_zero f
  · obtain ⟨ky, ey, hqy, hey_lo, _, hky_lt, _, _⟩ := bits_toRat?_tight hb
    obtain ⟨sv'', hsv'', _, _, herr_half⟩ := Nearest.rounds_err_le_half_zpow hes_lo hes_hi hmax hbin hs
    rw [hsv] at hsv''; cases hsv''
    have hnear_x : (sv - (x + y)).abs ≤ y.abs := by
      simpa [show x - (x + y) = -y by grind, Rat.abs_neg] using hs.2 sv hsv x ⟨a, ha⟩
    by_cases hgap : x.abs < (2 : Rat) ^ (ey + 2 * (f.mantissaBits : Int))
    · exact rem_rep_of_bounded_gap hqx hex_lo hx_ge hqy hey_lo hky_lt hes_lo hes_hi hqsv herr hes_cases hgap
    · have hx_lt := scaled_abs_lt_p hqx hkx_lt
      have hey_lt : ey + f.mantissaBits < ex := by
        have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ey + 2 * (f.mantissaBits : Int)) <
          (2 : Rat) ^ (ex + f.mantissaBits) by grind); omega
      have hy_lt := scaled_abs_lt_p hqy hky_lt
      have hy_lt_half : y.abs < (2 : Rat) ^ (ex - 1) := by
        have := zpow_mono (show ey + f.mantissaBits ≤ ex - 1 by omega); grind
      have hes_le_ex : e_s ≤ ex := by
        rcases hes_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, hgt⟩
        · omega
        · omega
        · exfalso; have := zpow_strictMono (show ex - 1 < ex by omega); grind
      by_cases hy_tiny : y.abs < (2 : Rat) ^ (ex - 2)
      · have := two_mul_zpow_sub_one (ex - 1); rw [show ex - 1 - 1 = ex - 2 by omega] at this
        have hsc := scaled_sub (mul_zpow_of_ge_exp (e1 := ex - 1) hqsv (by rcases hes_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega))
          (mul_zpow_of_ge_exp (e1 := ex - 1) ⟨kx, hqx⟩ (by omega))
        rw [eq_of_scaled_lt_one hsc (by grind [Rat.abs]), show x + y - x = y by grind]; exact ⟨b, hb⟩
      · have hgap_tight : ex - 1 - ey ≤ f.mantissaBits := by
          have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ex - 2) < (2 : Rat) ^ (ey + f.mantissaBits) by grind); omega
        have hsc := scaled_add_sub (mul_zpow_of_ge_exp (e1 := ey) ⟨kx, hqx⟩ (by omega)) ⟨ky, hqy⟩
          (mul_zpow_of_ge_exp (e1 := ey) hqsv (by rcases hes_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> unfold Format.mantissaBits at hey_lt <;> omega))
        have hrem_le : ((x + y) - sv).abs ≤ ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ ey := by
          rw [zpow_mul_two_pow]
          have := zpow_mono (show e_s - 1 ≤ ex - 1 by omega)
          have := zpow_mono (show ex - 1 ≤ ey + f.mantissaBits by omega); grind [Rat.abs]
        exact rep_of_scaled_le hey_lo hsc hrem_le
          (Rat.le_trans (by grind [Rat.abs]) (NondetFloat.Representable.abs_le_maxFinite ⟨b, hb⟩))

/-- **Unconditional exactness of `FastTwoSum` under `NearestRounds` (Dekker 1971, RNE & RNA):**
For ALL finite `a, b` with `|b| ≤ |a|` and `|a + b| ≤ maxFinite f`, `fastTwoSumNearest a b` is
**100% exact (`s + e = a + b`)** with `|s - (a + b)| ≤ u f * |a + b|`! -/
theorem fastTwoSum_exact_nearest {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hle : y.abs ≤ x.abs) (hmax : (x + y).abs ≤ maxFinite f) :
    fastTwoSumNearest a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        sv + ev = x + y ∧ (sv - (x + y)).abs ≤ u f * (x + y).abs := by
  dsimp only [fastTwoSumNearest, wpBind, wpPure]
  wp_step using Nearest.add_intro ha hb; intro s hs
  obtain ⟨sv, _, _, hsv, _, _, _, _, hrep_z, _, _⟩ := add_major_spec ha hb hle hmax hs.1
  obtain ⟨sv', hsv', herr_u⟩ := nearest_add_err_u ⟨a, ha⟩ ⟨b, hb⟩ hmax hs
  rw [hsv] at hsv'; cases hsv'
  refine Nearest.sub_exact hsv ha rfl hrep_z fun z hz => ?_
  have hrep_rem : Representable f (y - (sv - x)) := by
    rw [show y - (sv - x) = (x + y) - sv by grind]; exact rem_rep_nearest_major ha hb hle hmax hs hsv
  exact Nearest.sub_exact hb hz rfl hrep_rem fun e he => ⟨sv, y - (sv - x), hsv, he, by grind, herr_u⟩

/-! ## Sharp Counterexample: Exact `FastTwoSum` & `TwoSum` Fail Under `NondetFloat` (RUP) -/

private theorem rounds_exact_of_sign {r : Bits f} {q : Rat} {zs : Option Bool}
    (hr : r.toRat? = some q) (hs : (q = 0 → ∀ s, zs = some s → r.sign = s) ∧
      (0 < q → r.sign = false) ∧ (q < 0 → r.sign = true)) :
    NondetFloat.Rounds f q zs r := by
  unfold NondetFloat.Rounds; rw [toVal hr]
  exact ⟨⟨hs.2.2, hs.2.1, hs.1⟩, fun _ _ => ⟨fun h => h, fun h => h⟩⟩

/-- Exactness failure of `b - eps f` for `b = 2^(-2*p)`: `2^(-2*p) - 2^(-m)` requires `p + 1` bits
and is NOT representable in format `f`, while `-2^(-m)` is an allowed `NondetFloat` rounding! -/
private theorem counterexample_witness
    (hmin : f.minExponent ≤ -(2 * (f.mantissaBits : Int))) :
    ∃ (a b s z e : Bits f),
      a.toRat? = some 1 ∧
      b.toRat? = some ((2 : Rat) ^ (-(2 * (f.mantissaBits : Int)))) ∧
      s.toRat? = some (1 + eps f) ∧
      z.toRat? = some (eps f) ∧
      e.toRat? = some (-eps f) ∧
      (NondetFloat.add a b).Allows s ∧
      (NondetFloat.sub s a).Allows z ∧
      (NondetFloat.sub s z).Allows a ∧
      (NondetFloat.sub a a).Allows (Bits.zero f false) ∧
      (NondetFloat.sub b z).Allows e ∧
      (NondetFloat.add (Bits.zero f false) e).Allows e := by
  have hm := f.hm; have he := f.he
  have hbias_pos : 1 ≤ f.exponentBias := by
    unfold Format.exponentBias; have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by omega); omega
  have h1peps_rep : Representable f (1 + eps f) := by
    let n1p : Nat := 2 ^ f.mantissaBitsWithoutImplicit + 1
    have h1 : (1 : Rat) + eps f = ((n1p : Int) : Rat) * (2 : Rat) ^ (-(f.mantissaBitsWithoutImplicit : Int)) := by
      rw [Rat.intCast_natCast]; dsimp [n1p]
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
        Rat.add_mul, Rat.one_mul, nat_two_pow_eq_zpow, eps, ← zpow_add_two,
        show (f.mantissaBitsWithoutImplicit : Int) + -(f.mantissaBitsWithoutImplicit : Int) = 0 by omega, Rat.zpow_zero]
    have h2p : n1p < 2 ^ f.mantissaBits := by
      have := two_pow_m_ge_two f; rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]; omega
    exact rep_of_scaled_lt (e := -(f.mantissaBitsWithoutImplicit : Int))
      (by unfold Format.mantissaBits at hmin; omega) (by unfold emax; omega) ⟨n1p, h1⟩
      (by rw [h1, rat_abs_scaled]; simp only [Int.natAbs_natCast]
          exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr h2p) (zpow_pos _))
  have heps_rep : Representable f (eps f) :=
    representable_zpow (by unfold Format.mantissaBits at hmin; omega) (by unfold emax; omega)
  obtain ⟨a, ha⟩ := representable_one f
  obtain ⟨b, hb⟩ := representable_zpow (f := f) hmin (by unfold emax; omega)
  obtain ⟨s, hs⟩ := h1peps_rep
  obtain ⟨z, hz⟩ := heps_rep
  let e : Bits f := z.neg
  have he_rat : e.toRat? = some (-eps f) := bits_toRat?_neg hz
  have hsign_pos {r : Bits f} {q : Rat} (hr : r.toRat? = some q) (hq : 0 < q) : r.sign = false :=
    (Val.fin.inj ((toVal hr).symm.trans (val_pos_of_toRat? hr hq))).1
  have ha_s := hsign_pos ha (by decide)
  have hz_s := hsign_pos hz (eps_pos f)
  have hs_s := hsign_pos hs (by have := eps_pos f; grind)
  have he_s : e.sign = true := by
    have := Val.fin.inj ((toVal he_rat).symm.trans (bits_val_neg_fin (toVal hz))); simp [this.1, hz_s]
  have hadd_ab : (NondetFloat.add a b).Allows s := by
    apply nondet_add_allows ha hb; unfold NondetFloat.Rounds; rw [toVal hs]
    have hb_lt_eps : (2 : Rat) ^ (-(2 * (f.mantissaBits : Int))) < eps f :=
      zpow_strictMono (by unfold Format.mantissaBits; omega)
    have hb_pos : (0 : Rat) < (2 : Rat) ^ (-(2 * (f.mantissaBits : Int))) := zpow_pos _
    refine ⟨⟨by grind, fun _ => hs_s, by grind⟩, fun y hy => ⟨fun _ => by grind, fun hge => ?_⟩⟩
    have hy_ge1 : (2 : Rat) ^ (-(f.mantissaBitsWithoutImplicit : Int) + f.mantissaBitsWithoutImplicit) ≤ y.abs := by
      rw [show -(f.mantissaBitsWithoutImplicit : Int) + f.mantissaBitsWithoutImplicit = 0 by omega, Rat.zpow_zero]
      grind [Rat.abs]
    obtain ⟨ky, hqy⟩ := representable_mul_zpow_of_ge hy (by unfold Format.mantissaBits at hmin; omega) (Or.inr (Or.inr hy_ge1))
    have h1_eq : (1 : Rat) = ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * eps f := by
      rw [nat_two_pow_eq_zpow, eps, ← zpow_add_two,
        show (f.mantissaBitsWithoutImplicit : Int) + -(f.mantissaBitsWithoutImplicit : Int) = 0 by omega, Rat.zpow_zero]
    have hky_gt : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Int) < ky :=
      Classical.byContradiction fun hle => by
        have h1 : (ky : Rat) ≤ ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) := by
          simpa [Rat.intCast_natCast] using Rat.intCast_le_intCast.mpr (by omega : ky ≤ ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Int))
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (eps_pos f))
        rw [← h1_eq, eps] at h2; rw [← hqy] at h2; grind
    have hle' := Rat.mul_le_mul_of_nonneg_right
      (Rat.intCast_le_intCast.mpr (by omega : (((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Int) + 1 : Int) ≤ ky))
      (Rat.le_of_lt (eps_pos f))
    rw [Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one, Rat.add_mul, Rat.one_mul, ← h1_eq] at hle'
    rwa [show (ky : Rat) * eps f = y from hqy.symm] at hle'
  have hsub_bz : (NondetFloat.sub b z).Allows e := by
    apply nondet_sub_allows hb hz; unfold NondetFloat.Rounds; rw [toVal he_rat]
    have hb_pos : (0 : Rat) < (2 : Rat) ^ (-(2 * (f.mantissaBits : Int))) := zpow_pos _
    have hb_lt_half : (2 : Rat) ^ (-(2 * (f.mantissaBits : Int))) < (2 : Rat) ^ (-(2 * (f.mantissaBitsWithoutImplicit : Int) + 1)) :=
      zpow_strictMono (by unfold Format.mantissaBits; omega)
    have hq_neg : (2 : Rat) ^ (-(2 * (f.mantissaBits : Int))) - eps f < 0 := by
      have : (2 : Rat) ^ (-(2 * (f.mantissaBits : Int))) < eps f := zpow_strictMono (by unfold Format.mantissaBits; omega)
      grind
    refine ⟨⟨fun _ => he_s, by grind, by grind⟩, fun y hy => ⟨fun hle => ?_, fun _ => by grind⟩⟩
    exact Classical.byContradiction fun hgt => by
      let e_sub : Int := -(2 * (f.mantissaBitsWithoutImplicit : Int) + 1)
      have hy_ge_half : (2 : Rat) ^ (e_sub + f.mantissaBitsWithoutImplicit) ≤ y.abs := by
        have h1 : (2 : Rat) ^ (e_sub + f.mantissaBitsWithoutImplicit) = eps f / 2 := by
          rw [show e_sub + f.mantissaBitsWithoutImplicit = -(f.mantissaBitsWithoutImplicit : Int) - 1 by omega,
            eps, zpow_sub_two, Rat.zpow_one]
        have : (2 : Rat) ^ (-(2 * (f.mantissaBits : Int))) < eps f / 2 := by
          rw [← h1]; exact zpow_strictMono (by unfold Format.mantissaBits; omega)
        grind [Rat.abs]
      obtain ⟨ky, hqy⟩ := representable_mul_zpow_of_ge hy (by dsimp [e_sub]; unfold Format.mantissaBits at hmin; omega) (Or.inr (Or.inr hy_ge_half))
      have heps_eq : eps f = ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ e_sub := by
        rw [zpow_mul_two_pow, eps]; congr 1; dsimp [e_sub]; unfold Format.mantissaBits; omega
      have hlo_k : -((2 ^ f.mantissaBits : Nat) : Int) < ky := Classical.byContradiction fun h => by
        have h1 : (ky : Rat) ≤ -((2 ^ f.mantissaBits : Nat) : Rat) := by
          simpa [Rat.intCast_neg, Rat.intCast_natCast] using Rat.intCast_le_intCast.mpr (by omega : ky ≤ -((2 ^ f.mantissaBits : Nat) : Int))
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 (zpow_nonneg e_sub)
        rw [Rat.neg_mul, ← heps_eq, ← hqy] at h2; grind
      have hhi_k : ky < -((2 ^ f.mantissaBits : Nat) : Int) + 1 := Classical.byContradiction fun h => by
        have h2 := Rat.mul_le_mul_of_nonneg_right
          (Rat.intCast_le_intCast.mpr (by omega : -((2 ^ f.mantissaBits : Nat) : Int) + 1 ≤ ky)) (zpow_nonneg e_sub)
        rw [Rat.intCast_add, Rat.intCast_neg, Rat.intCast_natCast, Rat.intCast_one,
          Rat.add_mul, Rat.neg_mul, Rat.one_mul, ← heps_eq, ← hqy] at h2; grind
      omega
  have heps_pos := eps_pos f
  refine ⟨a, b, s, z, e, ha, hb, hs, hz, he_rat, hadd_ab,
    nondet_sub_allows hs ha (rounds_exact_of_sign (by simpa [show 1 + eps f - 1 = eps f by grind] using hz) ⟨by grind, fun _ => hz_s, by grind⟩),
    nondet_sub_allows hs hz (rounds_exact_of_sign (by simpa [show 1 + eps f - eps f = 1 by grind] using ha) ⟨by grind, fun _ => ha_s, by grind⟩),
    nondet_sub_allows ha ha (rounds_exact_of_sign (by simpa [show (1 : Rat) - 1 = 0 by grind] using NondetFloat.Bits.toRat?_zero f false)
      ⟨fun _ _ h => by simp [ha_s] at h, by grind, by grind⟩),
    hsub_bz,
    nondet_add_allows (NondetFloat.Bits.toRat?_zero f false) he_rat
      (rounds_exact_of_sign (by simpa [show (0 : Rat) + -eps f = -eps f by grind] using he_rat) ⟨by grind, by grind, fun _ => he_s⟩)⟩

/-- **Sharp Counterexample (`FastTwoSum` fails exactness under `NondetFloat` / faithful rounding):**
For every format `f` with `f.minExponent ≤ -2 * f.mantissaBits` (including `binary32` and `binary64`),
at `a = 1, b = 2^(-2*p)` (`2^-106` in `binary64`, `2^-48` in `binary32`), `fastTwoSumNondet a b`
allows `(s, e) = (1 + eps f, -eps f)` with `s + e = 1 ≠ 1 + 2^(-2*p)`! -/
theorem fastTwoSum_not_exact_nondet
    (hmin : f.minExponent ≤ -(2 * (f.mantissaBits : Int))) :
    ∃ (a b : Bits f),
      a.toRat? = some 1 ∧
      b.toRat? = some ((2 : Rat) ^ (-(2 * (f.mantissaBits : Int)))) ∧
      ¬ fastTwoSumNondet a b (fun (s, e) =>
          ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
            sv + ev = 1 + (2 : Rat) ^ (-(2 * (f.mantissaBits : Int)))) := by
  obtain ⟨a, b, s, _, e, ha, hb, hs, _, he, hadd_ab, hsub_sa, _, _, hsub_bz, _⟩ := counterexample_witness hmin
  refine ⟨a, b, ha, hb, wp_not_of_allows (r := (s, e))
    (wpBind_allows hadd_ab (wpBind_allows hsub_sa (wpBind_allows hsub_bz (wpPure_allows (s, e))))) ?_⟩
  rintro ⟨sv, ev, hsv, hev, hsum⟩
  rw [hs] at hsv; rw [he] at hev; cases hsv; cases hev
  have := zpow_pos (-(2 * (f.mantissaBits : Int))); grind

/-- **Sharp Counterexample (Knuth's `TwoSum` fails exactness under `NondetFloat` / faithful rounding):**
At `a = 1, b = 2^(-2*p)` (`2^-106` in `binary64`, `2^-48` in `binary32`), `twoSumNondet a b` allows
`(s, e) = (1 + eps f, -eps f)` with `s + e = 1 ≠ 1 + 2^(-2*p)`, proving round-to-nearest is
genuinely necessary for unconditional exactness! -/
theorem twoSum_not_exact_nondet
    (hmin : f.minExponent ≤ -(2 * (f.mantissaBits : Int))) :
    ∃ (a b : Bits f),
      a.toRat? = some 1 ∧
      b.toRat? = some ((2 : Rat) ^ (-(2 * (f.mantissaBits : Int)))) ∧
      ¬ twoSumNondet a b (fun (s, e) =>
          ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
            sv + ev = 1 + (2 : Rat) ^ (-(2 * (f.mantissaBits : Int)))) := by
  obtain ⟨a, b, s, _, e, ha, hb, hs, _, he, hadd_ab, hsub_sa, hsub_sz, hsub_aa, hsub_bz, hadd_0e⟩ :=
    counterexample_witness hmin
  refine ⟨a, b, ha, hb, wp_not_of_allows (r := (s, e))
    (wpBind_allows hadd_ab (wpBind_allows hsub_sa (wpBind_allows hsub_sz
      (wpBind_allows hsub_aa (wpBind_allows hsub_bz (wpBind_allows hadd_0e (wpPure_allows (s, e)))))))) ?_⟩
  rintro ⟨sv, ev, hsv, hev, hsum⟩
  rw [hs] at hsv; rw [he] at hev; cases hsv; cases hev
  have := zpow_pos (-(2 * (f.mantissaBits : Int))); grind

theorem twoSum_not_exact_binary64 :
    ∃ (a b : F64),
      a.toRat? = some 1 ∧ b.toRat? = some ((2 : Rat) ^ (-106 : Int)) ∧
      ¬ twoSumNondet a b (fun (s, e) =>
          ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
            sv + ev = 1 + (2 : Rat) ^ (-106 : Int)) :=
  twoSum_not_exact_nondet (f := Format.binary64) (by decide)

theorem twoSum_not_exact_binary32 :
    ∃ (a b : F32),
      a.toRat? = some 1 ∧ b.toRat? = some ((2 : Rat) ^ (-48 : Int)) ∧
      ¬ twoSumNondet a b (fun (s, e) =>
          ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
            sv + ev = 1 + (2 : Rat) ^ (-48 : Int)) :=
  twoSum_not_exact_nondet (f := Format.binary32) (by decide)

/-! ## Knuth's `TwoSum`: Minor-Case Structural Lemmas (`|a| < |b|`) -/

/-- Helper: when `|x| < |y|` and `|y| ≤ maxFinite - maxUlp`, `sv - x` never overflows,
and BOTH `a' = sv - b'` AND `db = y - b'` are unconditionally exact across all 6 rounding modes! -/
private theorem twosum_minor_step {a b s b' : Bits f} {x y sv : Rat}
    {ky ey e_s : Int} {zs zs' : Option Bool}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hs : s.toRat? = some sv)
    (hlt : x.abs < y.abs) (hy_safe : y.abs ≤ maxFinite f - maxUlp f)
    (hmax : (x + y).abs ≤ maxFinite f)
    (hqy : y = (ky : Rat) * (2 : Rat) ^ ey)
    (hey_lo : f.minExponent ≤ ey) (hey_hi : ey ≤ emax f - (f.mantissaBitsWithoutImplicit : Int))
    (hky_lt : ky.natAbs < 2 ^ f.mantissaBits)
    (hy_ge : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) ≤ y.abs)
    (hes_lo : f.minExponent ≤ e_s) (hes_hi : e_s ≤ emax f - (f.mantissaBitsWithoutImplicit : Int))
    (hqsv : ∃ ksv : Int, sv = (ksv : Rat) * (2 : Rat) ^ e_s)
    (herr_s : (sv - (x + y)).abs < (2 : Rat) ^ e_s)
    (hes_cases :
      e_s = ey - 1 ∧ (y + x).abs < (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) ∧ x.abs < y.abs / 2 ∨
      e_s = ey ∧ (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) ≤ (y + x).abs ∧ (y + x).abs < (2 : Rat) ^ (ey + f.mantissaBits) ∨
      e_s = ey + 1 ∧ (2 : Rat) ^ (ey + f.mantissaBits) ≤ (y + x).abs ∧ (2 : Rat) ^ ey < x.abs)
    (hs_r : NondetFloat.Rounds f (x + y) zs s)
    (hb' : NondetFloat.Rounds f (sv - x) zs' b') :
    ∃ (bv : Rat) (eb' : Int),
      b'.toRat? = some bv ∧
      (sv - x).abs ≤ maxFinite f ∧
      Representable f (sv - bv) ∧
      Representable f (y - bv) ∧
      f.minExponent ≤ eb' ∧ eb' ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) ∧
      (sv - x).abs ≤ (2 : Rat) ^ (eb' + f.mantissaBits) ∧
      (bv - (sv - x)).abs < (2 : Rat) ^ eb' ∧
      (e_s = ey + 1 → eb' ≤ ey + 1 ∧ (∃ kb : Int, bv = (kb : Rat) * (2 : Rat) ^ ey)) ∧
      (e_s ≤ ey → eb' ≤ ey ∧
        (ey = f.minExponent → bv = sv - x) ∧
        (f.minExponent < ey → ∃ kb : Int, bv = (kb : Rat) * (2 : Rat) ^ (ey - 1))) := by
  have h4_le_2p := two_pow_p_ge_four f
  have hy_lt := scaled_abs_lt_p hqy hky_lt
  have hy_le_top := scaled_abs_le_top hqy hky_lt
  have hmax_s := NondetFloat.Representable.abs_le_maxFinite ⟨s, hs⟩
  have hmax_y := NondetFloat.Representable.abs_le_maxFinite ⟨b, hb⟩
  have h2ey_le_maxUlp : (2 : Rat) ^ ey ≤ maxUlp f := by rw [maxUlp]; exact zpow_mono hey_hi
  have htop_add_1 := top_add_one f ey
  have h2ey_p := zpow_p_eq_two_m f ey
  have hsv_sub_x_max : (sv - x).abs ≤ maxFinite f := by
    rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, _⟩
    · have : (2 : Rat) ^ (ey - 1) ≤ maxUlp f := by rw [maxUlp]; exact zpow_mono (by omega)
      grind [Rat.abs]
    · subst e_s; grind [Rat.abs]
    · have := rounds_same_sign_ge ⟨b, hb⟩ hmax (by grind [Rat.abs]) hs_r sv hs; grind [Rat.abs]
  rcases hes_cases with ⟨rfl, hlow_xy, hx_half⟩ | ⟨hes2, hge_m_xy, hlt_p_xy⟩ | ⟨rfl, hge_p_xy, hx_gt_ey⟩
  · -- Case A: `e_s = ey - 1`
    have hbin_b' : (sv - x).abs ≤ (2 : Rat) ^ (ey + f.mantissaBits) := by
      have := zpow_mono (show ey - 1 ≤ ey by omega); grind [Rat.abs]
    obtain ⟨bv, hbv, _, _, herr_b'⟩ := rounds_bracket_zpow hey_lo hey_hi hsv_sub_x_max hbin_b' hb'
    have h2ey_m : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) = 2 * (2 : Rat) ^ ((ey - 1) + f.mantissaBitsWithoutImplicit) := by
      have := two_mul_zpow_sub_one (ey + f.mantissaBitsWithoutImplicit)
      rw [show ey + f.mantissaBitsWithoutImplicit - 1 = (ey - 1) + f.mantissaBitsWithoutImplicit by omega] at this
      exact this.symm
    have hsubx_ge : (2 : Rat) ^ ((ey - 1) + f.mantissaBitsWithoutImplicit) ≤ (sv - x).abs := by
      have := zpow_mono (show ey - 1 ≤ (ey - 1) + f.mantissaBitsWithoutImplicit by omega); grind [Rat.abs]
    have hbv_ge := rounds_abs_ge_of_rep (representable_zpow (by omega) (by omega))
      (zpow_nonneg _) hsubx_ge hsv_sub_x_max hb' bv hbv
    have hqbv := representable_mul_zpow_of_ge ⟨b', hbv⟩ hes_lo (Or.inr (Or.inr hbv_ge))
    have h2ey_eq := two_mul_zpow_sub_one ey
    have hrep_ybv : Representable f (y - bv) :=
      rep_of_scaled_lt hes_lo (by omega) (scaled_sub (mul_zpow_of_ge_exp (e1 := ey - 1) ⟨ky, hqy⟩ (by omega)) hqbv) (by
        have hlt3 : ((3 : Nat) : Rat) * (2 : Rat) ^ (ey - 1) ≤ ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (ey - 1) :=
          Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg _)
        have : ((3 : Nat) : Rat) * (2 : Rat) ^ (ey - 1) = (2 : Rat) ^ (ey - 1) + (2 : Rat) ^ ey := by grind
        grind [Rat.abs])
    have hrep_svbv : Representable f (sv - bv) := by
      have hyh : y.abs / 2 = (ky.natAbs : Rat) * (2 : Rat) ^ (ey - 1) := by
        rw [hqy, rat_abs_scaled, ← h2ey_eq]; grind
      have hyhalf_rep : Representable f (y.abs / 2) :=
        rep_of_scaled_lt hes_lo (by omega) ⟨ky.natAbs, by simpa [Rat.intCast_natCast] using hyh⟩
          (by rw [Rat.abs_of_nonneg (by grind [Rat.abs]), hyh]
              exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hky_lt) (zpow_pos _))
      have hsv_ge_half := rounds_abs_ge_of_rep hyhalf_rep (by grind [Rat.abs]) (by grind [Rat.abs]) hmax hs_r sv hs
      have hsv_bet := rounds_between_zero_and ⟨b, hb⟩ (by grind [Rat.abs]) hs_r sv hs
      have hbv_same := rounds_same_sign_zero (y := y) hsv_sub_x_max (by
        have := zpow_strictMono (show ey - 1 < ey + f.mantissaBitsWithoutImplicit by have := f.hm; omega)
        grind [Rat.abs]) hb' bv hbv
      have hmax_svbv : (sv - bv).abs ≤ maxFinite f := by
        have := NondetFloat.Representable.abs_le_maxFinite ⟨b', hbv⟩; grind [Rat.abs]
      by_cases hsv_top : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) ≤ sv.abs
      · have hbv_ge_m := rounds_abs_ge_of_rep (representable_zpow (e := ey + f.mantissaBitsWithoutImplicit) (by omega) (by omega))
          (zpow_nonneg _) (by grind [Rat.abs]) hsv_sub_x_max hb' bv hbv
        exact rep_of_scaled_lt hey_lo hey_hi
          (scaled_sub (representable_mul_zpow_of_ge ⟨s, hs⟩ hey_lo (Or.inr (Or.inr hsv_top)))
            (representable_mul_zpow_of_ge ⟨b', hbv⟩ hey_lo (Or.inr (Or.inr hbv_ge_m))))
          (by rw [zpow_mul_two_pow]; grind [Rat.abs])
      · refine rep_of_scaled_le hes_lo (scaled_sub hqsv hqbv) ?_ hmax_svbv
        rw [zpow_mul_two_pow, show (ey - 1) + f.mantissaBits = ey + f.mantissaBitsWithoutImplicit by unfold Format.mantissaBits; omega]
        by_cases hsv_le_xy : sv.abs ≤ (x + y).abs
        · have hbv_le_y := rounds_abs_le_of_rep (representable_abs_iff.mpr ⟨b, hb⟩) (by grind [Rat.abs]) (by grind [Rat.abs]) hb' bv hbv
          grind [Rat.abs]
        · obtain ⟨ksv, hqsv'⟩ := hqsv
          have hsvh : sv.abs = (ksv.natAbs : Rat) * (2 : Rat) ^ (ey - 1) := by rw [hqsv', rat_abs_scaled]
          have hksv_gt : ky.natAbs < ksv.natAbs := Classical.byContradiction fun hle => by
            have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : ksv.natAbs ≤ ky.natAbs)) (zpow_nonneg (ey - 1))
            grind [Rat.abs]
          have hsv_ge_plus : y.abs / 2 + (2 : Rat) ^ (ey - 1) ≤ sv.abs := by
            have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : ky.natAbs + 1 ≤ ksv.natAbs)) (zpow_nonneg (ey - 1))
            rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul] at this; grind
          have hyplus_rep : Representable f (y.abs + (2 : Rat) ^ ey) := by
            have h1 : y.abs + (2 : Rat) ^ ey = (((ky.natAbs + 1 : Nat) : Int) : Rat) * (2 : Rat) ^ ey := by
              rw [hqy, rat_abs_scaled, Rat.intCast_natCast, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
            exact h1 ▸ representable_of_scaled_le hey_lo (by simp; omega) (by rw [← h1]; grind [Rat.abs])
          have hbv_le_plus := rounds_abs_le_of_rep hyplus_rep (by have := zpow_pos ey; grind [Rat.abs])
            (by have := zpow_mono (show ey - 1 ≤ ey by omega); grind [Rat.abs]) hb' bv hbv
          grind [Rat.abs]
    exact ⟨bv, ey, hbv, hsv_sub_x_max, hrep_svbv, hrep_ybv, hey_lo, hey_hi, hbin_b', herr_b',
      fun h => by omega, fun _ => ⟨Int.le_refl _, fun h => by omega, fun _ => hqbv⟩⟩
  · -- Case B: `e_s = ey`
    subst e_s
    have hbin_b' : (sv - x).abs ≤ (2 : Rat) ^ (ey + f.mantissaBits) := by grind [Rat.abs]
    obtain ⟨bv, hbv, _, _, herr_b'⟩ := rounds_bracket_zpow hey_lo hey_hi hsv_sub_x_max hbin_b' hb'
    by_cases hsubx_ge_m : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) ≤ (sv - x).abs
    · have hbv_ge_m := rounds_abs_ge_of_rep (representable_zpow (by omega) (by omega))
        (zpow_nonneg _) hsubx_ge_m hsv_sub_x_max hb' bv hbv
      have hqbv := representable_mul_zpow_of_ge ⟨b', hbv⟩ hey_lo (Or.inr (Or.inr hbv_ge_m))
      have hrep_ybv : Representable f (y - bv) :=
        rep_of_scaled_lt hey_lo hey_hi (scaled_sub ⟨ky, hqy⟩ hqbv) (by
          have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 2 ≤ 2 ^ f.mantissaBits)) (zpow_nonneg ey)
          grind [Rat.abs])
      have hrep_svbv := rep_of_scaled_lt hey_lo hey_hi (scaled_sub hqsv hqbv) (by rw [zpow_mul_two_pow]; grind [Rat.abs])
      refine ⟨bv, ey, hbv, hsv_sub_x_max, hrep_svbv, hrep_ybv, hey_lo, hey_hi, hbin_b', herr_b',
        fun h => by omega, fun _ => ⟨Int.le_refl _, fun hey0 => ?_, fun _ => mul_zpow_of_ge_exp (e1 := ey - 1) hqbv (by omega)⟩⟩
      have hsc := scaled_sub (representable_mul_eta ⟨s, hs⟩) (representable_mul_eta ⟨a, ha⟩)
      have hrep_subx := rep_of_scaled_le (Int.le_refl _) hsc (by rw [zpow_mul_two_pow, ← hey0]; exact hbin_b') hsv_sub_x_max
      have hEq := NondetFloat.Rounds.exact hrep_subx hb'; rw [hbv] at hEq; exact Option.some.inj hEq
    · have hsubx_lt_m : (sv - x).abs < (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) := by grind
      by_cases hey0 : ey = f.minExponent
      · have hsc := scaled_sub (representable_mul_eta ⟨s, hs⟩) (representable_mul_eta ⟨a, ha⟩)
        obtain ⟨kdiff, hkdiff⟩ := hsc
        rw [hey0, minExponent_eq, show emin f - f.mantissaBitsWithoutImplicit + f.mantissaBitsWithoutImplicit = emin f by omega] at hsubx_lt_m
        have hEq := NondetFloat.Rounds.exact (hkdiff ▸ representable_of_subnormal_quantum (by rw [eta, ← hkdiff]; exact hsubx_lt_m)) hb'
        rw [hbv] at hEq; cases hEq
        have hrem_sc := scaled_add_sub (representable_mul_eta ⟨a, ha⟩) (representable_mul_eta ⟨b, hb⟩) (representable_mul_eta ⟨s, hs⟩)
        have hsv_eq : x + y = sv := eq_of_scaled_lt_one hrem_sc (by rw [← hey0]; grind [Rat.abs])
        exact ⟨sv - x, ey, hbv, hsv_sub_x_max, by rw [show sv - (sv - x) = x by grind]; exact ⟨a, ha⟩,
          by rw [show y - (sv - x) = 0 by grind]; exact representable_zero f, hey_lo, hey_hi, hbin_b', herr_b',
          fun h => by omega, fun _ => ⟨Int.le_refl _, fun _ => rfl, fun hgt => by omega⟩⟩
      · have heym1_lo : f.minExponent ≤ ey - 1 := by omega
        have hbin_m1 : (sv - x).abs ≤ (2 : Rat) ^ ((ey - 1) + f.mantissaBits) := by
          rw [show (ey - 1) + f.mantissaBits = ey + f.mantissaBitsWithoutImplicit by unfold Format.mantissaBits; omega]
          exact Rat.le_of_lt hsubx_lt_m
        obtain ⟨bv', hbv', _, _, herr_b'm1⟩ := rounds_bracket_zpow heym1_lo (by omega) hsv_sub_x_max hbin_m1 hb'
        rw [hbv] at hbv'; cases hbv'
        have hy_eq_pow : y.abs = (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) := by
          have hky_le : ky.natAbs ≤ 2 ^ f.mantissaBitsWithoutImplicit := Classical.byContradiction fun hgt => by
            have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 2 ^ f.mantissaBitsWithoutImplicit + 1 ≤ ky.natAbs)) (zpow_nonneg ey)
            rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, zpow_mul_two_pow, ← rat_abs_scaled, ← hqy] at this
            grind [Rat.abs]
          have hky_ge : 2 ^ f.mantissaBitsWithoutImplicit ≤ ky.natAbs := Classical.byContradiction fun hlt' => by
            have := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by omega : ky.natAbs < 2 ^ f.mantissaBitsWithoutImplicit)) (zpow_pos ey)
            rw [zpow_mul_two_pow, ← rat_abs_scaled, ← hqy] at this; grind
          rw [hqy, rat_abs_scaled, show ky.natAbs = 2 ^ f.mantissaBitsWithoutImplicit by omega, zpow_mul_two_pow]
        have h2ey_m : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) = 2 * (2 : Rat) ^ ((ey - 1) + f.mantissaBitsWithoutImplicit) := by
          have := two_mul_zpow_sub_one (ey + f.mantissaBitsWithoutImplicit)
          rw [show ey + f.mantissaBitsWithoutImplicit - 1 = (ey - 1) + f.mantissaBitsWithoutImplicit by omega] at this
          exact this.symm
        have hsubx_ge_m1 : (2 : Rat) ^ ((ey - 1) + f.mantissaBitsWithoutImplicit) ≤ (sv - x).abs := by
          have := zpow_mono (show ey ≤ (ey - 1) + f.mantissaBitsWithoutImplicit by have := f.hm; omega); grind [Rat.abs]
        have hbv_ge_m1 := rounds_abs_ge_of_rep (representable_zpow (by omega) (by omega))
          (zpow_nonneg _) hsubx_ge_m1 hsv_sub_x_max hb' bv hbv
        have hqbv := representable_mul_zpow_of_ge ⟨b', hbv⟩ heym1_lo (Or.inr (Or.inr hbv_ge_m1))
        have h2ey_eq := two_mul_zpow_sub_one ey
        have hrep_ybv : Representable f (y - bv) :=
          rep_of_scaled_lt heym1_lo (by omega) (scaled_sub (mul_zpow_of_ge_exp (e1 := ey - 1) ⟨ky, hqy⟩ (by omega)) hqbv) (by
            have hlt3 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 3 ≤ 2 ^ f.mantissaBits)) (zpow_nonneg (ey - 1))
            have : ((3 : Nat) : Rat) * (2 : Rat) ^ (ey - 1) = (2 : Rat) ^ ey + (2 : Rat) ^ (ey - 1) := by grind
            grind [Rat.abs])
        have hsv_ge_y := rounds_same_sign_ge ⟨b, hb⟩ hmax (by grind [Rat.abs]) hs_r sv hs
        have hbv_same := rounds_same_sign_zero (y := y) hsv_sub_x_max (by
          have := zpow_mono (show ey ≤ ey + f.mantissaBitsWithoutImplicit by omega); grind [Rat.abs]) hb' bv hbv
        have hx_le_m1 : x.abs ≤ (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) - (2 : Rat) ^ (ey - 1) := by
          by_cases hx_big : (2 : Rat) ^ ((ey - 1) + f.mantissaBitsWithoutImplicit) ≤ x.abs
          · obtain ⟨kx', hqx'⟩ := representable_mul_zpow_of_ge ⟨a, ha⟩ heym1_lo (Or.inr (Or.inr hx_big))
            have hkx_lt' := scaled_natAbs_lt (hqx' ▸ (show x.abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (ey - 1) by
              rw [zpow_mul_two_pow, show (ey - 1) + f.mantissaBits = ey + f.mantissaBitsWithoutImplicit by unfold Format.mantissaBits; omega]; grind))
            have := scaled_abs_le_top hqx' hkx_lt'
            have := top_add_one f (ey - 1)
            rw [show (ey - 1) + f.mantissaBits = ey + f.mantissaBitsWithoutImplicit by unfold Format.mantissaBits; omega] at this; grind
          · have := zpow_mono (show ey - 1 ≤ (ey - 1) + f.mantissaBitsWithoutImplicit by omega); grind
        obtain ⟨ksv, hqsv'⟩ := hqsv
        have hsv_le_top : sv.abs ≤ (2 : Rat) ^ (ey + f.mantissaBits) - (2 : Rat) ^ ey := by
          have hksv_lt := scaled_natAbs_lt (hqsv' ▸ (show sv.abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ ey by
            rw [zpow_mul_two_pow]; grind [Rat.abs]))
          have := scaled_abs_le_top hqsv' hksv_lt; grind
        have hnm1_eq : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) - (2 : Rat) ^ ey =
            ((2 ^ f.mantissaBitsWithoutImplicit - 1 : Nat) : Rat) * (2 : Rat) ^ ey := by
          have := Nat.one_le_two_pow (n := f.mantissaBitsWithoutImplicit)
          have h2 : ((2 ^ f.mantissaBitsWithoutImplicit - 1 : Nat) : Rat) + 1 = ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) := by
            rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add]; congr 1; omega
          rw [← zpow_mul_two_pow]; grind
        have hlo_bv_rep : Representable f ((2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) - (2 : Rat) ^ ey) :=
          rep_of_scaled_lt hey_lo hey_hi ⟨((2 ^ f.mantissaBitsWithoutImplicit - 1 : Nat) : Int), by rwa [Rat.intCast_natCast]⟩ (by
            have : 2 ^ f.mantissaBitsWithoutImplicit - 1 < 2 ^ f.mantissaBits := by
              rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]; have := Nat.one_le_two_pow (n := f.mantissaBitsWithoutImplicit); omega
            rw [hnm1_eq, Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (zpow_nonneg _))]
            exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr this) (zpow_pos _))
        have hbv_ge_lo := rounds_abs_ge_of_rep hlo_bv_rep
          (by have := zpow_mono (show ey ≤ ey + f.mantissaBitsWithoutImplicit by omega); grind)
          (by grind [Rat.abs]) hsv_sub_x_max hb' bv hbv
        have hmax_svbv : (sv - bv).abs ≤ maxFinite f := by grind [Rat.abs]
        have hrep_svbv : Representable f (sv - bv) := by
          by_cases hbv_eq_lo : bv.abs = (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) - (2 : Rat) ^ ey
          · have hbv_mul_ey : ∃ kbv_y : Int, bv = (kbv_y : Rat) * (2 : Rat) ^ ey := by
              rcases Rat.le_total (a := 0) (b := bv) with hb0 | hb0
              · exact ⟨((2 ^ f.mantissaBitsWithoutImplicit - 1 : Nat) : Int), by rw [Rat.intCast_natCast, ← hnm1_eq, ← hbv_eq_lo, Rat.abs_of_nonneg hb0]⟩
              · exact ⟨-((2 ^ f.mantissaBitsWithoutImplicit - 1 : Nat) : Int), by rw [Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul, ← hnm1_eq, ← hbv_eq_lo, Rat.abs_of_nonpos hb0]; grind⟩
            exact rep_of_scaled_le hey_lo (scaled_sub ⟨ksv, hqsv'⟩ hbv_mul_ey)
              (by rw [zpow_mul_two_pow]; grind [Rat.abs]) hmax_svbv
          · obtain ⟨kbv, hqbv'⟩ := hqbv
            have htop_m1 := top_add_one f (ey - 1)
            rw [show (ey - 1) + f.mantissaBits = ey + f.mantissaBitsWithoutImplicit by unfold Format.mantissaBits; omega] at htop_m1
            have h2p_sub2 : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) - (2 : Rat) ^ ey =
                ((2 ^ f.mantissaBits - 2 : Nat) : Rat) * (2 : Rat) ^ (ey - 1) := by
              have : ((2 ^ f.mantissaBits - 2 : Nat) : Rat) + 2 = ((2 ^ f.mantissaBits : Nat) : Rat) := by
                rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← Rat.natCast_add]; congr 1; omega
              have : ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (ey - 1) = (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) := by
                rw [zpow_mul_two_pow]; congr 1; unfold Format.mantissaBits; omega
              grind
            have hkbv_gt : 2 ^ f.mantissaBits - 2 < kbv.natAbs := Classical.byContradiction fun hle => by
              have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : kbv.natAbs ≤ 2 ^ f.mantissaBits - 2)) (zpow_nonneg (ey - 1))
              rw [← h2p_sub2] at this; rw [hqbv', rat_abs_scaled] at hbv_ge_lo hbv_eq_lo; grind
            have hbv_ge_m1' : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) - (2 : Rat) ^ (ey - 1) ≤ bv.abs := by
              have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 2 ^ f.mantissaBits - 1 ≤ kbv.natAbs)) (zpow_nonneg (ey - 1))
              rw [← rat_abs_scaled, ← hqbv'] at this; grind
            refine rep_of_scaled_le heym1_lo (scaled_sub (mul_zpow_of_ge_exp (e1 := ey - 1) ⟨ksv, hqsv'⟩ (by omega)) ⟨kbv, hqbv'⟩) ?_ hmax_svbv
            rw [zpow_mul_two_pow, show (ey - 1) + f.mantissaBits = ey + f.mantissaBitsWithoutImplicit by unfold Format.mantissaBits; omega]
            have := zpow_mono (show ey - 1 ≤ ey by omega); grind [Rat.abs]
        exact ⟨bv, ey - 1, hbv, hsv_sub_x_max, hrep_svbv, hrep_ybv, heym1_lo, by omega, hbin_m1, herr_b'm1,
          fun h => by omega, fun _ => ⟨by omega, fun h => by omega, fun _ => hqbv⟩⟩
  · -- Case C: `e_s = ey + 1`
    have hsv_ge_y := rounds_same_sign_ge ⟨b, hb⟩ hmax (by grind [Rat.abs]) hs_r sv hs
    have hpow_p_rep : Representable f ((2 : Rat) ^ (ey + f.mantissaBits)) :=
      representable_zpow (by unfold Format.mantissaBits; omega) (by unfold Format.mantissaBits; omega)
    have hsv_ge_p := rounds_abs_ge_of_rep hpow_p_rep (zpow_nonneg _) (by grind [Rat.abs]) hmax hs_r sv hs
    have hky_gt_m : 2 ^ f.mantissaBitsWithoutImplicit < ky.natAbs := Classical.byContradiction fun hle => by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : ky.natAbs ≤ 2 ^ f.mantissaBitsWithoutImplicit)) (zpow_nonneg ey)
      rw [zpow_mul_two_pow, ← rat_abs_scaled, ← hqy] at this; grind [Rat.abs]
    have hsubx_ge_m : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) ≤ (sv - x).abs := by
      by_cases hky2 : 2 ^ f.mantissaBitsWithoutImplicit + 2 ≤ ky.natAbs
      · have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hky2) (zpow_nonneg ey)
        rw [Rat.natCast_add, show ((2 : Nat) : Rat) = 2 from rfl, Rat.add_mul, zpow_mul_two_pow, ← zpow_succ_eq, ← rat_abs_scaled, ← hqy] at this
        grind [Rat.abs]
      · have hx_le_m : x.abs ≤ (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) := by
          by_cases hx_ge_m : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) ≤ x.abs
          · obtain ⟨kx_y, hqx_y⟩ := representable_mul_zpow_of_ge ⟨a, ha⟩ hey_lo (Or.inr (Or.inr hx_ge_m))
            have hy_eq : y.abs = ((2 ^ f.mantissaBitsWithoutImplicit + 1 : Nat) : Rat) * (2 : Rat) ^ ey := by
              rw [hqy, rat_abs_scaled, show ky.natAbs = 2 ^ f.mantissaBitsWithoutImplicit + 1 by omega]
            have hkx_lt' := scaled_natAbs_lt (hqx_y ▸ (by grind : x.abs < ((2 ^ f.mantissaBitsWithoutImplicit + 1 : Nat) : Rat) * (2 : Rat) ^ ey))
            rw [hqx_y, rat_abs_scaled, ← zpow_mul_two_pow]
            exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg ey)
          · grind
        grind [Rat.abs]
    have hpow_m_rep : Representable f ((2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit)) :=
      representable_zpow (by omega) (by omega)
    have hqsv_y := mul_zpow_of_ge_exp (e1 := ey) hqsv (by omega)
    have h2ey1 := zpow_succ_eq ey
    by_cases hsubx_le_p : (sv - x).abs ≤ (2 : Rat) ^ (ey + f.mantissaBits)
    · obtain ⟨bv, hbv, _, _, herr_b'⟩ := rounds_bracket_zpow hey_lo hey_hi hsv_sub_x_max hsubx_le_p hb'
      have hbv_ge_m := rounds_abs_ge_of_rep hpow_m_rep (zpow_nonneg _) hsubx_ge_m hsv_sub_x_max hb' bv hbv
      have hqbv := representable_mul_zpow_of_ge ⟨b', hbv⟩ hey_lo (Or.inr (Or.inr hbv_ge_m))
      have hrep_ybv := rep_of_scaled_lt hey_lo hey_hi (scaled_sub ⟨ky, hqy⟩ hqbv) (by
        have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 3 ≤ 2 ^ f.mantissaBits)) (zpow_nonneg ey)
        grind [Rat.abs])
      have hrep_svbv := rep_of_scaled_lt hey_lo hey_hi (scaled_sub hqsv_y hqbv) (by rw [zpow_mul_two_pow]; grind [Rat.abs])
      exact ⟨bv, ey, hbv, hsv_sub_x_max, hrep_svbv, hrep_ybv, hey_lo, hey_hi, hsubx_le_p, herr_b',
        fun _ => ⟨by omega, hqbv⟩, fun h => by omega⟩
    · have hbin_b' : (sv - x).abs ≤ (2 : Rat) ^ ((ey + 1) + f.mantissaBits) := by
        rw [show (ey + 1) + f.mantissaBits = (ey + f.mantissaBits) + 1 by omega, zpow_succ_eq]
        have := zpow_mono (show ey + 1 ≤ ey + f.mantissaBits by unfold Format.mantissaBits; have := f.hm; omega)
        grind [Rat.abs]
      obtain ⟨bv, hbv, _, _, herr_b'⟩ := rounds_bracket_zpow hes_lo hes_hi hsv_sub_x_max hbin_b' hb'
      have hbv_ge_p := rounds_abs_ge_of_rep hpow_p_rep (zpow_nonneg _) (by grind) hsv_sub_x_max hb' bv hbv
      have hbv_ge_m : (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) ≤ bv.abs := by
        have := zpow_mono (show ey + f.mantissaBitsWithoutImplicit ≤ ey + f.mantissaBits by unfold Format.mantissaBits; omega); grind
      have hqbv := representable_mul_zpow_of_ge ⟨b', hbv⟩ hey_lo (Or.inr (Or.inr hbv_ge_m))
      have hrep_ybv := rep_of_scaled_lt hey_lo hey_hi (scaled_sub ⟨ky, hqy⟩ hqbv) (by
        have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h4_le_2p) (zpow_nonneg ey)
        grind [Rat.abs])
      have htop2_rep : Representable f (((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ (ey + 1)) :=
        rep_of_scaled_lt hes_lo hes_hi ⟨((2 ^ f.mantissaBits - 1 : Nat) : Int), by rw [Rat.intCast_natCast]⟩ (by
          rw [Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (zpow_nonneg _))]
          exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by omega)) (zpow_pos _))
      have hsv_le_top2 := rounds_abs_le_of_rep htop2_rep (Rat.mul_nonneg Rat.natCast_nonneg (zpow_nonneg _))
        (by rw [h2ey1]; grind [Rat.abs]) hs_r sv hs
      have hbv_same := rounds_same_sign_zero (y := y) hsv_sub_x_max (by
        have := zpow_mono (show ey + 1 ≤ ey + f.mantissaBits by unfold Format.mantissaBits; have := f.hm; omega)
        grind [Rat.abs]) hb' bv hbv
      have hrep_svbv := rep_of_scaled_lt hey_lo hey_hi (scaled_sub hqsv_y hqbv) (by
        rw [zpow_mul_two_pow]; have := zpow_pos ey; grind [Rat.abs])
      exact ⟨bv, ey + 1, hbv, hsv_sub_x_max, hrep_svbv, hrep_ybv, hes_lo, hes_hi, hbin_b', herr_b',
        fun _ => ⟨Int.le_refl _, hqbv⟩, fun h => by omega⟩

/-- Shared bounded-gap exactness of `da = x - (sv - bv)` in Knuth's `TwoSum` (used by both
`twoSum_exact_bounded_gap` and `twoSum_exact_nearest`). -/
private theorem da_rep_of_bounded_gap {x y sv bv : Rat} {kx ex ey0 e_s eb' : Int}
    (hx_sc : x = (kx : Rat) * (2 : Rat) ^ ex) (hex_lo : f.minExponent ≤ ex)
    (hey0_lo : f.minExponent ≤ ey0) (hes_lo : f.minExponent ≤ e_s)
    (hy0_ge : (2 : Rat) ^ (ey0 + f.mantissaBitsWithoutImplicit) ≤ y.abs)
    (hqsv : ∃ ksv : Int, sv = (ksv : Rat) * (2 : Rat) ^ e_s)
    (heb'_lo : f.minExponent ≤ eb') (heb'_hi : eb' ≤ emax f - (f.mantissaBitsWithoutImplicit : Int))
    (herr_b' : (bv - (sv - x)).abs < (2 : Rat) ^ eb')
    (hes_cases :
      e_s = ey0 - 1 ∧ (y + x).abs < (2 : Rat) ^ (ey0 + f.mantissaBitsWithoutImplicit) ∧ x.abs < y.abs / 2 ∨
      e_s = ey0 ∧ (2 : Rat) ^ (ey0 + f.mantissaBitsWithoutImplicit) ≤ (y + x).abs ∧ (y + x).abs < (2 : Rat) ^ (ey0 + f.mantissaBits) ∨
      e_s = ey0 + 1 ∧ (2 : Rat) ^ (ey0 + f.mantissaBits) ≤ (y + x).abs ∧ (2 : Rat) ^ ey0 < x.abs)
    (hcase_up : e_s = ey0 + 1 → eb' ≤ ey0 + 1 ∧ (∃ kb : Int, bv = (kb : Rat) * (2 : Rat) ^ ey0))
    (hcase_le : e_s ≤ ey0 → eb' ≤ ey0 ∧
      (ey0 = f.minExponent → bv = sv - x) ∧
      (f.minExponent < ey0 → ∃ kb : Int, bv = (kb : Rat) * (2 : Rat) ^ (ey0 - 1)))
    (hgap_yx : y.abs < (2 : Rat) ^ (ex + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1)) :
    Representable f (x - (sv - bv)) := by
  have hda_eq : x - (sv - bv) = bv + x - sv := by grind
  rw [hda_eq]
  have hmax_da : (bv + x - sv).abs ≤ maxFinite f := by
    have := zpow_le_maxFinite heb'_lo (by omega); grind [Rat.abs]
  have hey0_gap : ey0 - ex ≤ f.mantissaBitsWithoutImplicit := by
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ey0 + f.mantissaBitsWithoutImplicit) <
      (2 : Rat) ^ (ex + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) by grind); omega
  by_cases hex_le : ex ≤ ey0 - 1
  · have hbv_ex : ∃ kbv_x : Int, bv = (kbv_x : Rat) * (2 : Rat) ^ ex := by
      rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, _⟩
      · exact mul_zpow_of_ge_exp (e1 := ex) ((hcase_le (by omega)).2.2 (by omega)) (by omega)
      · exact mul_zpow_of_ge_exp (e1 := ex) ((hcase_le (by omega)).2.2 (by omega)) (by omega)
      · exact mul_zpow_of_ge_exp (e1 := ex) (hcase_up rfl).2 (by omega)
    have hsv_ex : ∃ ksv_x : Int, sv = (ksv_x : Rat) * (2 : Rat) ^ ex := by
      rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, _⟩ <;> exact mul_zpow_of_ge_exp (e1 := ex) hqsv (by omega)
    have heb'_le_gap : eb' ≤ ex + f.mantissaBits := by
      rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, _⟩
      · have := (hcase_le (by omega)).1; unfold Format.mantissaBits; omega
      · have := (hcase_le (by omega)).1; unfold Format.mantissaBits; omega
      · have := (hcase_up rfl).1; unfold Format.mantissaBits; omega
    obtain ⟨k, hk⟩ := scaled_add_sub hbv_ex ⟨kx, hx_sc⟩ hsv_ex
    have hlt_p : (bv + x - sv).abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ ex := by
      rw [zpow_mul_two_pow]; have := zpow_mono heb'_le_gap; grind [Rat.abs]
    exact hk ▸ representable_of_scaled hex_lo (scaled_natAbs_lt (hk ▸ hlt_p)) (by rwa [← hk])
  · by_cases h0 : ey0 = f.minExponent
    · rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, _⟩
      · omega
      · rw [(hcase_le (by omega)).2.1 h0, show sv - x + x - sv = 0 by grind]; exact representable_zero f
      · obtain ⟨k, hk⟩ := scaled_add_sub (hcase_up rfl).2 (mul_zpow_of_ge_exp (e1 := ey0) ⟨kx, hx_sc⟩ (by omega))
          (mul_zpow_of_ge_exp (e1 := ey0) hqsv (by omega))
        have h4 := two_pow_p_ge_four f; have := zpow_mono (hcase_up rfl).1; have := zpow_succ_eq ey0
        have hlt2 : k.natAbs < 2 := scaled_natAbs_lt (B := 2) (hk ▸ show (bv + x - sv).abs < ((2 : Nat) : Rat) * (2 : Rat) ^ ey0 by grind [Rat.abs])
        exact hk ▸ representable_of_scaled hey0_lo (by omega) (by rwa [← hk])
    · have hbv_m1 : ∃ kbv_m : Int, bv = (kbv_m : Rat) * (2 : Rat) ^ (ey0 - 1) := by
        rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, _⟩
        · exact (hcase_le (by omega)).2.2 (by omega)
        · exact (hcase_le (by omega)).2.2 (by omega)
        · exact mul_zpow_of_ge_exp (e1 := ey0 - 1) (hcase_up rfl).2 (by omega)
      have hsv_m1 : ∃ ksv_m : Int, sv = (ksv_m : Rat) * (2 : Rat) ^ (ey0 - 1) := by
        rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, _⟩ <;> exact mul_zpow_of_ge_exp (e1 := ey0 - 1) hqsv (by omega)
      obtain ⟨k, hk⟩ := scaled_add_sub hbv_m1 (mul_zpow_of_ge_exp (e1 := ey0 - 1) ⟨kx, hx_sc⟩ (by omega)) hsv_m1
      have heb_le : eb' ≤ ey0 + 1 := by
        rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, _⟩
        · have := (hcase_le (by omega)).1; omega
        · have := (hcase_le (by omega)).1; omega
        · exact (hcase_up rfl).1
      have h4 := two_pow_p_ge_four f; have := zpow_mono heb_le
      have h2 : (2 : Rat) ^ (ey0 + 1) = ((4 : Nat) : Rat) * (2 : Rat) ^ (ey0 - 1) := by
        rw [show ((4 : Nat) : Rat) = (2 : Rat) ^ (2 : Int) by decide, ← zpow_add_two]; congr 1; omega
      have hlt4 : k.natAbs < 4 := scaled_natAbs_lt (B := 4) (hk ▸ show (bv + x - sv).abs < ((4 : Nat) : Rat) * (2 : Rat) ^ (ey0 - 1) by grind [Rat.abs])
      exact hk ▸ representable_of_scaled (by omega) (by omega) (by rwa [← hk])

private theorem twosum_minor_combine {x y sv bv dav ev : Rat}
    (herr_s : (sv - (x + y)).abs ≤ eps f * (x + y).abs)
    (herr_da : (dav - (x - (sv - bv))).abs ≤ eps f * eps f * (x.abs + y.abs))
    (herr_e : (ev - (dav + (y - bv))).abs ≤ eps f * (dav + (y - bv)).abs) :
    ev.abs ≤ 3 * eps f * (x.abs + y.abs) ∧
    ((sv + ev) - (x + y)).abs ≤ 3 * (eps f * eps f) * (x.abs + y.abs) := by
  have heps_pos := eps_pos f; have heps_half := eps_le_half f
  have h1 := Rat.mul_le_mul_of_nonneg_left (show (x + y).abs ≤ x.abs + y.abs by grind [Rat.abs]) (Rat.le_of_lt heps_pos)
  have hsum_le : (dav + (y - bv)).abs ≤ (1 + eps f) * eps f * (x.abs + y.abs) := by
    have : dav + (y - bv) = ((x + y) - sv) + (dav - (x - (sv - bv))) := by grind
    grind [Rat.abs]
  have herr_e_le : (ev - (dav + (y - bv))).abs ≤ (1 + eps f) * (eps f * eps f) * (x.abs + y.abs) := by
    have := Rat.mul_le_mul_of_nonneg_left hsum_le (Rat.le_of_lt heps_pos); grind
  have htot : ((sv + ev) - (x + y)).abs ≤ 3 * (eps f * eps f) * (x.abs + y.abs) := by
    have hcoef := Rat.mul_le_mul_of_nonneg_right (show 2 + eps f ≤ 3 by grind)
      (Rat.mul_nonneg (Rat.le_of_lt heps_pos) (Rat.le_of_lt heps_pos))
    have := Rat.mul_le_mul_of_nonneg_right hcoef (show 0 ≤ x.abs + y.abs by grind [Rat.abs])
    grind [Rat.abs]
  have hev_le : ev.abs ≤ 3 * eps f * (x.abs + y.abs) := by
    have h3 : 3 * (eps f * eps f) ≤ 2 * eps f := by
      have := Rat.mul_le_mul_of_nonneg_left heps_half (Rat.le_of_lt heps_pos); grind
    have := Rat.mul_le_mul_of_nonneg_right h3 (show 0 ≤ x.abs + y.abs by grind [Rat.abs])
    grind [Rat.abs]
  exact ⟨hev_le, htot⟩

private theorem twosum_minor_dadb_max {x y sv bv dav : Rat}
    (hx_lt_y : x.abs < y.abs) (hy_max : y.abs ≤ maxFinite f) (hxy_max : (x + y).abs ≤ maxFinite f)
    (herr_s : (sv - (x + y)).abs ≤ eps f * (x + y).abs)
    (herr_da : (dav - (x - (sv - bv))).abs ≤ eps f * eps f * (x.abs + y.abs)) :
    (dav + (y - bv)).abs ≤ maxFinite f := by
  have heps_pos := eps_pos f; have heps_half := eps_le_half f
  have := Rat.mul_le_mul_of_nonneg_right heps_half (show 0 ≤ (x + y).abs by grind [Rat.abs])
  have he2 : eps f * eps f ≤ 1 / 4 := by
    have := Rat.mul_le_mul_of_nonneg_left heps_half (Rat.le_of_lt heps_pos)
    have := Rat.mul_le_mul_of_nonneg_right heps_half (by grind : (0 : Rat) ≤ 1 / 2); grind
  have := Rat.mul_le_mul_of_nonneg_right he2 (show 0 ≤ x.abs + y.abs by grind [Rat.abs])
  grind [Rat.abs]

/-! ## Knuth's `TwoSum`: Unconditional Faithful Accuracy, Bounded-Gap Exactness, & Nearest Exactness -/

/-- **Unconditional faithful-rounding Knuth `TwoSum` theorem (`NondetFloat`, all 6 modes):**
For ALL finite `a, b` with `|a|, |b| ≤ maxFinite f - maxUlp f` and `|a + b| ≤ maxFinite f`,
across **all 6 rounding modes**:
- `|s - (a + b)| ≤ eps f * |a + b|`
- `|e| ≤ 3 * eps f * (|a| + |b|)`
- `|(s + e) - (a + b)| ≤ 3 * (eps f)^2 * (|a| + |b|)` (~103+ bits in `binary64`, zero underflow floor!). -/
theorem twoSum_approx_nondet {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (ha_safe : x.abs ≤ maxFinite f - maxUlp f)
    (hb_safe : y.abs ≤ maxFinite f - maxUlp f)
    (hsum_safe : (x + y).abs ≤ maxFinite f) :
    twoSumNondet a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        (sv - (x + y)).abs ≤ eps f * (x + y).abs ∧
        ev.abs ≤ 3 * eps f * (x.abs + y.abs) ∧
        ((sv + ev) - (x + y)).abs ≤ 3 * (eps f * eps f) * (x.abs + y.abs) := by
  have _ := ha_safe
  have heps_pos := eps_pos f; have heps_half := eps_le_half f
  have := toVal ha; have := toVal hb
  dsimp only [twoSumNondet, wpBind, wpPure]; wp_step
  by_cases hge : y.abs ≤ x.abs
  · obtain ⟨sv, _, _, hsv, _, _, _, _, hrep_z, herr_s, _⟩ := add_major_spec ha hb hge hsum_safe hr_
    refine nondet_sub_exact hsv ha rfl hrep_z fun b' hb' =>
      nondet_sub_exact hsv hb' (by grind) ⟨a, ha⟩ fun a' ha' =>
      nondet_sub_exact ha ha' (by grind) (representable_zero f) fun da hda => ?_
    have := bits_val_neg_fin (toVal hb')
    dsimp only [NondetFloat.sub]; wp_step
    have hmax_rem : (y + -(sv - x)).abs ≤ maxFinite f := by
      have := Rat.mul_le_mul_of_nonneg_right (show eps f ≤ 1 by grind) (show 0 ≤ (x + y).abs by grind [Rat.abs])
      grind [Rat.abs]
    obtain ⟨dbv, hdbv, herr_db⟩ := rounds_add_err_eps ⟨b, hb⟩ (representable_neg ⟨b', hb'⟩) hmax_rem hr_
    refine NondetFloat.add_exact hda hdbv (by grind) ⟨r_, hdbv⟩ fun e he => ?_
    have hquad1 : ((sv + dbv) - (x + y)).abs ≤ eps f * eps f * (x + y).abs := by
      have h1 := Rat.mul_le_mul_of_nonneg_left herr_s (Rat.le_of_lt heps_pos)
      rw [show y + -(sv - x) = (x + y) - sv by grind] at herr_db
      have : ((x + y) - sv).abs = (sv - (x + y)).abs := by grind [Rat.abs]
      rw [this] at herr_db; rw [show (sv + dbv) - (x + y) = dbv - ((x + y) - sv) by grind, Rat.mul_assoc]
      exact Rat.le_trans herr_db h1
    have h1 : 0 ≤ eps f * eps f := Rat.mul_nonneg (Rat.le_of_lt heps_pos) (Rat.le_of_lt heps_pos)
    have := Rat.mul_le_mul_of_nonneg_left (show (x + y).abs ≤ x.abs + y.abs by grind [Rat.abs]) h1
    have := Rat.mul_nonneg h1 (show 0 ≤ x.abs + y.abs by grind [Rat.abs])
    have := Rat.mul_le_mul_of_nonneg_left (show (x + y).abs ≤ x.abs + y.abs by grind [Rat.abs]) (Rat.le_of_lt heps_pos)
    have h3 : 3 * (eps f * eps f) ≤ 2 * eps f := by
      have := Rat.mul_le_mul_of_nonneg_left heps_half (Rat.le_of_lt heps_pos); grind
    have := Rat.mul_le_mul_of_nonneg_right h3 (show 0 ≤ x.abs + y.abs by grind [Rat.abs])
    exact ⟨sv, dbv, hsv, he, herr_s, by grind [Rat.abs], by grind⟩
  · have hlt : x.abs < y.abs := by grind
    have hs_symm : NondetFloat.Rounds f (y + x) (if b.sign = a.sign then some b.sign else none) r_ := by
      have hzs : (if a.sign = b.sign then some a.sign else none) = (if b.sign = a.sign then some b.sign else none) := by
        cases a.sign <;> cases b.sign <;> rfl
      simpa [Rat.add_comm x y, hzs] using hr_
    obtain ⟨sv, ky, ey, hsv, hqy, hey_lo, hey_hi, hky_lt, _, herr_s_symm, hcases⟩ :=
      add_major_spec hb ha (Rat.le_of_lt hlt) (by simpa [Rat.add_comm x y] using hsum_safe) hs_symm
    have herr_s : (sv - (x + y)).abs ≤ eps f * (x + y).abs := by simpa [Rat.add_comm y x] using herr_s_symm
    rcases hcases with hsv_eq | ⟨e_s, _, hy_ge, hes_lo, hes_hi, _, hqsv, herr_es_symm, hes_cases⟩
    · have : sv = x + y := by grind
      subst this
      refine twoSumNondet_exact_tail ha hb hsv fun e he => ?_
      have hnn1 := Rat.mul_nonneg (show 0 ≤ 3 * eps f by grind) (show 0 ≤ x.abs + y.abs by grind [Rat.abs])
      have hnn2 := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 3 by decide) (Rat.mul_nonneg (Rat.le_of_lt heps_pos) (Rat.le_of_lt heps_pos)))
        (show 0 ≤ x.abs + y.abs by grind [Rat.abs])
      exact ⟨x + y, 0, hsv, he, herr_s, by simpa [Rat.abs] using hnn1, by rw [show x + y + 0 - (x + y) = 0 by grind]; simpa [Rat.abs] using hnn2⟩
    · refine nondet_sub_intro hsv ha fun b' hb' => ?_
      have herr_es : (sv - (x + y)).abs < (2 : Rat) ^ e_s := by simpa [Rat.add_comm y x] using herr_es_symm
      obtain ⟨bv, eb', hbv, _, hrep_svbv, hrep_ybv, _, _, _, herr_b', hcase_up, hcase_le⟩ :=
        twosum_minor_step ha hb hsv hlt hb_safe hsum_safe hqy hey_lo hey_hi hky_lt hy_ge
          hes_lo hes_hi hqsv herr_es hes_cases hr_ hb'
      refine nondet_sub_exact hsv hbv rfl hrep_svbv fun a' ha' =>
        nondet_sub_intro ha ha' fun da hda => ?_
      have h2eb'_le : (2 : Rat) ^ eb' ≤ eps f * (x.abs + y.abs) := by
        have hxy_le : y.abs ≤ x.abs + y.abs := by grind [Rat.abs]
        rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, hge_p, _⟩
        · have := zpow_mono (hcase_le (by omega)).1
          have h2 : (2 : Rat) ^ ey = eps f * (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) := by rw [eps, ← zpow_add_two]; congr 1; omega
          have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hy_ge hxy_le) (Rat.le_of_lt heps_pos); grind
        · subst e_s
          have := zpow_mono (hcase_le (by omega)).1
          have h2 : (2 : Rat) ^ ey = eps f * (2 : Rat) ^ (ey + f.mantissaBitsWithoutImplicit) := by rw [eps, ← zpow_add_two]; congr 1; omega
          have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hy_ge hxy_le) (Rat.le_of_lt heps_pos); grind
        · have := zpow_mono (hcase_up rfl).1
          have h2 : (2 : Rat) ^ (ey + 1) = eps f * (2 : Rat) ^ (ey + f.mantissaBits) := by rw [eps, ← zpow_add_two, Format.mantissaBits]; congr 1; omega
          have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hge_p (show (y + x).abs ≤ x.abs + y.abs by grind [Rat.abs])) (Rat.le_of_lt heps_pos); grind
      have hda_arg_le : (x - (sv - bv)).abs ≤ eps f * (x.abs + y.abs) := by
        have : x - (sv - bv) = bv - (sv - x) := by grind
        rw [this]; grind
      have hda_max : (x - (sv - bv)).abs ≤ maxFinite f := by
        have := Rat.mul_le_mul_of_nonneg_right heps_half (show 0 ≤ x.abs + y.abs by grind [Rat.abs])
        have := NondetFloat.Representable.abs_le_maxFinite ⟨b, hb⟩; grind [Rat.abs]
      obtain ⟨dav, hdav, herr_da⟩ := rounds_add_err_eps ⟨a, ha⟩ (representable_neg ⟨a', ha'⟩)
        (by simpa [Rat.sub_eq_add_neg] using hda_max) (by simpa [Rat.sub_eq_add_neg] using hda)
      rw [← Rat.sub_eq_add_neg] at herr_da
      have herr_da_le : (dav - (x - (sv - bv))).abs ≤ eps f * eps f * (x.abs + y.abs) := by
        have := Rat.mul_le_mul_of_nonneg_left hda_arg_le (Rat.le_of_lt heps_pos); rw [Rat.mul_assoc]; exact Rat.le_trans herr_da this
      refine nondet_sub_exact hb hbv rfl hrep_ybv fun db hdb => ?_
      have := toVal hdav; have := toVal hdb; wp_step
      have hsum_dadb_max := twosum_minor_dadb_max hlt (NondetFloat.Representable.abs_le_maxFinite ⟨b, hb⟩) hsum_safe herr_s herr_da_le
      obtain ⟨ev, hev, herr_e⟩ := rounds_add_err_eps ⟨da, hdav⟩ ⟨db, hdb⟩ hsum_dadb_max hr_
      have ⟨hev_le, htot⟩ := twosum_minor_combine herr_s herr_da_le herr_e
      exact ⟨sv, ev, hsv, hev, herr_s, hev_le, htot⟩

/-- **Bounded-exponent-gap exactness of Knuth's `TwoSum` (`NondetFloat`, all 6 rounding modes):**
Whenever `|a|, |b| ≤ maxFinite f - maxUlp f`, `|a + b| ≤ maxFinite f`, and `|e_a - e_b| ≤ m`,
Knuth's `TwoSum` is **100% exact (`s + e = a + b`)** across all 6 rounding modes! -/
theorem twoSum_exact_bounded_gap {a b : Bits f} {x y : Rat} {kx ex ky ey : Int}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (ha_safe : x.abs ≤ maxFinite f - maxUlp f)
    (hb_safe : y.abs ≤ maxFinite f - maxUlp f)
    (hsum_safe : (x + y).abs ≤ maxFinite f)
    (hx_sc : x = (kx : Rat) * (2 : Rat) ^ ex) (hex_lo : f.minExponent ≤ ex) (hkx_lt : kx.natAbs < 2 ^ f.mantissaBits)
    (hy_sc : y = (ky : Rat) * (2 : Rat) ^ ey) (hey_lo : f.minExponent ≤ ey) (hky_lt : ky.natAbs < 2 ^ f.mantissaBits)
    (hgap_xy : x.abs < (2 : Rat) ^ (ey + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1))
    (hgap_yx : y.abs < (2 : Rat) ^ (ex + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1)) :
    twoSumNondet a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧ sv + ev = x + y := by
  have _ := ha_safe
  have := toVal ha; have := toVal hb
  dsimp only [twoSumNondet, wpBind, wpPure]; wp_step
  by_cases hge : y.abs ≤ x.abs
  · obtain ⟨sv, kx0, ex0, hsv, hqx0, hex0_lo, _, _, hrep_z, _, hcases⟩ := add_major_spec ha hb hge hsum_safe hr_
    refine nondet_sub_exact hsv ha rfl hrep_z fun b' hb' =>
      nondet_sub_exact hsv hb' (by grind) ⟨a, ha⟩ fun a' ha' =>
      nondet_sub_exact ha ha' (by grind) (representable_zero f) fun da hda => ?_
    have hrep_rem : Representable f (y - (sv - x)) := by
      rw [show y - (sv - x) = (x + y) - sv by grind]
      rcases hcases with rfl | ⟨_, _, hx0_ge, hes_lo, hes_hi, _, hqsv, herr, hes_cases⟩
      · rw [show x + y - (x + y) = 0 by grind]; exact representable_zero f
      · have := zpow_mono (show ey + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1 ≤ ey + 2 * (f.mantissaBits : Int) by unfold Format.mantissaBits; omega)
        exact rem_rep_of_bounded_gap hqx0 hex0_lo hx0_ge hy_sc hey_lo hky_lt hes_lo hes_hi hqsv herr hes_cases (by grind)
    exact nondet_sub_exact hb hb' rfl hrep_rem fun db hdb =>
      NondetFloat.add_exact hda hdb (by grind) hrep_rem fun e he => ⟨sv, y - (sv - x), hsv, he, by grind⟩
  · have hlt : x.abs < y.abs := by grind
    have hs_symm : NondetFloat.Rounds f (y + x) (if b.sign = a.sign then some b.sign else none) r_ := by
      have hzs : (if a.sign = b.sign then some a.sign else none) = (if b.sign = a.sign then some b.sign else none) := by
        cases a.sign <;> cases b.sign <;> rfl
      simpa [Rat.add_comm x y, hzs] using hr_
    obtain ⟨sv, ky0, ey0, hsv, hqy0, hey0_lo, hey0_hi, hky0_lt, _, _, hcases⟩ :=
      add_major_spec hb ha (Rat.le_of_lt hlt) (by simpa [Rat.add_comm x y] using hsum_safe) hs_symm
    rcases hcases with hsv_eq | ⟨e_s, _, hy0_ge, hes_lo, hes_hi, _, hqsv, herr_es_symm, hes_cases⟩
    · have : sv = x + y := by grind
      subst this; exact twoSumNondet_exact_tail ha hb hsv fun e he => ⟨x + y, 0, hsv, he, by grind⟩
    · refine nondet_sub_intro hsv ha fun b' hb' => ?_
      have herr_es : (sv - (x + y)).abs < (2 : Rat) ^ e_s := by simpa [Rat.add_comm y x] using herr_es_symm
      obtain ⟨bv, eb', hbv, _, hrep_svbv, hrep_ybv, heb'_lo, heb'_hi, _, herr_b', hcase_up, hcase_le⟩ :=
        twosum_minor_step ha hb hsv hlt hb_safe hsum_safe hqy0 hey0_lo hey0_hi hky0_lt hy0_ge
          hes_lo hes_hi hqsv herr_es hes_cases hr_ hb'
      have hrep_da := da_rep_of_bounded_gap hx_sc hex_lo hey0_lo hes_lo hy0_ge hqsv heb'_lo heb'_hi
        herr_b' hes_cases hcase_up hcase_le hgap_yx
      refine nondet_sub_exact hsv hbv rfl hrep_svbv fun a' ha' =>
        nondet_sub_exact ha ha' rfl hrep_da fun da hda =>
        nondet_sub_exact hb hbv rfl hrep_ybv fun db hdb => ?_
      have hrep_e : Representable f ((x - (sv - bv)) + (y - bv)) := by
        rw [show (x - (sv - bv)) + (y - bv) = (y + x) - sv by grind]
        have := zpow_mono (show ex + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1 ≤ ex + 2 * (f.mantissaBits : Int) by unfold Format.mantissaBits; omega)
        exact rem_rep_of_bounded_gap hqy0 hey0_lo hy0_ge hx_sc hex_lo hkx_lt hes_lo hes_hi hqsv herr_es_symm hes_cases (by grind)
      exact NondetFloat.add_exact hda hdb rfl hrep_e fun e he => ⟨sv, (x - (sv - bv)) + (y - bv), hsv, he, by grind⟩

/-- **Unconditional exactness of Knuth's `TwoSum` under `NearestRounds` (Knuth 1969, RNE & RNA):**
For ALL finite `a, b` with `|a|, |b| ≤ maxFinite f - maxUlp f` and `|a + b| ≤ maxFinite f`,
`twoSumNearest a b` is **100% exact (`s + e = a + b`)** with `|s - (a + b)| ≤ u f * |a + b|`! -/
theorem twoSum_exact_nearest {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (ha_safe : x.abs ≤ maxFinite f - maxUlp f)
    (hb_safe : y.abs ≤ maxFinite f - maxUlp f)
    (hsum_safe : (x + y).abs ≤ maxFinite f) :
    twoSumNearest a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        sv + ev = x + y ∧ (sv - (x + y)).abs ≤ u f * (x + y).abs := by
  have _ := ha_safe
  dsimp only [twoSumNearest, wpBind, wpPure]
  wp_step using Nearest.add_intro ha hb; intro s hs
  obtain ⟨sv0, hsv0, herr_u⟩ := nearest_add_err_u ⟨a, ha⟩ ⟨b, hb⟩ hsum_safe hs
  by_cases hge : y.abs ≤ x.abs
  · obtain ⟨sv, _, _, hsv, _, _, _, _, hrep_z, _, _⟩ := add_major_spec ha hb hge hsum_safe hs.1
    have : sv0 = sv := by rw [hsv] at hsv0; exact (Option.some.inj hsv0).symm
    subst sv0
    have hrep_rem : Representable f (y - (sv - x)) := by
      rw [show y - (sv - x) = (x + y) - sv by grind]; exact rem_rep_nearest_major ha hb hge hsum_safe hs hsv
    exact Nearest.sub_exact hsv ha rfl hrep_z fun _ hb' =>
      Nearest.sub_exact hsv hb' (by grind) ⟨a, ha⟩ fun _ ha' =>
      Nearest.sub_exact ha ha' (by grind) (representable_zero f) fun _ hda =>
      Nearest.sub_exact hb hb' rfl hrep_rem fun _ hdb =>
      Nearest.add_exact hda hdb (by grind) hrep_rem fun e he => ⟨sv, y - (sv - x), hsv, he, by grind, herr_u⟩
  · have hlt : x.abs < y.abs := by grind
    have hs_symm : NearestRounds f (y + x) (if b.sign = a.sign then some b.sign else none) s := by
      have hzs : (if a.sign = b.sign then some a.sign else none) = (if b.sign = a.sign then some b.sign else none) := by
        cases a.sign <;> cases b.sign <;> rfl
      exact ⟨by simpa [Rat.add_comm x y, hzs] using hs.1, fun rv hrv y' hy' => by simpa [Rat.add_comm x y] using hs.2 rv hrv y' hy'⟩
    obtain ⟨sv, ky0, ey0, hsv, hqy0, hey0_lo, hey0_hi, hky0_lt, _, _, hcases⟩ :=
      add_major_spec hb ha (Rat.le_of_lt hlt) (by simpa [Rat.add_comm x y] using hsum_safe) hs_symm.1
    have : sv0 = sv := by rw [hsv] at hsv0; exact (Option.some.inj hsv0).symm
    subst sv0
    have hrep_rem : Representable f ((x + y) - sv) := by
      rw [Rat.add_comm x y]
      exact rem_rep_nearest_major hb ha (Rat.le_of_lt hlt) (by simpa [Rat.add_comm x y] using hsum_safe) hs_symm hsv
    rcases hcases with hsv_eq | ⟨e_s, _, hy0_ge, hes_lo, hes_hi, _, hqsv, herr_es_symm, hes_cases⟩
    · have : sv = x + y := by grind
      subst this; exact twoSumNearest_exact_tail ha hb hsv fun e he => ⟨x + y, 0, hsv, he, by grind, herr_u⟩
    · refine Nearest.sub_intro hsv ha fun b' hb' => ?_
      have herr_es : (sv - (x + y)).abs < (2 : Rat) ^ e_s := by simpa [Rat.add_comm y x] using herr_es_symm
      obtain ⟨bv, eb', hbv, hsubx_max, hrep_svbv, hrep_ybv, heb'_lo, heb'_hi, hbin_b', herr_b', hcase_up, hcase_le⟩ :=
        twosum_minor_step ha hb hsv hlt hb_safe hsum_safe hqy0 hey0_lo hey0_hi hky0_lt hy0_ge
          hes_lo hes_hi hqsv herr_es hes_cases hs.1 hb'.1
      obtain ⟨kx, ex, hqx, hex_lo, _, hkx_lt, _, _⟩ := bits_toRat?_tight ha
      have hrep_da : Representable f (x - (sv - bv)) := by
        by_cases hgap_yx : y.abs < (2 : Rat) ^ (ex + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1)
        · exact da_rep_of_bounded_gap hqx hex_lo hey0_lo hes_lo hy0_ge hqsv heb'_lo heb'_hi
            herr_b' hes_cases hcase_up hcase_le hgap_yx
        · obtain ⟨bv'', hbv'', _, _, herr_b'_half⟩ := Nearest.rounds_err_le_half_zpow heb'_lo heb'_hi hsubx_max hbin_b' hb'
          rw [hbv] at hbv''; cases hbv''
          have hy0_lt := scaled_abs_lt_p hqy0 hky0_lt
          have hex_lt_ey : ex + f.mantissaBits ≤ ey0 := by
            have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ex + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) <
              (2 : Rat) ^ (ey0 + f.mantissaBits) by grind)
            unfold Format.mantissaBits at this ⊢; omega
          have hx_lt := scaled_abs_lt_p hqx hkx_lt
          have hx_lt_ey : x.abs < (2 : Rat) ^ ey0 := by have := zpow_mono hex_lt_ey; grind
          have hes_le_ey : e_s ≤ ey0 := by
            rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨_, _, hgt⟩
            · omega
            · omega
            · exfalso; grind
          have heb'_le_ey := (hcase_le hes_le_ey).1
          have hey0_gt_min : f.minExponent < ey0 := by unfold Format.mantissaBits at hex_lt_ey; have := f.hm; omega
          by_cases hx_tiny : x.abs < (2 : Rat) ^ (ey0 - 2)
          · have hnear_y : (sv - (x + y)).abs ≤ x.abs := by
              simpa [show y - (x + y) = -x by grind, Rat.abs_neg] using hs.2 sv hsv y ⟨b, hb⟩
            have h2m1 := two_mul_zpow_sub_one (ey0 - 1); rw [show ey0 - 1 - 1 = ey0 - 2 by omega] at h2m1
            have hdiff_lt : (sv - y).abs < (2 : Rat) ^ (ey0 - 1) := by grind [Rat.abs]
            have hsc_sy := scaled_sub (mul_zpow_of_ge_exp (e1 := ey0 - 1) hqsv (by rcases hes_cases with ⟨rfl, _, _⟩ | ⟨hes2, _, _⟩ | ⟨rfl, _, _⟩ <;> omega))
              (mul_zpow_of_ge_exp (e1 := ey0 - 1) ⟨ky0, hqy0⟩ (by omega))
            have hsv_eq_y : sv = y := eq_of_scaled_lt_one hsc_sy hdiff_lt
            have hnear_b'y : (bv - (sv - x)).abs ≤ x.abs := by
              have := hb'.2 bv hbv y ⟨b, hb⟩; rw [hsv_eq_y] at this ⊢; simpa [show y - (y - x) = x by grind] using this
            have hbv_lt : (bv - y).abs < (2 : Rat) ^ (ey0 - 1) := by rw [hsv_eq_y] at hnear_b'y; grind [Rat.abs]
            have hbv_eq_y : bv = y := eq_of_scaled_lt_one
              (scaled_sub ((hcase_le hes_le_ey).2.2 hey0_gt_min) (mul_zpow_of_ge_exp (e1 := ey0 - 1) ⟨ky0, hqy0⟩ (by omega))) hbv_lt
            rw [hsv_eq_y, hbv_eq_y, show x - (y - y) = x by grind]; exact ⟨a, ha⟩
          · have hgap_tight : ey0 - 1 - ex ≤ f.mantissaBits := by
              have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ey0 - 2) < (2 : Rat) ^ (ex + f.mantissaBits) by grind); omega
            have hex_le_eym1 : ex ≤ ey0 - 1 := by unfold Format.mantissaBits at hex_lt_ey; have := f.hm; omega
            have hsc := scaled_add_sub (mul_zpow_of_ge_exp (e1 := ex) ((hcase_le hes_le_ey).2.2 hey0_gt_min) hex_le_eym1)
              ⟨kx, hqx⟩ (mul_zpow_of_ge_exp (e1 := ex) hqsv (by rcases hes_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega))
            have hmax_da : (bv + x - sv).abs ≤ maxFinite f := by
              have := zpow_le_maxFinite heb'_lo (by omega); grind [Rat.abs]
            have hle_p : (bv + x - sv).abs ≤ ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ ex := by
              rw [zpow_mul_two_pow]; have := zpow_mono (show eb' - 1 ≤ ey0 - 1 by omega)
              have := zpow_mono (show ey0 - 1 ≤ ex + f.mantissaBits by omega); grind [Rat.abs]
            rw [show x - (sv - bv) = bv + x - sv by grind]
            exact rep_of_scaled_le hex_lo hsc hle_p hmax_da
      exact Nearest.sub_exact hsv hbv rfl hrep_svbv fun _ ha' =>
        Nearest.sub_exact ha ha' rfl hrep_da fun _ hda =>
        Nearest.sub_exact hb hbv rfl hrep_ybv fun _ hdb =>
        Nearest.add_exact hda hdb rfl (by rwa [show (x - (sv - bv)) + (y - bv) = (x + y) - sv by grind])
          fun e he => ⟨sv, (x - (sv - bv)) + (y - bv), hsv, he, by grind, herr_u⟩

end Main

/-! ## Concrete `binary32` & `binary64` Instantiations -/

theorem twoSum_approx_binary64 {a b : F64} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (ha_safe : x.abs ≤ maxFinite Format.binary64 - maxUlp Format.binary64)
    (hb_safe : y.abs ≤ maxFinite Format.binary64 - maxUlp Format.binary64)
    (hsum_safe : (x + y).abs ≤ maxFinite Format.binary64) :
    twoSumNondet a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        (sv - (x + y)).abs ≤ eps Format.binary64 * (x + y).abs ∧
        ev.abs ≤ 3 * eps Format.binary64 * (x.abs + y.abs) ∧
        ((sv + ev) - (x + y)).abs ≤ 3 * (eps Format.binary64 * eps Format.binary64) * (x.abs + y.abs) :=
  twoSum_approx_nondet ha hb ha_safe hb_safe hsum_safe

theorem twoSum_exact_nearest_binary64 {a b : F64} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (ha_safe : x.abs ≤ maxFinite Format.binary64 - maxUlp Format.binary64)
    (hb_safe : y.abs ≤ maxFinite Format.binary64 - maxUlp Format.binary64)
    (hsum_safe : (x + y).abs ≤ maxFinite Format.binary64) :
    twoSumNearest a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        sv + ev = x + y ∧ (sv - (x + y)).abs ≤ u Format.binary64 * (x + y).abs :=
  twoSum_exact_nearest ha hb ha_safe hb_safe hsum_safe

theorem twoSum_exact_nearest_binary32 {a b : F32} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (ha_safe : x.abs ≤ maxFinite Format.binary32 - maxUlp Format.binary32)
    (hb_safe : y.abs ≤ maxFinite Format.binary32 - maxUlp Format.binary32)
    (hsum_safe : (x + y).abs ≤ maxFinite Format.binary32) :
    twoSumNearest a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        sv + ev = x + y ∧ (sv - (x + y)).abs ≤ u Format.binary32 * (x + y).abs :=
  twoSum_exact_nearest ha hb ha_safe hb_safe hsum_safe

end Eft
