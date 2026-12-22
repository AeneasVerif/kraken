/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.Examples.Eft.Basic
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# Eft.TwoProd: `TwoProdFMA`, `TwoDivFMA`, `TwoSqrtFMA`, Veltkamp Splitting, & Dekker's `TwoProd`

Machine-checked proofs of multiplicative, division, and square-root Error-Free Transformations
across `NondetFloat` (all 6 rounding modes), `NondetNormalFloat` (flush-oblivious), and
`NearestRounds` / `NearestSqrtRounds` (RNE & RNA).
-/

namespace Eft

open Float.Model UnpackedFloat
open NondetFloatCore hiding Format

/-! ## Program Definitions -/

def twoProdFMANondet {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (NondetFloat.mul a b) fun p =>
  wpBind (NondetFloat.fma a b p.neg) fun e =>
  wpPure (p, e)

def twoProdFMANormal {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (NondetNormalFloat.mul a b) fun p =>
  wpBind (NondetNormalFloat.fma a b p.neg) fun e =>
  wpPure (p, e)

def twoProdFMANearest {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (Nearest.mul a b) fun p =>
  wpBind (Nearest.fma a b p.neg) fun e =>
  wpPure (p, e)

def twoDivFMANondet {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (NondetFloat.div a b) fun q =>
  wpBind (NondetFloat.fma q.neg b a) fun r =>
  wpPure (q, r)

def twoDivFMANormal {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (NondetNormalFloat.div a b) fun q =>
  wpBind (NondetNormalFloat.fma q.neg b a) fun r =>
  wpPure (q, r)

def twoSqrtFMANondet {f : Format} (a : Bits f) : WP (Bits f × Bits f) :=
  wpBind (NondetFloat.sqrt a) fun s =>
  wpBind (NondetFloat.fma s.neg s a) fun r =>
  wpPure (s, r)

def twoSqrtFMANearest {f : Format} (a : Bits f) : WP (Bits f × Bits f) :=
  wpBind (Nearest.sqrt a) fun s =>
  wpBind (Nearest.fma s.neg s a) fun r =>
  wpPure (s, r)

def veltkampShift (f : Format) : Nat := (f.mantissaBits + 1) / 2
def veltkampConst (f : Format) : Rat := ((2 ^ veltkampShift f + 1 : Nat) : Rat)

def veltkampSplitNearest {f : Format} (cBit a : Bits f) : WP (Bits f × Bits f) :=
  wpBind (Nearest.mul cBit a) fun c =>
  wpBind (Nearest.sub c a) fun t =>
  wpBind (Nearest.sub c t) fun a_hi =>
  wpBind (Nearest.sub a a_hi) fun a_lo =>
  wpPure (a_hi, a_lo)

def dekkerTwoProdNearest {f : Format} (cBit a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (Nearest.mul a b) fun p =>
  wpBind (veltkampSplitNearest cBit a) fun (a_hi, a_lo) =>
  wpBind (veltkampSplitNearest cBit b) fun (b_hi, b_lo) =>
  wpBind (Nearest.mul a_hi b_hi) fun t1 =>
  wpBind (Nearest.sub t1 p) fun t2 =>
  wpBind (Nearest.mul a_hi b_lo) fun t3 =>
  wpBind (Nearest.add t2 t3) fun t4 =>
  wpBind (Nearest.mul a_lo b_hi) fun t5 =>
  wpBind (Nearest.add t4 t5) fun t6 =>
  wpBind (Nearest.mul a_lo b_lo) fun t7 =>
  wpBind (Nearest.add t6 t7) fun e =>
  wpPure (p, e)

/-! ## Private Grid & Rounding Helpers -/

section Helpers
variable {f : Format}

private theorem toVal {a : Bits f} {x : Rat} (h : a.toRat? = some x) : a.val = .fin a.sign x :=
  NondetFloat.Bits.toRat?_eq_some_iff.mp h

private theorem toNVal {a : Bits f} {x : Rat} (h : a.toNormalRat? = some x) :
    a.normVal? = some (.fin a.sign x) :=
  NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp h

private theorem zpow_mul_two_pow' (n : Nat) (e : Int) :
    ((2 ^ n : Nat) : Rat) * (2 : Rat) ^ e = (2 : Rat) ^ (e + n) := by
  rw [nat_two_pow_eq_zpow, ← zpow_add_two]; congr 1; omega

private theorem rat_abs_scaled' (k e : Int) :
    ((k : Rat) * (2 : Rat) ^ e).abs = (k.natAbs : Rat) * (2 : Rat) ^ e := by
  rw [rat_abs_mul, rat_abs_intCast, Rat.abs_of_nonneg (zpow_nonneg e)]

private theorem scaled_natAbs_lt' {k e : Int} {B : Nat}
    (h : ((k : Rat) * (2 : Rat) ^ e).abs < (B : Rat) * (2 : Rat) ^ e) : k.natAbs < B := by
  rw [rat_abs_scaled'] at h
  exact Classical.byContradiction fun hge => by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : B ≤ k.natAbs)) (zpow_nonneg e)
    grind

private theorem scaled_natAbs_le' {k e : Int} {B : Nat}
    (h : ((k : Rat) * (2 : Rat) ^ e).abs ≤ (B : Rat) * (2 : Rat) ^ e) : k.natAbs ≤ B := by
  rw [rat_abs_scaled'] at h
  exact Classical.byContradiction fun hgt => by
    have := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by omega : B < k.natAbs)) (zpow_pos e)
    grind

private theorem mul_zpow_of_ge_exp' {q : Rat} {e1 e2 : Int}
    (hq : ∃ k : Int, q = (k : Rat) * (2 : Rat) ^ e2) (hle : e1 ≤ e2) :
    ∃ k : Int, q = (k : Rat) * (2 : Rat) ^ e1 := by
  obtain ⟨k, rfl⟩ := hq
  refine ⟨k * (2 ^ (e2 - e1).toNat : Nat), ?_⟩
  rw [Rat.intCast_mul, Rat.intCast_natCast, nat_two_pow_eq_zpow, Rat.mul_assoc, ← zpow_add_two]
  congr 2; omega

private theorem scaled_abs_lt_p' {q : Rat} {k e : Int}
    (hq : q = (k : Rat) * (2 : Rat) ^ e) (hk : k.natAbs < 2 ^ f.mantissaBits) :
    q.abs < (2 : Rat) ^ (e + f.mantissaBits) := by
  rw [hq, rat_abs_scaled', ← zpow_mul_two_pow']
  exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hk) (zpow_pos e)

private theorem scaled_abs_ge_m' {q : Rat} {k e : Int}
    (hq : q = (k : Rat) * (2 : Rat) ^ e) (hk : 2 ^ f.mantissaBitsWithoutImplicit ≤ k.natAbs) :
    (2 : Rat) ^ (e + f.mantissaBitsWithoutImplicit) ≤ q.abs := by
  rw [hq, rat_abs_scaled', ← zpow_mul_two_pow']
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) (zpow_nonneg e)

private theorem zpow_le_maxFinite' {e : Int}
    (he_lo : f.minExponent ≤ e) (he_hi : e ≤ emax f) : (2 : Rat) ^ e ≤ maxFinite f := by
  have h1 := NondetFloat.Representable.abs_le_maxFinite (representable_zpow he_lo he_hi)
  rwa [Rat.abs_of_nonneg (zpow_nonneg e)] at h1

private theorem representable_maxFinite' (f : Format) : Representable f (maxFinite f) := by
  have h1 : maxFinite f = (((2 ^ f.mantissaBits - 1 : Nat) : Int) : Rat) *
      (2 : Rat) ^ (emax f - (f.mantissaBitsWithoutImplicit : Int)) := by rw [maxFinite, Rat.intCast_natCast]
  have := Nat.one_le_two_pow (n := f.mantissaBits)
  exact h1 ▸ representable_of_scaled (minExponent_le_maxUlpExp f) (by simp; omega)
    (by rw [← h1, Rat.abs_of_nonneg (Rat.le_of_lt (maxFinite_pos f))]; exact Rat.le_refl)

private theorem rounds_abs_ge_of_rep' {q b : Rat} {zs : Option Bool} {r : Bits f}
    (hb : Representable f b) (hb0 : 0 ≤ b) (hle : b ≤ q.abs)
    (hmax : q.abs ≤ maxFinite f) (hr : NondetFloat.Rounds f q zs r) :
    ∀ rv, r.toRat? = some rv → b ≤ rv.abs := fun rv hrv => by
  rcases Rat.le_total (a := 0) (b := q) with hq0 | hq0
  · obtain ⟨rv', hrv', h1, _⟩ := NondetFloat.Rounds.mem_Icc hb (representable_maxFinite' f)
      (by grind [Rat.abs]) (by grind [Rat.abs]) hr
    rw [hrv] at hrv'; cases hrv'; grind [Rat.abs]
  · obtain ⟨rv', hrv', _, h2⟩ := NondetFloat.Rounds.mem_Icc
      (representable_neg (representable_maxFinite' f)) (representable_neg hb)
      (by grind [Rat.abs]) (by grind [Rat.abs]) hr
    rw [hrv] at hrv'; cases hrv'; grind [Rat.abs]

private theorem nondet_fma_normal_exact {a b c : Bits f} {x y z q : Rat} {Q : Bits f → Prop}
    (ha : a.toNormalRat? = some x) (hb : b.toNormalRat? = some y) (hc : c.toNormalRat? = some z)
    (hq : x * y + z = q) (hrep : NormalRep f q)
    (k : ∀ r : Bits f, r.toNormalRat? = some q → Q r) : NondetNormalFloat.fma a b c Q := by
  have := toNVal ha; have := toNVal hb; have := toNVal hc; wp_step
  exact k r (NondetNormalFloat.Rounds.exact_normal hrep (hq ▸ hr))

private theorem normalRep_of_scaled_ge_emin {q : Rat} {k e : Int}
    (hrep : Representable f q) (hq : q = (k : Rat) * (2 : Rat) ^ e) (he : emin f ≤ e) :
    NormalRep f q := by
  refine normalRep_iff_representable.mpr ⟨hrep, ?_⟩
  by_cases hk : k = 0
  · left; rw [hq, hk]; simp
  · right; rw [hq, rat_abs_scaled', minNormal]
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 1 ≤ k.natAbs)) (zpow_nonneg e)
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at h1
    exact Rat.le_trans (zpow_mono he) h1

private theorem nondet_rounds_of_normal {q : Rat} {zs : Option Bool} {r : Bits f}
    (hge : minNormal f ≤ q.abs) (hmax : q.abs ≤ maxFinite f)
    (hr : NondetNormalFloat.Rounds f q zs r) :
    NondetFloat.Rounds f q zs r ∧ r.toNormalRat? = r.toRat? := by
  unfold NondetNormalFloat.Rounds at hr
  cases hn : r.normVal? <;> rw [hn] at hr
  · exfalso; cases r.sign <;> simp at hr <;> grind [Rat.abs]
  · rename_i v; cases v with
    | nan => exact hr.elim
    | inf s => exfalso; grind [Rat.abs, hr.2]
    | fin s rv =>
      have hnr : r.toNormalRat? = some rv := by simp [Bits.toNormalRat?, hn]
      have hrr : r.toRat? = some rv := bits_toNormalRat?_toRat? hnr
      have hs_eq : r.sign = s := by
        have hvn := toNVal hnr; rw [hn] at hvn; exact (Val.fin.inj (Option.some.inj hvn)).1.symm
      refine ⟨?_, by rw [hnr, hrr]⟩
      unfold NondetFloat.Rounds; rw [toVal hrr, hs_eq]
      refine ⟨hr.1, fun y hy => ?_⟩
      have hmn_pos : NormalRep f (minNormal f) := normalRep_iff_representable.mpr
        ⟨representable_zpow (by rw [minExponent_eq]; omega) (emin_le_emax f),
          Or.inr (by rw [Rat.abs_of_nonneg (Rat.le_of_lt (minNormal_pos f))]; exact Rat.le_refl)⟩
      have hmn_neg : NormalRep f (-minNormal f) := normalRep_iff_representable.mpr
        ⟨representable_neg (representable_zpow (by rw [minExponent_eq]; omega) (emin_le_emax f)),
          Or.inr (by rw [Rat.abs_neg, Rat.abs_of_nonneg (Rat.le_of_lt (minNormal_pos f))]; exact Rat.le_refl)⟩
      by_cases hny : y = 0 ∨ minNormal f ≤ y.abs
      · exact hr.2 y (normalRep_iff_representable.mpr ⟨hy, hny⟩)
      · have hy_lt : y < minNormal f := by grind [Rat.abs]
        have hy_gt : -minNormal f < y := by grind [Rat.abs]
        constructor <;> intro hcmp
        · rcases Rat.le_total (a := 0) (b := q) with hq0 | hq0
          · exact Rat.le_trans (Rat.le_of_lt hy_lt) ((hr.2 (minNormal f) hmn_pos).1 (by rwa [Rat.abs_of_nonneg hq0] at hge))
          · rw [Rat.abs_of_nonpos hq0] at hge; grind
        · rcases Rat.le_total (a := 0) (b := q) with hq0 | hq0
          · rw [Rat.abs_of_nonneg hq0] at hge; grind
          · exact Rat.le_trans ((hr.2 (-minNormal f) hmn_neg).2 (by rw [Rat.abs_of_nonpos hq0] at hge; grind)) (Rat.le_of_lt hy_gt)

private theorem prod_exps_of_ge {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hge : (2 : Rat) ^ (emin f + f.mantissaBits) ≤ (x * y).abs) :
    ∃ kx ex ky ey : Int,
      x = (kx : Rat) * (2 : Rat) ^ ex ∧ y = (ky : Rat) * (2 : Rat) ^ ey ∧
      kx.natAbs < 2 ^ f.mantissaBits ∧ ky.natAbs < 2 ^ f.mantissaBits ∧
      f.minExponent ≤ ex + ey ∧ minNormal f ≤ (x * y).abs := by
  obtain ⟨kx, ex, hqx, _, _, hkx_lt, _, _⟩ := bits_toRat?_tight ha
  obtain ⟨ky, ey, hqy, _, _, hky_lt, _, _⟩ := bits_toRat?_tight hb
  have hxy_lt : (x * y).abs < (2 : Rat) ^ (ex + ey + 2 * (f.mantissaBits : Int)) := by
    have h1 := Rat.mul_lt_mul_of_pos_right (scaled_abs_lt_p' hqx hkx_lt) (zpow_pos (ey + f.mantissaBits))
    have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (scaled_abs_lt_p' hqy hky_lt)) (show 0 ≤ x.abs by grind [Rat.abs])
    rw [← zpow_add_two, show (ex + f.mantissaBits) + (ey + f.mantissaBits) = ex + ey + 2 * (f.mantissaBits : Int) by omega] at h1
    rw [rat_abs_mul]; grind
  have he_sum : f.minExponent ≤ ex + ey := by
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (emin f + f.mantissaBits) < (2 : Rat) ^ (ex + ey + 2 * (f.mantissaBits : Int)) by grind)
    rw [minExponent_eq]; unfold Format.mantissaBits at this; omega
  have hxy_norm : minNormal f ≤ (x * y).abs := by
    rw [minNormal]; have := zpow_mono (show emin f ≤ emin f + f.mantissaBits by omega); grind
  exact ⟨kx, ex, ky, ey, hqx, hqy, hkx_lt, hky_lt, he_sum, hxy_norm⟩

end Helpers

/-! ## 1. `TwoProdFMA`: 100% Exact Across ALL 6 Rounding Modes (`NondetFloat` & `NondetNormalFloat`) -/

section Main
variable {f : Format}

/-- Core exactness lemma for `TwoProdFMA`: across **all 6 rounding modes**, whenever
`x = kx * 2^ex`, `y = ky * 2^ey` (`|kx|, |ky| < 2^p`), `ex + ey ≥ f.minExponent`, and
`|x * y| ≤ maxFinite f`, the rounding error `x * y - pv` is **always representable** as an integer
multiple of `2^(ex + ey)` with significand `< 2^p`! -/
theorem twoProdFMA_residual_rep {x y pv : Rat} {kx ky ex ey : Int} {p : Bits f}
    {zs : Option Bool}
    (hx : x = (kx : Rat) * (2 : Rat) ^ ex) (hy : y = (ky : Rat) * (2 : Rat) ^ ey)
    (hkx_lt : kx.natAbs < 2 ^ f.mantissaBits) (hky_lt : ky.natAbs < 2 ^ f.mantissaBits)
    (he_sum : f.minExponent ≤ ex + ey)
    (hmax : (x * y).abs ≤ maxFinite f)
    (hp : NondetFloat.Rounds f (x * y) zs p) (hpv : p.toRat? = some pv) :
    Representable f (x * y - pv) ∧ ∃ kr : Int, x * y - pv = (kr : Rat) * (2 : Rat) ^ (ex + ey) := by
  have hprod_eq : x * y = ((kx * ky : Int) : Rat) * (2 : Rat) ^ (ex + ey) := by
    rw [hx, hy, Rat.intCast_mul, zpow_add_two]; grind
  by_cases hsmall : (kx * ky).natAbs < 2 ^ f.mantissaBits
  · have hEq := NondetFloat.Rounds.exact (hprod_eq ▸ representable_of_scaled he_sum hsmall (by rwa [← hprod_eq])) hp
    rw [hpv] at hEq; cases hEq
    exact ⟨by rw [show x * y - x * y = 0 by grind]; exact representable_zero f, ⟨0, by simp [show x * y - x * y = 0 by grind]⟩⟩
  · have hxy_ge_p : (2 : Rat) ^ (ex + ey + f.mantissaBits) ≤ (x * y).abs := by
      rw [hprod_eq, rat_abs_scaled', ← zpow_mul_two_pow']
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg _)
    have hxy_norm : minNormal f ≤ (x * y).abs := by
      rw [minNormal]
      have := zpow_mono (show emin f ≤ ex + ey + f.mantissaBits by rw [minExponent_eq] at he_sum; unfold Format.mantissaBits; omega)
      grind
    obtain ⟨ep, hep_lo, hep_hi, hbin_p, hnorm_p, _⟩ := exists_ulpExp hmax
    have ⟨hep_ge, hep_lt⟩ := hnorm_p hxy_norm
    have he_lt_ep : ex + ey < ep := by
      have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ex + ey + f.mantissaBits) < (2 : Rat) ^ (ep + f.mantissaBits) by grind); omega
    have hxy_lt_2p : (x * y).abs < (2 : Rat) ^ (ex + ey + 2 * (f.mantissaBits : Int)) := by
      have hprod_lt : (kx * ky).natAbs < 2 ^ (2 * f.mantissaBits) := by
        rw [Int.natAbs_mul, show 2 ^ (2 * f.mantissaBits) = 2 ^ f.mantissaBits * 2 ^ f.mantissaBits by rw [Nat.two_mul, Nat.pow_add]]
        exact Nat.mul_lt_mul_of_lt_of_lt hkx_lt hky_lt
      rw [hprod_eq, rat_abs_scaled', show ex + ey + 2 * (f.mantissaBits : Int) = (ex + ey) + ((2 * f.mantissaBits : Nat) : Int) by omega, ← zpow_mul_two_pow']
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hprod_lt) (zpow_pos (ex + ey))
    have hep_le : ep ≤ ex + ey + f.mantissaBits := by
      have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ep + f.mantissaBitsWithoutImplicit) < (2 : Rat) ^ (ex + ey + 2 * (f.mantissaBits : Int)) by grind)
      unfold Format.mantissaBits at this ⊢; omega
    obtain ⟨pv', hpv', _, _, herr_p⟩ := rounds_bracket_zpow hep_lo hep_hi hmax hbin_p hp
    rw [hpv] at hpv'; cases hpv'
    have hpv_ge := rounds_abs_ge_of_rep' (representable_zpow (by omega) (by omega)) (zpow_nonneg _) hep_ge hmax hp pv hpv
    obtain ⟨kpv, hqpv⟩ := mul_zpow_of_ge_exp' (e1 := ex + ey) (representable_mul_zpow_of_ge ⟨p, hpv⟩ hep_lo (Or.inr (Or.inr hpv_ge))) (by omega)
    have hres_eq : x * y - pv = ((kx * ky - kpv : Int) : Rat) * (2 : Rat) ^ (ex + ey) := by
      rw [hprod_eq, hqpv, Rat.intCast_sub]; grind
    have hres_lt : (x * y - pv).abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (ex + ey) := by
      rw [zpow_mul_two_pow']; have := zpow_mono hep_le; grind [Rat.abs]
    have hmax_res : (x * y - pv).abs ≤ maxFinite f := by
      have := zpow_le_maxFinite' hep_lo (by omega); grind [Rat.abs]
    exact ⟨hres_eq ▸ representable_of_scaled he_sum (scaled_natAbs_lt' (hres_eq ▸ hres_lt)) (by rwa [← hres_eq]),
      ⟨kx * ky - kpv, hres_eq⟩⟩

/-- **Exact `TwoProdFMA` (`NondetFloat`, ALL 6 rounding modes — NO RNE needed!):**
For ALL finite `a, b` with tight exponents `ex + ey ≥ f.minExponent` and `|a * b| ≤ maxFinite f`,
`twoProdFMANondet a b` computes `(p, e)` with **`p + e = a * b` 100% EXACT** across all 6 modes! -/
theorem twoProdFMA_exact_nondet {a b : Bits f} {x y : Rat} {kx ky ex ey : Int}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hx : x = (kx : Rat) * (2 : Rat) ^ ex) (hy : y = (ky : Rat) * (2 : Rat) ^ ey)
    (hkx_lt : kx.natAbs < 2 ^ f.mantissaBits) (hky_lt : ky.natAbs < 2 ^ f.mantissaBits)
    (he_sum : f.minExponent ≤ ex + ey) (hmax : (x * y).abs ≤ maxFinite f) :
    twoProdFMANondet a b fun (p, e) =>
      ∃ pv ev : Rat, p.toRat? = some pv ∧ e.toRat? = some ev ∧
        pv + ev = x * y ∧ ev.abs ≤ eps f * (x * y).abs + eta f := by
  have := toVal ha; have := toVal hb
  dsimp only [twoProdFMANondet, wpBind, wpPure]; wp_step
  obtain ⟨pv, hpv, herr_p⟩ := rounds_err_le_eps_add_eta hmax hr_
  have ⟨hrep_res, _⟩ := twoProdFMA_residual_rep hx hy hkx_lt hky_lt he_sum hmax hr_ hpv
  exact nondet_fma_exact ha hb (bits_toRat?_neg hpv) (show x * y + -pv = x * y - pv by grind) hrep_res
    fun e he => ⟨pv, x * y - pv, hpv, he, by grind, by grind [Rat.abs]⟩

/-- Clean magnitude-threshold corollary for `TwoProdFMA` (`NondetFloat`, ALL 6 rounding modes):
Whenever `|a * b| ≤ maxFinite f` and either `a * b = 0` or `2^(emin f + f.mantissaBits) ≤ |a * b|`
(`2^-969` in `binary64`, `2^-102` in `binary32`), `twoProdFMANondet a b` is **100% exact**! -/
theorem twoProdFMA_exact_nondet_of_ge {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hmax : (x * y).abs ≤ maxFinite f)
    (hlo : x * y = 0 ∨ (2 : Rat) ^ (emin f + f.mantissaBits) ≤ (x * y).abs) :
    twoProdFMANondet a b fun (p, e) =>
      ∃ pv ev : Rat, p.toRat? = some pv ∧ e.toRat? = some ev ∧
        pv + ev = x * y ∧ ev.abs ≤ eps f * (x * y).abs := by
  have := toVal ha; have := toVal hb
  dsimp only [twoProdFMANondet, wpBind, wpPure]; wp_step
  rcases hlo with h0 | hge
  · have hp0 : r_.toRat? = some 0 := NondetFloat.Rounds.exact (representable_zero f) (h0 ▸ hr_)
    exact nondet_fma_exact ha hb (bits_toRat?_neg hp0) (by grind) (representable_zero f)
      fun e he => ⟨0, 0, hp0, he, by grind, by rw [h0]; simp [Rat.abs]⟩
  · obtain ⟨kx, ex, ky, ey, hqx, hqy, hkx_lt, hky_lt, he_sum, hxy_norm⟩ := prod_exps_of_ge ha hb hge
    obtain ⟨pv, hpv, herr_p⟩ := rounds_err_lt_eps_mul hxy_norm hmax hr_
    have ⟨hrep_res, _⟩ := twoProdFMA_residual_rep hqx hqy hkx_lt hky_lt he_sum hmax hr_ hpv
    exact nondet_fma_exact ha hb (bits_toRat?_neg hpv) (show x * y + -pv = x * y - pv by grind) hrep_res
      fun e he => ⟨pv, x * y - pv, hpv, he, by grind, by grind [Rat.abs]⟩

/-- **Exact `TwoProdFMA` on `NondetNormalFloat` (ALL 6 rounding modes + ALL MXCSR/FPCR flush states):**
Whenever `ex + ey ≥ emin f` (for instance `|x * y| ≥ 2^(emin + 2*p - 1)`), the exact residual
`x * y - pv` is ALWAYS a normal float or zero, so `TwoProdFMA` is **100% exact even under FTZ/DAZ**! -/
theorem twoProdFMA_exact_normal {a b : Bits f} {x y : Rat} {kx ky ex ey : Int}
    (ha : a.toNormalRat? = some x) (hb : b.toNormalRat? = some y)
    (hx : x = (kx : Rat) * (2 : Rat) ^ ex) (hy : y = (ky : Rat) * (2 : Rat) ^ ey)
    (hkx_lt : kx.natAbs < 2 ^ f.mantissaBits) (hky_lt : ky.natAbs < 2 ^ f.mantissaBits)
    (he_sum : emin f ≤ ex + ey) (hmax : (x * y).abs ≤ maxFinite f) :
    twoProdFMANormal a b fun (p, e) =>
      ∃ pv ev : Rat, p.toNormalRat? = some pv ∧ e.toNormalRat? = some ev ∧ pv + ev = x * y := by
  have := toNVal ha; have := toNVal hb
  dsimp only [twoProdFMANormal, wpBind, wpPure]; wp_step
  by_cases h0 : x * y = 0
  · have h0n : NormalRep f 0 := normalRep_iff_representable.mpr ⟨representable_zero f, Or.inl rfl⟩
    have hp0 : r_.toNormalRat? = some 0 := NondetNormalFloat.Rounds.exact_normal h0n (h0 ▸ hr_)
    exact nondet_fma_normal_exact ha hb (bits_toNormalRat?_neg hp0) (by grind) h0n fun e he => ⟨0, 0, hp0, he, by grind⟩
  · have hxy_norm : minNormal f ≤ (x * y).abs := by
      have hne : kx * ky ≠ 0 := fun h => h0 (by
        have : (kx : Rat) * (ky : Rat) = 0 := by rw [← Rat.intCast_mul, h]; rfl
        rw [hx, hy]; grind)
      have hprod : x * y = ((kx * ky : Int) : Rat) * (2 : Rat) ^ (ex + ey) := by rw [hx, hy, Rat.intCast_mul, zpow_add_two]; grind
      rw [hprod, rat_abs_scaled', minNormal]
      have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 1 ≤ (kx * ky).natAbs)) (zpow_nonneg (ex + ey))
      rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at h1; exact Rat.le_trans (zpow_mono he_sum) h1
    have ⟨hp_nondet, hnr_eq⟩ := nondet_rounds_of_normal hxy_norm hmax hr_
    obtain ⟨pv, hpv_rat, _⟩ := rounds_err_lt_eps_mul hxy_norm hmax hp_nondet
    have hpv_norm : r_.toNormalRat? = some pv := by rw [hnr_eq, hpv_rat]
    have ⟨hrep_res, ⟨kr, hkr⟩⟩ := twoProdFMA_residual_rep hx hy hkx_lt hky_lt (by rw [minExponent_eq]; omega) hmax hp_nondet hpv_rat
    exact nondet_fma_normal_exact ha hb (bits_toNormalRat?_neg hpv_norm) (show x * y + -pv = x * y - pv by grind)
      (normalRep_of_scaled_ge_emin hrep_res hkr he_sum) fun e he => ⟨pv, x * y - pv, hpv_norm, he, by grind⟩

/-- **Flush-oblivious `TwoProdFMA` on `NondetNormalFloat`:**
Even when `ex + ey` is only `≥ f.minExponent` (so the residual may be subnormal and subject to FTZ),
every `InVal` denoted by `e` satisfies `|pv + ev - x * y| ≤ minNormal f` across all MXCSR/FPCR states! -/
theorem twoProdFMA_subnormal_band_normal {a b : Bits f} {x y : Rat} {kx ky ex ey : Int}
    (ha : a.toNormalRat? = some x) (hb : b.toNormalRat? = some y)
    (hx : x = (kx : Rat) * (2 : Rat) ^ ex) (hy : y = (ky : Rat) * (2 : Rat) ^ ey)
    (hkx_lt : kx.natAbs < 2 ^ f.mantissaBits) (hky_lt : ky.natAbs < 2 ^ f.mantissaBits)
    (he_sum : f.minExponent ≤ ex + ey)
    (hxy_norm : minNormal f ≤ (x * y).abs) (hmax : (x * y).abs ≤ maxFinite f) :
    twoProdFMANormal a b fun (p, e) =>
      ∃ pv : Rat, p.toNormalRat? = some pv ∧
        ∀ ve, NondetNormalFloat.InVal e ve →
          ∃ ev : Rat, ve = .fin e.sign ev ∧ ((pv + ev) - x * y).abs ≤ minNormal f := by
  have := toNVal ha; have := toNVal hb
  dsimp only [twoProdFMANormal, wpBind, wpPure]; wp_step
  have ⟨hp_nondet, hnr_eq⟩ := nondet_rounds_of_normal hxy_norm hmax hr_
  obtain ⟨pv, hpv_rat, _⟩ := rounds_err_lt_eps_mul hxy_norm hmax hp_nondet
  have hpv_norm : r_.toNormalRat? = some pv := by rw [hnr_eq, hpv_rat]
  have ⟨hrep_res, _⟩ := twoProdFMA_residual_rep hx hy hkx_lt hky_lt he_sum hmax hp_nondet hpv_rat
  by_cases hres_norm : (x * y - pv) = 0 ∨ minNormal f ≤ (x * y - pv).abs
  · refine nondet_fma_normal_exact ha hb (bits_toNormalRat?_neg hpv_norm) (show x * y + -pv = x * y - pv by grind)
      (normalRep_iff_representable.mpr ⟨hrep_res, hres_norm⟩) fun e he => ⟨pv, hpv_norm, fun ve hve => ?_⟩
    rw [(NondetNormalFloat.inVal_of_toNormalRat? he).mp hve]
    exact ⟨x * y - pv, rfl, by rw [show pv + (x * y - pv) - x * y = 0 by grind]; simpa [Rat.abs] using Rat.le_of_lt (minNormal_pos f)⟩
  · have := toNVal (bits_toNormalRat?_neg hpv_norm); wp_step
    refine ⟨pv, hpv_norm, fun ve hve => ?_⟩
    obtain ⟨ev, rfl, herr⟩ := NondetNormalFloat.Rounds.subnormal_width
      (by rw [show x * y + -pv = x * y - pv by grind]; grind) hr_ ve hve
    exact ⟨ev, rfl, by simpa [show pv + ev - x * y = ev - (x * y + -pv) by grind] using herr⟩

/-- `TwoProdFMA` under `NearestRounds` (exact `p + e = a * b` with half-ULP `|e| ≤ u * |a * b|`). -/
theorem twoProdFMA_exact_nearest_of_ge {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hmax : (x * y).abs ≤ maxFinite f)
    (hlo : x * y = 0 ∨ (2 : Rat) ^ (emin f + f.mantissaBits) ≤ (x * y).abs) :
    twoProdFMANearest a b fun (p, e) =>
      ∃ pv ev : Rat, p.toRat? = some pv ∧ e.toRat? = some ev ∧
        pv + ev = x * y ∧ ev.abs ≤ u f * (x * y).abs := by
  dsimp only [twoProdFMANearest, wpBind, wpPure]
  wp_step using Nearest.mul_intro ha hb; intro p hp
  rcases hlo with h0 | hge
  · have hp0 : p.toRat? = some 0 := NondetFloat.Rounds.exact (representable_zero f) (h0 ▸ hp.1)
    exact Nearest.fma_exact ha hb (bits_toRat?_neg hp0) (by grind) (representable_zero f)
      fun e he => ⟨0, 0, hp0, he, by grind, by rw [h0]; simp [Rat.abs]⟩
  · obtain ⟨kx, ex, ky, ey, hqx, hqy, hkx_lt, hky_lt, he_sum, hxy_norm⟩ := prod_exps_of_ge ha hb hge
    obtain ⟨pv, hpv, herr_u⟩ := Nearest.rounds_err_le_u_mul hxy_norm hmax hp
    have ⟨hrep_res, _⟩ := twoProdFMA_residual_rep hqx hqy hkx_lt hky_lt he_sum hmax hp.1 hpv
    exact Nearest.fma_exact ha hb (bits_toRat?_neg hpv) (show x * y + -pv = x * y - pv by grind) hrep_res
      fun e he => ⟨pv, x * y - pv, hpv, he, by grind, by grind [Rat.abs]⟩

/-! ## 2. `TwoDivFMA`: 100% Exact Across ALL 6 Rounding Modes (`NondetFloat` & `NondetNormalFloat`) -/

/-- Core exactness lemma for `TwoDivFMA`: across **all 6 rounding modes**, whenever `y ≠ 0`,
`minNormal f ≤ |x / y| ≤ maxFinite f`, and `2^(emin + p) ≤ |x|`, the residual `x - qv * y` is
**always representable** as an integer multiple of `2^(e_q + e_y)` with significand `< 2^p`! -/
theorem twoDivFMA_residual_rep {a b q : Bits f} {x y qv : Rat} {zs : Option Bool}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hy0 : y ≠ 0)
    (hq_lo : minNormal f ≤ (x / y).abs) (hq_hi : (x / y).abs ≤ maxFinite f)
    (hx_lo : (2 : Rat) ^ (emin f + f.mantissaBits) ≤ x.abs)
    (hq : NondetFloat.Rounds f (x / y) zs q) (hqv : q.toRat? = some qv) :
    Representable f (x - qv * y) ∧
      ∃ (e_r kr : Int), f.minExponent ≤ e_r ∧ x - qv * y = (kr : Rat) * (2 : Rat) ^ e_r ∧
        ((2 : Rat) ^ (emin f + 2 * (f.mantissaBits : Int) - 1) ≤ x.abs → emin f ≤ e_r) := by
  obtain ⟨kx, ex, hqx, _, _, hkx_lt, _, _⟩ := bits_toRat?_tight ha
  obtain ⟨ky, ey, hqy, _, _, hky_lt, _, _⟩ := bits_toRat?_tight hb
  obtain ⟨eq, heq_lo, heq_hi, hbin_q, hnorm_q, _⟩ := exists_ulpExp hq_hi
  have ⟨heq_ge, heq_lt⟩ := hnorm_q hq_lo
  obtain ⟨qv', hqv', _, _, herr_q⟩ := rounds_bracket_zpow heq_lo heq_hi hq_hi hbin_q hq
  rw [hqv] at hqv'; cases hqv'
  have hqv_ge := rounds_abs_ge_of_rep' (representable_zpow (by omega) (by omega)) (zpow_nonneg _) heq_ge hq_hi hq qv hqv
  obtain ⟨kqv, hqqv⟩ := representable_mul_zpow_of_ge ⟨q, hqv⟩ heq_lo (Or.inr (Or.inr hqv_ge))
  have hy_pos : 0 < y.abs := by grind [Rat.abs]
  have hy_ge : (2 : Rat) ^ ey ≤ y.abs := by
    have hky_ne : ky ≠ 0 := fun h => hy0 (by rw [hqy, h]; simp)
    rw [hqy, rat_abs_scaled']
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 1 ≤ ky.natAbs)) (zpow_nonneg ey)
    rwa [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at h1
  have hy_lt := scaled_abs_lt_p' hqy hky_lt
  have hx_eq_mul : x.abs = (x / y).abs * y.abs := by rw [← rat_abs_mul, Rat.div_mul_cancel hy0]
  have hx_lt_ex := scaled_abs_lt_p' hqx hkx_lt
  have heq_ey_le_ex : eq + ey ≤ ex := by
    have h1 : (2 : Rat) ^ ((eq + f.mantissaBitsWithoutImplicit) + ey) ≤ x.abs := by
      rw [hx_eq_mul, zpow_add_two]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right heq_ge (zpow_nonneg ey))
        (Rat.mul_le_mul_of_nonneg_left hy_ge (by grind [Rat.abs]))
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ ((eq + f.mantissaBitsWithoutImplicit) + ey) < (2 : Rat) ^ (ex + f.mantissaBits) by grind)
    unfold Format.mantissaBits at this; omega
  have hx_lt_eq_ey : x.abs < (2 : Rat) ^ (eq + ey + 2 * (f.mantissaBits : Int)) := by
    rw [hx_eq_mul]
    have h1 := Rat.mul_lt_mul_of_pos_right heq_lt (zpow_pos (ey + f.mantissaBits))
    have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hy_lt) (show 0 ≤ (x / y).abs by grind [Rat.abs])
    rw [← zpow_add_two, show (eq + f.mantissaBits) + (ey + f.mantissaBits) = eq + ey + 2 * (f.mantissaBits : Int) by omega] at h1; grind
  have heq_ey_ge_min : f.minExponent ≤ eq + ey := by
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (emin f + f.mantissaBits) < (2 : Rat) ^ (eq + ey + 2 * (f.mantissaBits : Int)) by grind)
    rw [minExponent_eq]; unfold Format.mantissaBits at this; omega
  obtain ⟨kx', hqx'⟩ := mul_zpow_of_ge_exp' (e1 := eq + ey) ⟨kx, hqx⟩ heq_ey_le_ex
  have hres_eq : x - qv * y = ((kx' - kqv * ky : Int) : Rat) * (2 : Rat) ^ (eq + ey) := by
    rw [hqx', hqqv, hqy, Rat.intCast_sub, Rat.intCast_mul, zpow_add_two]; grind
  have hres_fact : (x - qv * y).abs = (x / y - qv).abs * y.abs := by
    rw [← rat_abs_mul, show (x / y - qv) * y = x / y * y - qv * y by grind, Rat.div_mul_cancel hy0]
  have hres_lt : (x - qv * y).abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (eq + ey) := by
    rw [hres_fact, zpow_mul_two_pow']
    have h1 := Rat.mul_lt_mul_of_pos_right (show (x / y - qv).abs < (2 : Rat) ^ eq by grind [Rat.abs]) (zpow_pos (ey + f.mantissaBits))
    have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hy_lt) (show 0 ≤ (x / y - qv).abs by grind [Rat.abs])
    rw [← zpow_add_two, show eq + (ey + f.mantissaBits) = eq + ey + f.mantissaBits by omega] at h1; grind
  have hmax_res : (x - qv * y).abs ≤ maxFinite f := by
    have h1 : (2 : Rat) ^ eq ≤ eps f * (x / y).abs := by
      rw [show (2 : Rat) ^ eq = eps f * (2 : Rat) ^ (eq + f.mantissaBitsWithoutImplicit) by rw [eps, ← zpow_add_two]; congr 1; omega]
      exact Rat.mul_le_mul_of_nonneg_left heq_ge (Rat.le_of_lt (eps_pos f))
    have h2 := Rat.mul_le_mul_of_nonneg_right
      (Rat.le_trans (Rat.le_of_lt (by simpa [show x / y - qv = -(qv - x / y) by grind, Rat.abs_neg] using herr_q)) h1)
      (Rat.le_of_lt hy_pos)
    have h3 := Rat.mul_le_mul_of_nonneg_right (show eps f ≤ 1 by have := eps_le_half f; grind) (show 0 ≤ x.abs by grind [Rat.abs])
    have h4 := NondetFloat.Representable.abs_le_maxFinite ⟨a, ha⟩
    rw [hres_fact, show (x / y - qv).abs = (qv - x / y).abs by grind [Rat.abs]]
    rw [Rat.mul_assoc, ← hx_eq_mul] at h2; rw [Rat.one_mul] at h3; exact Rat.le_trans h2 (Rat.le_trans h3 h4)
  refine ⟨hres_eq ▸ representable_of_scaled heq_ey_ge_min (scaled_natAbs_lt' (hres_eq ▸ hres_lt)) (by rwa [← hres_eq]),
    eq + ey, kx' - kqv * ky, heq_ey_ge_min, hres_eq, fun hx_big => ?_⟩
  have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (emin f + 2 * (f.mantissaBits : Int) - 1) < (2 : Rat) ^ (eq + ey + 2 * (f.mantissaBits : Int)) by grind); omega

/-- **Exact `TwoDivFMA` (`NondetFloat`, ALL 6 rounding modes — NO RNE needed!):**
For ALL finite `a, b` (`b ≠ 0`) with `minNormal f ≤ |a / b| ≤ maxFinite f` and
`2^(emin f + f.mantissaBits) ≤ |a|` (or `a = 0`), `q := div a b; r := fma q.neg b a` satisfies
**`q * b + r = a` 100% EXACT** across all 6 rounding modes! -/
theorem twoDivFMA_exact_nondet {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hy0 : y ≠ 0)
    (hdiv : x = 0 ∨ (minNormal f ≤ (x / y).abs ∧ (x / y).abs ≤ maxFinite f ∧
      (2 : Rat) ^ (emin f + f.mantissaBits) ≤ x.abs)) :
    twoDivFMANondet a b fun (q, r) =>
      ∃ qv rv : Rat, q.toRat? = some qv ∧ r.toRat? = some rv ∧ qv * y + rv = x := by
  have := toVal ha; have := toVal hb
  dsimp only [twoDivFMANondet, wpBind, wpPure]; wp_step; · exact hy0
  rcases hdiv with rfl | ⟨hq_lo, hq_hi, hx_lo⟩
  · have hq0 : r_.toRat? = some 0 := NondetFloat.Rounds.exact (representable_zero f) (by simpa [Rat.div_def] using hr_)
    exact nondet_fma_exact (bits_toRat?_neg hq0) hb ha (by grind) (representable_zero f) fun r hr => ⟨0, 0, hq0, hr, by grind⟩
  · obtain ⟨qv, hqv, _⟩ := rounds_err_lt_eps_mul hq_lo hq_hi hr_
    have ⟨hrep_res, _⟩ := twoDivFMA_residual_rep ha hb hy0 hq_lo hq_hi hx_lo hr_ hqv
    exact nondet_fma_exact (bits_toRat?_neg hqv) hb ha (show (-qv) * y + x = x - qv * y by grind) hrep_res
      fun r hr => ⟨qv, x - qv * y, hqv, hr, by grind⟩

/-- **Exact `TwoDivFMA` on `NondetNormalFloat` (ALL 6 modes + ALL MXCSR/FPCR flush states):**
Whenever `minNormal f ≤ |a / b| ≤ maxFinite f` and `2^(emin f + 2 * f.mantissaBits - 1) ≤ |a|`
(or `a = 0`), `TwoDivFMA` is **100% exact (`q * b + r = a`)** regardless of `DAZ`/`FTZ`! -/
theorem twoDivFMA_exact_normal {a b : Bits f} {x y : Rat}
    (ha : a.toNormalRat? = some x) (hb : b.toNormalRat? = some y) (hy0 : y ≠ 0)
    (hdiv : x = 0 ∨ (minNormal f ≤ (x / y).abs ∧ (x / y).abs ≤ maxFinite f ∧
      (2 : Rat) ^ (emin f + 2 * (f.mantissaBits : Int) - 1) ≤ x.abs)) :
    twoDivFMANormal a b fun (q, r) =>
      ∃ qv rv : Rat, q.toNormalRat? = some qv ∧ r.toNormalRat? = some rv ∧ qv * y + rv = x := by
  have := toNVal ha; have := toNVal hb
  dsimp only [twoDivFMANormal, wpBind, wpPure]; wp_step; · exact hy0
  rcases hdiv with rfl | ⟨hq_lo, hq_hi, hx_big⟩
  · have h0n : NormalRep f 0 := normalRep_iff_representable.mpr ⟨representable_zero f, Or.inl rfl⟩
    have hq0 : r_.toNormalRat? = some 0 := NondetNormalFloat.Rounds.exact_normal h0n (by simpa [Rat.div_def] using hr_)
    exact nondet_fma_normal_exact (bits_toNormalRat?_neg hq0) hb ha (by grind) h0n fun r hr => ⟨0, 0, hq0, hr, by grind⟩
  · have ⟨hq_nondet, hnr_eq⟩ := nondet_rounds_of_normal hq_lo hq_hi hr_
    obtain ⟨qv, hqv_rat, _⟩ := rounds_err_lt_eps_mul hq_lo hq_hi hq_nondet
    have hqv_norm : r_.toNormalRat? = some qv := by rw [hnr_eq, hqv_rat]
    have hx_lo : (2 : Rat) ^ (emin f + f.mantissaBits) ≤ x.abs := by
      have := zpow_mono (show emin f + f.mantissaBits ≤ emin f + 2 * (f.mantissaBits : Int) - 1 by unfold Format.mantissaBits; have := f.hm; omega); grind
    have ⟨hrep_res, ⟨e_r, kr, _, hkr, her_ge⟩⟩ :=
      twoDivFMA_residual_rep (bits_toNormalRat?_toRat? ha) (bits_toNormalRat?_toRat? hb) hy0 hq_lo hq_hi hx_lo hq_nondet hqv_rat
    exact nondet_fma_normal_exact (bits_toNormalRat?_neg hqv_norm) hb ha (show (-qv) * y + x = x - qv * y by grind)
      (normalRep_of_scaled_ge_emin hrep_res hkr (her_ge hx_big)) fun r hr => ⟨qv, x - qv * y, hqv_norm, hr, by grind⟩

/-! ## 3. `TwoSqrtFMA`: Counterexample Under Faithful Rounding, Quadratic Bound, & Exact Nearest -/

/-- **Counterexample: Exact `TwoSqrtFMA` FAILS under `NondetFloat` (faithful rounding / RUP)!**
For any format `f` with `3 ≤ m` and `2 * p ≤ emax f` (including `binary32` and `binary64`),
at `a = (2^p - 3) * 2^p` (`(2^53 - 3) * 2^53` in `binary64`, `(2^24 - 3) * 2^24` in `binary32`),
RUP selects `s = 2^p - 1`, leaving residual `a - s^2 = -(2^p + 1)` which requires `p + 1` bits
and is NOT representable! -/
theorem twoSqrtFMA_not_exact_nondet
    (hm3 : 3 ≤ f.mantissaBitsWithoutImplicit)
    (hemax : 2 * (f.mantissaBits : Int) ≤ emax f) :
    ∃ a : Bits f,
      a.toRat? = some (((2 ^ f.mantissaBits - 3 : Nat) : Rat) * (2 : Rat) ^ (f.mantissaBits : Int)) ∧
      ¬ twoSqrtFMANondet a (fun (s, r) =>
          ∃ sv rv : Rat, s.toRat? = some sv ∧ r.toRat? = some rv ∧
            sv * sv + rv = ((2 ^ f.mantissaBits - 3 : Nat) : Rat) * (2 : Rat) ^ (f.mantissaBits : Int)) := by
  have hp_ge4 : 4 ≤ f.mantissaBits := by unfold Format.mantissaBits; omega
  have h2p_ge16 : 16 ≤ 2 ^ f.mantissaBits := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hp_ge4
  have hmin_le0 : f.minExponent ≤ 0 := by
    rw [minExponent_eq, emin, Format.exponentBias]
    have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega); omega
  let nx := 2 ^ f.mantissaBits - 3; let ns := 2 ^ f.mantissaBits - 1; let nr := 2 ^ f.mantissaBits
  let x : Rat := (nx : Rat) * (2 : Rat) ^ (f.mantissaBits : Int)
  have hcast_sub (c : Nat) (hc : c ≤ 2 ^ f.mantissaBits) : ((2 ^ f.mantissaBits - c : Nat) : Rat) = (2 : Rat) ^ (f.mantissaBits : Int) - (c : Rat) := by
    rw [← nat_two_pow_eq_zpow]
    have := congrArg (Nat.cast : Nat → Rat) (show 2 ^ f.mantissaBits - c + c = 2 ^ f.mantissaBits by omega)
    rw [Rat.natCast_add] at this; grind
  have hns_eq : (ns : Rat) = (2 : Rat) ^ (f.mantissaBits : Int) - 1 := hcast_sub 1 (by omega)
  have hnx_eq : (nx : Rat) = (2 : Rat) ^ (f.mantissaBits : Int) - 3 := hcast_sub 3 (by omega)
  have hnm1_eq : ((ns - 1 : Nat) : Rat) = (2 : Rat) ^ (f.mantissaBits : Int) - 2 := by
    simpa [ns, show 2 ^ f.mantissaBits - 1 - 1 = 2 ^ f.mantissaBits - 2 by omega] using hcast_sub 2 (by omega)
  have hnr_eq : (nr : Rat) = (2 : Rat) ^ (f.mantissaBits : Int) := by dsimp [nr]; rw [nat_two_pow_eq_zpow]
  have hx_rep : Representable f x := by
    have h1 : x = ((nx : Int) : Rat) * (2 : Rat) ^ (f.mantissaBits : Int) := by dsimp [x]; rw [Rat.intCast_natCast]
    exact h1 ▸ representable_of_scaled (by omega) (by simp [nx]; omega) (by
      rw [← h1, Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (zpow_nonneg _)), maxFinite]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by dsimp [nx]; omega)) (zpow_nonneg _))
        (Rat.mul_le_mul_of_nonneg_left (zpow_mono (by unfold Format.mantissaBits at hemax ⊢; omega)) Rat.natCast_nonneg))
  have hs_rep : Representable f (ns : Rat) := by
    have h1 : (ns : Rat) = ((ns : Int) : Rat) * (2 : Rat) ^ (0 : Int) := by simp [Rat.intCast_natCast]
    exact h1 ▸ representable_of_scaled hmin_le0 (by simp [ns]; omega) (by
      rw [← h1, Rat.abs_of_nonneg Rat.natCast_nonneg, maxFinite]
      simpa [ns] using Rat.mul_le_mul_of_nonneg_left (zpow_mono (show (0 : Int) ≤ emax f - f.mantissaBitsWithoutImplicit by
        unfold Format.mantissaBits at hemax; omega)) (Rat.natCast_nonneg (a := 2 ^ f.mantissaBits - 1)))
  obtain ⟨a, ha⟩ := hx_rep; obtain ⟨s, hs⟩ := hs_rep
  obtain ⟨r, hr⟩ := representable_neg (hnr_eq ▸ representable_zpow (f := f) (by omega) (by omega))
  have hge16 : (16 : Rat) ≤ (2 : Rat) ^ (f.mantissaBits : Int) := by rw [← nat_two_pow_eq_zpow]; simpa using Rat.natCast_le_natCast.mpr h2p_ge16
  have hx_lt_s2 : x < (ns : Rat) * (ns : Rat) := by dsimp [x]; rw [hns_eq, hnx_eq]; grind
  have hsm1_lt_x : ((ns - 1 : Nat) : Rat) * ((ns - 1 : Nat) : Rat) < x := by dsimp [x]; rw [hnm1_eq, hnx_eq]; grind
  have hres_val : -(ns : Rat) * (ns : Rat) + x = -((nr : Rat) + 1) := by dsimp [x]; rw [hns_eq, hnx_eq, hnr_eq]; grind
  have hx_pos : 0 < x := Rat.mul_pos (by simpa using Rat.natCast_lt_natCast.mpr (show 0 < nx by dsimp [nx]; omega)) (zpow_pos _)
  have hs_pos : (0 : Rat) < (ns : Rat) := by simpa using Rat.natCast_lt_natCast.mpr (show 0 < ns by dsimp [ns]; omega)
  have hr_pos : (0 : Rat) < (nr : Rat) := by simpa using Rat.natCast_lt_natCast.mpr (show 0 < nr by dsimp [nr]; omega)
  have hs_sign : s.sign = false := (Val.fin.inj ((toVal hs).symm.trans (val_pos_of_toRat? hs hs_pos))).1
  have hr_sign : r.sign = true := by
    have hneg := val_pos_of_toRat? (bits_toRat?_neg hr) (by grind)
    have := Val.fin.inj ((bits_val_neg_fin (toVal hr)).symm.trans hneg); cases hr_s : r.sign <;> simp_all
  have hsqrt_allows : (NondetFloat.sqrt a).Allows s := by
    apply nondet_sqrt_allows ha hx_pos
    refine ⟨(ns : Rat), by rw [← hs_sign]; exact toVal hs, fun y hy => ⟨fun hlo => ?_, fun ⟨hy0, hy2⟩ => ?_⟩⟩
    · rcases hlo with hy0 | hy2
      · grind
      · exact Classical.byContradiction fun hgt => by
          have := Rat.mul_lt_mul_of_pos_right (show (ns : Rat) < y by grind) hs_pos
          have := Rat.mul_le_mul_of_nonneg_left (show (ns : Rat) ≤ y by grind) (show 0 ≤ y by grind); grind
    · exact Classical.byContradiction fun hlt => by
        have hy_gt : ((ns - 1 : Nat) : Rat) < y := Classical.byContradiction fun hle => by
          have := Rat.mul_le_mul_of_nonneg_right (show y ≤ ((ns - 1 : Nat) : Rat) by grind) hy0
          have := Rat.mul_le_mul_of_nonneg_left (show y ≤ ((ns - 1 : Nat) : Rat) by grind) (Rat.natCast_nonneg (a := ns - 1)); grind
        have hy_ge_m : (2 : Rat) ^ ((0 : Int) + f.mantissaBitsWithoutImplicit) ≤ y.abs := by
          rw [Rat.abs_of_nonneg hy0, show (0 : Int) + f.mantissaBitsWithoutImplicit = f.mantissaBitsWithoutImplicit by omega, ← nat_two_pow_eq_zpow]
          have : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
          have := Rat.natCast_le_natCast.mpr (show 2 ^ f.mantissaBitsWithoutImplicit ≤ ns - 1 by dsimp [ns]; omega); grind
        obtain ⟨ky, hqy⟩ := representable_mul_zpow_of_ge hy hmin_le0 (Or.inr (Or.inr hy_ge_m))
        rw [Rat.zpow_zero, Rat.mul_one] at hqy
        have : ((ns - 1 : Nat) : Int) < ky := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_natCast, ← hqy]; exact hy_gt)
        have : ky < (ns : Int) := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_natCast, ← hqy]; grind)
        omega
  have hfma_allows : (NondetFloat.fma s.neg s a).Allows r := by
    apply nondet_fma_allows (bits_toRat?_neg hs) hs ha; unfold NondetFloat.Rounds; rw [toVal hr, hres_val]
    refine ⟨⟨fun _ => hr_sign, by grind, by grind⟩, fun y hy => ⟨fun _ => by grind, fun hge => Classical.byContradiction fun hlt => ?_⟩⟩
    have hy_ge_2p : (2 : Rat) ^ ((1 : Int) + f.mantissaBitsWithoutImplicit) ≤ y.abs := by
      have : (2 : Rat) ^ ((1 : Int) + f.mantissaBitsWithoutImplicit) = (nr : Rat) := by rw [hnr_eq, Format.mantissaBits]; congr 1
      rw [this]; grind [Rat.abs]
    obtain ⟨ky, hqy⟩ := representable_mul_zpow_of_ge hy (by omega) (Or.inr (Or.inr hy_ge_2p))
    rw [Rat.zpow_one] at hqy
    let n2m := 2 ^ f.mantissaBitsWithoutImplicit
    have h2m_eq : (nr : Rat) = ((n2m : Int) : Rat) * 2 := by
      rw [Rat.intCast_natCast]; dsimp [nr, n2m]; rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one, Rat.natCast_mul, Rat.natCast_ofNat, Rat.mul_comm]
    have hhi_k : ky < -(n2m : Int) := Classical.byContradiction fun h => by
      have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega : -(n2m : Int) ≤ ky)) (by decide : (0 : Rat) ≤ 2)
      rw [Rat.intCast_neg, Rat.neg_mul, ← h2m_eq, ← hqy] at h1; grind
    have hlo_k : -(n2m : Int) - 1 < ky := Classical.byContradiction fun h => by
      have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega : ky ≤ -(n2m : Int) - 1)) (by decide : (0 : Rat) ≤ 2)
      rw [Rat.intCast_sub, Rat.intCast_neg, Rat.intCast_one, ← hqy] at h1
      have : (-((n2m : Int) : Rat) - 1) * 2 = -(nr : Rat) - 2 := by rw [h2m_eq]; grind
      grind
    omega
  refine ⟨a, ha, wp_not_of_allows (r := (s, r)) (wpBind_allows hsqrt_allows (wpBind_allows hfma_allows (wpPure_allows (s, r)))) ?_⟩
  rintro ⟨sv, rv, hsv, hrv, hsum⟩; rw [hs] at hsv; rw [hr] at hrv; cases hsv; cases hrv; grind

theorem twoSqrtFMA_not_exact_binary64 :
    ∃ a : F64,
      a.toRat? = some (((2 ^ 53 - 3 : Nat) : Rat) * (2 : Rat) ^ (53 : Int)) ∧
      ¬ twoSqrtFMANondet a (fun (s, r) =>
          ∃ sv rv : Rat, s.toRat? = some sv ∧ r.toRat? = some rv ∧
            sv * sv + rv = ((2 ^ 53 - 3 : Nat) : Rat) * (2 : Rat) ^ (53 : Int)) :=
  twoSqrtFMA_not_exact_nondet (f := Format.binary64) (by decide) (by decide)

theorem twoSqrtFMA_not_exact_binary32 :
    ∃ a : F32,
      a.toRat? = some (((2 ^ 24 - 3 : Nat) : Rat) * (2 : Rat) ^ (24 : Int)) ∧
      ¬ twoSqrtFMANondet a (fun (s, r) =>
          ∃ sv rv : Rat, s.toRat? = some sv ∧ r.toRat? = some rv ∧
            sv * sv + rv = ((2 ^ 24 - 3 : Nat) : Rat) * (2 : Rat) ^ (24 : Int)) :=
  twoSqrtFMA_not_exact_nondet (f := Format.binary32) (by decide) (by decide)

/-- Helper: finds the square-root binade exponent `e_s` such that
`2^(2*e_s + 2*m) ≤ x < 2^(2*e_s + 2*m + 2)` for any `x` with `2^(emin + p) ≤ x ≤ maxFinite`. -/
private theorem exists_sqrt_ulpExp {x : Rat}
    (hx_lo : (2 : Rat) ^ (emin f + f.mantissaBits) ≤ x) (hx_hi : x ≤ maxFinite f) :
    ∃ e_s : Int,
      f.minExponent ≤ e_s ∧ e_s ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) ∧
      f.minExponent ≤ 2 * e_s ∧
      (2 : Rat) ^ (2 * e_s + 2 * (f.mantissaBitsWithoutImplicit : Int)) ≤ x ∧
      x < (2 : Rat) ^ (2 * e_s + 2 * (f.mantissaBitsWithoutImplicit : Int) + 2) := by
  have hx_nn := Rat.le_trans (zpow_nonneg _) hx_lo
  have hx_norm : minNormal f ≤ x.abs := by rw [minNormal, Rat.abs_of_nonneg hx_nn]; exact Rat.le_trans (zpow_mono (by omega)) hx_lo
  obtain ⟨ex, _, hex_hi, _, hnorm, _⟩ := exists_ulpExp (by rwa [Rat.abs_of_nonneg hx_nn])
  have ⟨hx_ge, hx_lt⟩ := hnorm hx_norm; rw [Rat.abs_of_nonneg hx_nn] at hx_ge hx_lt
  let b := ex + f.mantissaBitsWithoutImplicit; let e_s := b / 2 - f.mantissaBitsWithoutImplicit
  have hb_lo : emin f + f.mantissaBits ≤ b := by
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (emin f + f.mantissaBits) < (2 : Rat) ^ (ex + f.mantissaBits) by grind)
    dsimp [b]; unfold Format.mantissaBits at this ⊢; omega
  have h1lt := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega)
  refine ⟨e_s, by dsimp [e_s]; rw [minExponent_eq]; unfold emin Format.mantissaBits at hb_lo; unfold emin; omega,
    by dsimp [e_s, b]; unfold emax Format.exponentBias at hex_hi ⊢; omega,
    by dsimp [e_s]; rw [minExponent_eq]; unfold Format.mantissaBits at hb_lo; omega,
    Rat.le_trans (zpow_mono (by dsimp [e_s, b]; omega)) hx_ge, ?_⟩
  have := zpow_mono (show ex + f.mantissaBits ≤ 2 * e_s + 2 * (f.mantissaBitsWithoutImplicit : Int) + 2 by dsimp [e_s, b]; unfold Format.mantissaBits; omega)
  grind

/-- Shared binade bracketing & ±1 ULP neighbor representability for `TwoSqrtFMA` (used by both
`twoSqrtFMA_approx_nondet` and `twoSqrtFMA_exact_nearest`). -/
private theorem sqrt_binade_neighbors {s : Bits f} {x sv : Rat}
    (hx_lo : (2 : Rat) ^ (emin f + f.mantissaBits) ≤ x) (hx_max : x ≤ maxFinite f)
    (hs : NondetFloat.SqrtRounds f x s) (hsv : s.toRat? = some sv) :
    ∃ (e_s ksv : Int),
      f.minExponent ≤ e_s ∧ f.minExponent ≤ 2 * e_s ∧
      (2 : Rat) ^ (2 * e_s + 2 * (f.mantissaBitsWithoutImplicit : Int)) ≤ x ∧
      (2 : Rat) ^ (e_s + f.mantissaBitsWithoutImplicit) * (2 : Rat) ^ (e_s + f.mantissaBitsWithoutImplicit) ≤ x ∧
      x ≤ (2 : Rat) ^ (e_s + f.mantissaBits) * (2 : Rat) ^ (e_s + f.mantissaBits) ∧
      (2 : Rat) ^ (e_s + f.mantissaBitsWithoutImplicit) ≤ sv ∧ sv ≤ (2 : Rat) ^ (e_s + f.mantissaBits) ∧
      sv = (ksv : Rat) * (2 : Rat) ^ e_s ∧
      (sv ≠ (2 : Rat) ^ (e_s + f.mantissaBitsWithoutImplicit) → Representable f (sv - (2 : Rat) ^ e_s)) ∧
      (sv ≠ (2 : Rat) ^ (e_s + f.mantissaBits) →
        sv ≤ (2 : Rat) ^ (e_s + f.mantissaBits) - (2 : Rat) ^ e_s ∧ Representable f (sv + (2 : Rat) ^ e_s)) := by
  obtain ⟨e_s, hes_lo, _, h2es_lo, hx_ge_sq, hx_lt_sq⟩ := exists_sqrt_ulpExp hx_lo hx_max
  obtain ⟨sv', hvs, hbr⟩ := hs
  have hsv' : s.toRat? = some sv' := by simp [Bits.toRat?, hvs]
  rw [hsv] at hsv'; cases hsv'
  have hlo_rep : Representable f ((2 : Rat) ^ (e_s + f.mantissaBitsWithoutImplicit)) := representable_zpow (by omega) (by
    have := maxFinite_lt_zpow f
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (2 * e_s + 2 * (f.mantissaBitsWithoutImplicit : Int)) < (2 : Rat) ^ (emax f + 1) by grind)
    unfold emax Format.exponentBias at this ⊢; have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega); omega)
  have hhi_rep : Representable f ((2 : Rat) ^ (e_s + f.mantissaBits)) := representable_zpow (by unfold Format.mantissaBits; omega) (by
    have := maxFinite_lt_zpow f
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (2 * e_s + 2 * (f.mantissaBitsWithoutImplicit : Int)) < (2 : Rat) ^ (emax f + 1) by grind)
    unfold Format.mantissaBits emax Format.exponentBias at this ⊢; have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega); omega)
  have hsq_lo : (2 : Rat) ^ (e_s + f.mantissaBitsWithoutImplicit) * (2 : Rat) ^ (e_s + f.mantissaBitsWithoutImplicit) ≤ x := by
    rw [← zpow_add_two, show (e_s + f.mantissaBitsWithoutImplicit) + (e_s + f.mantissaBitsWithoutImplicit) = 2 * e_s + 2 * (f.mantissaBitsWithoutImplicit : Int) by omega]; exact hx_ge_sq
  have hsq_hi : x ≤ (2 : Rat) ^ (e_s + f.mantissaBits) * (2 : Rat) ^ (e_s + f.mantissaBits) := by
    rw [← zpow_add_two, show (e_s + f.mantissaBits) + (e_s + f.mantissaBits) = 2 * e_s + 2 * (f.mantissaBitsWithoutImplicit : Int) + 2 by unfold Format.mantissaBits; omega]
    exact Rat.le_of_lt hx_lt_sq
  have hsv_ge : (2 : Rat) ^ (e_s + f.mantissaBitsWithoutImplicit) ≤ sv := (hbr _ hlo_rep).1 (Or.inr hsq_lo)
  have hsv_le : sv ≤ (2 : Rat) ^ (e_s + f.mantissaBits) := (hbr _ hhi_rep).2 ⟨zpow_nonneg _, hsq_hi⟩
  have hsv_nn := Rat.le_trans (zpow_nonneg _) hsv_ge
  obtain ⟨ksv, hqsv⟩ := representable_mul_zpow_of_ge ⟨s, hsv⟩ hes_lo (Or.inr (Or.inr (by rwa [Rat.abs_of_nonneg hsv_nn])))
  have hk_nn : 0 ≤ ksv := Classical.byContradiction fun hlt => by
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega : ksv ≤ 0)) (zpow_nonneg e_s)
    rw [Rat.intCast_zero, Rat.zero_mul, ← hqsv] at h1; have := zpow_pos (e_s + f.mantissaBitsWithoutImplicit); grind
  refine ⟨e_s, ksv, hes_lo, h2es_lo, hx_ge_sq, hsq_lo, hsq_hi, hsv_ge, hsv_le, hqsv, fun hbot => ?_, fun htop => ?_⟩
  · have hsc : sv - (2 : Rat) ^ e_s = ((ksv - 1 : Int) : Rat) * (2 : Rat) ^ e_s := by rw [hqsv, Rat.intCast_sub, Rat.intCast_one]; grind
    have hk_le : ksv.natAbs ≤ 2 ^ f.mantissaBits := scaled_natAbs_le' (by rw [← hqsv, Rat.abs_of_nonneg hsv_nn, zpow_mul_two_pow']; exact hsv_le)
    have hk_pos : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Int) < ksv := Classical.byContradiction fun hle => by
      have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega : ksv ≤ ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Int))) (zpow_nonneg e_s)
      rw [Rat.intCast_natCast, ← hqsv, zpow_mul_two_pow'] at h1; grind
    have := Nat.one_le_two_pow (n := f.mantissaBitsWithoutImplicit)
    exact hsc ▸ representable_of_scaled hes_lo (by omega) (by
      rw [← hsc, Rat.abs_of_nonneg (by have := zpow_mono (show e_s ≤ e_s + f.mantissaBitsWithoutImplicit by omega); grind)]
      have := NondetFloat.Representable.abs_le_maxFinite ⟨s, hsv⟩; rw [Rat.abs_of_nonneg hsv_nn] at this; have := zpow_pos e_s; grind)
  · have hk_lt : ksv.natAbs < 2 ^ f.mantissaBits := scaled_natAbs_lt' (by rw [← hqsv, Rat.abs_of_nonneg hsv_nn, zpow_mul_two_pow']; grind)
    have hsp1_le : sv + (2 : Rat) ^ e_s ≤ (2 : Rat) ^ (e_s + f.mantissaBits) := by
      have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega : ksv + 1 ≤ (2 ^ f.mantissaBits : Nat))) (zpow_nonneg e_s)
      rw [Rat.intCast_add, Rat.intCast_one, Rat.intCast_natCast, Rat.add_mul, Rat.one_mul, ← hqsv, zpow_mul_two_pow'] at h1; exact h1
    have hsc : sv + (2 : Rat) ^ e_s = ((ksv + 1 : Int) : Rat) * (2 : Rat) ^ e_s := by rw [hqsv, Rat.intCast_add, Rat.intCast_one]; grind
    have hmax_hi := NondetFloat.Representable.abs_le_maxFinite hhi_rep; rw [Rat.abs_of_nonneg (zpow_nonneg _)] at hmax_hi
    exact ⟨by grind, hsc ▸ representable_of_scaled_le hes_lo (by omega)
      (by rw [← hsc, Rat.abs_of_nonneg (by have := zpow_pos e_s; grind)]; exact Rat.le_trans hsp1_le hmax_hi)⟩

/-- **Unconditional faithful-rounding `TwoSqrtFMA` quadratic accuracy (`NondetFloat`, all 6 modes):**
For all `2^(emin + p) ≤ x ≤ maxFinite` (in any standard format with `2 ≤ m ≤ bias - 1`), across all 6
rounding modes: `|(s * s + r) - x| ≤ 4 * (eps f)^2 * x`! -/
theorem twoSqrtFMA_approx_nondet {a : Bits f} {x : Rat}
    (ha : a.toRat? = some x)
    (hx_lo : (2 : Rat) ^ (emin f + f.mantissaBits) ≤ x)
    (hm2 : 2 ≤ f.mantissaBitsWithoutImplicit) :
    twoSqrtFMANondet a fun (s, r) =>
      ∃ sv rv : Rat, s.toRat? = some sv ∧ r.toRat? = some rv ∧
        ((sv * sv + rv) - x).abs ≤ 4 * (eps f * eps f) * x := by
  have hx_pos : 0 < x := by have := zpow_pos (emin f + f.mantissaBits); grind
  have hx_max : x ≤ maxFinite f := by
    have := NondetFloat.Representable.abs_le_maxFinite ⟨a, ha⟩; rwa [Rat.abs_of_nonneg (Rat.le_of_lt hx_pos)] at this
  have := val_pos_of_toRat? ha hx_pos
  dsimp only [twoSqrtFMANondet, wpBind, wpPure]; wp_step; · exact Rat.ne_of_gt hx_pos
  obtain ⟨sv, hvs, hbr⟩ := hr_
  have hsv : r_.toRat? = some sv := by simp [Bits.toRat?, hvs]
  obtain ⟨e_s, ksv, _, h2es_lo, hx_ge_sq, hsq_lo, hsq_hi, hsv_ge, hsv_le, hqsv, hsm1, hsp1⟩ :=
    sqrt_binade_neighbors hx_lo hx_max ⟨sv, hvs, hbr⟩ hsv
  have hpos2 : 0 < (2 : Rat) ^ e_s * (2 : Rat) ^ e_s := Rat.mul_pos (zpow_pos e_s) (zpow_pos e_s)
  have hpow_eq : 2 * (2 : Rat) ^ (e_s + f.mantissaBits) * (2 : Rat) ^ e_s =
      (2 : Rat) ^ (2 * e_s + f.mantissaBitsWithoutImplicit + 2) := by
    rw [Rat.mul_assoc, ← zpow_add_two, ← two_mul_zpow_sub_one (2 * e_s + f.mantissaBitsWithoutImplicit + 2)]
    congr 2; unfold Format.mantissaBits; omega
  have hdiff_lt : (x - sv * sv).abs < (2 : Rat) ^ (2 * e_s + f.mantissaBitsWithoutImplicit + 2) := by
    have hlo_sq : sv * sv - x < 2 * sv * (2 : Rat) ^ e_s := by
      by_cases hbot : sv = (2 : Rat) ^ (e_s + f.mantissaBitsWithoutImplicit)
      · rw [hbot]; have := Rat.mul_pos (zpow_pos (e_s + f.mantissaBitsWithoutImplicit)) (zpow_pos e_s); grind
      · have hsm1_lt : (sv - (2 : Rat) ^ e_s) * (sv - (2 : Rat) ^ e_s) < x := Classical.byContradiction fun hge => by
          have := (hbr _ (hsm1 hbot)).2 ⟨by have := zpow_mono (show e_s ≤ e_s + f.mantissaBitsWithoutImplicit by omega); grind, by grind⟩
          have := zpow_pos e_s; grind
        grind
    have hhi_sq : x - sv * sv < (2 : Rat) ^ (2 * e_s + f.mantissaBitsWithoutImplicit + 2) := by
      by_cases htop : sv = (2 : Rat) ^ (e_s + f.mantissaBits)
      · rw [htop]; have := zpow_pos (2 * e_s + f.mantissaBitsWithoutImplicit + 2); grind
      · have ⟨hsv_le_m1, hsp1_rep⟩ := hsp1 htop
        have hsp1_gt : x < (sv + (2 : Rat) ^ e_s) * (sv + (2 : Rat) ^ e_s) := Classical.byContradiction fun hle => by
          have := (hbr _ hsp1_rep).1 (Or.inr (by grind)); have := zpow_pos e_s; grind
        have := Rat.mul_le_mul_of_nonneg_right (show 2 * sv ≤ 2 * ((2 : Rat) ^ (e_s + f.mantissaBits) - (2 : Rat) ^ e_s) by grind) (zpow_nonneg e_s)
        grind
    have := Rat.mul_le_mul_of_nonneg_right (show 2 * sv ≤ 2 * (2 : Rat) ^ (e_s + f.mantissaBits) by grind) (zpow_nonneg e_s)
    grind [Rat.abs]
  have := toVal hsv; have := bits_val_neg_fin (toVal hsv); wp_step
  obtain ⟨kx_e, hqx_e⟩ := representable_mul_eta ⟨a, ha⟩
  obtain ⟨ks_e, hqs_e⟩ := mul_zpow_of_ge_exp' (q := sv * sv) (e1 := f.minExponent)
    ⟨ksv * ksv, by rw [hqsv, Rat.intCast_mul, show 2 * e_s = e_s + e_s by omega, zpow_add_two]; grind⟩ h2es_lo
  have hkr : (-sv) * sv + x = ((kx_e - ks_e : Int) : Rat) * eta f := by rw [Rat.neg_mul, hqx_e, hqs_e, eta, Rat.intCast_sub]; grind
  have hres_le_4eps : ((-sv) * sv + x).abs ≤ 4 * eps f * x := by
    have h1 : (2 : Rat) ^ (2 * e_s + f.mantissaBitsWithoutImplicit + 2) = 4 * eps f * (2 : Rat) ^ (2 * e_s + 2 * (f.mantissaBitsWithoutImplicit : Int)) := by
      rw [eps, show (4 : Rat) = (2 : Rat) ^ (2 : Int) by decide, Rat.mul_assoc, ← zpow_add_two, ← zpow_add_two]; congr 1; omega
    have := Rat.mul_le_mul_of_nonneg_left hx_ge_sq (show 0 ≤ 4 * eps f by have := eps_pos f; grind)
    grind [Rat.abs]
  have hres_max : ((-sv) * sv + x).abs ≤ maxFinite f := by
    have h4eps : 4 * eps f ≤ 1 := by
      rw [eps, show (4 : Rat) = (2 : Rat) ^ (2 : Int) by decide, ← zpow_add_two]
      simpa using zpow_mono (show (2 : Int) + -(f.mantissaBitsWithoutImplicit : Int) ≤ 0 by omega)
    have := Rat.mul_le_mul_of_nonneg_right h4eps (Rat.le_of_lt hx_pos); grind
  obtain ⟨rv, hrv, herr_r⟩ := rounds_err_le_eps_of_quantum (hkr ▸ hres_max) (hkr ▸ hr_)
  rw [← hkr] at herr_r
  have := Rat.mul_le_mul_of_nonneg_left hres_le_4eps (Rat.le_of_lt (eps_pos f))
  exact ⟨sv, rv, hsv, hrv, by rw [show (sv * sv + rv) - x = rv - ((-sv) * sv + x) by grind]; grind⟩

/-- **Exact `TwoSqrtFMA` under `NearestSqrtRounds` (RNE & RNA):**
Whenever `x = 0` or `2^(emin f + f.mantissaBits) ≤ x` (for any format with `m ≤ bias - 1`),
`s := sqrt a; r := fma s.neg s a` is **100% EXACT (`s * s + r = a`)**! -/
theorem twoSqrtFMA_exact_nearest {a : Bits f} {x : Rat}
    (ha : a.toRat? = some x)
    (hx : x = 0 ∨ (2 : Rat) ^ (emin f + f.mantissaBits) ≤ x) :
    twoSqrtFMANearest a fun (s, r) =>
      ∃ sv rv : Rat, s.toRat? = some sv ∧ r.toRat? = some rv ∧ sv * sv + rv = x := by
  dsimp only [twoSqrtFMANearest, wpBind, wpPure]
  rcases hx with rfl | hx_lo
  · unfold Nearest.sqrt Nearest.realize; rw [toVal ha]; simp only [Val.sqrt, ↓reduceIte]; intro s hs
    have hs0 : s.toRat? = some 0 := NondetFloat.Rounds.exact (representable_zero f) hs.1
    exact Nearest.fma_exact (bits_toRat?_neg hs0) hs0 ha (by grind) (representable_zero f) fun r hr => ⟨0, 0, hs0, hr, by grind⟩
  · have hx_pos : 0 < x := by have := zpow_pos (emin f + f.mantissaBits); grind
    have hx_max : x ≤ maxFinite f := by
      have := NondetFloat.Representable.abs_le_maxFinite ⟨a, ha⟩; rwa [Rat.abs_of_nonneg (Rat.le_of_lt hx_pos)] at this
    unfold Nearest.sqrt Nearest.realize; rw [val_pos_of_toRat? ha hx_pos]
    simp only [Val.sqrt, Rat.ne_of_gt hx_pos, ↓reduceIte, Bool.false_eq_true]; intro s hs
    obtain ⟨sv, hvs, hbr⟩ := hs.1
    have hsv : s.toRat? = some sv := by simp [Bits.toRat?, hvs]
    obtain ⟨e_s, ksv, _, h2es_lo, hx_ge_sq, hsq_lo, hsq_hi, hsv_ge, hsv_le, hqsv, hsm1, hsp1⟩ :=
      sqrt_binade_neighbors hx_lo hx_max hs.1 hsv
    obtain ⟨kx_2, hqx_2⟩ := representable_mul_zpow_of_ge ⟨a, ha⟩ h2es_lo (Or.inr (Or.inr (by
      rw [Rat.abs_of_nonneg (Rat.le_of_lt hx_pos)]; exact Rat.le_trans (zpow_mono (by omega)) hx_ge_sq)))
    have hres_eq : x - sv * sv = ((kx_2 - ksv * ksv : Int) : Rat) * (2 : Rat) ^ (2 * e_s) := by
      rw [hqx_2, hqsv, Rat.intCast_sub, Rat.intCast_mul, show 2 * e_s = e_s + e_s by omega, zpow_add_two]; grind
    have hres_lt : (x - sv * sv).abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (2 * e_s) := by
      rw [show ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (2 * e_s) = (2 : Rat) ^ (e_s + f.mantissaBits) * (2 : Rat) ^ e_s by
        rw [zpow_mul_two_pow', ← zpow_add_two]; congr 1; omega]
      have hpos2 : 0 < (2 : Rat) ^ e_s * (2 : Rat) ^ e_s := Rat.mul_pos (zpow_pos e_s) (zpow_pos e_s)
      have hlo_bound : sv * sv - x < (2 : Rat) ^ (e_s + f.mantissaBits) * (2 : Rat) ^ e_s := by
        by_cases hbot : sv = (2 : Rat) ^ (e_s + f.mantissaBitsWithoutImplicit)
        · rw [hbot]; have := Rat.mul_pos (zpow_pos (e_s + f.mantissaBits)) (zpow_pos e_s); grind
        · have hnear := (hs.2 sv hsv _ (hsm1 hbot) (by have := zpow_mono (show e_s ≤ e_s + f.mantissaBitsWithoutImplicit by omega); grind)).1
            (by have := zpow_pos e_s; grind)
          have := Rat.mul_le_mul_of_nonneg_right hsv_le (zpow_nonneg e_s); grind
      have hhi_bound : x - sv * sv < (2 : Rat) ^ (e_s + f.mantissaBits) * (2 : Rat) ^ e_s := by
        by_cases htop : sv = (2 : Rat) ^ (e_s + f.mantissaBits)
        · rw [htop]; have := Rat.mul_pos (zpow_pos (e_s + f.mantissaBits)) (zpow_pos e_s); grind
        · have ⟨hsv_le_m1, hsp1_rep⟩ := hsp1 htop
          have hnear := (hs.2 sv hsv _ hsp1_rep (by have := Rat.le_trans (zpow_nonneg _) hsv_ge; have := zpow_pos e_s; grind)).2
            (by have := zpow_pos e_s; grind)
          have := Rat.mul_le_mul_of_nonneg_right hsv_le_m1 (zpow_nonneg e_s); grind
      grind [Rat.abs]
    have hmax_res : (x - sv * sv).abs ≤ maxFinite f := by
      have : ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (2 * e_s) ≤ x := by
        rw [zpow_mul_two_pow']
        have := zpow_mono (show 2 * e_s + f.mantissaBits ≤ 2 * e_s + 2 * (f.mantissaBitsWithoutImplicit : Int) by unfold Format.mantissaBits; have := f.hm; omega)
        grind
      grind
    exact Nearest.fma_exact (bits_toRat?_neg hsv) hsv ha (show (-sv) * sv + x = x - sv * sv by grind)
      (hres_eq ▸ representable_of_scaled h2es_lo (scaled_natAbs_lt' (hres_eq ▸ hres_lt)) (by rwa [← hres_eq]))
      fun r hr => ⟨sv, x - sv * sv, hsv, hr, by grind⟩

/-! ## 4. Veltkamp Splitting & Dekker's No-FMA `TwoProd` (`NearestRounds`, RNE & RNA) -/

/-- **Veltkamp's Splitting (`NearestRounds`, RNE & RNA):**
For any format `f` (`m ≥ 2`) and normal float `a = k * 2^e_a` with no overflow in `(2^s + 1) * a`
(`e_a + m + s + 1 ≤ emax f`, where `s = (p + 1) / 2`), `veltkampSplitNearest cBit a` produces
`(a_hi, a_lo)` with:
- `a_hi + a_lo = a` (100% EXACT!)
- `a_hi = k_hi * 2^(e_a + s)` with `|k_hi| ≤ 2^(p - s)`
- `a_lo = k_lo * 2^e_a` with `|k_lo| ≤ 2^(s - 1)`! -/
theorem veltkampSplit_exact_nearest {cBit a : Bits f} {x : Rat} {kx ex : Int}
    (hc : cBit.toRat? = some (veltkampConst f))
    (ha : a.toRat? = some x)
    (hx : x = (kx : Rat) * (2 : Rat) ^ ex)
    (hex_lo : f.minExponent ≤ ex)
    (hkx_ge : 2 ^ f.mantissaBitsWithoutImplicit ≤ kx.natAbs)
    (hkx_lt : kx.natAbs < 2 ^ f.mantissaBits)
    (hno_ovf : ex + (f.mantissaBitsWithoutImplicit : Int) + (veltkampShift f : Int) + 1 ≤ emax f) :
    veltkampSplitNearest cBit a fun (a_hi, a_lo) =>
      ∃ (x_hi x_lo : Rat) (k_hi k_lo : Int),
        a_hi.toRat? = some x_hi ∧ a_lo.toRat? = some x_lo ∧
        x_hi + x_lo = x ∧
        x_hi = (k_hi : Rat) * (2 : Rat) ^ (ex + veltkampShift f) ∧
        k_hi.natAbs ≤ 2 ^ (f.mantissaBits - veltkampShift f) ∧
        x_lo = (k_lo : Rat) * (2 : Rat) ^ ex ∧
        k_lo.natAbs ≤ 2 ^ (veltkampShift f - 1) := by
  let s := veltkampShift f
  have hs_ge1 : 1 ≤ s := by dsimp [s, veltkampShift]; unfold Format.mantissaBits; have := f.hm; omega
  have hs_le_m : s ≤ f.mantissaBitsWithoutImplicit := by dsimp [s, veltkampShift]; unfold Format.mantissaBits; have := f.hm; omega
  have hps_lt_p : 2 ^ (f.mantissaBits - s) < 2 ^ f.mantissaBits := Nat.pow_lt_pow_right (by omega) (by unfold Format.mantissaBits; omega)
  have hsm1_lt_p : 2 ^ (s - 1) < 2 ^ f.mantissaBits := Nat.pow_lt_pow_right (by omega) (by unfold Format.mantissaBits; omega)
  have hx_ge := scaled_abs_ge_m' hx hkx_ge
  have hx_lt := scaled_abs_lt_p' hx hkx_lt
  have hx_le_top : x.abs ≤ ((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ ex := by
    rw [hx, rat_abs_scaled']; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg ex)
  have hCx_eq : veltkampConst f * x = (2 : Rat) ^ (s : Int) * x + x := by
    rw [veltkampConst, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, nat_two_pow_eq_zpow, Rat.add_mul, Rat.one_mul]
  have hC_nn : 0 ≤ veltkampConst f := by unfold veltkampConst; exact Rat.natCast_nonneg
  have hCx_ge : (2 : Rat) ^ ((ex + s) + f.mantissaBitsWithoutImplicit) ≤ (veltkampConst f * x).abs := by
    rw [rat_abs_mul, Rat.abs_of_nonneg hC_nn, show (2 : Rat) ^ ((ex + s) + f.mantissaBitsWithoutImplicit) =
      (2 : Rat) ^ (s : Int) * (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) by rw [← zpow_add_two]; congr 1; omega]
    have h2 : (2 : Rat) ^ (s : Int) ≤ veltkampConst f := by rw [veltkampConst, Rat.natCast_add, nat_two_pow_eq_zpow]; grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hx_ge (zpow_nonneg _)) (Rat.mul_le_mul_of_nonneg_right h2 (by grind [Rat.abs]))
  have hC_le : veltkampConst f ≤ (2 : Rat) ^ ((s + 1 : Nat) : Int) := by
    rw [veltkampConst, ← nat_two_pow_eq_zpow]; apply Rat.natCast_le_natCast.mpr
    dsimp [s]; rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := veltkampShift f); omega
  have hCx_lt_top : (veltkampConst f * x).abs < (2 : Rat) ^ ((ex + s + 1) + f.mantissaBits) := by
    rw [rat_abs_mul, Rat.abs_of_nonneg hC_nn]
    have h2 := Rat.mul_le_mul_of_nonneg_right hC_le (show 0 ≤ x.abs by grind [Rat.abs])
    have h3 := Rat.mul_lt_mul_of_pos_left hx_lt (zpow_pos (s + 1 : Nat))
    rw [← zpow_add_two, show ((s + 1 : Nat) : Int) + (ex + f.mantissaBits) = (ex + s + 1) + f.mantissaBits by omega] at h3; grind
  have hCx_max : (veltkampConst f * x).abs ≤ maxFinite f := by
    rw [rat_abs_mul, Rat.abs_of_nonneg hC_nn, maxFinite]
    have h2 := Rat.mul_le_mul_of_nonneg_right hC_le (show 0 ≤ x.abs by grind [Rat.abs])
    have h3 := Rat.mul_le_mul_of_nonneg_left hx_le_top (zpow_nonneg (s + 1 : Nat))
    have h4 : (2 : Rat) ^ ((s + 1 : Nat) : Int) * (((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ ex) =
        ((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ (ex + s + 1) := by
      rw [← Rat.mul_assoc, Rat.mul_comm ((2 : Rat) ^ ((s + 1 : Nat) : Int)), Rat.mul_assoc, ← zpow_add_two]; congr 2; omega
    exact Rat.le_trans h2 (Rat.le_trans h3 (by rw [h4]; exact Rat.mul_le_mul_of_nonneg_left (zpow_mono (by omega)) Rat.natCast_nonneg))
  dsimp only [veltkampSplitNearest, wpBind, wpPure]
  wp_step using Nearest.mul_intro hc ha; intro c hc_rnd
  obtain ⟨cv, hcv, _, _, herr_c⟩ := Nearest.rounds_err_le_half_zpow (e := ex + s + 1) (by omega) (by omega) hCx_max (Rat.le_of_lt hCx_lt_top) hc_rnd
  have herr_c' : (cv - veltkampConst f * x).abs ≤ (2 : Rat) ^ (ex + s) := by simpa [show (ex + s + 1) - 1 = ex + s by omega] using herr_c
  have hpow_c_rep : Representable f ((2 : Rat) ^ ((ex + s) + f.mantissaBitsWithoutImplicit)) := representable_zpow (by omega) (by omega)
  have hcv_ge := rounds_abs_ge_of_rep' hpow_c_rep (zpow_nonneg _) hCx_ge hCx_max hc_rnd.1 cv hcv
  obtain ⟨kcv, hqcv⟩ := representable_mul_zpow_of_ge ⟨c, hcv⟩ (by omega) (Or.inr (Or.inr hcv_ge))
  have h2sx_scale : (2 : Rat) ^ (s : Int) * (2 : Rat) ^ ex = (2 : Rat) ^ (ex + s) := by rw [← zpow_add_two]; congr 1; omega
  have hcx_le : (cv - x).abs ≤ (2 : Rat) ^ ((ex + s) + f.mantissaBits) := by
    have h2sx : ((2 : Rat) ^ (s : Int) * x).abs ≤ ((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ (ex + s) := by
      rw [rat_abs_mul, Rat.abs_of_nonneg (zpow_nonneg _)]
      have h1 := Rat.mul_le_mul_of_nonneg_left hx_le_top (zpow_nonneg s)
      have : (2 : Rat) ^ (s : Int) * (((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ ex) =
          ((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ (ex + s) := by
        rw [← Rat.mul_assoc, Rat.mul_comm ((2 : Rat) ^ (s : Int)), Rat.mul_assoc, h2sx_scale]
      rwa [this] at h1
    have htop1 : ((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ (ex + s) + (2 : Rat) ^ (ex + s) = (2 : Rat) ^ ((ex + s) + f.mantissaBits) := by
      have := Nat.one_le_two_pow (n := f.mantissaBits)
      have h2 : ((2 ^ f.mantissaBits - 1 : Nat) : Rat) + 1 = ((2 ^ f.mantissaBits : Nat) : Rat) := by
        rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add]; congr 1; omega
      rw [← zpow_mul_two_pow' f.mantissaBits (ex + s), ← h2, Rat.add_mul, Rat.one_mul]
    rw [show cv - x = (2 : Rat) ^ (s : Int) * x + (cv - veltkampConst f * x) by grind]; grind [Rat.abs]
  have hcx_ge : (2 : Rat) ^ ((ex + s) + f.mantissaBitsWithoutImplicit) ≤ (cv - x).abs := by
    by_cases hx_pow : kx.natAbs = 2 ^ f.mantissaBitsWithoutImplicit
    · have hCx_rep : Representable f (veltkampConst f * x) := by
        have h2s1_lt : 2 ^ s + 1 < 2 ^ f.mantissaBits := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) hs_le_m
          have : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
          have := Nat.one_lt_two_pow (n := f.mantissaBitsWithoutImplicit) (by have := f.hm; omega); omega
        rw [← representable_abs_iff, rat_abs_mul, Rat.abs_of_nonneg hC_nn, hx, rat_abs_scaled', hx_pow, zpow_mul_two_pow', veltkampConst]
        have h1 : ((2 ^ s + 1 : Nat) : Rat) * (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) =
            (((2 ^ s + 1 : Nat) : Int) : Rat) * (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) := by rw [Rat.intCast_natCast]
        exact h1 ▸ representable_of_scaled (k := ((2 ^ s + 1 : Nat) : Int)) (by omega) (by rw [Int.natAbs_natCast]; exact h2s1_lt)
          (by rw [← h1, Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (zpow_nonneg _))]
              rw [rat_abs_mul, Rat.abs_of_nonneg hC_nn, hx, rat_abs_scaled', hx_pow, zpow_mul_two_pow', veltkampConst] at hCx_max; exact hCx_max)
      have hEq := NondetFloat.Rounds.exact hCx_rep hc_rnd.1; rw [hcv] at hEq; cases hEq
      rw [show veltkampConst f * x - x = (2 : Rat) ^ (s : Int) * x by grind, rat_abs_mul, Rat.abs_of_nonneg (zpow_nonneg _),
        show (2 : Rat) ^ ((ex + s) + f.mantissaBitsWithoutImplicit) = (2 : Rat) ^ (s : Int) * (2 : Rat) ^ (ex + f.mantissaBitsWithoutImplicit) by
          rw [← zpow_add_two]; congr 1; omega]
      exact Rat.mul_le_mul_of_nonneg_left hx_ge (zpow_nonneg _)
    · have h2sx_ge : (2 : Rat) ^ ((ex + s) + f.mantissaBitsWithoutImplicit) + (2 : Rat) ^ (ex + s) ≤ ((2 : Rat) ^ (s : Int) * x).abs := by
        rw [rat_abs_mul, Rat.abs_of_nonneg (zpow_nonneg _), hx, rat_abs_scaled', ← Rat.mul_assoc, Rat.mul_comm ((2 : Rat) ^ (s : Int)), Rat.mul_assoc, h2sx_scale]
        have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 2 ^ f.mantissaBitsWithoutImplicit + 1 ≤ kx.natAbs)) (zpow_nonneg (ex + s))
        rwa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, zpow_mul_two_pow'] at h2
      rw [show cv - x = (2 : Rat) ^ (s : Int) * x + (cv - veltkampConst f * x) by grind]; grind [Rat.abs]
  have hcx_max : (cv - x).abs ≤ maxFinite f :=
    Rat.le_trans hcx_le (zpow_le_maxFinite' (by unfold Format.mantissaBits; omega) (by unfold Format.mantissaBits; omega))
  refine Nearest.sub_intro hcv ha fun t ht => ?_
  obtain ⟨tv, htv, _, _, herr_t⟩ := Nearest.rounds_err_le_half_zpow (e := ex + s) (by omega) (by omega) hcx_max hcx_le ht
  have htv_ge := rounds_abs_ge_of_rep' hpow_c_rep (zpow_nonneg _) hcx_ge hcx_max ht.1 tv htv
  obtain ⟨ktv, hqtv⟩ := representable_mul_zpow_of_ge ⟨t, htv⟩ (by omega) (Or.inr (Or.inr htv_ge))
  have hhi_sc : cv - tv = ((kcv - ktv : Int) : Rat) * (2 : Rat) ^ (ex + s) := by rw [hqcv, hqtv, Rat.intCast_sub]; grind
  have hhi_err : ((cv - tv) - x).abs ≤ (2 : Rat) ^ (ex + s - 1) := by simpa [show (cv - tv) - x = -(tv - (cv - x)) by grind, Rat.abs_neg] using herr_t
  have hk_hi_le : (kcv - ktv).natAbs ≤ 2 ^ (f.mantissaBits - s) := by
    have hlt_plus : (cv - tv).abs < ((2 ^ (f.mantissaBits - s) + 1 : Nat) : Rat) * (2 : Rat) ^ (ex + s) := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, zpow_mul_two_pow',
        show (ex + s) + ((f.mantissaBits - s : Nat) : Int) = ex + f.mantissaBits by unfold Format.mantissaBits; omega]
      have := zpow_mono (show ex + s - 1 ≤ ex + s by omega); grind [Rat.abs]
    have := scaled_natAbs_lt' (hhi_sc ▸ hlt_plus); omega
  have hhi_le : (cv - tv).abs ≤ (2 : Rat) ^ (ex + f.mantissaBits) := by
    rw [hhi_sc, rat_abs_scaled', show ex + f.mantissaBits = (ex + s) + ((f.mantissaBits - s : Nat) : Int) by unfold Format.mantissaBits; omega, ← zpow_mul_two_pow' (f.mantissaBits - s) (ex + s)]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk_hi_le) (zpow_nonneg _)
  have hrep_hi : Representable f (cv - tv) := hhi_sc ▸ representable_of_scaled (by omega) (by omega)
    (by rw [← hhi_sc]; exact Rat.le_trans hhi_le (zpow_le_maxFinite' (by unfold Format.mantissaBits; omega) (by unfold Format.mantissaBits; omega)))
  obtain ⟨k_hi_ex, hhi_ex⟩ := mul_zpow_of_ge_exp' (e1 := ex) ⟨kcv - ktv, hhi_sc⟩ (by omega)
  have hlo_sc : x - (cv - tv) = ((kx - k_hi_ex : Int) : Rat) * (2 : Rat) ^ ex := by rw [hx, hhi_ex, Rat.intCast_sub]; grind
  have hlo_le : (x - (cv - tv)).abs ≤ ((2 ^ (s - 1) : Nat) : Rat) * (2 : Rat) ^ ex := by
    rw [zpow_mul_two_pow', show ex + ((s - 1 : Nat) : Int) = ex + s - 1 by omega]
    simpa [show x - (cv - tv) = -((cv - tv) - x) by grind, Rat.abs_neg] using hhi_err
  have hk_lo_le : (kx - k_hi_ex).natAbs ≤ 2 ^ (s - 1) := scaled_natAbs_le' (hlo_sc ▸ hlo_le)
  have hrep_lo : Representable f (x - (cv - tv)) := hlo_sc ▸ representable_of_scaled hex_lo (by omega)
    (by rw [← hlo_sc]; exact Rat.le_trans (by simpa [show x - (cv - tv) = -((cv - tv) - x) by grind, Rat.abs_neg] using hhi_err)
          (zpow_le_maxFinite' (by omega) (by omega)))
  exact Nearest.sub_exact hcv htv rfl hrep_hi fun _ ha_hi =>
    Nearest.sub_exact ha ha_hi rfl hrep_lo fun _ ha_lo =>
      ⟨cv - tv, x - (cv - tv), kcv - ktv, kx - k_hi_ex, ha_hi, ha_lo, by grind, hhi_sc, hk_hi_le, hlo_sc, hk_lo_le⟩

private theorem dekker_cross_prod {u v : Rat} {k l eu ev : Int}
    (hu : u = (k : Rat) * (2 : Rat) ^ eu) (hv : v = (l : Rat) * (2 : Rat) ^ ev)
    (hkl : (k * l).natAbs ≤ 2 ^ (f.mantissaBits - 1))
    (he_lo : f.minExponent ≤ eu + ev) (he_hi : eu + ev + (f.mantissaBits - 1 : Nat) ≤ emax f) :
    u * v = ((k * l : Int) : Rat) * (2 : Rat) ^ (eu + ev) ∧
    (u * v).abs ≤ (2 : Rat) ^ (eu + ev + f.mantissaBitsWithoutImplicit) ∧
    Representable f (u * v) := by
  have hsc : u * v = ((k * l : Int) : Rat) * (2 : Rat) ^ (eu + ev) := by rw [hu, hv, Rat.intCast_mul, zpow_add_two]; grind
  have hlt : (k * l).natAbs < 2 ^ f.mantissaBits :=
    Nat.lt_of_le_of_lt hkl (Nat.pow_lt_pow_right (by omega) (by unfold Format.mantissaBits; omega))
  have habs : (u * v).abs ≤ (2 : Rat) ^ (eu + ev + f.mantissaBitsWithoutImplicit) := by
    rw [hsc, rat_abs_scaled', show eu + ev + f.mantissaBitsWithoutImplicit = (eu + ev) + ((f.mantissaBits - 1 : Nat) : Int) by unfold Format.mantissaBits; omega, ← zpow_mul_two_pow']
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hkl) (zpow_nonneg _)
  exact ⟨hsc, habs, hsc ▸ representable_of_scaled he_lo hlt (by
    rw [← hsc]; exact Rat.le_trans habs (zpow_le_maxFinite' (by omega) (by unfold Format.mantissaBits at he_hi; omega)))⟩

private theorem dekker_post_split {p a_hi a_lo b_hi b_lo : Bits f}
    {x y pv x_hi x_lo y_hi y_lo : Rat} {ex ey ep kpv k1 k2 l1 l2 : Int}
    (hm3 : 3 ≤ f.mantissaBitsWithoutImplicit)
    (hpv : p.toRat? = some pv)
    (ha_hi : a_hi.toRat? = some x_hi) (ha_lo : a_lo.toRat? = some x_lo)
    (hb_hi : b_hi.toRat? = some y_hi) (hb_lo : b_lo.toRat? = some y_lo)
    (hx_split : x_hi + x_lo = x) (hy_split : y_hi + y_lo = y)
    (hx_hi : x_hi = (k1 : Rat) * (2 : Rat) ^ (ex + veltkampShift f))
    (hk1_le : k1.natAbs ≤ 2 ^ (f.mantissaBits - veltkampShift f))
    (hx_lo : x_lo = (k2 : Rat) * (2 : Rat) ^ ex)
    (hk2_le : k2.natAbs ≤ 2 ^ (veltkampShift f - 1))
    (hy_hi : y_hi = (l1 : Rat) * (2 : Rat) ^ (ey + veltkampShift f))
    (hl1_le : l1.natAbs ≤ 2 ^ (f.mantissaBits - veltkampShift f))
    (hy_lo : y_lo = (l2 : Rat) * (2 : Rat) ^ ey)
    (hl2_le : l2.natAbs ≤ 2 ^ (veltkampShift f - 1))
    (he_sum : f.minExponent ≤ ex + ey)
    (hno_ovf_prod : ex + ey + 2 * (f.mantissaBits : Int) ≤ emax f)
    (hep_lo : f.minExponent ≤ ep)
    (hep_ge_m : ex + ey + f.mantissaBitsWithoutImplicit ≤ ep)
    (hep_le_p : ep ≤ ex + ey + f.mantissaBits)
    (hqpv : pv = (kpv : Rat) * (2 : Rat) ^ ep)
    (herr_p_half : (pv - x * y).abs ≤ (2 : Rat) ^ (ep - 1))
    (hrep_res : Representable f (x * y - pv)) :
    (wpBind (Nearest.mul a_hi b_hi) fun t1 =>
     wpBind (Nearest.sub t1 p) fun t2 =>
     wpBind (Nearest.mul a_hi b_lo) fun t3 =>
     wpBind (Nearest.add t2 t3) fun t4 =>
     wpBind (Nearest.mul a_lo b_hi) fun t5 =>
     wpBind (Nearest.add t4 t5) fun t6 =>
     wpBind (Nearest.mul a_lo b_lo) fun t7 =>
     wpBind (Nearest.add t6 t7) fun e =>
     wpPure (p, e))
      (fun (p', e) => ∃ pv' ev : Rat, p'.toRat? = some pv' ∧ e.toRat? = some ev ∧ pv' + ev = x * y) := by
  let s := veltkampShift f
  have hs_ge2 : 2 ≤ s := by dsimp [s, veltkampShift]; unfold Format.mantissaBits; omega
  have hs_le_m1 : s + 1 ≤ f.mantissaBitsWithoutImplicit := by dsimp [s, veltkampShift]; unfold Format.mantissaBits; omega
  have h2s_ge_p : f.mantissaBits ≤ 2 * s := by dsimp [s, veltkampShift]; unfold Format.mantissaBits; omega
  have h2ps_le_p : 2 * (f.mantissaBits - s) ≤ f.mantissaBits := by dsimp [s, veltkampShift]; unfold Format.mantissaBits; omega
  have h2sm1_lt_p : 2 * (s - 1) < f.mantissaBits := by dsimp [s, veltkampShift]; unfold Format.mantissaBits; omega
  have ht1_sc : x_hi * y_hi = ((k1 * l1 : Int) : Rat) * (2 : Rat) ^ (ex + ey + 2 * (s : Int)) := by
    rw [hx_hi, hy_hi, Rat.intCast_mul]
    have hpow : (2 : Rat) ^ (ex + veltkampShift f) * (2 : Rat) ^ (ey + veltkampShift f) =
        (2 : Rat) ^ (ex + ey + 2 * (s : Int)) := by
      rw [← zpow_add_two]; congr 1; dsimp [s]; omega
    grind
  have hk1l1_tight : (k1 * l1).natAbs ≤ 2 ^ (2 * (f.mantissaBits - s)) := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hk1_le hl1_le) (by rw [← Nat.pow_add, ← Nat.two_mul]; exact Nat.le_refl _)
  have hk1l1_le : (k1 * l1).natAbs ≤ 2 ^ f.mantissaBits := Nat.le_trans hk1l1_tight (Nat.pow_le_pow_right (by omega) h2ps_le_p)
  have hrep_t1 : Representable f (x_hi * y_hi) := ht1_sc ▸ representable_of_scaled_le (by omega) hk1l1_le (by
    rw [rat_abs_scaled']
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk1l1_tight) (zpow_nonneg (ex + ey + 2 * (s : Int)))
    rw [zpow_mul_two_pow'] at h1
    exact Rat.le_trans h1 (zpow_le_maxFinite' (by omega) (by unfold Format.mantissaBits at hno_ovf_prod ⊢; omega)))
  have hcross {k l : Int} (hk : k.natAbs ≤ 2 ^ (f.mantissaBits - s)) (hl : l.natAbs ≤ 2 ^ (s - 1)) :
      (k * l).natAbs ≤ 2 ^ (f.mantissaBits - 1) := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hk hl) (by rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by omega); unfold Format.mantissaBits; omega)
  have ⟨ht3_sc, ht3_abs_le, hrep_t3⟩ := dekker_cross_prod (f := f) hx_hi hy_lo (hcross hk1_le hl2_le) (by omega) (by unfold Format.mantissaBits at hno_ovf_prod ⊢; omega)
  have ⟨ht5_sc, ht5_abs_le, hrep_t5⟩ := dekker_cross_prod (f := f) hx_lo hy_hi (by rw [Int.mul_comm]; exact hcross hl1_le hk2_le) (by omega) (by unfold Format.mantissaBits at hno_ovf_prod ⊢; omega)
  rw [show (ex + (veltkampShift f : Int)) + ey = ex + ey + (s : Int) by dsimp [s]; omega] at ht3_sc ht3_abs_le
  rw [show ex + (ey + (veltkampShift f : Int)) = ex + ey + (s : Int) by dsimp [s]; omega] at ht5_sc ht5_abs_le
  have ht7_sc : x_lo * y_lo = ((k2 * l2 : Int) : Rat) * (2 : Rat) ^ (ex + ey) := by rw [hx_lo, hy_lo, Rat.intCast_mul, zpow_add_two]; grind
  have hk2l2_le : (k2 * l2).natAbs ≤ 2 ^ (2 * (s - 1)) := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hk2_le hl2_le) (by rw [← Nat.pow_add, ← Nat.two_mul]; exact Nat.le_refl _)
  have ht7_abs_le : (x_lo * y_lo).abs ≤ (2 : Rat) ^ (ex + ey + 2 * (s : Int) - 2) := by
    rw [ht7_sc, rat_abs_scaled', show ex + ey + 2 * (s : Int) - 2 = (ex + ey) + ((2 * (s - 1) : Nat) : Int) by omega, ← zpow_mul_two_pow']
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk2l2_le) (zpow_nonneg _)
  have hrep_t7 : Representable f (x_lo * y_lo) := ht7_sc ▸ representable_of_scaled he_sum
    (Nat.lt_of_le_of_lt hk2l2_le (Nat.pow_lt_pow_right (by omega) h2sm1_lt_p))
    (by rw [← ht7_sc]; exact Rat.le_trans ht7_abs_le (zpow_le_maxFinite' (by omega) (by unfold Format.mantissaBits at hno_ovf_prod; omega)))
  have hxy_expand : x * y = x_hi * y_hi + x_hi * y_lo + x_lo * y_hi + x_lo * y_lo := by rw [← hx_split, ← hy_split]; grind
  have hres_half : (x * y - pv).abs ≤ (2 : Rat) ^ (ep - 1) := by simpa [show x * y - pv = -(pv - x * y) by grind, Rat.abs_neg] using herr_p_half
  obtain ⟨kt1_ep, hqt1_ep⟩ := mul_zpow_of_ge_exp' (e1 := ep) ⟨k1 * l1, ht1_sc⟩ (by omega)
  have ht2_sc : x_hi * y_hi - pv = ((kt1_ep - kpv : Int) : Rat) * (2 : Rat) ^ ep := by rw [hqt1_ep, hqpv, Rat.intCast_sub]; grind
  have ht2_lt : (x_hi * y_hi - pv).abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ ep := by
    rw [zpow_mul_two_pow', show x_hi * y_hi - pv = (x * y - pv) - (x_hi * y_lo + x_lo * y_hi + x_lo * y_lo) by grind]
    have := zpow_mono (show ep - 1 ≤ ep + f.mantissaBitsWithoutImplicit - 2 by omega)
    have := zpow_mono (show ex + ey + (s : Int) + f.mantissaBitsWithoutImplicit ≤ ep + f.mantissaBitsWithoutImplicit - 1 by omega)
    have := zpow_mono (show ex + ey + 2 * (s : Int) - 2 ≤ ep + f.mantissaBitsWithoutImplicit - 2 by omega)
    have h4 := two_mul_zpow_sub_one (ep + f.mantissaBitsWithoutImplicit - 1); rw [show ep + f.mantissaBitsWithoutImplicit - 1 - 1 = ep + f.mantissaBitsWithoutImplicit - 2 by omega] at h4
    have h5 := two_mul_zpow_sub_one (ep + f.mantissaBitsWithoutImplicit)
    have h6 := two_mul_zpow_sub_one (ep + f.mantissaBits); rw [show ep + f.mantissaBits - 1 = ep + f.mantissaBitsWithoutImplicit by unfold Format.mantissaBits; omega] at h6
    have := zpow_pos (ep + f.mantissaBitsWithoutImplicit - 1); grind [Rat.abs]
  have hrep_t2 : Representable f (x_hi * y_hi - pv) := ht2_sc ▸ representable_of_scaled hep_lo (scaled_natAbs_lt' (ht2_sc ▸ ht2_lt))
    (by rw [← ht2_sc]; exact Rat.le_trans (Rat.le_of_lt ht2_lt) (by rw [zpow_mul_two_pow']; exact zpow_le_maxFinite' (by unfold Format.mantissaBits; omega) (by unfold Format.mantissaBits at hep_le_p hno_ovf_prod ⊢; omega)))
  obtain ⟨kt2_s, hqt2_s⟩ := mul_zpow_of_ge_exp' (e1 := ex + ey + s) ⟨kt1_ep - kpv, ht2_sc⟩ (by omega)
  have ht4_sc : (x_hi * y_hi - pv) + x_hi * y_lo = ((kt2_s + k1 * l2 : Int) : Rat) * (2 : Rat) ^ (ex + ey + s) := by rw [hqt2_s, ht3_sc, Rat.intCast_add]; grind
  have ht4_lt : ((x_hi * y_hi - pv) + x_hi * y_lo).abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (ex + ey + s) := by
    rw [zpow_mul_two_pow', show (x_hi * y_hi - pv) + x_hi * y_lo = (x * y - pv) - (x_lo * y_hi + x_lo * y_lo) by grind]
    have := zpow_mono (show ep - 1 ≤ ex + ey + f.mantissaBitsWithoutImplicit + s - 2 by unfold Format.mantissaBits at hep_le_p; omega)
    have := zpow_mono (show ex + ey + 2 * (s : Int) - 2 ≤ ex + ey + f.mantissaBitsWithoutImplicit + s - 2 by omega)
    have h4 := two_mul_zpow_sub_one (ex + ey + f.mantissaBitsWithoutImplicit + s - 1); rw [show ex + ey + f.mantissaBitsWithoutImplicit + s - 1 - 1 = ex + ey + f.mantissaBitsWithoutImplicit + s - 2 by omega] at h4
    have h5 := two_mul_zpow_sub_one (ex + ey + f.mantissaBitsWithoutImplicit + s)
    have h6 := two_mul_zpow_sub_one (ex + ey + (s : Int) + f.mantissaBits); rw [show ex + ey + (s : Int) + f.mantissaBits - 1 = ex + ey + f.mantissaBitsWithoutImplicit + s by unfold Format.mantissaBits; omega] at h6
    have := zpow_pos (ex + ey + f.mantissaBitsWithoutImplicit + s - 1)
    rw [show ex + ey + (s : Int) + f.mantissaBitsWithoutImplicit = ex + ey + f.mantissaBitsWithoutImplicit + s by omega] at ht5_abs_le
    grind [Rat.abs]
  have hrep_t4 : Representable f ((x_hi * y_hi - pv) + x_hi * y_lo) := ht4_sc ▸ representable_of_scaled (by omega) (scaled_natAbs_lt' (ht4_sc ▸ ht4_lt))
    (by rw [← ht4_sc]; exact Rat.le_trans (Rat.le_of_lt ht4_lt) (by rw [zpow_mul_two_pow']; exact zpow_le_maxFinite' (by unfold Format.mantissaBits; omega) (by unfold Format.mantissaBits at hno_ovf_prod ⊢; omega)))
  have ht6_sc : ((x_hi * y_hi - pv) + x_hi * y_lo) + x_lo * y_hi = ((kt2_s + k1 * l2 + k2 * l1 : Int) : Rat) * (2 : Rat) ^ (ex + ey + s) := by rw [ht4_sc, ht5_sc, Rat.intCast_add]; grind
  have ht6_lt : (((x_hi * y_hi - pv) + x_hi * y_lo) + x_lo * y_hi).abs < ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (ex + ey + s) := by
    rw [zpow_mul_two_pow', show ((x_hi * y_hi - pv) + x_hi * y_lo) + x_lo * y_hi = (x * y - pv) - x_lo * y_lo by grind]
    have := zpow_mono (show ep - 1 ≤ ex + ey + f.mantissaBitsWithoutImplicit + s - 1 by unfold Format.mantissaBits at hep_le_p; omega)
    have := zpow_mono (show ex + ey + 2 * (s : Int) - 2 ≤ ex + ey + f.mantissaBitsWithoutImplicit + s - 1 by omega)
    have := two_mul_zpow_sub_one (ex + ey + f.mantissaBitsWithoutImplicit + s)
    have := zpow_strictMono (show ex + ey + f.mantissaBitsWithoutImplicit + s < ex + ey + (s : Int) + f.mantissaBits by unfold Format.mantissaBits; omega)
    grind [Rat.abs]
  have hrep_t6 : Representable f (((x_hi * y_hi - pv) + x_hi * y_lo) + x_lo * y_hi) := ht6_sc ▸ representable_of_scaled (by omega) (scaled_natAbs_lt' (ht6_sc ▸ ht6_lt))
    (by rw [← ht6_sc]; exact Rat.le_trans (Rat.le_of_lt ht6_lt) (by rw [zpow_mul_two_pow']; exact zpow_le_maxFinite' (by unfold Format.mantissaBits; omega) (by unfold Format.mantissaBits at hno_ovf_prod ⊢; omega)))
  dsimp only [wpBind, wpPure]
  refine Nearest.mul_exact ha_hi hb_hi rfl hrep_t1 fun _ ht1 => ?_
  refine Nearest.sub_exact ht1 hpv rfl hrep_t2 fun _ ht2 => ?_
  refine Nearest.mul_exact ha_hi hb_lo rfl hrep_t3 fun _ ht3 => ?_
  refine Nearest.add_exact ht2 ht3 rfl hrep_t4 fun _ ht4 => ?_
  refine Nearest.mul_exact ha_lo hb_hi rfl hrep_t5 fun _ ht5 => ?_
  refine Nearest.add_exact ht4 ht5 rfl hrep_t6 fun _ ht6 => ?_
  refine Nearest.mul_exact ha_lo hb_lo rfl hrep_t7 fun _ ht7 => ?_
  exact Nearest.add_exact ht6 ht7 (show (((x_hi * y_hi - pv) + x_hi * y_lo) + x_lo * y_hi) + x_lo * y_lo = x * y - pv by grind)
    hrep_res fun e he => ⟨pv, x * y - pv, hpv, he, by grind⟩

/-- **Dekker's No-FMA `TwoProd` (`NearestRounds`, RNE & RNA):**
For any format `f` with `3 ≤ m` (including `bfloat16`, `binary16`, `binary32`, `binary64`, `binary128`),
for all normal `a, b` with no overflow in Veltkamp splitting or `a * b` and `ex + ey ≥ f.minExponent`,
`dekkerTwoProdNearest cBit a b` computes `(p, e)` with **`p + e = a * b` 100% EXACT** without FMA! -/
theorem dekkerTwoProd_exact_nearest {cBit a b : Bits f} {x y : Rat} {kx ky ex ey : Int}
    (hm3 : 3 ≤ f.mantissaBitsWithoutImplicit)
    (hc : cBit.toRat? = some (veltkampConst f))
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hx : x = (kx : Rat) * (2 : Rat) ^ ex) (hy : y = (ky : Rat) * (2 : Rat) ^ ey)
    (hex_lo : f.minExponent ≤ ex) (hey_lo : f.minExponent ≤ ey)
    (hkx_ge : 2 ^ f.mantissaBitsWithoutImplicit ≤ kx.natAbs) (hkx_lt : kx.natAbs < 2 ^ f.mantissaBits)
    (hky_ge : 2 ^ f.mantissaBitsWithoutImplicit ≤ ky.natAbs) (hky_lt : ky.natAbs < 2 ^ f.mantissaBits)
    (he_sum : f.minExponent ≤ ex + ey)
    (hno_ovf_a : ex + (f.mantissaBitsWithoutImplicit : Int) + (veltkampShift f : Int) + 1 ≤ emax f)
    (hno_ovf_b : ey + (f.mantissaBitsWithoutImplicit : Int) + (veltkampShift f : Int) + 1 ≤ emax f)
    (hno_ovf_prod : ex + ey + 2 * (f.mantissaBits : Int) ≤ emax f) :
    dekkerTwoProdNearest cBit a b fun (p, e) =>
      ∃ pv ev : Rat, p.toRat? = some pv ∧ e.toRat? = some ev ∧ pv + ev = x * y := by
  have hxy_ge : (2 : Rat) ^ (ex + ey + 2 * (f.mantissaBitsWithoutImplicit : Int)) ≤ (x * y).abs := by
    rw [rat_abs_mul, show ex + ey + 2 * (f.mantissaBitsWithoutImplicit : Int) = (ex + f.mantissaBitsWithoutImplicit) + (ey + f.mantissaBitsWithoutImplicit) by omega, zpow_add_two]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (scaled_abs_ge_m' hx hkx_ge) (zpow_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left (scaled_abs_ge_m' hy hky_ge) (by grind [Rat.abs]))
  have hxy_lt : (x * y).abs < (2 : Rat) ^ (ex + ey + 2 * (f.mantissaBits : Int)) := by
    rw [rat_abs_mul, show ex + ey + 2 * (f.mantissaBits : Int) = (ex + f.mantissaBits) + (ey + f.mantissaBits) by omega, zpow_add_two]
    have h1 := Rat.mul_lt_mul_of_pos_right (scaled_abs_lt_p' hx hkx_lt) (zpow_pos (ey + f.mantissaBits))
    have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (scaled_abs_lt_p' hy hky_lt)) (show 0 ≤ x.abs by grind [Rat.abs]); grind
  have hxy_max : (x * y).abs ≤ maxFinite f := Rat.le_trans (Rat.le_of_lt hxy_lt) (zpow_le_maxFinite' (by omega) hno_ovf_prod)
  have hxy_norm : minNormal f ≤ (x * y).abs := by
    rw [minNormal]; have := zpow_mono (show emin f ≤ ex + ey + 2 * (f.mantissaBitsWithoutImplicit : Int) by rw [minExponent_eq] at he_sum; omega); grind
  dsimp only [dekkerTwoProdNearest, wpBind, wpPure]
  wp_step using Nearest.mul_intro ha hb; intro p hp
  obtain ⟨ep, hep_lo, hep_hi, hbin_p, hnorm_p, _⟩ := exists_ulpExp hxy_max
  have ⟨hep_ge, hep_lt⟩ := hnorm_p hxy_norm
  obtain ⟨pv, hpv, _, _, herr_p_half⟩ := Nearest.rounds_err_le_half_zpow hep_lo hep_hi hxy_max hbin_p hp
  have hpv_ge := rounds_abs_ge_of_rep' (representable_zpow (by omega) (by omega)) (zpow_nonneg _) hep_ge hxy_max hp.1 pv hpv
  obtain ⟨kpv, hqpv⟩ := representable_mul_zpow_of_ge ⟨p, hpv⟩ hep_lo (Or.inr (Or.inr hpv_ge))
  have hep_ge_m : ex + ey + f.mantissaBitsWithoutImplicit ≤ ep := by
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ex + ey + 2 * (f.mantissaBitsWithoutImplicit : Int)) < (2 : Rat) ^ (ep + f.mantissaBits) by grind)
    unfold Format.mantissaBits at this; omega
  have hep_le_p : ep ≤ ex + ey + f.mantissaBits := by
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ep + f.mantissaBitsWithoutImplicit) < (2 : Rat) ^ (ex + ey + 2 * (f.mantissaBits : Int)) by grind)
    unfold Format.mantissaBits at this ⊢; omega
  have ⟨hrep_res, _⟩ := twoProdFMA_residual_rep hx hy hkx_lt hky_lt he_sum hxy_max hp.1 hpv
  have hmono_split {cB u : Bits f} {P Q : Bits f × Bits f → Prop}
      (himp : ∀ r, P r → Q r) : veltkampSplitNearest cB u P → veltkampSplitNearest cB u Q := by
    dsimp only [veltkampSplitNearest, wpBind, wpPure]; wp_mono
  refine hmono_split (fun (_, _) ⟨_, _, _, _, ha_hi, ha_lo, hx_split, hx_hi, hk1_le, hx_lo, hk2_le⟩ => ?_)
    (veltkampSplit_exact_nearest hc ha hx hex_lo hkx_ge hkx_lt hno_ovf_a)
  refine hmono_split (fun (_, _) ⟨_, _, _, _, hb_hi, hb_lo, hy_split, hy_hi, hl1_le, hy_lo, hl2_le⟩ => ?_)
    (veltkampSplit_exact_nearest hc hb hy hey_lo hky_ge hky_lt hno_ovf_b)
  exact dekker_post_split hm3 hpv ha_hi ha_lo hb_hi hb_lo hx_split hy_split hx_hi hk1_le hx_lo hk2_le
    hy_hi hl1_le hy_lo hl2_le he_sum hno_ovf_prod hep_lo hep_ge_m hep_le_p hqpv herr_p_half hrep_res

end Main

/-! ## Concrete `binary32` & `binary64` Instantiations -/

theorem twoProdFMA_exact_binary64 {a b : F64} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hmax : (x * y).abs ≤ maxFinite Format.binary64)
    (hlo : x * y = 0 ∨ (2 : Rat) ^ (-969 : Int) ≤ (x * y).abs) :
    twoProdFMANondet a b fun (p, e) =>
      ∃ pv ev : Rat, p.toRat? = some pv ∧ e.toRat? = some ev ∧
        pv + ev = x * y ∧ ev.abs ≤ eps Format.binary64 * (x * y).abs :=
  twoProdFMA_exact_nondet_of_ge ha hb hmax hlo

theorem twoProdFMA_exact_binary32 {a b : F32} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hmax : (x * y).abs ≤ maxFinite Format.binary32)
    (hlo : x * y = 0 ∨ (2 : Rat) ^ (-102 : Int) ≤ (x * y).abs) :
    twoProdFMANondet a b fun (p, e) =>
      ∃ pv ev : Rat, p.toRat? = some pv ∧ e.toRat? = some ev ∧
        pv + ev = x * y ∧ ev.abs ≤ eps Format.binary32 * (x * y).abs :=
  twoProdFMA_exact_nondet_of_ge ha hb hmax hlo

theorem twoDivFMA_exact_binary64 {a b : F64} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hy0 : y ≠ 0)
    (hdiv : x = 0 ∨ (minNormal Format.binary64 ≤ (x / y).abs ∧ (x / y).abs ≤ maxFinite Format.binary64 ∧
      (2 : Rat) ^ (-969 : Int) ≤ x.abs)) :
    twoDivFMANondet a b fun (q, r) =>
      ∃ qv rv : Rat, q.toRat? = some qv ∧ r.toRat? = some rv ∧ qv * y + rv = x :=
  twoDivFMA_exact_nondet ha hb hy0 hdiv

theorem twoSqrtFMA_exact_nearest_binary64 {a : F64} {x : Rat}
    (ha : a.toRat? = some x)
    (hx : x = 0 ∨ (2 : Rat) ^ (-969 : Int) ≤ x) :
    twoSqrtFMANearest a fun (s, r) =>
      ∃ sv rv : Rat, s.toRat? = some sv ∧ r.toRat? = some rv ∧ sv * sv + rv = x :=
  twoSqrtFMA_exact_nearest ha hx

end Eft
