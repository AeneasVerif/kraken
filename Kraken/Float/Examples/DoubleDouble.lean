/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.RNEPortaFloatLattice
public import Kraken.Float.ArchFloatCore
public import Kraken.Float.Examples.Eft.TwoSum

/-!
# DoubleDouble: Non-Overlapping Renormalization & Addition (`QD`) Under `RNEPortaFloat`

Formal verification of Hida–Li–Bailey double-double (`dd`) non-overlapping renormalization
(`ddQuickTwoSum`, `ddTwoSum`) and addition (`ddAdd`) under `RNEPortaFloat` (round-to-nearest-even
with gradual underflow), together with a concrete `F32` separation counterexample showing that the
`(1 / 2) * ulp` non-overlapping invariant fails under directed rounding (`ArchFloatCore.Mode.rup`).
-/

@[expose] public section

namespace DoubleDouble

open Float.Model UnpackedFloat
open NondetFloatCore hiding Format
open Eft hiding eps u eta maxUlp wpPure wpBind

/-! ## Section 1: Format Constants, ULP, & Non-Overlapping Invariant -/

/-- Unit in the last place of `1.0`: `2^(-m)`. -/
def eps (f : Format) : Rat := Eft.eps f
/-- Unit roundoff `2^(-p) = eps f / 2`. -/
def u (f : Format) : Rat := Eft.u f
/-- Subnormal quantum `2^(minExponent)`. -/
def eta (f : Format) : Rat := Eft.eta f
/-- ULP at `maxFinite f`: `2^(emax f - m)`. -/
def maxUlp (f : Format) : Rat := Eft.maxUlp f

/-- Exact `⌊log₂ |q|⌋` for any nonzero `q : Rat`. -/
def floorLog2Rat (q : Rat) : Int :=
  let e0 : Int := (q.num.natAbs.log2 : Int) - (q.den.log2 : Int)
  if (2 : Rat) ^ e0 ≤ q.abs then e0 else e0 - 1

/-- Exact IEEE 754 ULP exponent of `x : Rat` (`minExponent` below `minNormal`, else
`⌊log₂ |x|⌋ - m`). -/
def ulpExp (f : Format) (x : Rat) : Int :=
  if x.abs < minNormal f then f.minExponent
  else floorLog2Rat x - (f.mantissaBitsWithoutImplicit : Int)

/-- IEEE 754 `ulp f x = 2^(ulpExp f x)` (Harrison/Muller convention, gradual underflow). -/
def ulp (f : Format) (x : Rat) : Rat := (2 : Rat) ^ ulpExp f x

/-- Non-overlapping double-double invariant (`QD`): both components are finite and
`|lo| ≤ (1 / 2) * ulp f hi`. -/
def NonOverlapping (f : Format) (hi lo : Bits f) : Prop :=
  ∃ hv lv : Rat, hi.toRat? = some hv ∧ lo.toRat? = some lv ∧
    lv.abs ≤ (1 / 2 : Rat) * ulp f hv

/-- Double-double pair `(hi, lo)` representing `hi + lo`. -/
structure DD (f : Format) where
  hi : Bits f
  lo : Bits f

/-- Compositional `WP` pure & bind combinators (monad-free). -/
def wpPure {α : Type} (a : α) : WP α := fun Q => Q a
def wpBind {α β : Type} (w : WP α) (k : α → WP β) : WP β := fun Q => w (fun r => k r Q)

/-! ### ULP Characterization -/

private theorem rat_abs_scaled (k e : Int) :
    ((k : Rat) * (2 : Rat) ^ e).abs = (k.natAbs : Rat) * (2 : Rat) ^ e := by
  rw [rat_abs_mul, rat_abs_intCast, Rat.abs_of_nonneg (zpow_nonneg e)]

private theorem rat_abs_mul_den (q : Rat) : q.abs * (q.den : Rat) = (q.num.natAbs : Rat) := by
  have hmul : q * (q.den : Rat) = (q.num : Rat) := by
    have hden : (q.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr q.den_nz
    have hgcd : (q.num * (q.den : Int)).natAbs.gcd q.den = q.den := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left_left]
    rw [Rat.mul_def]
    simp only [Rat.normalize, Rat.maybeNormalize, Rat.num_natCast, Rat.den_natCast,
      Nat.mul_one, hgcd]
    apply Rat.ext
    · split <;> simp_all [Int.mul_ediv_cancel _ hden]
    · split <;> simp_all [Nat.div_self (Nat.pos_of_ne_zero q.den_nz)]
  rw [← Rat.abs_of_nonneg Rat.natCast_nonneg, ← rat_abs_mul, hmul, rat_abs_intCast]

private theorem floorLog2Rat_spec {q : Rat} (hq : q ≠ 0) :
    (2 : Rat) ^ floorLog2Rat q ≤ q.abs ∧ q.abs < (2 : Rat) ^ (floorLog2Rat q + 1) := by
  have ha0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun h => hq (Rat.num_eq_zero.mp h)
  have hd_nn : (0 : Rat) ≤ (q.den : Rat) := Rat.natCast_nonneg
  have hmd := rat_abs_mul_den q
  let e0 : Int := (q.num.natAbs.log2 : Int) - (q.den.log2 : Int)
  have hhi : q.abs < (2 : Rat) ^ (e0 + 1) := by
    have h1 : (q.num.natAbs : Rat) < (2 : Rat) ^ ((q.num.natAbs.log2 + 1 : Nat) : Int) := by
      rw [← nat_two_pow_eq_zpow]
      exact Rat.natCast_lt_natCast.mpr ((Nat.log2_lt ha0).mp (Nat.lt_succ_self _))
    have h2 : (2 : Rat) ^ (q.den.log2 : Int) ≤ (q.den : Rat) := by
      rw [← nat_two_pow_eq_zpow]; exact Rat.natCast_le_natCast.mpr (Nat.log2_self_le q.den_nz)
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (zpow_nonneg (e0 + 1))
    rw [← zpow_add_two, show e0 + 1 + (q.den.log2 : Int) =
      ((q.num.natAbs.log2 + 1 : Nat) : Int) by dsimp [e0]; omega] at h3
    exact Classical.byContradiction fun h => by
      have := Rat.mul_le_mul_of_nonneg_right (show (2 : Rat) ^ (e0 + 1) ≤ q.abs by grind) hd_nn
      grind
  have hlo : (2 : Rat) ^ (e0 - 1) < q.abs := by
    have h1 : (2 : Rat) ^ (q.num.natAbs.log2 : Int) ≤ (q.num.natAbs : Rat) := by
      rw [← nat_two_pow_eq_zpow]; exact Rat.natCast_le_natCast.mpr (Nat.log2_self_le ha0)
    have h2 : (q.den : Rat) < (2 : Rat) ^ ((q.den.log2 + 1 : Nat) : Int) := by
      rw [← nat_two_pow_eq_zpow]
      exact Rat.natCast_lt_natCast.mpr ((Nat.log2_lt q.den_nz).mp (Nat.lt_succ_self _))
    have h3 := Rat.mul_lt_mul_of_pos_left h2 (zpow_pos (e0 - 1))
    rw [← zpow_add_two, show e0 - 1 + ((q.den.log2 + 1 : Nat) : Int) =
      (q.num.natAbs.log2 : Int) by dsimp [e0]; omega] at h3
    exact Classical.byContradiction fun h => by
      have := Rat.mul_le_mul_of_nonneg_right (show q.abs ≤ (2 : Rat) ^ (e0 - 1) by grind) hd_nn
      grind
  unfold floorLog2Rat; dsimp only
  split
  · exact ⟨‹_›, hhi⟩
  · refine ⟨Rat.le_of_lt hlo, ?_⟩; rw [show e0 - 1 + 1 = e0 by omega]; grind

/-- Fundamental `ulpExp` characterization: below `minNormal` it is `minExponent`; for normals it
brackets `|x|` in `[2^(e + m), 2^(e + p))`. -/
theorem ulpExp_spec {f : Format} (x : Rat) :
    f.minExponent ≤ ulpExp f x ∧
    (x.abs < minNormal f → ulpExp f x = f.minExponent) ∧
    (minNormal f ≤ x.abs →
      (2 : Rat) ^ (ulpExp f x + f.mantissaBitsWithoutImplicit) ≤ x.abs ∧
      x.abs < (2 : Rat) ^ (ulpExp f x + f.mantissaBits)) := by
  unfold ulpExp; split
  · exact ⟨Int.le_refl _, fun _ => rfl, fun _ => by grind⟩
  · rename_i hnorm
    have hx_ne : x ≠ 0 := fun h => by
      subst h; have := zpow_pos (emin f); unfold minNormal at hnorm; grind [Rat.abs]
    obtain ⟨hlo, hhi⟩ := floorLog2Rat_spec hx_ne
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ emin f <
      (2 : Rat) ^ (floorLog2Rat x + 1) by unfold minNormal at hnorm; grind)
    refine ⟨by rw [minExponent_eq]; omega, fun _ => by grind, fun _ => ⟨?_, ?_⟩⟩
    · rwa [show floorLog2Rat x - f.mantissaBitsWithoutImplicit + f.mantissaBitsWithoutImplicit =
        floorLog2Rat x by omega]
    · rwa [show floorLog2Rat x - f.mantissaBitsWithoutImplicit + f.mantissaBits =
        floorLog2Rat x + 1 by unfold Format.mantissaBits; omega]

private theorem ulpExp_eq_of_bracket {f : Format} {x : Rat} {e : Int}
    (hmn : minNormal f ≤ x.abs)
    (hlo : (2 : Rat) ^ (e + f.mantissaBitsWithoutImplicit) ≤ x.abs)
    (hhi : x.abs < (2 : Rat) ^ (e + f.mantissaBits)) : ulpExp f x = e := by
  have ⟨hlo', hhi'⟩ := (ulpExp_spec x).2.2 hmn
  have h1 := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (e + f.mantissaBitsWithoutImplicit) <
    (2 : Rat) ^ (ulpExp f x + f.mantissaBits) by grind)
  have h2 := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ulpExp f x + f.mantissaBitsWithoutImplicit) <
    (2 : Rat) ^ (e + f.mantissaBits) by grind)
  unfold Format.mantissaBits at h1 h2; omega

theorem ulp_pos (f : Format) (x : Rat) : 0 < ulp f x := zpow_pos _

theorem ulp_neg (f : Format) (x : Rat) : ulp f (-x) = ulp f x := by
  simp [ulp, ulpExp, floorLog2Rat, Rat.abs_neg, Rat.neg_num, Rat.neg_den]

theorem ulp_le_maxUlp {f : Format} {x : Rat} (hmax : x.abs ≤ maxFinite f) :
    ulp f x ≤ maxUlp f := by
  unfold ulp maxUlp Eft.maxUlp; apply zpow_mono
  obtain ⟨_, hsub, hnorm⟩ := ulpExp_spec (f := f) x
  by_cases hs : x.abs < minNormal f
  · rw [hsub hs]; exact minExponent_le_maxUlpExp f
  · have ⟨hlo, _⟩ := hnorm (by grind)
    have hlt := maxFinite_lt_zpow f
    have := zpow_lt_zpow_iff.mp (show (2 : Rat) ^ (ulpExp f x + f.mantissaBitsWithoutImplicit) <
      (2 : Rat) ^ (emax f + 1) by grind)
    omega

theorem ulp_maxFinite (f : Format) : ulp f (maxFinite f) = maxUlp f := by
  have hpos := maxFinite_pos f
  have hge : (2 : Rat) ^ emax f ≤ maxFinite f := by
    have : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
      rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
    have := Nat.one_lt_two_pow (n := f.mantissaBitsWithoutImplicit) (by have := f.hm; omega)
    have h2 := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (show 2 ^ f.mantissaBitsWithoutImplicit ≤
        2 ^ f.mantissaBits - 1 by omega))
      (zpow_nonneg (emax f - f.mantissaBitsWithoutImplicit))
    rwa [nat_two_pow_eq_zpow, ← zpow_add_two,
      show (f.mantissaBitsWithoutImplicit : Int) + (emax f - f.mantissaBitsWithoutImplicit) =
        emax f by omega] at h2
  have he := ulpExp_eq_of_bracket (f := f) (x := maxFinite f)
    (e := emax f - f.mantissaBitsWithoutImplicit)
    (by
      rw [Rat.abs_of_nonneg (Rat.le_of_lt hpos)]
      exact Rat.le_trans (zpow_mono (emin_le_emax f)) hge)
    (by
      rw [Rat.abs_of_nonneg (Rat.le_of_lt hpos),
        show emax f - f.mantissaBitsWithoutImplicit + f.mantissaBitsWithoutImplicit = emax f by
          omega]
      exact hge)
    (by
      rw [Rat.abs_of_nonneg (Rat.le_of_lt hpos),
        show emax f - f.mantissaBitsWithoutImplicit + f.mantissaBits = emax f + 1 by
          unfold Format.mantissaBits; omega]
      exact maxFinite_lt_zpow f)
  unfold ulp maxUlp Eft.maxUlp; rw [he]

/-! ## Section 2: Half-ULP RNE Error Bound & `NonOverlapping` -/

section GridAndRNE
variable {f : Format}

private theorem toVal {a : Bits f} {x : Rat} (h : a.toRat? = some x) : a.val = .fin a.sign x :=
  NondetFloat.Bits.toRat?_eq_some_iff.mp h

private theorem bits_toRat?_ulp_decomp {a : Bits f} {rv : Rat} (ha : a.toRat? = some rv) :
    ∃ k : Int, rv = (k : Rat) * ulp f rv ∧ k.natAbs < 2 ^ f.mantissaBits := by
  obtain ⟨k, e, hq, _, _, hk_lt, hnorm, hsub⟩ := bits_toRat?_tight ha
  have he_eq : e = ulpExp f rv := by
    by_cases hs : rv.abs < minNormal f
    · rw [(hsub hs).1, (ulpExp_spec rv).2.1 hs]
    · have hmn : minNormal f ≤ rv.abs := by grind
      refine (ulpExp_eq_of_bracket hmn ?_ ?_).symm
      · rw [hq, rat_abs_scaled, zpow_add_two, ← nat_two_pow_eq_zpow, Rat.mul_comm]
        exact Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (hnorm hmn)) (zpow_nonneg e)
      · rw [hq, rat_abs_scaled, zpow_add_two, ← nat_two_pow_eq_zpow, Rat.mul_comm (2 ^ e)]
        exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hk_lt) (zpow_pos e)
  exact ⟨k, by unfold ulp; rwa [← he_eq], hk_lt⟩

private theorem representable_add_ulp {a : Bits f} {rv : Rat}
    (ha : a.toRat? = some rv) (hlt : rv < maxFinite f) :
    Representable f (rv + ulp f rv) := by
  obtain ⟨k, hq, hk_lt⟩ := bits_toRat?_ulp_decomp ha
  let e : Int := ulpExp f rv
  have he_lo : f.minExponent ≤ e := (ulpExp_spec rv).1
  have hsum : rv + (2 : Rat) ^ e = ((k + 1 : Int) : Rat) * (2 : Rat) ^ e := by
    rw [show rv = (k : Rat) * (2 : Rat) ^ e from hq, Rat.intCast_add, Rat.intCast_one,
      Rat.add_mul, Rat.one_mul]
  have hmax_rv := NondetFloat.Representable.abs_le_maxFinite ⟨a, ha⟩
  have hle_max : (rv + (2 : Rat) ^ e).abs ≤ maxFinite f := by
    by_cases hneg : rv < 0
    · have hk_le : k ≤ -1 := by
        have hkn : (k : Rat) < 0 := Classical.byContradiction fun h => by
          have := Rat.mul_nonneg (show (0 : Rat) ≤ (k : Rat) by grind) (zpow_nonneg e); grind
        have := Rat.intCast_lt_intCast.mp (by simpa using hkn : (k : Rat) < (0 : Int)); omega
      have : (rv + (2 : Rat) ^ e).abs ≤ rv.abs := by
        rw [hsum, show rv = (k : Rat) * (2 : Rat) ^ e from hq, rat_abs_scaled, rat_abs_scaled]
        exact Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg _)
      grind
    · have he_hi : e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) :=
        zpow_le_zpow_iff.mp (ulp_le_maxUlp hmax_rv)
      by_cases he_eq : e = emax f - (f.mantissaBitsWithoutImplicit : Int)
      · have hk_lt_top : k.natAbs < 2 ^ f.mantissaBits - 1 :=
          Classical.byContradiction fun hge => by
          have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega :
            2 ^ f.mantissaBits - 1 ≤ k.natAbs)) (zpow_nonneg e)
          rw [← rat_abs_scaled, ← show rv = (k : Rat) * (2 : Rat) ^ e from hq,
            Rat.abs_of_nonneg (by grind), he_eq] at this
          grind [maxFinite]
        rw [hsum, rat_abs_scaled, maxFinite, he_eq]
        exact Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (by omega)) (zpow_nonneg _)
      · have htop_le := NondetFloat.Representable.abs_le_maxFinite
          (representable_zpow (f := f) (e := e + f.mantissaBits)
            (by unfold Format.mantissaBits; omega) (by unfold Format.mantissaBits; omega))
        rw [Rat.abs_of_nonneg (zpow_nonneg _)] at htop_le
        rw [hsum, rat_abs_scaled]
        have hle1 := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (show (k + 1).natAbs ≤ 2 ^ f.mantissaBits by omega))
          (zpow_nonneg e)
        rw [nat_two_pow_eq_zpow, ← zpow_add_two, Int.add_comm (f.mantissaBits : Int) e] at hle1
        exact Rat.le_trans hle1 htop_le
  change Representable f (rv + (2 : Rat) ^ e)
  rw [hsum]
  exact representable_of_scaled_le he_lo (by omega) (hsum ▸ hle_max)

private theorem representable_sub_ulp {a : Bits f} {rv : Rat}
    (ha : a.toRat? = some rv) (hgt : -maxFinite f < rv) :
    Representable f (rv - ulp f rv) := by
  have h1 := representable_add_ulp (bits_toRat?_neg ha) (by grind)
  rw [ulp_neg] at h1
  simpa [show -(-rv + ulp f rv) = rv - ulp f rv by grind] using representable_neg h1

/-- Pure nearest-neighbor half-ULP error bound: any finite float `r` that is a nearest
representable float to a non-overflowing rational `q` satisfies `|q - rv| ≤ (1/2) * ulp f rv`. -/
theorem nearest_half_ulp {q : Rat} {r : Bits f} {rv : Rat}
    (hrv : r.toRat? = some rv) (hno : ¬ RNEPortaFloat.Overflows f q)
    (hnear : ∀ y : Rat, Representable f y → (rv - q).abs ≤ (y - q).abs) :
    (q - rv).abs ≤ (1 / 2 : Rat) * ulp f rv := by
  have := ulp_pos f rv
  have hhalf_max : RNEPortaFloat.halfMaxUlp f = (1 / 2 : Rat) * maxUlp f := by
    unfold RNEPortaFloat.halfMaxUlp maxUlp Eft.maxUlp
    have := two_mul_zpow_sub_one (emax f - (f.mantissaBitsWithoutImplicit : Int)); grind
  have hmax_rv := NondetFloat.Representable.abs_le_maxFinite ⟨r, hrv⟩
  rcases Rat.le_total (a := rv) (b := q) with hle | hge
  · by_cases htop : rv < maxFinite f
    · have := hnear (rv + ulp f rv) (representable_add_ulp hrv htop); grind [Rat.abs]
    · rw [show rv = maxFinite f by grind [Rat.abs], ulp_maxFinite]
      unfold RNEPortaFloat.Overflows at hno; rw [hhalf_max] at hno; grind [Rat.abs]
  · by_cases hbot : -maxFinite f < rv
    · have := hnear (rv - ulp f rv) (representable_sub_ulp hrv hbot); grind [Rat.abs]
    · rw [show rv = -maxFinite f by grind [Rat.abs], ulp_neg, ulp_maxFinite]
      unfold RNEPortaFloat.Overflows at hno; rw [hhalf_max] at hno; grind [Rat.abs]

/-- **Fundamental Half-ULP RNE Error Bound (`RNEPortaFloat`):**
For every rational `q` and finite `r` satisfying `RNEPortaFloat.Rounds f q zs r`,
`|q - rv| ≤ (1 / 2) * ulp f rv`. -/
theorem rne_rounds_half_ulp {q : Rat} {zs : Option Bool} {r : Bits f} {rv : Rat}
    (hr : RNEPortaFloat.Rounds f q zs r) (hrv : r.toRat? = some rv) :
    (q - rv).abs ≤ (1 / 2 : Rat) * ulp f rv := by
  unfold RNEPortaFloat.Rounds at hr; rw [toVal hrv] at hr
  exact nearest_half_ulp hrv hr.2.1 (fun y hy => (hr.2.2 y hy).1)

/-- If `hi` is the `RNEPortaFloat` rounding of `q = hi + lo`, then `(hi, lo)` is
`NonOverlapping`. -/
theorem nonOverlapping_of_rne_rounds {q : Rat} {zs : Option Bool}
    {hi lo : Bits f} {hv lv : Rat}
    (hr : RNEPortaFloat.Rounds f q zs hi)
    (hhi : hi.toRat? = some hv) (hlo : lo.toRat? = some lv)
    (hsum : hv + lv = q) : NonOverlapping f hi lo :=
  ⟨hv, lv, hhi, hlo, by have := rne_rounds_half_ulp hr hhi; rwa [show q - hv = lv by grind] at this⟩

/-- Nearest-neighbor characterization: if `hi` is a nearest representable float to `hi + lo`
and `hi + lo` does not overflow, then `(hi, lo)` is `NonOverlapping`. -/
theorem nonOverlapping_of_nearest {hi lo : Bits f} {hv lv : Rat}
    (hhi : hi.toRat? = some hv) (hlo : lo.toRat? = some lv)
    (hno : ¬ RNEPortaFloat.Overflows f (hv + lv))
    (hnear : ∀ y, Representable f y → (hv - (hv + lv)).abs ≤ (y - (hv + lv)).abs) :
    NonOverlapping f hi lo :=
  ⟨hv, lv, hhi, hlo, by
    have := nearest_half_ulp hhi hno hnear; rwa [show (hv + lv) - hv = lv by grind] at this⟩

/-- Unconditional relative bound from `NonOverlapping`: for ALL finite `(hi, lo)` (including
subnormals and zero!), `NonOverlapping f hi lo` implies `|lo| ≤ u f * |hi|`. -/
theorem nonOverlapping_imp_u_bound {hi lo : Bits f} (h : NonOverlapping f hi lo) :
    ∃ hv lv : Rat, hi.toRat? = some hv ∧ lo.toRat? = some lv ∧ lv.abs ≤ u f * hv.abs := by
  obtain ⟨hv, lv, hhi, hlo, hhalf⟩ := h
  refine ⟨hv, lv, hhi, hlo, ?_⟩
  obtain ⟨_, hsub, hnorm⟩ := ulpExp_spec (f := f) hv
  by_cases hs : hv.abs < minNormal f
  · rw [show ulp f hv = Eft.eta f by unfold ulp Eft.eta; rw [hsub hs]] at hhalf
    obtain ⟨k, hk⟩ := representable_mul_eta ⟨lo, hlo⟩
    have hk0 : k = 0 := by
      rw [hk, Eft.eta, rat_abs_scaled] at hhalf
      have hkn : k.natAbs < 1 := Classical.byContradiction fun hge => by
        have := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (by omega : 1 ≤ k.natAbs)) (zpow_nonneg f.minExponent)
        have := zpow_pos f.minExponent; grind
      omega
    have := Rat.mul_nonneg (Rat.le_of_lt (u_pos f)) (show 0 ≤ hv.abs by grind [Rat.abs])
    rw [hk, hk0]; unfold u; simp; grind
  · have ⟨hge, _⟩ := hnorm (by grind)
    have hhalf_eq : (1 / 2 : Rat) * ulp f hv =
        u f * (2 : Rat) ^ (ulpExp f hv + f.mantissaBitsWithoutImplicit) := by
      unfold ulp u Eft.u
      have := two_mul_zpow_sub_one (ulpExp f hv)
      rw [← zpow_add_two, Format.mantissaBits,
        show -((1 + f.mantissaBitsWithoutImplicit : Nat) : Int) +
          (ulpExp f hv + f.mantissaBitsWithoutImplicit) = ulpExp f hv - 1 by omega]
      grind
    have := Rat.mul_le_mul_of_nonneg_left hge (Rat.le_of_lt (u_pos f))
    unfold u at *; grind

end GridAndRNE

/-! ## Section 3: Renormalization (`ddQuickTwoSum`, `ddTwoSum`) & `ddAdd` Under `RNEPortaFloat` -/

/-- Dekker's `FastTwoSum` (Hida–Li–Bailey `QuickTwoSum`) under `RNEPortaFloat`. -/
def ddQuickTwoSum {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (RNEPortaFloat.add a b) fun s =>
  wpBind (RNEPortaFloat.sub s a) fun z =>
  wpBind (RNEPortaFloat.sub b z) fun e =>
  wpPure (s, e)

/-- Knuth's 6-op `TwoSum` under `RNEPortaFloat`. -/
def ddTwoSum {f : Format} (a b : Bits f) : WP (Bits f × Bits f) :=
  wpBind (RNEPortaFloat.add a b) fun s =>
  wpBind (RNEPortaFloat.sub s a) fun b' =>
  wpBind (RNEPortaFloat.sub s b') fun a' =>
  wpBind (RNEPortaFloat.sub a a') fun da =>
  wpBind (RNEPortaFloat.sub b b') fun db =>
  wpBind (RNEPortaFloat.add da db) fun e =>
  wpPure (s, e)

/-- Hida–Li–Bailey double-double addition (`ddAdd`) under `RNEPortaFloat`. -/
def ddAdd {f : Format} (a b : DD f) : WP (DD f) :=
  wpBind (ddTwoSum a.hi b.hi) fun (s, e) =>
  wpBind (RNEPortaFloat.add a.lo b.lo) fun t =>
  wpBind (RNEPortaFloat.add e t) fun c =>
  wpBind (ddTwoSum s c) fun (rh, rl) =>
  wpPure ⟨rh, rl⟩

section Renorm
variable {f : Format}

private theorem rne_imp_nearest {q : Rat} {zs : Option Bool} {r : Bits f}
    (hr : RNEPortaFloat.Rounds f q zs r) : NearestRounds f q zs r :=
  ⟨RNEPortaFloatLattice.rnePorta_rounds_imp_nondetFloat hr, fun rv hrv y hy => by
    unfold RNEPortaFloat.Rounds at hr; rw [toVal hrv] at hr; exact (hr.2.2 y hy).1⟩

private theorem rne_mono {v : Ideal} {P Q : Bits f → Prop}
    (h : ∀ r, P r → Q r) : RNEPortaFloat.realize f v P → RNEPortaFloat.realize f v Q := by
  cases v with
  | nan => exact WPTactic.qnan_mono h
  | inf _ => exact h _
  | fin _ _ | sqrt _ => exact fun hP r hr => h r (hP r hr)

private theorem rne_const {v : Ideal} {Q : Bits f → Prop}
    (h : ∀ r, Q r) : RNEPortaFloat.realize f v Q := by
  cases v with
  | inf _ => exact h _
  | nan | fin _ _ | sqrt _ => exact fun r _ => h r

private theorem rne_and {v : Ideal} {P Q : Bits f → Prop}
    (hP : RNEPortaFloat.realize f v P) (hQ : RNEPortaFloat.realize f v Q) :
    RNEPortaFloat.realize f v (fun r => P r ∧ Q r) := by
  cases v with
  | inf _ => exact ⟨hP, hQ⟩
  | nan | fin _ _ | sqrt _ => exact fun r hr => ⟨hP r hr, hQ r hr⟩

private theorem rne_add_of_nearest {a b : Bits f} {Q : Bits f → Prop}
    (h : Nearest.add a b Q) : RNEPortaFloat.add a b Q := by
  unfold RNEPortaFloat.add; unfold Nearest.add at h
  cases ha : a.val <;> cases hb : b.val <;> simp only [ha, hb, Val.add] at h ⊢
  all_goals first | exact h | (split at h <;> simp_all <;> exact h) |
    exact fun r hr => h r (rne_imp_nearest hr)

private theorem rne_add_intro {a b : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (k : ∀ r : Bits f, RNEPortaFloat.Rounds f (x + y)
      (if a.sign = b.sign then some a.sign else none) r → Q r) :
    RNEPortaFloat.add a b Q := by
  unfold RNEPortaFloat.add RNEPortaFloat.realize; rw [toVal ha, toVal hb]; exact k

private theorem rne_add_err_u {a b : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hmax : (x + y).abs ≤ maxFinite f)
    (k : ∀ r : Bits f, ∀ rv : Rat, r.toRat? = some rv →
      (rv - (x + y)).abs ≤ u f * (x + y).abs → Q r) :
    RNEPortaFloat.add a b Q := by
  refine rne_add_intro ha hb fun r hr => ?_
  obtain ⟨kx, hkx⟩ := representable_mul_eta ⟨a, ha⟩
  obtain ⟨ky, hky⟩ := representable_mul_eta ⟨b, hb⟩
  have hq : x + y = ((kx + ky : Int) : Rat) * Eft.eta f := by
    rw [hkx, hky, Rat.intCast_add, Rat.add_mul]
  obtain ⟨rv, hrv, herr⟩ := Nearest.rounds_err_le_u_of_quantum (hq ▸ hmax) (hq ▸ rne_imp_nearest hr)
  exact k r rv hrv (hq ▸ herr)

private theorem ddTwoSum_mono {a b : Bits f} {P Q : Bits f × Bits f → Prop}
    (h : ∀ p, P p → Q p) (hP : ddTwoSum a b P) : ddTwoSum a b Q :=
  rne_mono (fun _ => rne_mono (fun _ => rne_mono (fun _ =>
    rne_mono (fun _ => rne_mono (fun _ => rne_mono (fun _ hq => h _ hq)))))) hP

/-- **Dekker's `FastTwoSum` / `ddQuickTwoSum` under `RNEPortaFloat`:**
When `|b| ≤ |a|` and `|a + b| ≤ maxFinite f`, `ddQuickTwoSum a b` produces `(s, e)` with:
- `s + e = a + b` **100% exact**,
- **`NonOverlapping f s e`** (`|e| ≤ (1/2) * ulp f s`), and
- `|s - (a + b)| ≤ u f * |a + b|`. -/
theorem ddQuickTwoSum_rne {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hle : y.abs ≤ x.abs) (hmax : (x + y).abs ≤ maxFinite f) :
    ddQuickTwoSum a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        sv + ev = x + y ∧ NonOverlapping f s e ∧ (sv - (x + y)).abs ≤ u f * (x + y).abs := by
  have h1 : ddQuickTwoSum a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        sv + ev = x + y ∧ (sv - (x + y)).abs ≤ u f * (x + y).abs :=
    rne_add_of_nearest (Nearest.realize_mono
      (fun _ h1 => rne_add_of_nearest (Nearest.realize_mono
        (fun _ h2 => rne_add_of_nearest h2) h1))
      (fastTwoSum_exact_nearest ha hb hle hmax))
  have h2 : ddQuickTwoSum a b fun (s, _) =>
      RNEPortaFloat.Rounds f (x + y) (if a.sign = b.sign then some a.sign else none) s :=
    rne_add_intro ha hb fun _ hs => rne_const fun _ => rne_const fun _ => hs
  exact rne_mono (fun _ ⟨p1, q1⟩ => rne_mono (fun _ ⟨p2, q2⟩ =>
    rne_mono (fun _ ⟨⟨sv, ev, hsv, hev, hex, herr⟩, hs⟩ =>
      ⟨sv, ev, hsv, hev, hex, nonOverlapping_of_rne_rounds hs hsv hev hex, herr⟩)
      (rne_and p2 q2)) (rne_and p1 q1)) (rne_and h1 h2)

/-- **Knuth's `TwoSum` / `ddTwoSum` under `RNEPortaFloat`:**
For ALL finite `a, b` with `|a|, |b| ≤ maxFinite f - maxUlp f` and `|a + b| ≤ maxFinite f`,
`ddTwoSum a b` produces `(s, e)` with:
- `s + e = a + b` **100% exact**,
- **`NonOverlapping f s e`** (`|e| ≤ (1/2) * ulp f s`), and
- `|s - (a + b)| ≤ u f * |a + b|`. -/
theorem ddTwoSum_rne {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (ha_safe : x.abs ≤ maxFinite f - maxUlp f)
    (hb_safe : y.abs ≤ maxFinite f - maxUlp f)
    (hmax : (x + y).abs ≤ maxFinite f) :
    ddTwoSum a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        sv + ev = x + y ∧ NonOverlapping f s e ∧ (sv - (x + y)).abs ≤ u f * (x + y).abs := by
  have h1 : ddTwoSum a b fun (s, e) =>
      ∃ sv ev : Rat, s.toRat? = some sv ∧ e.toRat? = some ev ∧
        sv + ev = x + y ∧ (sv - (x + y)).abs ≤ u f * (x + y).abs :=
    rne_add_of_nearest (Nearest.realize_mono (fun _ h1 =>
      rne_add_of_nearest (Nearest.realize_mono (fun _ h2 =>
        rne_add_of_nearest (Nearest.realize_mono (fun _ h3 =>
          rne_add_of_nearest (Nearest.realize_mono (fun _ h4 =>
            rne_add_of_nearest (Nearest.realize_mono (fun _ h5 =>
              rne_add_of_nearest h5) h4)) h3)) h2)) h1))
      (twoSum_exact_nearest ha hb ha_safe hb_safe hmax))
  have h2 : ddTwoSum a b fun (s, _) =>
      RNEPortaFloat.Rounds f (x + y) (if a.sign = b.sign then some a.sign else none) s :=
    rne_add_intro ha hb fun _ hs =>
      rne_const fun _ => rne_const fun _ => rne_const fun _ => rne_const fun _ =>
        rne_const fun _ => hs
  exact rne_mono (fun _ ⟨p1, q1⟩ => rne_mono (fun _ ⟨p2, q2⟩ =>
    rne_mono (fun _ ⟨p3, q3⟩ => rne_mono (fun _ ⟨p4, q4⟩ => rne_mono (fun _ ⟨p5, q5⟩ =>
      rne_mono (fun _ ⟨⟨sv, ev, hsv, hev, hex, herr⟩, hs⟩ =>
        ⟨sv, ev, hsv, hev, hex, nonOverlapping_of_rne_rounds hs hsv hev hex, herr⟩)
        (rne_and p5 q5)) (rne_and p4 q4)) (rne_and p3 q3)) (rne_and p2 q2)) (rne_and p1 q1))
    (rne_and h1 h2)

private theorem no_u_bound {hi lo : Bits f} {hv lv : Rat}
    (hhi : hi.toRat? = some hv) (hlo : lo.toRat? = some lv) (h : NonOverlapping f hi lo) :
    lv.abs ≤ u f * hv.abs := by
  obtain ⟨hv', lv', h1, h2, hle⟩ := nonOverlapping_imp_u_bound h
  rw [hhi] at h1; rw [hlo] at h2; cases h1; cases h2; exact hle

/-- **Hida–Li–Bailey Double-Double Addition (`ddAdd`) under `RNEPortaFloat`:**
Preserves the **`NonOverlapping`** invariant (`|r.lo| ≤ (1/2) * ulp f r.hi`) AND satisfies the
explicit quadratic error bound
`|(r.hi + r.lo) - ((a.hi + a.lo) + (b.hi + b.lo))| ≤ 4 * u² * (|a.hi| + |b.hi|)`! -/
theorem ddAdd_rne {a b : DD f} {ah al bh bl : Rat}
    (hah : a.hi.toRat? = some ah) (hal : a.lo.toRat? = some al)
    (hbh : b.hi.toRat? = some bh) (hbl : b.lo.toRat? = some bl)
    (ha_no : NonOverlapping f a.hi a.lo) (hb_no : NonOverlapping f b.hi b.lo)
    (hsafe : 8 * (ah.abs + bh.abs) ≤ maxFinite f) :
    ddAdd a b fun r =>
      ∃ rh rl : Rat, r.hi.toRat? = some rh ∧ r.lo.toRat? = some rl ∧
        NonOverlapping f r.hi r.lo ∧
        ((rh + rl) - ((ah + al) + (bh + bl))).abs ≤
          4 * (u f * u f) * (ah.abs + bh.abs) := by
  have ha_lo := no_u_bound hah hal ha_no
  have hb_lo := no_u_bound hbh hbl hb_no
  have hu_pos : 0 < u f := u_pos f
  have hu_q : u f ≤ (1 : Rat) / 4 := u_le_quarter f
  let H := ah.abs + bh.abs
  have hH_nn : 0 ≤ H := by dsimp [H]; grind [Rat.abs]
  have hmax_half : maxFinite f / 2 ≤ maxFinite f - maxUlp f := by
    have : 2 ≤ 2 ^ f.mantissaBitsWithoutImplicit := Nat.one_lt_two_pow (by have := f.hm; omega)
    have : 4 ≤ 2 ^ f.mantissaBits := by rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]; omega
    have h2 : 2 * maxUlp f ≤ maxFinite f := by
      unfold maxUlp Eft.maxUlp maxFinite
      simpa [Rat.natCast_ofNat] using Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (show 2 ≤ 2 ^ f.mantissaBits - 1 by omega))
        (zpow_nonneg (emax f - f.mantissaBitsWithoutImplicit))
    grind
  have huH_le : u f * H ≤ H / 4 := by
    have := Rat.mul_le_mul_of_nonneg_right hu_q hH_nn; grind
  have hu2H_le : (u f * u f) * H ≤ (1 / 4 : Rat) * u f * H := by
    have := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hu_q (Rat.le_of_lt hu_pos)) hH_nn
    grind
  dsimp only [ddAdd, wpBind, wpPure]
  refine ddTwoSum_mono (fun (s, e) ⟨sv, ev, hs, he, hex1, _, hs_err⟩ => ?_)
    (ddTwoSum_rne hah hbh (by grind [Rat.abs]) (by grind [Rat.abs]) (by grind [Rat.abs]))
  have hab_le := Rat.mul_le_mul_of_nonneg_left
    (show (ah + bh).abs ≤ H by dsimp [H]; grind [Rat.abs]) (Rat.le_of_lt hu_pos)
  have halbl_le : (al + bl).abs ≤ u f * H := by dsimp [H]; grind [Rat.abs]
  refine rne_add_err_u hal hbl (by grind [Rat.abs]) fun t tv ht herr_t => ?_
  have herr_t_le : (tv - (al + bl)).abs ≤ (u f * u f) * H := by
    have := Rat.mul_le_mul_of_nonneg_left halbl_le (Rat.le_of_lt hu_pos); grind
  have het_le : (ev + tv).abs ≤ 3 * u f * H := by
    have := Rat.mul_nonneg (Rat.le_of_lt hu_pos) hH_nn; grind [Rat.abs]
  refine rne_add_err_u he ht (by grind [Rat.abs]) fun c cv hc herr_c => ?_
  have herr_c_le : (cv - (ev + tv)).abs ≤ 3 * (u f * u f) * H := by
    have := Rat.mul_le_mul_of_nonneg_left het_le (Rat.le_of_lt hu_pos); grind
  refine ddTwoSum_mono (fun (_, _) ⟨rhv, rlv, hrh, hrl, hex2, hno, _⟩ => ?_)
    (ddTwoSum_rne hs hc (by grind [Rat.abs]) (by grind [Rat.abs]) (by grind [Rat.abs]))
  exact ⟨rhv, rlv, hrh, hrl, hno, by grind [Rat.abs]⟩

end Renorm

/-! ## Section 4: Concrete `F32` Separation Counterexample Under Directed Rounding (`.rup`) -/

section DirectedCounterexample

/-- `F32` `a = 1.0` (`0x3f800000`). -/
def f32One : F32 := ⟨0x3f800000#32⟩
/-- `F32` `b = 2^(-25)` (`0x33000000`, one quarter of `ulp F32 1`). -/
def f32QuarterUlp : F32 := ⟨0x33000000#32⟩
/-- `F32` `s = 1 + 2^(-23)` (`0x3f800001`, `.rup` rounding of `1 + 2^(-25)`). -/
def f32OnePlusUlp : F32 := ⟨0x3f800001#32⟩
/-- `F32` `z = 2^(-23)` (`0x34000000 = s - a`). -/
def f32UlpOne : F32 := ⟨0x34000000#32⟩
/-- `F32` `e = -3 * 2^(-25)` (`0xb3c00000 = b - z`, with `|e| = (3/4) * ulp F32 s`). -/
def f32NegThreeQuartersUlp : F32 := ⟨0xb3c00000#32⟩

private theorem zpow_neg_23_eq : (2 : Rat) ^ (-23 : Int) = 4 * (2 : Rat) ^ (-25 : Int) := by
  have := two_mul_zpow_sub_one (-23); have := two_mul_zpow_sub_one (-24); grind

private theorem zpow_23_mul_neg_23 : ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) = 1 := by
  rw [nat_two_pow_eq_zpow, ← zpow_add_two]; simp

private theorem f32_toRat?_normal {b : F32} (s : Bool) (e m : Nat) {q : Rat}
    (hs : b.sign = s := by decide) (he : b.exp.toNat = e := by decide)
    (hm : b.mant.toNat = m := by decide)
    (he_lo : 1 ≤ e := by omega) (he_hi : e < 255 := by omega)
    (hq : (if s then -(((2 ^ 23 + m : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 150))
           else ((2 ^ 23 + m : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 150)) = q) :
    b.toRat? = some q := by
  have hne : (b.exp == -1#_) = false := by
    simp [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj, he]; omega
  have hz : (b.exp == 0#_) = false := by simp [← BitVec.toNat_inj, he]; omega
  simp only [Bits.toRat?, Bits.val, hne, hz, Bool.false_eq_true, ↓reduceIte, hs, he, hm]
  congr 1
  simpa [Format.binary32, Format.exponentBias, show (e : Int) - 127 - 23 = (e : Int) - 150 by omega]
    using hq

private theorem f32One_toRat? : f32One.toRat? = some 1 :=
  f32_toRat?_normal false 127 0 (hq := by simpa using zpow_23_mul_neg_23)

private theorem f32QuarterUlp_toRat? : f32QuarterUlp.toRat? = some ((2 : Rat) ^ (-25 : Int)) :=
  f32_toRat?_normal false 102 0 (hq := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, nat_two_pow_eq_zpow, ← zpow_add_two]
    rfl)

private theorem f32OnePlusUlp_toRat? :
    f32OnePlusUlp.toRat? = some (1 + (2 : Rat) ^ (-23 : Int)) :=
  f32_toRat?_normal false 127 1 (hq := by
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.natCast_add,
      show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul,
      show ((127 : Nat) : Int) - 150 = -23 by omega, zpow_23_mul_neg_23])

private theorem f32UlpOne_toRat? : f32UlpOne.toRat? = some ((2 : Rat) ^ (-23 : Int)) :=
  f32_toRat?_normal false 104 0 (hq := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, nat_two_pow_eq_zpow, ← zpow_add_two]
    rfl)

private theorem f32NegThreeQuartersUlp_toRat? :
    f32NegThreeQuartersUlp.toRat? = some (-3 * (2 : Rat) ^ (-25 : Int)) :=
  f32_toRat?_normal true 103 4194304 (hq := by
    have h1 : ((2 ^ 23 + 4194304 : Nat) : Rat) = 3 * (2 : Rat) ^ (22 : Int) := by
      rw [show 2 ^ 23 + 4194304 = 3 * 2 ^ 22 by decide, Rat.natCast_mul, Rat.natCast_ofNat,
        nat_two_pow_eq_zpow]; rfl
    simp only [↓reduceIte, h1, Rat.mul_assoc, ← zpow_add_two, ← Rat.neg_mul]; rfl)

private theorem roundsMode_rup_exact {f : Format} {r : Bits f} {q : Rat} {zs : Option Bool}
    (hr : r.toRat? = some q) (hq : q ≠ 0) (hs : r.sign = decide (q < 0)) :
    ArchFloatCore.RoundsMode f .rup q zs r := by
  unfold ArchFloatCore.RoundsMode; rw [toVal hr]
  have := NondetFloat.Representable.abs_le_maxFinite ⟨r, hr⟩
  refine ⟨?_, by unfold ArchFloatCore.OverflowsToInf; grind [Rat.abs], Rat.le_refl, fun _ _ h => h⟩
  unfold ArchFloatCore.SignExact; rw [hs]; by_cases hlt : q < 0 <;> simp [hlt] <;> grind

/-- Under `ArchFloatCore.Mode.rup`, `1 + 2^(-25)` rounds up to `s = 1 + 2^(-23)` in `binary32`. -/
theorem f32_rup_rounds_add :
    ArchFloatCore.RoundsMode Format.binary32 .rup
      (1 + (2 : Rat) ^ (-25 : Int)) (some false) f32OnePlusUlp := by
  have hp25 := zpow_pos (-25)
  have h4 := zpow_neg_23_eq
  unfold ArchFloatCore.RoundsMode; rw [toVal f32OnePlusUlp_toRat?]
  refine ⟨?_, ?_, by grind, fun y hy hle => ?_⟩
  · unfold ArchFloatCore.SignExact
    rw [show f32OnePlusUlp.sign = false by decide]; grind
  · unfold ArchFloatCore.OverflowsToInf
    have := NondetFloat.Representable.abs_le_maxFinite ⟨f32OnePlusUlp, f32OnePlusUlp_toRat?⟩
    grind [Rat.abs]
  · have hy_ge :
        (2 : Rat) ^ ((-23 : Int) + Format.binary32.mantissaBitsWithoutImplicit) ≤ y.abs := by
      rw [show (2 : Rat) ^ ((-23 : Int) + Format.binary32.mantissaBitsWithoutImplicit) = 1 from
        Rat.zpow_zero 2]; grind [Rat.abs]
    obtain ⟨k, rfl⟩ := representable_mul_zpow_of_ge hy
      (by decide : Format.binary32.minExponent ≤ -23) (Or.inr (Or.inr hy_ge))
    have hpow : (1 : Rat) = ((2 ^ 23 : Int) : Rat) * (2 : Rat) ^ (-23 : Int) := by
      simpa [Rat.intCast_natCast] using zpow_23_mul_neg_23.symm
    have hk_gt : (2 ^ 23 : Int) < k := Rat.intCast_lt_intCast.mp
      (Rat.lt_of_mul_lt_mul_right (by grind :
        ((2 ^ 23 : Int) : Rat) * (2 : Rat) ^ (-23 : Int) < (k : Rat) * (2 : Rat) ^ (-23 : Int))
        (zpow_nonneg (-23)))
    have hstep : ((2 ^ 23 + 1 : Int) : Rat) * (2 : Rat) ^ (-23 : Int) =
        1 + (2 : Rat) ^ (-23 : Int) := by
      rw [Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul]
      simpa [Rat.intCast_natCast] using congrArg (· + (2 : Rat) ^ (-23 : Int)) zpow_23_mul_neg_23
    rw [← hstep]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega)) (zpow_nonneg (-23))

/-- **Concrete `F32` Separation Counterexample (Directed Rounding vs. RNE):**
Under `ArchFloatCore.Mode.rup`, Dekker's `QuickTwoSum` on `a = 1.0`, `b = 2^(-25)` executes
step-by-step to `(s, e) = (1 + 2^(-23), -3 * 2^(-25))` with `s + e = a + b` exact, yet
`|e| = (3/4) * ulp F32 s > (1/2) * ulp F32 s`, violating `NonOverlapping Format.binary32 s e`! -/
theorem f32_rup_quickTwoSum_violates_nonOverlapping :
    ∃ a b s z e : F32, ∃ av bv sv zv ev : Rat,
      a.toRat? = some av ∧ b.toRat? = some bv ∧
      s.toRat? = some sv ∧ z.toRat? = some zv ∧ e.toRat? = some ev ∧
      bv.abs ≤ av.abs ∧
      ArchFloatCore.RoundsMode Format.binary32 .rup (av + bv) (some false) s ∧
      ArchFloatCore.RoundsMode Format.binary32 .rup (sv - av) none z ∧
      ArchFloatCore.RoundsMode Format.binary32 .rup (bv - zv) none e ∧
      sv + ev = av + bv ∧
      (1 / 2 : Rat) * ulp Format.binary32 sv < ev.abs ∧
      ¬ NonOverlapping Format.binary32 s e := by
  have hp25 := zpow_pos (-25)
  have h4 := zpow_neg_23_eq
  have hulp : ulp Format.binary32 (1 + (2 : Rat) ^ (-23 : Int)) = (2 : Rat) ^ (-23 : Int) := by
    have hlt1 : (2 : Rat) ^ (-23 : Int) < 1 := by
      simpa [Rat.zpow_zero] using zpow_strictMono (show (-23 : Int) < 0 by omega)
    have hmn : minNormal Format.binary32 ≤ (1 + (2 : Rat) ^ (-23 : Int)).abs := by
      have : minNormal Format.binary32 ≤ 1 := by
        simpa [minNormal, Rat.zpow_zero] using zpow_mono (by decide : emin Format.binary32 ≤ 0)
      grind [Rat.abs]
    have he := ulpExp_eq_of_bracket (f := Format.binary32) (x := 1 + (2 : Rat) ^ (-23 : Int))
      (e := -23) hmn
      (by rw [show (2 : Rat) ^ ((-23 : Int) + Format.binary32.mantissaBitsWithoutImplicit) = 1 from
        Rat.zpow_zero 2]; grind [Rat.abs])
      (by rw [show (2 : Rat) ^ ((-23 : Int) + Format.binary32.mantissaBits) = 2 from
        Rat.zpow_one 2]; grind [Rat.abs])
    unfold ulp; rw [he]
  have h25_le_1 : (2 : Rat) ^ (-25 : Int) ≤ 1 := by
    simpa [Rat.zpow_zero] using zpow_mono (show (-25 : Int) ≤ 0 by omega)
  have hgt : (1 / 2 : Rat) * ulp Format.binary32 (1 + (2 : Rat) ^ (-23 : Int)) <
      (-3 * (2 : Rat) ^ (-25 : Int)).abs := by rw [hulp]; grind [Rat.abs]
  refine ⟨f32One, f32QuarterUlp, f32OnePlusUlp, f32UlpOne, f32NegThreeQuartersUlp,
    1, (2 : Rat) ^ (-25 : Int), 1 + (2 : Rat) ^ (-23 : Int),
    (2 : Rat) ^ (-23 : Int), -3 * (2 : Rat) ^ (-25 : Int),
    f32One_toRat?, f32QuarterUlp_toRat?, f32OnePlusUlp_toRat?,
    f32UlpOne_toRat?, f32NegThreeQuartersUlp_toRat?,
    by grind [Rat.abs], f32_rup_rounds_add, ?_, ?_, by grind, hgt, ?_⟩
  · exact roundsMode_rup_exact
      (by rw [show 1 + (2 : Rat) ^ (-23 : Int) - 1 = (2 : Rat) ^ (-23 : Int) by grind]
          exact f32UlpOne_toRat?)
      (by grind) (by rw [show f32UlpOne.sign = false by decide]; grind)
  · exact roundsMode_rup_exact
      (by rw [show (2 : Rat) ^ (-25 : Int) - (2 : Rat) ^ (-23 : Int) = -3 * (2 : Rat) ^ (-25 : Int)
            by grind]
          exact f32NegThreeQuartersUlp_toRat?)
      (by grind) (by rw [show f32NegThreeQuartersUlp.sign = true by decide]; grind)
  · rintro ⟨hv, lv, hhi, hlo, hle⟩
    rw [f32OnePlusUlp_toRat?] at hhi; rw [f32NegThreeQuartersUlp_toRat?] at hlo
    cases hhi; cases hlo; grind

end DirectedCounterexample

end DoubleDouble

end
