module

public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.NondetNormalFloat.Lemmas
public import Kraken.Float.WPTactic

@[expose] public section

namespace KahanQuadratic

open Float.Model UnpackedFloat
open NondetFloatCore hiding Format
open NondetNormalFloat

/-! ## Format Unit Roundoff & Basic `Rat` Helpers -/

/-- Worst-case directed-rounding relative error bound `u(f) = 2^(-m)` where
`m = f.mantissaBitsWithoutImplicit` (for `binary64`, `u = 2^(-52)`; for `binary32`, `u = 2^(-23)`). -/
def u (f : Format) : Rat := (2 : Rat) ^ (-(f.mantissaBitsWithoutImplicit : Int))

theorem rat_zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e :=
  Rat.zpow_pos (by decide : (0 : Rat) < 2)

theorem rat_zpow_ne_zero (e : Int) : (2 : Rat) ^ e ≠ 0 :=
  Rat.ne_of_gt (rat_zpow_pos e)

theorem u_pos (f : Format) : (0 : Rat) < u f :=
  rat_zpow_pos _

private theorem zpow_add2 (a b : Int) : (2 : Rat) ^ (a + b) = (2 : Rat) ^ a * (2 : Rat) ^ b :=
  Rat.zpow_add (by decide) a b

private theorem nat2_mul_zpow (n : Nat) (e : Int) :
    ((2 ^ n : Nat) : Rat) * (2 : Rat) ^ e = (2 : Rat) ^ ((n : Int) + e) := by
  rw [Rat.natCast_pow, Rat.natCast_ofNat, ← Rat.zpow_natCast, ← zpow_add2]

theorem rat_zpow_mono {e1 e2 : Int} (h : e1 ≤ e2) : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  rw [show e2 = e1 + k by omega, zpow_add2]
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ (k : Int) := by
    simpa [Rat.zpow_natCast] using Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := k))
  simpa using Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (rat_zpow_pos e1))

theorem rat_zpow_strictMono {e1 e2 : Int} (h : e1 < e2) : (2 : Rat) ^ e1 < (2 : Rat) ^ e2 := by
  have := zpow_add2 e1 1; have := rat_zpow_mono (show e1 + 1 ≤ e2 by omega)
  have := rat_zpow_pos e1; rw [Rat.zpow_one] at *; grind

private theorem zpow_le_exp {e1 e2 : Int} (h : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2) : e1 ≤ e2 := by
  by_cases hle : e1 ≤ e2
  · exact hle
  · have := rat_zpow_strictMono (show e2 < e1 by omega); grind

private theorem zpow_lt_exp {e1 e2 : Int} (h : (2 : Rat) ^ e1 < (2 : Rat) ^ e2) : e1 < e2 := by
  by_cases hlt : e1 < e2
  · exact hlt
  · have := rat_zpow_mono (show e2 ≤ e1 by omega); grind

theorem u_le_quarter {f : Format} (hm : 2 ≤ f.mantissaBitsWithoutImplicit) :
    u f ≤ (1 : Rat) / 4 := by
  have hq : (2 : Rat) ^ (-2 : Int) = (1 : Rat) / 4 := by
    rw [Rat.zpow_neg, Rat.div_def, Rat.one_mul]; rfl
  rw [u, ← hq]; exact rat_zpow_mono (by omega)

theorem minNormal_pos (f : Format) : (0 : Rat) < minNormal f :=
  rat_zpow_pos (emin f)

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  have hm {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) := Rat.mul_nonneg ha hb
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have := hm hx hy; grind [Rat.abs]
  · have := hm hx (show 0 ≤ -y by grind); grind [Rat.abs]
  · have := hm (show 0 ≤ -x by grind) hy; grind [Rat.abs]
  · have := hm (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); grind [Rat.abs]

theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by grind [Rat.abs]
theorem rat_abs_nonneg (x : Rat) : (0 : Rat) ≤ x.abs := by grind [Rat.abs]
theorem rat_le_abs (x : Rat) : x ≤ x.abs := by grind [Rat.abs]
theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by grind [Rat.abs]
theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by grind [Rat.abs]
theorem rat_abs_sub_le (x y : Rat) : (x - y).abs ≤ x.abs + y.abs := by grind [Rat.abs]
theorem rat_abs_tri (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by grind [Rat.abs]
theorem rat_abs_of_nonneg {x : Rat} (h : 0 ≤ x) : x.abs = x := by grind [Rat.abs]
theorem rat_abs_of_nonpos {x : Rat} (h : x ≤ 0) : x.abs = -x := by grind [Rat.abs]
theorem rat_sq_eq_abs_sq (x : Rat) : x * x = x.abs * x.abs := by grind [Rat.abs]
theorem rat_mul_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := Rat.mul_nonneg hx hy

theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  rw [rat_sq_eq_abs_sq]; exact Rat.mul_nonneg (rat_abs_nonneg x) (rat_abs_nonneg x)

theorem rat_le_of_mul_le_mul_left {c x y : Rat} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  simp only [← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hc), Rat.one_mul] at this
  exact this

private theorem mul_le_mul_nn {a b c d : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    a * b ≤ c * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hbd ha) (Rat.mul_le_mul_of_nonneg_right hac (by grind))

private theorem mul_lt_mul_pos {a b c d : Rat} (ha : 0 < a) (hb : 0 < b) (hac : a < c) (hbd : b < d) :
    a * b < c * d := by
  have := Rat.mul_lt_mul_of_pos_left hbd ha
  have := Rat.mul_lt_mul_of_pos_right hac (show 0 < d by grind)
  grind

private theorem le_of_sq_le {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have := Rat.mul_le_mul_of_nonneg_left (show b ≤ a by grind) hb
    have := Rat.mul_lt_mul_of_pos_right (show b < a by grind) (show 0 < a by grind)
    grind

private theorem int_abs_natAbs (k : Int) : (k : Rat).abs = (k.natAbs : Rat) := by
  by_cases hk : k < 0
  · rw [rat_abs_of_nonpos (Rat.le_of_lt (by simpa using Rat.intCast_lt_intCast.mpr hk)),
      ← Rat.intCast_neg, ← Rat.intCast_natCast]; congr 1; omega
  · rw [rat_abs_of_nonneg (by simpa using Rat.intCast_le_intCast.mpr (show (0 : Int) ≤ k by omega)),
      ← Rat.intCast_natCast]; congr 1; omega

private theorem mul_zpow_le_iff {x y : Rat} {e : Int} :
    x * (2 : Rat) ^ e ≤ y * (2 : Rat) ^ e ↔ x ≤ y :=
  ⟨fun h => Rat.le_of_mul_le_mul_right h (rat_zpow_pos e),
   fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (rat_zpow_pos e))⟩

private theorem mul_zpow_lt_iff {x y : Rat} {e : Int} :
    x * (2 : Rat) ^ e < y * (2 : Rat) ^ e ↔ x < y :=
  ⟨fun h => by
    have := Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr (rat_zpow_pos e))
    simpa [Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_zpow_ne_zero e)] using this,
   fun h => Rat.mul_lt_mul_of_pos_right h (rat_zpow_pos e)⟩

private theorem natAbs_lt_of_mul_zpow_lt {k p : Int} {n : Nat}
    (h : ((k : Rat) * (2 : Rat) ^ p).abs < (2 : Rat) ^ (p + n)) : k.natAbs < 2 ^ n := by
  rw [rat_abs_mul, int_abs_natAbs, rat_abs_of_nonneg (Rat.le_of_lt (rat_zpow_pos p)),
    show p + (n : Int) = (n : Int) + p by omega, ← nat2_mul_zpow, mul_zpow_lt_iff] at h
  exact Rat.natCast_lt_natCast.mp h

private theorem ge_minNormal_of_grid {f : Format} {x : Rat}
    (hx : 0 < x) (hg : ∃ k : Int, x = (k : Rat) * minNormal f) : minNormal f ≤ x := by
  obtain ⟨k, rfl⟩ := hg
  have hk : (0 : Int) < k := Rat.intCast_lt_intCast.mp <| by
    have : (0 : Rat) * minNormal f < (k : Rat) * minNormal f := by simpa using hx
    exact mul_zpow_lt_iff.mp this
  have h1 : (1 : Rat) ≤ (k : Rat) := by simpa using Rat.intCast_le_intCast.mpr (show (1 : Int) ≤ k by omega)
  simpa using Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (minNormal_pos f))

theorem rat_abs_div (x y : Rat) : (x / y).abs = x.abs / y.abs := by
  by_cases hy : y = 0
  · subst hy; simp [Rat.div_def]
  · have hmul : (x / y) * y = x := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hy, Rat.mul_one]
    have habs : (x / y).abs * y.abs = x.abs := by rw [← rat_abs_mul, hmul]
    have hyne : y.abs ≠ 0 := by grind [Rat.abs]
    rw [← habs, Rat.div_def ((x / y).abs * y.abs), Rat.mul_assoc, Rat.mul_inv_cancel _ hyne, Rat.mul_one]

/-! ## Format Exponent Bounds (`3 ≤ f.exponentBits`) -/

theorem bias_ge_three {f : Format} (he : 3 ≤ f.exponentBits) : 3 ≤ f.exponentBias := by
  unfold Format.exponentBias
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ f.exponentBits - 1 by omega); omega

theorem emin_le_neg_two {f : Format} (he : 3 ≤ f.exponentBits) : emin f ≤ -2 := by
  have := bias_ge_three he; unfold emin; omega

theorem emax_ge_three {f : Format} (he : 3 ≤ f.exponentBits) : 3 ≤ emax f := by
  have := bias_ge_three he; unfold emax; omega

theorem maxFinite_lt_zpow (f : Format) : maxFinite f < (2 : Rat) ^ (emax f + 1) := by
  unfold maxFinite
  have h1 : ((2 ^ f.mantissaBits - 1 : Nat) : Rat) < ((2 ^ f.mantissaBits : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (by have := Nat.one_le_two_pow (n := f.mantissaBits); omega)
  have h2 := Rat.mul_lt_mul_of_pos_right h1 (rat_zpow_pos (emax f - (f.mantissaBitsWithoutImplicit : Int)))
  rw [nat2_mul_zpow] at h2
  rwa [show (f.mantissaBits : Int) + (emax f - f.mantissaBitsWithoutImplicit) = emax f + 1 by
    unfold Format.mantissaBits; omega] at h2

theorem maxFinite_ge_eight {f : Format} (he : 3 ≤ f.exponentBits) : (8 : Rat) ≤ maxFinite f := by
  have hemax := emax_ge_three he; unfold maxFinite
  have h2m : 2 ^ f.mantissaBitsWithoutImplicit ≤ 2 ^ f.mantissaBits - 1 := by
    rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
    have := Nat.one_le_two_pow (n := f.mantissaBitsWithoutImplicit); omega
  have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h2m)
    (Rat.le_of_lt (rat_zpow_pos (emax f - f.mantissaBitsWithoutImplicit)))
  rw [nat2_mul_zpow, show (f.mantissaBitsWithoutImplicit : Int) + (emax f - f.mantissaBitsWithoutImplicit) = emax f by omega] at h1
  exact Rat.le_trans (show (8 : Rat) ≤ (2 : Rat) ^ emax f from (show (8 : Rat) = (2 : Rat) ^ (3 : Int) by decide) ▸ rat_zpow_mono hemax) h1

/-! ## Exact Binade Existence -/

theorem rat_eq_num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  rw [← Rat.mkRat_eq_div, ← Rat.normalize_eq_mkRat q.den_nz, Rat.normalize_self]

theorem rat_floor_le (q : Rat) : (q.floor : Rat) ≤ q :=
  Rat.le_floor_iff.mp (Int.le_refl _)

theorem rat_lt_floor_add_one (q : Rat) : q < (q.floor : Rat) + 1 := by
  simpa [Rat.intCast_add] using Rat.floor_lt_iff.mp (show q.floor < q.floor + 1 by omega)

theorem rat_le_ceil (q : Rat) : q ≤ (q.ceil : Rat) :=
  Rat.ceil_le_iff.mp (Int.le_refl _)

theorem nat_le_sqrt_of_mul_le {a b : Nat} (h : a * a ≤ b) : a ≤ Nat.sqrt b := by
  by_cases hlt : a ≤ Nat.sqrt b
  · exact hlt
  · have := Nat.mul_le_mul (show Nat.sqrt b + 1 ≤ a by omega) (show Nat.sqrt b + 1 ≤ a by omega)
    have := Nat.lt_succ_sqrt b; simp only [Nat.succ_eq_add_one] at this; omega

theorem exists_binade {q : Rat} (hq : 0 < q) :
    ∃ e : Int, (2 : Rat) ^ e ≤ q ∧ q < (2 : Rat) ^ (e + 1) := by
  have hden_pos : (0 : Rat) < (q.den : Rat) := Rat.natCast_lt_natCast.mpr q.den_pos
  have hqmul : q * (q.den : Rat) = (q.num : Rat) := by
    conv => lhs; arg 1; rw [rat_eq_num_div_den q]
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hden_pos), Rat.mul_one]
  have hnum_pos : 0 < q.num := by
    have := Rat.mul_lt_mul_of_pos_right hq hden_pos
    rw [hqmul, Rat.zero_mul] at this; exact Rat.intCast_lt_intCast.mp (by simpa using this)
  let n : Nat := q.num.toNat; let a : Nat := Nat.log2 n; let b : Nat := Nat.log2 q.den
  have hn_eq : (n : Rat) = (q.num : Rat) := by rw [← Rat.intCast_natCast]; congr 1; omega
  have ha_lo : 2 ^ a ≤ n := Nat.log2_self_le (by omega)
  have ha_hi : n < 2 ^ (a + 1) := Nat.lt_log2_self
  have hb_lo : 2 ^ b ≤ q.den := Nat.log2_self_le (by have := q.den_pos; omega)
  have hb_hi : q.den < 2 ^ (b + 1) := Nat.lt_log2_self
  have hq_lo : (2 : Rat) ^ ((a : Int) - b - 1) ≤ q := by
    have h1 : (2 : Rat) ^ ((a : Int) - b - 1) * (q.den : Rat) ≤ q * (q.den : Rat) := by
      rw [hqmul, ← hn_eq]
      refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hb_hi))
        (Rat.le_of_lt (rat_zpow_pos _))) ?_
      rw [Rat.mul_comm, nat2_mul_zpow, show ((b + 1 : Nat) : Int) + ((a : Int) - b - 1) = (a : Int) by omega,
        Rat.zpow_natCast, ← Rat.natCast_ofNat, ← Rat.natCast_pow]
      exact Rat.natCast_le_natCast.mpr ha_lo
    exact Rat.le_of_mul_le_mul_right h1 hden_pos
  have hq_hi : q < (2 : Rat) ^ ((a : Int) - b + 1) := by
    have h1 : q * (q.den : Rat) < (2 : Rat) ^ ((a : Int) - b + 1) * (q.den : Rat) := by
      rw [hqmul, ← hn_eq]
      have hlt : (n : Rat) < ((2 ^ (a + 1) : Nat) : Rat) := Rat.natCast_lt_natCast.mpr ha_hi
      have hle : ((2 ^ (a + 1) : Nat) : Rat) ≤ (2 : Rat) ^ ((a : Int) - b + 1) * (q.den : Rat) := by
        rw [← Rat.mul_one ((2 ^ (a + 1) : Nat) : Rat), ← Rat.zpow_zero (2 : Rat), nat2_mul_zpow,
          show ((a + 1 : Nat) : Int) + 0 = (b : Int) + ((a : Int) - b + 1) by omega, ← nat2_mul_zpow, Rat.mul_comm]
        exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hb_lo) (Rat.le_of_lt (rat_zpow_pos _))
      grind
    have := Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr hden_pos)
    simpa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hden_pos)] using this
  by_cases hmid : q < (2 : Rat) ^ ((a : Int) - b)
  · exact ⟨(a : Int) - b - 1, hq_lo, by simpa [Int.sub_add_cancel] using hmid⟩
  · exact ⟨(a : Int) - b, by grind, hq_hi⟩

/-! ## `NormalRep` Dyadic Grid & `Bits` Algebra -/

theorem normalRep_zero (f : Format) : NormalRep f 0 :=
  ⟨⟨0⟩, by simp [Bits.toNormalRat?, Bits.normVal?, Bits.exp, Bits.mant,
    unpackExponent, unpackMantissa, Nat.ne_zero_of_lt f.he]⟩

theorem normalRep_neg {f : Format} {x : Rat} (hx : NormalRep f x) : NormalRep f (-x) :=
  let ⟨a, ha⟩ := hx; ⟨a.neg, WPTactic.bits_neg_toNormalRat? ha⟩

theorem normalRep_of_dyadic {f : Format} (e : Int) (k : Int)
    (he_lo : emin f ≤ e) (he_hi : e ≤ emax f)
    (hk_lo : 2 ^ f.mantissaBitsWithoutImplicit ≤ k.natAbs)
    (hk_hi : k.natAbs < 2 ^ (f.mantissaBitsWithoutImplicit + 1)) :
    NormalRep f ((k : Rat) * (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int))) := by
  suffices hpos : NormalRep f ((k.natAbs : Rat) * (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int))) by
    by_cases hk : k < 0
    · simpa [← Rat.neg_mul, ← Rat.intCast_natCast, ← Rat.intCast_neg, show -(k.natAbs : Int) = k by omega]
        using normalRep_neg hpos
    · rwa [← Rat.intCast_natCast, show (k.natAbs : Int) = k by omega] at hpos
  let eNat : Nat := (e + (f.exponentBias : Int)).toNat
  let mNat : Nat := k.natAbs - 2 ^ f.mantissaBitsWithoutImplicit
  have h2e : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
    have := f.he; rw [← Nat.pow_succ']; congr 1; omega
  have h2e_pos : 1 < 2 ^ (f.exponentBits - 1) := Nat.one_lt_two_pow (by have := f.he; omega)
  have hbias : f.exponentBias = 2 ^ (f.exponentBits - 1) - 1 := rfl
  have heNat_pos : 1 ≤ eNat := by unfold emin at he_lo; omega
  have heNat_lt : eNat < 2 ^ f.exponentBits - 1 := by unfold emax at he_hi; omega
  have hmNat_lt : mNat < 2 ^ f.mantissaBitsWithoutImplicit := by rw [Nat.pow_succ'] at hk_hi; omega
  let raw := packComponents f .positive (.ofNat _ eNat) (.ofNat _ mNat)
  have hmsb : raw.msb = false := by simp [raw, packComponents, BitVec.msb_append, Sign.toBitVec]
  refine ⟨⟨raw⟩, ?_⟩
  simp [Bits.toNormalRat?, Bits.normVal?, Bits.sign, Bits.exp, Bits.mant, raw, hmsb,
    BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj,
    Nat.mod_eq_of_lt (show eNat < 2 ^ f.exponentBits by omega), Nat.mod_eq_of_lt hmNat_lt,
    show eNat ≠ 2 ^ f.exponentBits - 1 by omega, show eNat ≠ 0 by omega,
    show 2 ^ f.mantissaBitsWithoutImplicit + mNat = k.natAbs by omega,
    show (eNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit = e - f.mantissaBitsWithoutImplicit by
      unfold emin at he_lo; omega]

/-- General dyadic normal representability: any integer multiple `k * 2^p` with `|k| < 2^(m+1)`,
`emin f ≤ p`, and `|k * 2^p| ≤ maxFinite f` is `NormalRep f`. -/
theorem normalRep_of_int_mul_zpow {f : Format} (p : Int) (k : Int)
    (hp_lo : emin f ≤ p)
    (hk_hi : k.natAbs < 2 ^ (f.mantissaBitsWithoutImplicit + 1))
    (hmax : ((k : Rat) * (2 : Rat) ^ p).abs ≤ maxFinite f) :
    NormalRep f ((k : Rat) * (2 : Rat) ^ p) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using normalRep_zero f
  · let j : Nat := Nat.log2 k.natAbs
    have hj_lo : 2 ^ j ≤ k.natAbs := Nat.log2_self_le (by omega)
    have hj_hi : k.natAbs < 2 ^ (j + 1) := Nat.lt_log2_self
    have hj_le : j ≤ f.mantissaBitsWithoutImplicit := by
      by_cases h : j ≤ f.mantissaBitsWithoutImplicit
      · exact h
      · have := Nat.pow_le_pow_right (n := 2) (by omega) (show f.mantissaBitsWithoutImplicit + 1 ≤ j by omega); omega
    let shift : Nat := f.mantissaBitsWithoutImplicit - j
    let k' : Int := k * (2 ^ shift : Nat); let e : Int := p + j
    have hk'_abs : k'.natAbs = k.natAbs * 2 ^ shift := by simp [k', Int.natAbs_mul]
    have hk'_lo : 2 ^ f.mantissaBitsWithoutImplicit ≤ k'.natAbs := by
      rw [hk'_abs, show f.mantissaBitsWithoutImplicit = j + shift by omega, Nat.pow_add]
      exact Nat.mul_le_mul_right _ hj_lo
    have hk'_hi : k'.natAbs < 2 ^ (f.mantissaBitsWithoutImplicit + 1) := by
      rw [hk'_abs, show f.mantissaBitsWithoutImplicit + 1 = (j + 1) + shift by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hj_hi (Nat.two_pow_pos shift)
    have he_hi : e ≤ emax f := by
      have h1 : (2 : Rat) ^ e ≤ ((k : Rat) * (2 : Rat) ^ p).abs := by
        rw [rat_abs_mul, int_abs_natAbs, rat_abs_of_nonneg (Rat.le_of_lt (rat_zpow_pos p)),
          show e = (j : Int) + p by omega, ← nat2_mul_zpow]
        exact mul_zpow_le_iff.mpr (Rat.natCast_le_natCast.mpr hj_lo)
      have := zpow_lt_exp (show (2 : Rat) ^ e < (2 : Rat) ^ (emax f + 1) by have := maxFinite_lt_zpow f; grind)
      omega
    have heq : (k : Rat) * (2 : Rat) ^ p = (k' : Rat) * (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int)) := by
      rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc, nat2_mul_zpow]; congr 2; omega
    rw [heq]; exact normalRep_of_dyadic e k' (by omega) he_hi hk'_lo hk'_hi

theorem normalRep_zpow {f : Format} (e : Int) (he_lo : emin f ≤ e) (he_hi : e ≤ emax f) :
    NormalRep f ((2 : Rat) ^ e) := by
  have h := normalRep_of_dyadic (f := f) e (2 ^ f.mantissaBitsWithoutImplicit : Nat) he_lo he_hi
    (by simp) (by rw [Int.natAbs_natCast, Nat.pow_succ']; have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; omega)
  rwa [Rat.intCast_natCast, nat2_mul_zpow, show (f.mantissaBitsWithoutImplicit : Int) + (e - f.mantissaBitsWithoutImplicit) = e by omega] at h

theorem normalRep_neg_zpow {f : Format} (e : Int) (he_lo : emin f ≤ e) (he_hi : e ≤ emax f) :
    NormalRep f (-((2 : Rat) ^ e)) :=
  normalRep_neg (normalRep_zpow e he_lo he_hi)

theorem normalRep_four {f : Format} (he : 3 ≤ f.exponentBits) : NormalRep f 4 := by
  simpa [show (2 : Rat) ^ (2 : Int) = 4 by decide] using
    normalRep_zpow (f := f) 2 (by have := emin_le_neg_two he; omega) (by have := emax_ge_three he; omega)

theorem normalRep_neg_four {f : Format} (he : 3 ≤ f.exponentBits) : NormalRep f (-4) :=
  normalRep_neg (normalRep_four he)

theorem normalRep_neg_half {f : Format} (he : 3 ≤ f.exponentBits) : NormalRep f (-1 / 2) := by
  have h := normalRep_neg_zpow (f := f) (-1) (by have := emin_le_neg_two he; omega)
    (by have := emax_ge_three he; omega)
  rwa [show -((2 : Rat) ^ (-1 : Int)) = -1 / 2 by rw [Rat.zpow_neg, Rat.zpow_one, Rat.div_def]; grind] at h

/-! ## `Bits` Decomposition, Sign, `neg`, and `copysign` -/

theorem Bits.toNormalRat?_decomp {f : Format} {a : Bits f} {q : Rat}
    (ha : a.toNormalRat? = some q) (hq : q ≠ 0) :
    ∃ (e k : Int), emin f ≤ e ∧ e ≤ emax f ∧
      2 ^ f.mantissaBitsWithoutImplicit ≤ k.natAbs ∧
      k.natAbs < 2 ^ (f.mantissaBitsWithoutImplicit + 1) ∧
      q = (k : Rat) * (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int)) ∧
      (2 : Rat) ^ e ≤ q.abs ∧ q.abs < (2 : Rat) ^ (e + 1) := by
  have hv := NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp ha
  unfold NondetFloatCore.Bits.normVal? at hv
  split at hv
  · split at hv <;> cases hv
  · split at hv
    · split at hv
      · simp only [Option.some.injEq, Val.fin.injEq, true_and] at hv; exact (hq hv.symm).elim
      · cases hv
    · rename_i he_ne he0
      simp only [Option.some.injEq, Val.fin.injEq, true_and] at hv
      have hf := f.he; have hmant_lt := a.mant.isLt; have := a.exp.isLt
      have hne_nat : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := by
        simpa [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj] using he_ne
      have he_pos : 1 ≤ a.exp.toNat := by
        have : a.exp.toNat ≠ 0 := by simpa [← BitVec.toNat_inj] using he0
        omega
      have hpow : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      have h2 : 1 < 2 ^ (f.exponentBits - 1) := Nat.one_lt_two_pow (by omega)
      have hbias : f.exponentBias = 2 ^ (f.exponentBits - 1) - 1 := rfl
      let e : Int := (a.exp.toNat : Int) - (f.exponentBias : Int)
      let magNat : Nat := 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat
      let k : Int := if a.sign then -(magNat : Int) else (magNat : Int)
      have hk_abs : k.natAbs = magNat := by cases hs : a.sign <;> simp [k, hs]
      have hq_eq : q = (k : Rat) * (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int)) := by
        rw [← hv]; cases hs : a.sign <;> simp [k, e, magNat, hs, Rat.neg_mul, Rat.intCast_natCast]
      have hq_abs : q.abs = (magNat : Rat) * (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int)) := by
        rw [hq_eq, rat_abs_mul, int_abs_natAbs, hk_abs, rat_abs_of_nonneg (Rat.le_of_lt (rat_zpow_pos _))]
      have hbin_lo : (2 : Rat) ^ e ≤ q.abs := by
        rw [hq_abs]
        have h := mul_zpow_le_iff (e := e - (f.mantissaBitsWithoutImplicit : Int)).mpr
          (Rat.natCast_le_natCast.mpr (show 2 ^ f.mantissaBitsWithoutImplicit ≤ magNat by omega))
        rwa [nat2_mul_zpow, show (f.mantissaBitsWithoutImplicit : Int) + (e - f.mantissaBitsWithoutImplicit) = e by omega] at h
      have hbin_hi : q.abs < (2 : Rat) ^ (e + 1) := by
        rw [hq_abs]
        have h := mul_zpow_lt_iff (e := e - (f.mantissaBitsWithoutImplicit : Int)).mpr
          (Rat.natCast_lt_natCast.mpr (show magNat < 2 ^ (f.mantissaBitsWithoutImplicit + 1) by rw [Nat.pow_succ']; omega))
        rwa [nat2_mul_zpow, show ((f.mantissaBitsWithoutImplicit + 1 : Nat) : Int) + (e - f.mantissaBitsWithoutImplicit) = e + 1 by omega] at h
      exact ⟨e, k, by unfold emin; omega, by unfold emax; omega, by omega,
        by rw [hk_abs, Nat.pow_succ']; omega, hq_eq, hbin_lo, hbin_hi⟩

theorem normalRep_mul_zpow {f : Format} {x : Rat} (hx : NormalRep f x) (d : Int)
    (hlo : x = 0 ∨ minNormal f ≤ (x * (2 : Rat) ^ d).abs)
    (hhi : (x * (2 : Rat) ^ d).abs ≤ maxFinite f) :
    NormalRep f (x * (2 : Rat) ^ d) := by
  by_cases hx0 : x = 0
  · subst hx0; simpa using normalRep_zero f
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨e, k, _, _, hk_lo, hk_hi, rfl, hbin_lo, hbin_hi⟩ := Bits.toNormalRat?_decomp ha hx0
    have hlo' := hlo.resolve_left hx0
    have hmul_abs : ((k : Rat) * (2 : Rat) ^ (e - ↑f.mantissaBitsWithoutImplicit) * (2 : Rat) ^ d).abs =
        ((k : Rat) * (2 : Rat) ^ (e - ↑f.mantissaBitsWithoutImplicit)).abs * (2 : Rat) ^ d := by
      rw [rat_abs_mul, rat_abs_of_nonneg (Rat.le_of_lt (rat_zpow_pos d))]
    have he_lo : emin f ≤ e + d := by
      have h1 : ((k : Rat) * (2 : Rat) ^ (e - ↑f.mantissaBitsWithoutImplicit) * (2 : Rat) ^ d).abs <
          (2 : Rat) ^ (e + d + 1) := by
        rw [hmul_abs, show e + d + 1 = (e + 1) + d by omega, zpow_add2]; exact mul_zpow_lt_iff.mpr hbin_hi
      have := zpow_lt_exp (show (2 : Rat) ^ emin f < (2 : Rat) ^ (e + d + 1) by unfold minNormal at hlo'; grind)
      omega
    have he_hi : e + d ≤ emax f := by
      have h1 : (2 : Rat) ^ (e + d) ≤
          ((k : Rat) * (2 : Rat) ^ (e - ↑f.mantissaBitsWithoutImplicit) * (2 : Rat) ^ d).abs := by
        rw [hmul_abs, zpow_add2]; exact mul_zpow_le_iff.mpr hbin_lo
      have := zpow_lt_exp (show (2 : Rat) ^ (e + d) < (2 : Rat) ^ (emax f + 1) by have := maxFinite_lt_zpow f; grind)
      omega
    rw [Rat.mul_assoc, ← zpow_add2, show e - ↑f.mantissaBitsWithoutImplicit + d = (e + d) - ↑f.mantissaBitsWithoutImplicit by omega]
    exact normalRep_of_dyadic (e + d) k he_lo he_hi hk_lo hk_hi

theorem Bits.toNormalRat?_neg {f : Format} {a : Bits f} {q : Rat}
    (ha : a.toNormalRat? = some q) : a.neg.toNormalRat? = some (-q) :=
  WPTactic.bits_neg_toNormalRat? ha

theorem Bits.toNormalRat?_copysign {f : Format} {x y : Bits f} {qx : Rat}
    (hx : x.toNormalRat? = some qx) (hqx : 0 ≤ qx) :
    (x.copysign y).toNormalRat? = some (if y.sign then -qx else qx) := by
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  have hex {s l : Nat} (hl : s + l < f.numBits) : (x.copysign y).raw.extractLsb' s l = x.raw.extractLsb' s l := by
    ext i hi
    simp [← BitVec.getLsbD_eq_getElem, Bits.copysign, Bits.abs, Bits.signMask, BitVec.getLsbD_intMin, hi,
      show s + i < f.numBits by omega, show s + i + 1 ≠ f.numBits by omega]
  have hexp : (x.copysign y).exp = x.exp := hex (by omega)
  have hmant : (x.copysign y).mant = x.mant := hex (by omega)
  have hsign : (x.copysign y).sign = y.sign := by
    have h0 : 0 < f.numBits := by have := f.he; omega
    simp [Bits.sign, Bits.copysign, Bits.abs, Bits.signMask, BitVec.msb_or, BitVec.msb_and,
      BitVec.msb_not, BitVec.msb_intMin, h0]
  have hm_pos : (0 : Rat) < ((2 ^ f.mantissaBitsWithoutImplicit + x.mant.toNat : Nat) : Rat) *
      (2 : Rat) ^ ((x.exp.toNat : Int) - ↑f.exponentBias - ↑f.mantissaBitsWithoutImplicit) :=
    Rat.mul_pos (Rat.natCast_lt_natCast.mpr (show 0 < 2 ^ f.mantissaBitsWithoutImplicit + x.mant.toNat by
      have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; omega)) (rat_zpow_pos _)
  grind [Bits.toNormalRat?, Bits.normVal?]

theorem Bits.toNormalRat?_sign {f : Format} {a : Bits f} {q : Rat}
    (ha : a.toNormalRat? = some q) :
    (q < 0 → a.sign = true) ∧ (0 < q → a.sign = false) := by
  have hm_pos : (0 : Rat) < ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
      (2 : Rat) ^ ((a.exp.toNat : Int) - ↑f.exponentBias - ↑f.mantissaBitsWithoutImplicit) :=
    Rat.mul_pos (Rat.natCast_lt_natCast.mpr (show 0 < 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat by
      have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; omega)) (rat_zpow_pos _)
  grind [Bits.toNormalRat?, Bits.normVal?]

/-! ## Normal-Range `Rounds` and `SqrtRounds` Bounds -/

theorem Rounds.normal_rel {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : minNormal f ≤ q.abs) (hhi : q.abs ≤ maxFinite f)
    (hr : Rounds f q zs r) :
    ∃ rv : Rat, r.toNormalRat? = some rv ∧
      (rv - q).abs ≤ u f * q.abs ∧
      (rv - q).abs ≤ u f * rv.abs ∧
      (0 < q → 0 < rv) ∧ (q < 0 → rv < 0) ∧
      ∀ e : Int, (2 : Rat) ^ e ≤ q.abs → q.abs < (2 : Rat) ^ (e + 1) →
        (rv - q).abs < (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int)) ∧
        ∃ k : Int, rv = (k : Rat) * (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int)) := by
  have hmn : 0 < minNormal f := minNormal_pos f
  have hq_ne : q ≠ 0 := by grind [Rat.abs]
  have ⟨s, rv, hnv, _, hbr⟩ : ∃ s rv, r.normVal? = some (.fin s rv) ∧ SignOk q zs s ∧
      Brackets f (· ≤ q) (q ≤ ·) rv := by
    unfold Rounds at hr; cases hv : r.normVal? <;> rw [hv] at hr
    · cases r.sign <;> simp at hr <;> grind [Rat.abs]
    · rename_i v; cases v with
      | nan => exact hr.elim
      | inf _ => grind [Rat.abs, hr.2]
      | fin s rv => exact ⟨s, rv, rfl, hr.1, hr.2⟩
  have hr_rat : r.toNormalRat? = some rv := by simp [Bits.toNormalRat?, hnv]
  have hbin : ∀ e : Int, (2 : Rat) ^ e ≤ q.abs → q.abs < (2 : Rat) ^ (e + 1) →
      (rv - q).abs < (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int)) ∧
      (2 : Rat) ^ e ≤ rv.abs ∧ (0 < q → 0 < rv) ∧ (q < 0 → rv < 0) ∧
      ∃ k : Int, rv = (k : Rat) * (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int)) := by
    intro e he_bin_lo he_bin_hi
    have he_lo : emin f ≤ e := by
      have := zpow_lt_exp (show (2 : Rat) ^ emin f < (2 : Rat) ^ (e + 1) by unfold minNormal at hlo; grind); omega
    have he_hi : e ≤ emax f := by
      have := zpow_lt_exp (show (2 : Rat) ^ e < (2 : Rat) ^ (emax f + 1) by have := maxFinite_lt_zpow f; grind); omega
    let m := f.mantissaBitsWithoutImplicit
    let step : Rat := (2 : Rat) ^ (e - (m : Int))
    have hstep_pos : 0 < step := rat_zpow_pos _
    let scaled : Rat := q * (2 : Rat) ^ ((m : Int) - e)
    have hscaled_eq : q = scaled * step := by
      simp only [scaled, step, Rat.mul_assoc, ← zpow_add2,
        show (m : Int) - e + (e - m) = 0 by omega, Rat.zpow_zero, Rat.mul_one]
    have hscaled_abs : scaled.abs = q.abs * (2 : Rat) ^ ((m : Int) - e) := by
      rw [rat_abs_mul, rat_abs_of_nonneg (Rat.le_of_lt (rat_zpow_pos _))]
    have hscaled_lo : ((2 ^ m : Nat) : Rat) ≤ scaled.abs := by
      rw [hscaled_abs, show ((2 ^ m : Nat) : Rat) = (2 : Rat) ^ e * (2 : Rat) ^ ((m : Int) - e) by
        rw [← zpow_add2, show e + ((m : Int) - e) = (m : Int) by omega, Rat.zpow_natCast, ← Rat.natCast_ofNat, ← Rat.natCast_pow]]
      exact mul_zpow_le_iff.mpr he_bin_lo
    have hscaled_hi : scaled.abs < ((2 ^ (m + 1) : Nat) : Rat) := by
      rw [hscaled_abs, show ((2 ^ (m + 1) : Nat) : Rat) = (2 : Rat) ^ (e + 1) * (2 : Rat) ^ ((m : Int) - e) by
        rw [← zpow_add2, show e + 1 + ((m : Int) - e) = ((m + 1 : Nat) : Int) by omega, Rat.zpow_natCast, ← Rat.natCast_ofNat, ← Rat.natCast_pow]]
      exact mul_zpow_lt_iff.mpr he_bin_hi
    have hrep_k (k : Int) (hk1 : 2 ^ m ≤ k.natAbs) (hk2 : k.natAbs ≤ 2 ^ (m + 1))
        (hkmax : e = emax f → k.natAbs < 2 ^ (m + 1)) : NormalRep f ((k : Rat) * step) := by
      by_cases hlt : k.natAbs < 2 ^ (m + 1)
      · exact normalRep_of_dyadic e k he_lo he_hi hk1 hlt
      · have he1_le : e + 1 ≤ emax f := by
          have : e ≠ emax f := fun h => hlt (hkmax h); omega
        have heq_abs : k.natAbs = 2 ^ (m + 1) := by omega
        have hstep_mul : ((2 ^ (m + 1) : Nat) : Rat) * step = (2 : Rat) ^ (e + 1) := by
          simp only [step]; rw [nat2_mul_zpow]; congr 1; omega
        by_cases hk : k < 0
        · rw [show (k : Rat) = -((2 ^ (m + 1) : Nat) : Rat) by
            rw [← Rat.intCast_natCast, ← Rat.intCast_neg]; congr 1; omega, Rat.neg_mul, hstep_mul]
          exact normalRep_neg_zpow (e + 1) (by omega) he1_le
        · rw [show (k : Rat) = ((2 ^ (m + 1) : Nat) : Rat) by
            rw [← Rat.intCast_natCast]; congr 1; omega, hstep_mul]
          exact normalRep_zpow (e + 1) (by omega) he1_le
    let kLo : Int := scaled.floor; let kHi : Int := scaled.ceil
    have hk_le : (kLo : Rat) ≤ scaled := rat_floor_le scaled
    have hk_ge : scaled ≤ (kHi : Rat) := rat_le_ceil scaled
    have hk_diff : kHi ≤ kLo + 1 :=
      Rat.ceil_le_iff.mpr (by simpa [Rat.intCast_add] using Rat.le_of_lt (rat_lt_floor_add_one scaled))
    have hbounds : ∀ k : Int, (k = kLo ∨ k = kHi) →
        2 ^ m ≤ k.natAbs ∧ k.natAbs ≤ 2 ^ (m + 1) ∧ (e = emax f → k.natAbs < 2 ^ (m + 1)) := by
      have hsc_emax : e = emax f → scaled.abs ≤ ((2 ^ (m + 1) - 1 : Nat) : Rat) := by
        intro heq; rw [hscaled_eq, rat_abs_mul, rat_abs_of_nonneg (Rat.le_of_lt hstep_pos)] at hhi
        have hmf : maxFinite f = ((2 ^ (m + 1) - 1 : Nat) : Rat) * step := by
          simp only [maxFinite, step, heq, Format.mantissaBits, m, show 1 + f.mantissaBitsWithoutImplicit = f.mantissaBitsWithoutImplicit + 1 by omega]
        exact mul_zpow_le_iff.mp (hmf ▸ hhi)
      have hsc_bound : (-(2 ^ (m + 1) : Nat) : Int) ≤ kLo ∧ kHi ≤ ((2 ^ (m + 1) : Nat) : Int) := by
        refine ⟨Rat.le_floor_iff.mpr ?_, Rat.ceil_le_iff.mpr ?_⟩
        · simpa [Rat.intCast_neg, Rat.intCast_natCast] using (show -((2 ^ (m + 1) : Nat) : Rat) ≤ scaled by grind [Rat.abs])
        · simpa [Rat.intCast_natCast] using (show scaled ≤ ((2 ^ (m + 1) : Nat) : Rat) by grind [Rat.abs])
      have hsc_emax_int : e = emax f →
          (-((2 ^ (m + 1) - 1 : Nat) : Int) ≤ kLo ∧ kHi ≤ ((2 ^ (m + 1) - 1 : Nat) : Int)) := by
        intro heq; have hle := hsc_emax heq
        refine ⟨Rat.le_floor_iff.mpr ?_, Rat.ceil_le_iff.mpr ?_⟩
        · simpa [Rat.intCast_neg, Rat.intCast_natCast] using (show -((2 ^ (m + 1) - 1 : Nat) : Rat) ≤ scaled by grind [Rat.abs])
        · simpa [Rat.intCast_natCast] using (show scaled ≤ ((2 ^ (m + 1) - 1 : Nat) : Rat) by grind [Rat.abs])
      have hmid : ((2 ^ m : Nat) : Int) ≤ kLo ∨ kHi ≤ -((2 ^ m : Nat) : Int) := by
        by_cases hpos : 0 < scaled
        · left; exact Rat.le_floor_iff.mpr (by simpa [Rat.intCast_natCast, rat_abs_of_nonneg (Rat.le_of_lt hpos)] using hscaled_lo)
        · right; apply Rat.ceil_le_iff.mpr
          have hsn : scaled ≤ 0 := by grind
          rw [rat_abs_of_nonpos hsn] at hscaled_lo
          simpa [Rat.intCast_neg, Rat.intCast_natCast] using (show scaled ≤ -((2 ^ m : Nat) : Rat) by grind)
      have hklo_le_khi : kLo ≤ kHi := Rat.intCast_le_intCast.mp (Rat.le_trans hk_le hk_ge)
      have h2m1_pos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      intro k hk; refine ⟨?_, ?_, fun heq => ?_⟩ <;> (have := hsc_emax_int; rcases hk with rfl | rfl <;> rcases hmid with h | h <;> omega)
    have hrep_lo : NormalRep f ((kLo : Rat) * step) :=
      let ⟨h1, h2, h3⟩ := hbounds kLo (Or.inl rfl); hrep_k kLo h1 h2 h3
    have hrep_hi : NormalRep f ((kHi : Rat) * step) :=
      let ⟨h1, h2, h3⟩ := hbounds kHi (Or.inr rfl); hrep_k kHi h1 h2 h3
    have hrv_lo : (kLo : Rat) * step ≤ rv := (hbr _ hrep_lo).1 (hscaled_eq ▸ mul_zpow_le_iff.mpr hk_le)
    have hrv_hi : rv ≤ (kHi : Rat) * step := (hbr _ hrep_hi).2 (hscaled_eq ▸ mul_zpow_le_iff.mpr hk_ge)
    have hrv_pos_ge : 0 < q → (2 : Rat) ^ e ≤ rv := fun hpos =>
      (hbr _ (normalRep_zpow e he_lo he_hi)).1 (by rwa [rat_abs_of_nonneg (Rat.le_of_lt hpos)] at he_bin_lo)
    have hrv_neg_le : q < 0 → rv ≤ -((2 : Rat) ^ e) := fun hneg =>
      (hbr _ (normalRep_neg_zpow e he_lo he_hi)).2 (by rw [rat_abs_of_nonpos (Rat.le_of_lt hneg)] at he_bin_lo; grind)
    have hrv_pos : 0 < q → 0 < rv := fun h => by have := hrv_pos_ge h; have := rat_zpow_pos e; grind
    have hrv_neg : q < 0 → rv < 0 := fun h => by have := hrv_neg_le h; have := rat_zpow_pos e; grind
    have hrv_abs_ge : (2 : Rat) ^ e ≤ rv.abs := by
      by_cases hpos : 0 < q
      · have := hrv_pos_ge hpos; have := rat_zpow_pos e; grind [Rat.abs]
      · have := hrv_neg_le (by grind); have := rat_zpow_pos e; grind [Rat.abs]
    have hrv_grid : ∃ k : Int, rv = (k : Rat) * step := by
      have hrv_ne : rv ≠ 0 := by have := rat_zpow_pos e; grind [Rat.abs]
      obtain ⟨er, kr, _, _, _, _, hrv_eq, _, hrb_hi⟩ := Bits.toNormalRat?_decomp hr_rat hrv_ne
      have her_ge : e ≤ er := by
        have := zpow_lt_exp (show (2 : Rat) ^ e < (2 : Rat) ^ (er + 1) by grind); omega
      let diff : Nat := (er - e).toNat
      refine ⟨kr * (2 ^ diff : Nat), ?_⟩
      rw [hrv_eq, Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc, nat2_mul_zpow]; congr 2; omega
    have hdiff_lt : (rv - q).abs < step := by
      by_cases hexact : scaled = (kLo : Rat)
      · have ⟨h1, h2⟩ := hbr q (by rw [hscaled_eq, hexact]; exact hrep_lo)
        have : rv = q := by grind [h1 Rat.le_refl, h2 Rat.le_refl]
        rw [this, Rat.sub_self]; grind [Rat.abs]
      · have hlt_lo : (kLo : Rat) < scaled := by grind
        have hlt_hi : scaled < (kHi : Rat) := by
          by_cases heq_hi : scaled = (kHi : Rat)
          · have : kLo = kHi := by show scaled.floor = kHi; rw [heq_hi]; exact Rat.floor_intCast kHi
            grind
          · grind
        have hq_lo : (kLo : Rat) * step < q := hscaled_eq ▸ mul_zpow_lt_iff.mpr hlt_lo
        have hq_hi : q < (kHi : Rat) * step := hscaled_eq ▸ mul_zpow_lt_iff.mpr hlt_hi
        have hgap : (kHi : Rat) * step - (kLo : Rat) * step ≤ step := by
          have hle := Rat.intCast_le_intCast.mpr hk_diff; rw [Rat.intCast_add] at hle
          have := Rat.mul_le_mul_of_nonneg_right (show (kHi : Rat) - (kLo : Rat) ≤ 1 by grind) (Rat.le_of_lt hstep_pos)
          grind
        grind [Rat.abs]
    exact ⟨hdiff_lt, hrv_abs_ge, hrv_pos, hrv_neg, hrv_grid⟩
  obtain ⟨e, he_lo, he_hi⟩ := exists_binade (show 0 < q.abs by grind [Rat.abs])
  obtain ⟨hdiff_lt, hrv_abs_ge, hrv_pos, hrv_neg, _⟩ := hbin e he_lo he_hi
  have hstep_eq : (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int)) = u f * (2 : Rat) ^ e := by
    unfold u; rw [← zpow_add2]; congr 1; omega
  have hrel_q : (rv - q).abs ≤ u f * q.abs :=
    Rat.le_trans (hstep_eq ▸ Rat.le_of_lt hdiff_lt) (Rat.mul_le_mul_of_nonneg_left he_lo (Rat.le_of_lt (u_pos f)))
  have hrel_rv : (rv - q).abs ≤ u f * rv.abs :=
    Rat.le_trans (hstep_eq ▸ Rat.le_of_lt hdiff_lt) (Rat.mul_le_mul_of_nonneg_left hrv_abs_ge (Rat.le_of_lt (u_pos f)))
  exact ⟨rv, hr_rat, hrel_q, hrel_rv, hrv_pos, hrv_neg, fun e' h1 h2 =>
    let ⟨hd, _, _, _, hg⟩ := hbin e' h1 h2; ⟨hd, hg⟩⟩

theorem Rounds.nonneg_ge {f : Format} {q lo : Rat} {zs : Option Bool} {r : Bits f}
    (hrep : NormalRep f lo) (hlo_pos : 0 < lo) (hle : lo ≤ q) (hhi : q ≤ maxFinite f)
    (hr : Rounds f q zs r) :
    ∃ rv : Rat, r.toNormalRat? = some rv ∧ lo ≤ rv := by
  have ⟨hnorm, _⟩ := NormalRep.bounds hrep
  obtain ⟨rv, hrv, _, _, _, _, _⟩ := Rounds.normal_rel (by grind [Rat.abs]) (by grind [Rat.abs]) hr
  have hv := NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp hrv
  unfold Rounds at hr; rw [hv] at hr
  exact ⟨rv, hrv, (hr.2 lo hrep).1 hle⟩

theorem SqrtRounds.normal_sq_rel {f : Format} {x : Rat} {r : Bits f}
    (hlo : minNormal f * minNormal f ≤ x) (hhi : x ≤ maxFinite f * maxFinite f)
    (hr : SqrtRounds f x r) :
    ∃ rv : Rat, r.normVal? = some (.fin false rv) ∧
      r.toNormalRat? = some rv ∧
      minNormal f ≤ rv ∧ rv ≤ maxFinite f ∧
      (rv * rv - x).abs ≤ u f * (2 + u f) * x ∧
      (rv * rv - x).abs ≤ u f * (2 + u f) * (rv * rv) := by
  have hmn : 0 < minNormal f := minNormal_pos f
  have hx_pos : 0 < x := by have := Rat.mul_pos hmn hmn; grind
  have ⟨rv, hnv, hbr⟩ : ∃ rv, r.normVal? = some (.fin false rv) ∧
      Brackets f (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv := by
    unfold SqrtRounds at hr; cases hv : r.normVal? <;> rw [hv] at hr
    · grind
    · rename_i v; cases v with
      | nan | inf _ => exact hr.elim
      | fin s rv => cases s with | true => exact hr.elim | false => exact ⟨rv, rfl, hr⟩
  have hr_rat : r.toNormalRat? = some rv := by simp [Bits.toNormalRat?, hnv]
  have hemin_le_emax : emin f ≤ emax f := by
    unfold emin emax Format.exponentBias
    have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega); omega
  have hrep_mn : NormalRep f (minNormal f) := normalRep_zpow (emin f) (Int.le_refl _) hemin_le_emax
  have hrep_mf : NormalRep f (maxFinite f) := by
    have h2p : 2 ^ f.mantissaBits = 2 ^ (f.mantissaBitsWithoutImplicit + 1) := by unfold Format.mantissaBits; congr 1; omega
    simpa [maxFinite, Rat.intCast_natCast] using normalRep_of_dyadic (f := f) (emax f)
      ((2 ^ f.mantissaBits - 1 : Nat) : Int) hemin_le_emax (Int.le_refl _)
      (by rw [Int.natAbs_natCast, h2p, Nat.pow_succ']; have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; omega)
      (by rw [Int.natAbs_natCast, h2p]; have := Nat.two_pow_pos (f.mantissaBitsWithoutImplicit + 1); omega)
  have hmf_nn : 0 ≤ maxFinite f := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos _))
  have hrv_ge_mn : minNormal f ≤ rv := (hbr _ hrep_mn).1 (Or.inr hlo)
  have hrv_le_mf : rv ≤ maxFinite f := (hbr _ hrep_mf).2 ⟨hmf_nn, hhi⟩
  have hcoeff_nn : 0 ≤ u f * (2 + u f) := Rat.mul_nonneg (Rat.le_of_lt (u_pos f)) (by have := u_pos f; grind)
  by_cases hxmax : x = maxFinite f * maxFinite f
  · have hrv_eq : rv = maxFinite f := by have := (hbr _ hrep_mf).1 (Or.inr (hxmax ▸ Rat.le_refl)); grind
    subst hrv_eq; rw [hxmax]
    have hnn := Rat.mul_nonneg hcoeff_nn (rat_sq_nonneg (maxFinite f))
    exact ⟨maxFinite f, hnv, hr_rat, hrv_ge_mn, Rat.le_refl, by rw [Rat.sub_self]; grind [Rat.abs], by rw [Rat.sub_self]; grind [Rat.abs]⟩
  · obtain ⟨e2, he2_lo, he2_hi⟩ := exists_binade hx_pos
    let m := f.mantissaBitsWithoutImplicit; let e : Int := e2 / 2
    have hx_lo_2e : (2 : Rat) ^ (2 * e) ≤ x := Rat.le_trans (rat_zpow_mono (by omega)) he2_lo
    have hx_hi_2e : x < (2 : Rat) ^ (2 * (e + 1)) := by have := rat_zpow_mono (show e2 + 1 ≤ 2 * (e + 1) by omega); grind
    have he_lo : emin f ≤ e := by
      have h1 : (2 : Rat) ^ (2 * emin f) < (2 : Rat) ^ (2 * (e + 1)) := by
        rw [show 2 * emin f = emin f + emin f by omega, zpow_add2]; unfold minNormal at hlo; grind
      have := zpow_lt_exp h1; omega
    have he_hi : e ≤ emax f := by
      have hmf_pos : 0 < maxFinite f := by have := NormalRep.bounds hrep_mf; grind [Rat.abs]
      have h1 : (2 : Rat) ^ (2 * e) < (2 : Rat) ^ (2 * (emax f + 1)) := by
        have hsq := mul_lt_mul_pos hmf_pos hmf_pos (maxFinite_lt_zpow f) (maxFinite_lt_zpow f)
        rw [← zpow_add2, show emax f + 1 + (emax f + 1) = 2 * (emax f + 1) by omega] at hsq; grind
      have := zpow_lt_exp h1; omega
    let step : Rat := (2 : Rat) ^ (e - (m : Int))
    have hstep_pos : 0 < step := rat_zpow_pos _
    let xScaled : Rat := x * (2 : Rat) ^ (2 * ((m : Int) - e))
    have hxScaled_eq : x = xScaled * (step * step) := by
      simp only [xScaled, step, Rat.mul_assoc, ← zpow_add2,
        show 2 * ((m : Int) - e) + ((e - m) + (e - m)) = 0 by omega, Rat.zpow_zero, Rat.mul_one]
    have hxScaled_lo : ((2 ^ (2 * m) : Nat) : Rat) ≤ xScaled := by
      rw [show ((2 ^ (2 * m) : Nat) : Rat) = (2 : Rat) ^ (2 * e) * (2 : Rat) ^ (2 * ((m : Int) - e)) by
        rw [← zpow_add2, show 2 * e + 2 * ((m : Int) - e) = ((2 * m : Nat) : Int) by omega, Rat.zpow_natCast, ← Rat.natCast_ofNat, ← Rat.natCast_pow]]
      exact mul_zpow_le_iff.mpr hx_lo_2e
    have hxScaled_hi : xScaled < ((2 ^ (2 * m + 2) : Nat) : Rat) := by
      rw [show ((2 ^ (2 * m + 2) : Nat) : Rat) = (2 : Rat) ^ (2 * (e + 1)) * (2 : Rat) ^ (2 * ((m : Int) - e)) by
        rw [← zpow_add2, show 2 * (e + 1) + 2 * ((m : Int) - e) = ((2 * m + 2 : Nat) : Int) by omega, Rat.zpow_natCast, ← Rat.natCast_ofNat, ← Rat.natCast_pow]]
      exact mul_zpow_lt_iff.mpr hx_hi_2e
    let S : Nat := xScaled.floor.toNat
    have hS_lo : 2 ^ (2 * m) ≤ S := by
      have : ((2 ^ (2 * m) : Nat) : Int) ≤ xScaled.floor :=
        Rat.le_floor_iff.mpr (by simpa [Rat.intCast_natCast] using hxScaled_lo)
      omega
    have hS_hi : S < 2 ^ (2 * m + 2) := by
      have h1 := rat_floor_le xScaled
      have h2 : xScaled.floor < ((2 ^ (2 * m + 2) : Nat) : Int) :=
        Rat.intCast_lt_intCast.mp (by simpa [Rat.intCast_natCast] using (show (xScaled.floor : Rat) < ((2 ^ (2 * m + 2) : Nat) : Rat) by grind))
      have := Nat.two_pow_pos (2 * m + 2); simp only [S]; omega
    have hS_eq : (S : Int) = xScaled.floor := by
      have : (0 : Int) ≤ xScaled.floor := Rat.le_floor_iff.mpr (by have := Rat.natCast_nonneg (a := 2 ^ (2 * m)); grind)
      simp only [S]; omega
    let k : Nat := Nat.sqrt S
    have hk_sq_le : k * k ≤ S := Nat.sqrt_le S
    have hS_lt_sq : S < (k + 1) * (k + 1) := Nat.lt_succ_sqrt S
    have hk_lo : 2 ^ m ≤ k :=
      nat_le_sqrt_of_mul_le (by rw [← Nat.pow_add, show m + m = 2 * m by omega]; exact hS_lo)
    have hk_hi : k < 2 ^ (m + 1) := by
      by_cases h : k < 2 ^ (m + 1)
      · exact h
      · have h1 := Nat.mul_le_mul (show 2 ^ (m + 1) ≤ k by omega) (show 2 ^ (m + 1) ≤ k by omega)
        rw [← Nat.pow_add, show m + 1 + (m + 1) = 2 * m + 2 by omega] at h1; omega
    let yLo : Rat := (k : Rat) * step; let yHi : Rat := ((k + 1 : Nat) : Rat) * step
    have hyLo_pos : 0 < yLo := Rat.mul_pos (Rat.natCast_lt_natCast.mpr (show 0 < k by have := Nat.two_pow_pos m; omega)) hstep_pos
    have hyHi_pos : 0 < yHi := Rat.mul_pos (Rat.natCast_lt_natCast.mpr (Nat.succ_pos k)) hstep_pos
    have hyLo_sq : yLo * yLo ≤ x := by
      rw [hxScaled_eq, show yLo * yLo = ((k : Rat) * (k : Rat)) * (step * step) by simp only [yLo]; grind]
      have h1 : (k : Rat) * (k : Rat) ≤ (S : Rat) := by simpa [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr hk_sq_le
      have h2 : (S : Rat) ≤ xScaled := by have := rat_floor_le xScaled; rwa [← hS_eq, Rat.intCast_natCast] at this
      exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h1 h2) (Rat.le_of_lt (Rat.mul_pos hstep_pos hstep_pos))
    have hyHi_sq : x ≤ yHi * yHi := by
      rw [hxScaled_eq, show yHi * yHi = (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) * (step * step) by simp only [yHi]; grind]
      have h1 : xScaled < (S : Rat) + 1 := by have := rat_lt_floor_add_one xScaled; rwa [← hS_eq, Rat.intCast_natCast] at this
      have h2 : (S : Rat) + 1 ≤ ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat) := by
        simpa [Rat.natCast_add, Rat.natCast_mul] using Rat.natCast_le_natCast.mpr (show S + 1 ≤ (k + 1) * (k + 1) by omega)
      exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.le_of_lt h1) h2) (Rat.le_of_lt (Rat.mul_pos hstep_pos hstep_pos))
    have hrep_yLo : NormalRep f yLo := by
      simpa [yLo, step, Rat.intCast_natCast] using normalRep_of_dyadic e (k : Int) he_lo he_hi (by simpa using hk_lo) (by simpa using hk_hi)
    have hrep_yHi : NormalRep f yHi := by
      by_cases hlt : k + 1 < 2 ^ (m + 1)
      · simpa [yHi, step, Rat.intCast_natCast] using normalRep_of_dyadic e ((k + 1 : Nat) : Int) he_lo he_hi
          (by rw [Int.natAbs_natCast]; exact Nat.le_trans hk_lo (Nat.le_succ k)) (by rw [Int.natAbs_natCast]; exact hlt)
      · by_cases hemax : e = emax f
        · exfalso
          have h2p : 2 ^ f.mantissaBits = 2 ^ (m + 1) := by unfold Format.mantissaBits; congr 1; omega
          have : yLo = maxFinite f := by simp only [yLo, step, maxFinite, show k = 2 ^ f.mantissaBits - 1 by omega, hemax, m]
          rw [this] at hyLo_sq; grind
        · rw [show yHi = (2 : Rat) ^ (e + 1) by
            simp only [yHi, step, show k + 1 = 2 ^ (m + 1) by omega]; rw [nat2_mul_zpow]; congr 1; omega]
          exact normalRep_zpow (e + 1) (by omega) (by omega)
    have hrv_lo : yLo ≤ rv := (hbr yLo hrep_yLo).1 (Or.inr hyLo_sq)
    have hrv_hi : rv ≤ yHi := (hbr yHi hrep_yHi).2 ⟨Rat.le_of_lt hyHi_pos, hyHi_sq⟩
    have hrv_sq_lo : yLo * yLo ≤ rv * rv := mul_le_mul_nn (Rat.le_of_lt hyLo_pos) (Rat.le_of_lt hyLo_pos) hrv_lo hrv_lo
    have hrv_sq_hi : rv * rv ≤ yHi * yHi := mul_le_mul_nn (by grind) (by grind) hrv_hi hrv_hi
    have hstep_le : step ≤ u f * yLo := by
      have h1 : (2 : Rat) ^ e ≤ yLo := by
        simp only [yLo, step]
        rw [show (2 : Rat) ^ e = ((2 ^ m : Nat) : Rat) * (2 : Rat) ^ (e - (m : Int)) by rw [nat2_mul_zpow]; congr 1; omega]
        exact mul_zpow_le_iff.mpr (Rat.natCast_le_natCast.mpr hk_lo)
      rw [show step = u f * (2 : Rat) ^ e by unfold step u; rw [← zpow_add2]; congr 1; omega]
      exact Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (u_pos f))
    have hgap_le : yHi * yHi - yLo * yLo ≤ u f * (2 + u f) * (yLo * yLo) := by
      have hyHi_eq : yHi = yLo + step := by simp only [yHi, yLo, Rat.natCast_add, Rat.natCast_ofNat]; grind
      have hgap_eq : yHi * yHi - yLo * yLo = step * (2 * yLo + step) := by rw [hyHi_eq]; grind
      have h1 := mul_le_mul_nn (Rat.le_of_lt hstep_pos) (by grind) hstep_le (show 2 * yLo + step ≤ (2 + u f) * yLo by grind)
      rw [hgap_eq]; grind
    have hdiff_le : (rv * rv - x).abs ≤ yHi * yHi - yLo * yLo := by grind [Rat.abs]
    exact ⟨rv, hnv, hr_rat, hrv_ge_mn, hrv_le_mf,
      Rat.le_trans hdiff_le (Rat.le_trans hgap_le (Rat.mul_le_mul_of_nonneg_left hyLo_sq hcoeff_nn)),
      Rat.le_trans hdiff_le (Rat.le_trans hgap_le (Rat.mul_le_mul_of_nonneg_left hrv_sq_lo hcoeff_nn))⟩

/-! ## Algorithm Definitions: `twoProdFMA`, `kahanDisc`, and `kahanQuadratic` -/

/-- Exact error-free transformation `w + e = a * c` using a single FMA (`TwoProdFMA`). -/
def twoProdFMA {f : Format} (a c : Bits f) : WP (Bits f × Bits f) :=
  fun Q =>
    NondetNormalFloat.mul a c fun w =>
    NondetNormalFloat.neg w fun nw =>
    NondetNormalFloat.fma a c nw fun e =>
    Q (w, e)

/-- Kahan's 2-FMA discriminant `b² - 4ac`:
```
  (w, e) := twoProdFMA a c     -- w + e = a * c EXACTLY across all 6 rounding modes
  mw4    := mul (-4) w         -- exact: -4 * w
  d0     := fma b b mw4        -- avoids catastrophic cancellation when b² ≈ 4ac
  e4     := mul 4 e            -- exact: 4 * e
  disc   := sub d0 e4          -- compensates rounding error of w
``` -/
def kahanDisc {f : Format} (a b c : Bits f) : WP (Bits f) :=
  fun Q =>
    ofRat (-4) fun neg4 =>
    ofRat 4 fun pos4 =>
    twoProdFMA a c fun (w, e) =>
    NondetNormalFloat.mul neg4 w fun mw4 =>
    NondetNormalFloat.fma b b mw4 fun d0 =>
    NondetNormalFloat.mul pos4 e fun e4 =>
    NondetNormalFloat.sub d0 e4 Q

/-- Kahan / Citardauq numerically stable quadratic solver:
```
  disc := kahanDisc a b c
  sd   := sqrt disc
  cs   := copysign sd b
  t    := add b cs             -- SAME SIGN as b: zero cancellation!
  q    := mul (-0.5) t         -- exact: -t / 2
  r1   := div q a
  r2   := div c q
``` -/
def kahanQuadratic {f : Format} (a b c : Bits f) : WP (Bits f × Bits f) :=
  fun Q =>
    kahanDisc a b c fun disc =>
    NondetNormalFloat.sqrt disc fun sd =>
    NondetNormalFloat.copysign sd b fun cs =>
    NondetNormalFloat.add b cs fun t =>
    ofRat (-1 / 2) fun negHalf =>
    NondetNormalFloat.mul negHalf t fun q =>
    NondetNormalFloat.div q a fun r1 =>
    NondetNormalFloat.div c q fun r2 =>
    Q (r1, r2)

/-! ## Section 1: Exactness of `TwoProdFMA` Across All 6 Rounding Modes -/

private theorem mul_exact_normal {f : Format} {a b : Bits f} {x y q : Rat} {Q : Bits f → Prop}
    (ha : a.toNormalRat? = some x) (hb : b.toNormalRat? = some y)
    (hq : x * y = q) (hrep : NormalRep f q)
    (k : ∀ r : Bits f, r.toNormalRat? = some q → Q r) :
    mul a b Q := by
  obtain ⟨_, han⟩ := WPTactic.Normal.normVal?_of_toNormalRat? ha
  obtain ⟨_, hbn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hb
  wp_step
  exact k r (Rounds.exact_normal hrep (hq ▸ hr))

private theorem fma_exact_normal {f : Format} {a b c : Bits f} {x y z q : Rat} {Q : Bits f → Prop}
    (ha : a.toNormalRat? = some x) (hb : b.toNormalRat? = some y) (hc : c.toNormalRat? = some z)
    (hq : x * y + z = q) (hrep : NormalRep f q)
    (k : ∀ r : Bits f, r.toNormalRat? = some q → Q r) :
    fma a b c Q := by
  obtain ⟨_, han⟩ := WPTactic.Normal.normVal?_of_toNormalRat? ha
  obtain ⟨_, hbn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hb
  obtain ⟨_, hcn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hc
  wp_step
  exact k r (Rounds.exact_normal hrep (hq ▸ hr))

private theorem prod_exp_ge {f : Format} {ea ec : Int} {va vc : Rat}
    (hva : va.abs < (2 : Rat) ^ (ea + 1)) (hvc : vc.abs < (2 : Rat) ^ (ec + 1))
    (hlo : (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) ≤ (va * vc).abs) :
    emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) ≤ ea + ec := by
  have hlt : (va * vc).abs < (2 : Rat) ^ (ea + ec + 2) := by
    have h1 := mul_lt_mul_pos (show 0 < va.abs by have := rat_zpow_pos (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1); grind [Rat.abs, rat_abs_mul])
      (show 0 < vc.abs by have := rat_zpow_pos (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1); grind [Rat.abs, rat_abs_mul]) hva hvc
    rw [← rat_abs_mul, ← zpow_add2, show ea + 1 + (ec + 1) = ea + ec + 2 by omega] at h1; exact h1
  have := zpow_lt_exp (show (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) < (2 : Rat) ^ (ea + ec + 2) by grind); omega

theorem twoProdFMA_exact {f : Format} {a c : Bits f} {va vc : Rat}
    (ha : a.toNormalRat? = some va) (hc : c.toNormalRat? = some vc)
    (hlo : va * vc = 0 ∨ (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) ≤ (va * vc).abs)
    (hhi : (va * vc).abs ≤ maxFinite f) :
    twoProdFMA a c fun (w, e) =>
      ∃ vw ve : Rat,
        w.toNormalRat? = some vw ∧
        e.toNormalRat? = some ve ∧
        vw + ve = va * vc ∧
        ve.abs ≤ u f * (va * vc).abs ∧
        ve.abs ≤ u f * vw.abs ∧
        (0 < va * vc → 0 < vw) ∧ (va * vc < 0 → vw < 0) ∧
        (∀ ep : Int, (2 : Rat) ^ ep ≤ (va * vc).abs → (va * vc).abs < (2 : Rat) ^ (ep + 1) →
          ve.abs < (2 : Rat) ^ (ep - (f.mantissaBitsWithoutImplicit : Int))) ∧
        (∃ ke : Int, ve = (ke : Rat) * minNormal f) := by
  unfold twoProdFMA
  by_cases hzero : va * vc = 0
  · wp_step using mul_exact_normal ha hc hzero (normalRep_zero f)
    intro w hw; dsimp only [NondetNormalFloat.neg, NondetFloatCore.neg]
    have hnw : w.neg.toNormalRat? = some 0 := by simpa using Bits.toNormalRat?_neg hw
    wp_step using fma_exact_normal ha hc hnw (by rw [hzero]; exact Rat.add_zero 0) (normalRep_zero f)
    intro e he
    refine ⟨0, 0, hw, he, by rw [hzero]; exact Rat.add_zero 0, ?_, ?_, ?_, ?_, ?_, ⟨0, by simp⟩⟩
    · rw [hzero]; simp [Rat.abs]
    · simp [Rat.abs]
    · intro h; rw [hzero] at h; grind
    · intro h; rw [hzero] at h; grind
    · intro ep h1 _; rw [hzero] at h1; have := rat_zpow_pos ep; grind [Rat.abs]
  · have hlo' := hlo.resolve_left hzero
    obtain ⟨ea, ka, _, _, _, _, hva_eq, hva_lo, hva_hi⟩ := Bits.toNormalRat?_decomp ha (by intro h; subst h; exact hzero (by simp))
    obtain ⟨ec, kc, _, _, _, _, hvc_eq, hvc_lo, hvc_hi⟩ := Bits.toNormalRat?_decomp hc (by intro h; subst h; exact hzero (by simp))
    let m := f.mantissaBitsWithoutImplicit
    have heaec_ge : emin f + 2 * (m : Int) ≤ ea + ec := prod_exp_ge hva_hi hvc_hi hlo'
    have hmn_le : minNormal f ≤ (va * vc).abs := Rat.le_trans (rat_zpow_mono (by omega)) hlo'
    obtain ⟨_, han⟩ := WPTactic.Normal.normVal?_of_toNormalRat? ha
    obtain ⟨_, hcn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hc
    wp_step; dsimp only [NondetNormalFloat.neg, NondetFloatCore.neg]
    obtain ⟨vw, hw, hrel_q, hrel_w, hw_pos, hw_neg, hbin_w⟩ := Rounds.normal_rel hmn_le hhi hw
    obtain ⟨ep, hep_lo, hep_hi⟩ := exists_binade (show 0 < (va * vc).abs by have := minNormal_pos f; grind)
    obtain ⟨hdiff_lt, ⟨kw, hvw_eq⟩⟩ := hbin_w ep hep_lo hep_hi
    have hep_ge : ea + ec ≤ ep := by
      have hge := mul_le_mul_nn (Rat.le_of_lt (rat_zpow_pos ea)) (Rat.le_of_lt (rat_zpow_pos ec)) hva_lo hvc_lo
      rw [← zpow_add2, ← rat_abs_mul] at hge
      have := zpow_lt_exp (show (2 : Rat) ^ (ea + ec) < (2 : Rat) ^ (ep + 1) by grind); omega
    have hep_le : ep ≤ ea + ec + 1 := by
      have hlt := mul_lt_mul_pos (show 0 < va.abs by have := rat_zpow_pos ea; grind)
        (show 0 < vc.abs by have := rat_zpow_pos ec; grind) hva_hi hvc_hi
      rw [← zpow_add2, ← rat_abs_mul, show ea + 1 + (ec + 1) = ea + ec + 2 by omega] at hlt
      have := zpow_lt_exp (show (2 : Rat) ^ ep < (2 : Rat) ^ (ea + ec + 2) by grind); omega
    let p : Int := ea + ec - 2 * (m : Int)
    let shiftW : Nat := (ep - ea - ec + (m : Int)).toNat
    let N : Int := ka * kc - kw * (2 ^ shiftW : Nat)
    have herr_eq : va * vc + -vw = (N : Rat) * (2 : Rat) ^ p := by
      have hprod_eq : va * vc = ((ka * kc : Int) : Rat) * (2 : Rat) ^ p := by
        rw [hva_eq, hvc_eq, Rat.intCast_mul]
        have : (2 : Rat) ^ (ea - (m : Int)) * (2 : Rat) ^ (ec - (m : Int)) = (2 : Rat) ^ p := by
          rw [← zpow_add2]; congr 1; omega
        rw [← this]; grind
      have hvw_p : vw = ((kw * (2 ^ shiftW : Nat) : Int) : Rat) * (2 : Rat) ^ p := by
        rw [hvw_eq, Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc, nat2_mul_zpow]; congr 2; omega
      rw [hprod_eq, hvw_p]; simp only [N, Rat.intCast_sub]; grind
    have hve_abs : (va * vc + -vw).abs = (vw - va * vc).abs := by
      rw [show va * vc + -vw = -(vw - va * vc) by grind, rat_abs_neg]
    have hN_lt : N.natAbs < 2 ^ (m + 1) := by
      refine natAbs_lt_of_mul_zpow_lt (p := p) ?_
      rw [← herr_eq, hve_abs]
      have := rat_zpow_mono (show ep - (m : Int) ≤ p + ((m + 1 : Nat) : Int) by omega); grind
    have herr_max : (va * vc + -vw).abs ≤ maxFinite f := by
      have hu_le : u f ≤ 1 := by unfold u; rw [show (1 : Rat) = (2 : Rat) ^ (0 : Int) by rfl]; exact rat_zpow_mono (by omega)
      have := Rat.mul_le_mul_of_nonneg_right hu_le (rat_abs_nonneg (va * vc)); rw [hve_abs]; grind
    have hrep_err : NormalRep f (va * vc + -vw) := by
      rw [herr_eq]; exact normalRep_of_int_mul_zpow p N (by omega) hN_lt (by rwa [← herr_eq])
    wp_step using fma_exact_normal ha hc (Bits.toNormalRat?_neg hw) rfl hrep_err
    intro e he
    have hve_grid : ∃ ke : Int, va * vc + -vw = (ke : Rat) * minNormal f := by
      let d : Nat := (p - emin f).toNat
      refine ⟨N * (2 ^ d : Nat), ?_⟩
      rw [herr_eq, Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc, minNormal, nat2_mul_zpow]; congr 2; omega
    exact ⟨vw, va * vc + -vw, hw, he, by grind, hve_abs.symm ▸ hrel_q, hve_abs.symm ▸ hrel_w,
      hw_pos, hw_neg, fun ep' h1 h2 => hve_abs.symm ▸ (hbin_w ep' h1 h2).1, hve_grid⟩

/-! ## Monotonicity Helpers for Compositional `WP` Proofs -/

theorem round1_mono {src dst : Format} {op : Val → Ideal} {a : Bits src} :
    WP.Mono (round1 (dst := dst) op a) := fun _ _ h => WPTactic.Normal.round1_mono h

theorem round2_mono {f : Format} {op : Val → Val → Ideal} {a b : Bits f} :
    WP.Mono (round2 op a b) := fun _ _ h => WPTactic.Normal.round2_mono h

theorem round3_mono {f : Format} {op : Val → Val → Val → Ideal} {a b c : Bits f} :
    WP.Mono (round3 op a b c) := fun _ _ h => WPTactic.Normal.round3_mono h

theorem ofRat_mono {f : Format} {q : Rat} : WP.Mono (ofRat (f := f) q) :=
  fun _ _ h => WPTactic.Normal.ofRat_mono h

theorem twoProdFMA_mono {f : Format} {a c : Bits f} : WP.Mono (twoProdFMA a c) := by
  intro Q Q' h; unfold twoProdFMA; wp_mono

theorem kahanDisc_mono {f : Format} {a b c : Bits f} : WP.Mono (kahanDisc a b c) := by
  intro Q Q' h; unfold kahanDisc twoProdFMA; dsimp only; wp_mono

/-! ## Section 2: Kahan 2-FMA Discriminant Accuracy & Non-Negativity -/

private theorem normalRep_mul_four {f : Format} {x : Rat} (hx : NormalRep f x)
    (hhi : 4 * x.abs ≤ maxFinite f) : NormalRep f (4 * x) := by
  have h4 : (2 : Rat) ^ (2 : Int) = 4 := by decide
  rw [show 4 * x = x * (2 : Rat) ^ (2 : Int) by rw [h4]; grind]
  refine normalRep_mul_zpow hx 2 ?_ ?_
  · by_cases h0 : x = 0
    · exact Or.inl h0
    · right; have hge := (NormalRep.bounds hx).1.resolve_left h0; have := minNormal_pos f
      rw [h4, rat_abs_mul, show (4 : Rat).abs = 4 by decide]; grind
  · rw [h4, rat_abs_mul, show (4 : Rat).abs = 4 by decide]; grind

/-- **Theorem (Kahan 2-FMA discriminant — all 6 rounding modes & all MXCSR/FPCR states):**
For normal `(a, b, c)` with `Δ := b² - 4ac ≥ 0` and normal intermediate range:
1. `disc` is ALWAYS a finite normal float (never NaN, never `±∞`, never subnormal!).
2. `0 ≤ vdisc` ALWAYS (zero spurious negative values, so `sqrt disc` NEVER produces NaN!).
3. Exact double-root preservation: `Δ = 0 → vdisc = 0` **EXACTLY**, and `0 < Δ → minNormal f ≤ vdisc`!
4. Sharp mixed error bound:
   `|vdisc - Δ| ≤ u(f) * (2 + u(f)) * Δ + 4 * (1 + u(f)) * u(f)² * |a * c|`.
(Note: for directed rounding, the `O(u²)|ac|` term is tight when `0 < Δ ~ O(u²)b²`, yet it still
guarantees `O(u)` relative error on `disc` whenever `Δ ≥ 4u|ac|` AND `O(u)` root residuals even at `Δ = 0`!) -/
theorem kahanDisc_spec {f : Format} {a b c : Bits f} {va vb vc : Rat}
    (he_bits : 3 ≤ f.exponentBits) (hm_bits : 2 ≤ f.mantissaBitsWithoutImplicit)
    (ha : a.toNormalRat? = some va) (hb : b.toNormalRat? = some vb) (hc : c.toNormalRat? = some vc)
    (hΔ_nn : 0 ≤ vb * vb - 4 * va * vc)
    (hb_lo : vb = 0 ∨ (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) ≤ vb * vb)
    (hac_lo : va * vc = 0 ∨ (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) ≤ (va * vc).abs)
    (hb_hi : vb * vb ≤ maxFinite f / 4)
    (hac_hi : 16 * (va * vc).abs ≤ maxFinite f) :
    kahanDisc a b c fun disc =>
      ∃ vdisc : Rat,
        disc.toNormalRat? = some vdisc ∧
        0 ≤ vdisc ∧ vdisc ≤ maxFinite f ∧
        (vb * vb - 4 * va * vc = 0 → vdisc = 0) ∧
        (0 < vb * vb - 4 * va * vc → minNormal f ≤ vdisc) ∧
        (vdisc - (vb * vb - 4 * va * vc)).abs ≤
          u f * (2 + u f) * (vb * vb - 4 * va * vc) +
          4 * (1 + u f) * u f * u f * (va * vc).abs := by
  let Δ : Rat := vb * vb - 4 * va * vc; let m := f.mantissaBitsWithoutImplicit
  have hu_pos : 0 < u f := u_pos f; have hu_le : u f ≤ (1 : Rat) / 4 := u_le_quarter hm_bits
  have hmn_pos : 0 < minNormal f := minNormal_pos f; have hmf_ge : (8 : Rat) ≤ maxFinite f := maxFinite_ge_eight he_bits
  unfold kahanDisc
  refine ofRat_exact (normalRep_neg_four he_bits) fun neg4 hneg4 => ?_
  refine ofRat_exact (normalRep_four he_bits) fun pos4 hpos4 => ?_
  have htp := twoProdFMA_exact ha hc hac_lo (by grind [Rat.abs])
  wp_step using twoProdFMA_mono _ htp; rintro ⟨w, e⟩ hwe
  obtain ⟨vw, ve, hw, he, hwe_eq, hve_ac, _, _, _, hve_bin, ⟨ke, hve_grid⟩⟩ := hwe
  have hve_q : ve.abs ≤ (1 : Rat) / 4 * (va * vc).abs :=
    Rat.le_trans hve_ac (Rat.mul_le_mul_of_nonneg_right hu_le (rat_abs_nonneg _))
  have hvw_le : vw.abs ≤ (5 : Rat) / 4 * (va * vc).abs := by grind [Rat.abs]
  have h4abs : (4 : Rat).abs = 4 := by decide
  have hmw4_rep : NormalRep f (-4 * vw) := by
    rw [show -4 * vw = -(4 * vw) by grind]; exact normalRep_neg (normalRep_mul_four ⟨w, hw⟩ (by grind))
  have he4_rep : NormalRep f (4 * ve) := normalRep_mul_four ⟨e, he⟩ (by grind)
  wp_step using mul_exact_normal hneg4 hw rfl hmw4_rep; intro mw4 hmw4
  obtain ⟨_, hbn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hb
  obtain ⟨_, hmwn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hmw4
  have hd0_exact_eq : vb * vb + -4 * vw = Δ + 4 * ve := by simp only [Δ]; grind
  have hd0_hi : (vb * vb + -4 * vw).abs ≤ (9 : Rat) / 16 * maxFinite f := by
    have := rat_abs_add_le (vb * vb) (-4 * vw)
    rw [rat_abs_of_nonneg (rat_sq_nonneg vb), rat_abs_mul, show (-4 : Rat).abs = 4 by decide] at this; grind
  -- Shared final `mul 4 e; sub d0 e4` + triangle inequality for both non-exact positive branches
  have hfinish : ∀ {d0 : Bits f} {vd0 : Rat}, d0.toNormalRat? = some vd0 → 0 < Δ →
      (vd0 - (Δ + 4 * ve)).abs ≤ u f * Δ + 4 * u f * u f * (va * vc).abs →
      minNormal f ≤ vd0 + -(4 * ve) → vd0 + -(4 * ve) ≤ maxFinite f →
      mul pos4 e fun e4 => sub d0 e4 fun disc =>
        ∃ vdisc : Rat, disc.toNormalRat? = some vdisc ∧ 0 ≤ vdisc ∧ vdisc ≤ maxFinite f ∧
          (Δ = 0 → vdisc = 0) ∧ (0 < Δ → minNormal f ≤ vdisc) ∧
          (vdisc - Δ).abs ≤ u f * (2 + u f) * Δ + 4 * (1 + u f) * u f * u f * (va * vc).abs := by
    intro d0 vd0 hd0_rat hΔ_pos hδ1_le hsub_ge_mn hsub_le_mf
    wp_step using mul_exact_normal hpos4 he rfl he4_rep; intro e4 he4
    have hsub_pos : 0 < vd0 + -(4 * ve) := by grind
    have he4_neg := Bits.toNormalRat?_neg he4
    obtain ⟨_, hd0n⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hd0_rat
    obtain ⟨_, he4n⟩ := WPTactic.Normal.normVal?_of_toNormalRat? he4_neg
    dsimp only [NondetNormalFloat.sub]; wp_step
    obtain ⟨vdisc, hdisc_rat, hdisc_rel, _, hdisc_pos, _, _⟩ :=
      Rounds.normal_rel (by rw [rat_abs_of_nonneg (Rat.le_of_lt hsub_pos)]; exact hsub_ge_mn)
        (by rw [rat_abs_of_nonneg (Rat.le_of_lt hsub_pos)]; exact hsub_le_mf) hdisc
    have ⟨hdisc_norm, hdisc_max⟩ := NormalRep.bounds ⟨disc, hdisc_rat⟩
    have hdisc_pos' := hdisc_pos hsub_pos
    have hdisc_ge_mn : minNormal f ≤ vdisc := by
      have := hdisc_norm.resolve_left (Rat.ne_of_gt hdisc_pos'); rwa [rat_abs_of_nonneg (Rat.le_of_lt hdisc_pos')] at this
    have hdisc_le_mf : vdisc ≤ maxFinite f := by rwa [rat_abs_of_nonneg (Rat.le_of_lt hdisc_pos')] at hdisc_max
    refine ⟨vdisc, hdisc_rat, Rat.le_of_lt hdisc_pos', hdisc_le_mf, fun h => by grind, fun _ => hdisc_ge_mn, ?_⟩
    have htri := rat_abs_tri vdisc (vd0 + -(4 * ve)) Δ
    have habs_sub : (vd0 + -(4 * ve)).abs ≤ Δ + (vd0 - (Δ + 4 * ve)).abs := by
      rw [rat_abs_of_nonneg (Rat.le_of_lt hsub_pos)]; have := rat_le_abs (vd0 - (Δ + 4 * ve)); grind
    have h1 := Rat.le_trans hdisc_rel (Rat.mul_le_mul_of_nonneg_left habs_sub (Rat.le_of_lt hu_pos))
    have h2 := Rat.mul_le_mul_of_nonneg_left hδ1_le (show 0 ≤ 1 + u f by grind)
    grind
  have hδ1_of_rel : ∀ {vd0 : Rat}, (vd0 - (vb * vb + -4 * vw)).abs ≤ u f * (vb * vb + -4 * vw).abs →
      (vd0 - (Δ + 4 * ve)).abs ≤ u f * Δ + 4 * u f * u f * (va * vc).abs := by
    intro vd0 hrel; rw [hd0_exact_eq] at hrel
    have h1 : (Δ + 4 * ve).abs ≤ Δ + 4 * ve.abs := by
      have := rat_abs_add_le Δ (4 * ve); rwa [rat_abs_of_nonneg hΔ_nn, rat_abs_mul, h4abs] at this
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hu_pos)
    have := Rat.mul_le_mul_of_nonneg_left hve_ac (Rat.mul_nonneg (show (0 : Rat) ≤ 4 by decide) (Rat.le_of_lt hu_pos))
    grind
  by_cases hac_pos : 0 < va * vc
  · -- Case 2: 0 < va * vc
    have hvb_ne : vb ≠ 0 := by intro h; subst h; grind
    have hvb_lo := hb_lo.resolve_left hvb_ne
    have hac_lo' := hac_lo.resolve_left (Rat.ne_of_gt hac_pos)
    obtain ⟨eb, kb, _, _, _, _, hvb_eq, hvb_bin_lo, hvb_bin_hi⟩ := Bits.toNormalRat?_decomp hb hvb_ne
    have hvb_sq_lo : (2 : Rat) ^ (2 * eb) ≤ vb * vb := by
      rw [rat_sq_eq_abs_sq, show 2 * eb = eb + eb by omega, zpow_add2]
      exact mul_le_mul_nn (Rat.le_of_lt (rat_zpow_pos eb)) (Rat.le_of_lt (rat_zpow_pos eb)) hvb_bin_lo hvb_bin_lo
    have hvb_sq_hi : vb * vb < (2 : Rat) ^ (2 * eb + 2) := by
      rw [rat_sq_eq_abs_sq, show 2 * eb + 2 = (eb + 1) + (eb + 1) by omega, zpow_add2]
      exact mul_lt_mul_pos (show 0 < vb.abs by have := rat_zpow_pos eb; grind)
        (show 0 < vb.abs by have := rat_zpow_pos eb; grind) hvb_bin_hi hvb_bin_hi
    have h2eb_ge : emin f + 2 * (m : Int) ≤ 2 * eb := by
      have := zpow_lt_exp (show (2 : Rat) ^ (emin f + 2 * (m : Int) + 1) < (2 : Rat) ^ (2 * eb + 2) by grind); omega
    let thresh : Rat := (2 : Rat) ^ (2 * eb - (m : Int) + 1)
    have hthresh_pos : 0 < thresh := rat_zpow_pos _
    have h4ve_lt : 4 * ve.abs < thresh := by
      obtain ⟨ep, hep_lo, hep_hi⟩ := exists_binade (show 0 < (va * vc).abs by grind [Rat.abs])
      have hep_lt : ep ≤ 2 * eb - 1 := by
        have h4 : (2 : Rat) ^ (2 * eb + 2) = 4 * (2 : Rat) ^ (2 * eb) := by
          rw [show 2 * eb + 2 = 2 + 2 * eb by omega, zpow_add2, show (2 : Rat) ^ (2 : Int) = 4 by decide]
        have := zpow_lt_exp (show (2 : Rat) ^ ep < (2 : Rat) ^ (2 * eb) by rw [rat_abs_of_nonneg (Rat.le_of_lt hac_pos)] at hep_lo; grind)
        omega
      have hve_lt := hve_bin ep hep_lo hep_hi
      have h2 : 4 * (2 : Rat) ^ (ep - (m : Int)) ≤ thresh := by
        unfold thresh; rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) by decide, ← zpow_add2]; exact rat_zpow_mono (by omega)
      grind
    by_cases hsmall : (vb * vb + -4 * vw).abs < thresh
    · -- Subcase 2a: d0 = vb² - 4w is 100% EXACT!
      have h4w_gt : (2 : Rat) ^ (2 * eb - 1) < 4 * vw := by
        have hth_le : thresh ≤ (2 : Rat) ^ (2 * eb - 1) := rat_zpow_mono (by omega)
        have h2eb_eq : (2 : Rat) ^ (2 * eb) = (2 : Rat) ^ (2 * eb - 1) * 2 := by
          conv => lhs; rw [show (2 * eb : Int) = (2 * eb - 1) + 1 by omega]
          rw [zpow_add2, Rat.zpow_one]
        have := rat_le_abs (vb * vb + -4 * vw); have := rat_neg_le_abs (vb * vb + -4 * vw); grind
      obtain ⟨e4w, k4w, _, _, _, _, h4w_eq, _, h4w_hi⟩ := Bits.toNormalRat?_decomp hmw4 (by have := rat_zpow_pos (2 * eb - 1); grind)
      have he4w_ge : 2 * eb - 1 ≤ e4w := by
        have := zpow_lt_exp (show (2 : Rat) ^ (2 * eb - 1) < (2 : Rat) ^ (e4w + 1) by
          have := rat_zpow_pos (2 * eb - 1); grind [Rat.abs]); omega
      let p : Int := 2 * eb - 2 * (m : Int)
      let shift4w : Nat := (e4w - 2 * eb + (m : Int)).toNat
      let M : Int := kb * kb + k4w * (2 ^ shift4w : Nat)
      have hd0_M : vb * vb + -4 * vw = (M : Rat) * (2 : Rat) ^ p := by
        have h1 : vb * vb = ((kb * kb : Int) : Rat) * (2 : Rat) ^ p := by
          rw [hvb_eq, Rat.intCast_mul]
          have : (2 : Rat) ^ (eb - (m : Int)) * (2 : Rat) ^ (eb - (m : Int)) = (2 : Rat) ^ p := by
            rw [← zpow_add2]; congr 1; omega
          rw [← this]; grind
        have h2 : -4 * vw = ((k4w * (2 ^ shift4w : Nat) : Int) : Rat) * (2 : Rat) ^ p := by
          rw [h4w_eq, Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc, nat2_mul_zpow]; congr 2; omega
        rw [h1, h2]; simp only [M, Rat.intCast_add]; grind
      have hM_lt : M.natAbs < 2 ^ (m + 1) := by
        refine natAbs_lt_of_mul_zpow_lt (p := p) ?_; rw [← hd0_M]
        rwa [show p + ((m + 1 : Nat) : Int) = 2 * eb - (m : Int) + 1 by omega]
      have hd0_rep : NormalRep f (vb * vb + -4 * vw) := by
        rw [hd0_M]; exact normalRep_of_int_mul_zpow p M (by omega) hM_lt (by rw [← hd0_M]; grind)
      wp_step using fma_exact_normal hb hb hmw4 rfl hd0_rep; intro d0 hd0
      wp_step using mul_exact_normal hpos4 he rfl he4_rep; intro e4 he4
      have hsub_eq : (vb * vb + -4 * vw) + -(4 * ve) = Δ := by rw [hd0_exact_eq]; grind
      have he4_neg := Bits.toNormalRat?_neg he4
      by_cases hΔ0 : Δ = 0
      · wp_step using add_exact hd0 he4_neg (by rw [hsub_eq, hΔ0]) (normalRep_zero f); intro disc hdisc
        refine ⟨0, hdisc, Rat.le_refl, by grind, fun _ => rfl, fun h => by grind, ?_⟩
        rw [show vb * vb - 4 * va * vc = 0 from hΔ0, Rat.sub_self, rat_abs_of_nonneg Rat.le_refl]
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 4 by decide) (show 0 ≤ 1 + u f by grind))
          (Rat.le_of_lt hu_pos)) (Rat.le_of_lt hu_pos)) (rat_abs_nonneg (va * vc)); grind
      · have hΔ_pos : 0 < Δ := by grind
        have hΔ_ge_mn : minNormal f ≤ Δ := by
          refine ge_minNormal_of_grid hΔ_pos ?_
          obtain ⟨ea, ka, _, _, _, _, hva_eq, _, hva_hi⟩ := Bits.toNormalRat?_decomp ha (by intro h; subst h; grind)
          obtain ⟨ec, kc, _, _, _, _, hvc_eq, _, hvc_hi⟩ := Bits.toNormalRat?_decomp hc (by intro h; subst h; grind)
          have heaec_ge := prod_exp_ge hva_hi hvc_hi hac_lo'
          let db : Nat := (2 * eb - 2 * (m : Int) - emin f).toNat
          let dac : Nat := (ea + ec - 2 * (m : Int) - emin f).toNat
          refine ⟨kb * kb * (2 ^ db : Nat) - 4 * ka * kc * (2 ^ dac : Nat), ?_⟩
          have h1 : vb * vb = ((kb * kb * (2 ^ db : Nat) : Int) : Rat) * minNormal f := by
            rw [hvb_eq, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc, Rat.mul_assoc]
            have : (2 : Rat) ^ (eb - (m : Int)) * (2 : Rat) ^ (eb - (m : Int)) = ((2 ^ db : Nat) : Rat) * minNormal f := by
              rw [minNormal, nat2_mul_zpow, ← zpow_add2]; congr 1; omega
            rw [← this]; grind
          have h2 : 4 * va * vc = ((4 * ka * kc * (2 ^ dac : Nat) : Int) : Rat) * minNormal f := by
            rw [hva_eq, hvc_eq, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
            have : (2 : Rat) ^ (ea - (m : Int)) * (2 : Rat) ^ (ec - (m : Int)) = ((2 ^ dac : Nat) : Rat) * minNormal f := by
              rw [minNormal, nat2_mul_zpow, ← zpow_add2]; congr 1; omega
            have h4c : ((4 : Int) : Rat) = 4 := rfl
            rw [h4c, Rat.mul_assoc (4 * (ka : Rat) * (kc : Rat)), ← this]; grind
          simp only [Δ, Rat.intCast_sub]; rw [h1, h2]; grind
        obtain ⟨_, hd0n⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hd0
        obtain ⟨_, he4n⟩ := WPTactic.Normal.normVal?_of_toNormalRat? he4_neg
        dsimp only [NondetNormalFloat.sub]; wp_step; rw [hsub_eq] at hdisc
        obtain ⟨vdisc, hdisc_rat, hrel_q, _, hdisc_pos, _, _⟩ :=
          Rounds.normal_rel (by rw [rat_abs_of_nonneg hΔ_nn]; exact hΔ_ge_mn)
            (by rw [rat_abs_of_nonneg hΔ_nn]; grind) hdisc
        have ⟨hdisc_norm, hdisc_max⟩ := NormalRep.bounds ⟨disc, hdisc_rat⟩
        have hdisc_pos' := hdisc_pos hΔ_pos
        have hdisc_ge_mn : minNormal f ≤ vdisc := by
          have := hdisc_norm.resolve_left (Rat.ne_of_gt hdisc_pos'); rwa [rat_abs_of_nonneg (Rat.le_of_lt hdisc_pos')] at this
        have hdisc_le_mf : vdisc ≤ maxFinite f := by rwa [rat_abs_of_nonneg (Rat.le_of_lt hdisc_pos')] at hdisc_max
        refine ⟨vdisc, hdisc_rat, Rat.le_of_lt hdisc_pos', hdisc_le_mf, fun h => (hΔ0 h).elim, fun _ => hdisc_ge_mn, ?_⟩
        rw [rat_abs_of_nonneg hΔ_nn] at hrel_q
        have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ 2 + u f by grind) (Rat.le_of_lt hu_pos)) hΔ_nn
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 4 by decide) (show 0 ≤ 1 + u f by grind))
          (Rat.le_of_lt hu_pos)) (Rat.le_of_lt hu_pos)) (rat_abs_nonneg (va * vc))
        grind
    · -- Subcase 2b: thresh ≤ |vb² - 4w|
      have hd0_in_ge : thresh ≤ vb * vb + -4 * vw := by
        have := rat_neg_le_abs ve; grind [Rat.abs]
      have hΔ_pos : 0 < Δ := by
        by_cases h0 : Δ = 0
        · exfalso; have : vb * vb + -4 * vw = 4 * ve := by rw [hd0_exact_eq, h0]; grind
          rw [this, rat_abs_mul, h4abs] at hsmall; exact hsmall h4ve_lt
        · grind
      have hth_ge_mn : minNormal f ≤ thresh := rat_zpow_mono (by omega)
      have hth_e_le : 2 * eb - (m : Int) + 1 ≤ emax f := by
        have := zpow_lt_exp (show (2 : Rat) ^ (2 * eb - (m : Int) + 1) < (2 : Rat) ^ (emax f + 1) by
          have := maxFinite_lt_zpow f; have := rat_le_abs (vb * vb + -4 * vw); grind); omega
      wp_step
      obtain ⟨vd0, hd0_rat, hd0_rel_q, _, _, _, _⟩ :=
        Rounds.normal_rel (by rw [rat_abs_of_nonneg (by grind)]; exact Rat.le_trans hth_ge_mn hd0_in_ge) (by grind) hd0
      have ⟨_, hd0_eq_ge, hd0_ge_th⟩ := Rounds.nonneg_ge (normalRep_zpow _ (by omega) hth_e_le)
        hthresh_pos hd0_in_ge (by have := rat_le_abs (vb * vb + -4 * vw); grind) hd0
      have hvd0_ge_th : thresh ≤ vd0 := by rw [hd0_rat] at hd0_eq_ge; injection hd0_eq_ge with heq; exact heq ▸ hd0_ge_th
      have hδ1_le := hδ1_of_rel hd0_rel_q
      have hsub_ge_mn : minNormal f ≤ vd0 + -(4 * ve) := by
        refine ge_minNormal_of_grid (by have := rat_le_abs ve; grind) ?_
        obtain ⟨ed0, kd0, _, _, _, _, hvd0_eq, _, hvd0_hi⟩ := Bits.toNormalRat?_decomp hd0_rat (by grind)
        have hed0_ge : 2 * eb - (m : Int) + 1 ≤ ed0 := by
          have := zpow_lt_exp (show (2 : Rat) ^ (2 * eb - (m : Int) + 1) < (2 : Rat) ^ (ed0 + 1) by
            rw [rat_abs_of_nonneg (by grind)] at hvd0_hi; grind); omega
        let dd0 : Nat := (ed0 - (m : Int) - emin f).toNat
        refine ⟨kd0 * (2 ^ dd0 : Nat) - 4 * ke, ?_⟩
        have hvd0_grid : vd0 = ((kd0 * (2 ^ dd0 : Nat) : Int) : Rat) * minNormal f := by
          rw [hvd0_eq, Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc, minNormal, nat2_mul_zpow]; congr 2; omega
        rw [hvd0_grid, hve_grid]; simp only [Rat.intCast_sub, Rat.intCast_mul]; grind
      have hsub_le_mf : vd0 + -(4 * ve) ≤ maxFinite f := by
        have := rat_le_abs (vd0 - (Δ + 4 * ve))
        have := Rat.mul_le_mul_of_nonneg_right hu_le hΔ_nn
        have hu2 : 4 * u f * u f ≤ (1 : Rat) / 4 := by
          have := mul_le_mul_nn (Rat.le_of_lt hu_pos) (Rat.le_of_lt hu_pos) hu_le hu_le; grind
        have := Rat.mul_le_mul_of_nonneg_right hu2 (rat_abs_nonneg (va * vc))
        simp only [Δ] at *; grind
      exact hfinish hd0_rat hΔ_pos hδ1_le hsub_ge_mn hsub_le_mf
  · -- Case 1: va * vc ≤ 0
    have hΔ_eq : Δ = vb * vb + 4 * (va * vc).abs := by
      simp only [Δ]; rw [rat_abs_of_nonpos (by grind)]; grind
    have h4ve_le_uΔ : 4 * ve.abs ≤ u f * Δ := by
      have h1 : 4 * (va * vc).abs ≤ Δ := by rw [hΔ_eq]; have := rat_sq_nonneg vb; grind
      have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hu_pos)
      have := Rat.mul_le_mul_of_nonneg_left hve_ac (by decide : (0 : Rat) ≤ 4); grind
    by_cases hΔ0 : Δ = 0
    · have hvb0 : vb = 0 := by
        by_cases h : vb = 0
        · exact h
        · have : 0 < vb * vb := by rw [rat_sq_eq_abs_sq]; exact Rat.mul_pos (by grind [Rat.abs]) (by grind [Rat.abs])
          have := rat_abs_nonneg (va * vc); grind
      have hac0 : va * vc = 0 := by grind [Rat.abs]
      have hve0 : ve = 0 := by rw [hac0] at hve_ac; grind [Rat.abs]
      have hvw0 : vw = 0 := by grind
      wp_step using fma_exact_normal hb hb hmw4 (by rw [hvb0, hvw0]; grind) (normalRep_zero f); intro d0 hd0
      wp_step using mul_exact_normal hpos4 he (by rw [hve0]; grind) (normalRep_zero f); intro e4 he4
      have he4_neg : e4.neg.toNormalRat? = some 0 := by simpa using Bits.toNormalRat?_neg he4
      wp_step using add_exact hd0 he4_neg (by grind) (normalRep_zero f); intro disc hdisc
      refine ⟨0, hdisc, Rat.le_refl, by grind, fun _ => rfl, fun h => by grind, ?_⟩
      rw [show vb * vb - 4 * va * vc = 0 from hΔ0, hac0, Rat.sub_self, rat_abs_of_nonneg Rat.le_refl]; grind
    · have hΔ_pos : 0 < Δ := by grind
      have hΔ_ge_4mn : 4 * minNormal f ≤ Δ := by
        have hpow_ge : 4 * minNormal f ≤ (2 : Rat) ^ (emin f + 2 * (m : Int) + 1) := by
          unfold minNormal; rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) by decide, ← zpow_add2]; exact rat_zpow_mono (by omega)
        by_cases hvb0 : vb = 0
        · have := hac_lo.resolve_left (by intro h; rw [hvb0, h] at hΔ_eq; grind [Rat.abs]); grind
        · have := hb_lo.resolve_left hvb0; grind
      have hd0_in_ge : minNormal f ≤ vb * vb + -4 * vw := by
        rw [hd0_exact_eq]
        have := Rat.le_trans h4ve_le_uΔ (Rat.mul_le_mul_of_nonneg_right hu_le hΔ_nn)
        have := rat_neg_le_abs ve; grind
      wp_step
      obtain ⟨vd0, hd0_rat, hd0_rel_q, _, _, _, _⟩ :=
        Rounds.normal_rel (by rw [rat_abs_of_nonneg (by grind)]; exact hd0_in_ge) (by grind) hd0
      have hδ1_le := hδ1_of_rel hd0_rel_q
      have hδ1_le_half : (vd0 - (Δ + 4 * ve)).abs ≤ (1 : Rat) / 2 * Δ := by
        rw [hd0_exact_eq] at hd0_rel_q
        have h1a := rat_abs_add_le Δ (4 * ve); rw [rat_abs_of_nonneg hΔ_nn, rat_abs_mul, h4abs] at h1a
        have := Rat.le_trans h4ve_le_uΔ (Rat.mul_le_mul_of_nonneg_right hu_le hΔ_nn)
        have := mul_le_mul_nn (Rat.le_of_lt hu_pos) (rat_abs_nonneg _) hu_le (show (Δ + 4 * ve).abs ≤ (5 : Rat) / 4 * Δ by grind)
        grind
      have hsub_ge_mn : minNormal f ≤ vd0 + -(4 * ve) := by have := rat_neg_le_abs (vd0 - (Δ + 4 * ve)); grind
      have hsub_le_mf : vd0 + -(4 * ve) ≤ maxFinite f := by have := rat_le_abs (vd0 - (Δ + 4 * ve)); grind
      exact hfinish hd0_rat hΔ_pos hδ1_le hsub_ge_mn hsub_le_mf

/-- **Corollary (`O(u)` relative error on Kahan 2-FMA discriminant):**
Whenever `4 * u(f) * |a * c| ≤ Δ` (which holds even when `b²` and `4ac` cancel down to `O(u)b²`,
where naive `b*b - 4*a*c` suffers 100% catastrophic cancellation!), Kahan's 2-FMA discriminant
achieves pure `O(u)` relative error: `|vdisc - Δ| ≤ (3 + 2u) * u * Δ ≤ 4 * u * Δ`. -/
theorem kahanDisc_rel_error {f : Format} {a b c : Bits f} {va vb vc : Rat}
    (he_bits : 3 ≤ f.exponentBits) (hm_bits : 2 ≤ f.mantissaBitsWithoutImplicit)
    (ha : a.toNormalRat? = some va) (hb : b.toNormalRat? = some vb) (hc : c.toNormalRat? = some vc)
    (hΔ_rel : 4 * u f * (va * vc).abs ≤ vb * vb - 4 * va * vc)
    (hb_lo : vb = 0 ∨ (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) ≤ vb * vb)
    (hac_lo : va * vc = 0 ∨ (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) ≤ (va * vc).abs)
    (hb_hi : vb * vb ≤ maxFinite f / 4)
    (hac_hi : 16 * (va * vc).abs ≤ maxFinite f) :
    kahanDisc a b c fun disc =>
      ∃ vdisc : Rat,
        disc.toNormalRat? = some vdisc ∧
        (vdisc - (vb * vb - 4 * va * vc)).abs ≤ (3 + 2 * u f) * u f * (vb * vb - 4 * va * vc) ∧
        (vdisc - (vb * vb - 4 * va * vc)).abs ≤ 4 * u f * (vb * vb - 4 * va * vc) := by
  have hu_pos : 0 < u f := u_pos f; have hu_le : u f ≤ (1 : Rat) / 4 := u_le_quarter hm_bits
  have hΔ_nn : 0 ≤ vb * vb - 4 * va * vc := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 4 by decide) (Rat.le_of_lt hu_pos)) (rat_abs_nonneg (va * vc)); grind
  wp_step using kahanDisc_mono _ (kahanDisc_spec he_bits hm_bits ha hb hc hΔ_nn hb_lo hac_lo hb_hi hac_hi)
  rintro disc ⟨vdisc, hdisc, _, _, _, _, herr⟩
  have h1 := Rat.mul_le_mul_of_nonneg_left hΔ_rel (Rat.mul_nonneg (show 0 ≤ 1 + u f by grind) (Rat.le_of_lt hu_pos))
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (show 3 + 2 * u f ≤ 4 by grind) (Rat.le_of_lt hu_pos)) hΔ_nn
  exact ⟨vdisc, hdisc, by grind, by grind⟩

/-! ## Section 3: No Cancellation in `b + copysign(sd, b)` and Exact `q = -0.5 * t` -/

/-- Sign-matched Citardauq combination `t = b + copysign(sd, b)` and `q = -0.5 * t`. -/
def citardauqQ {f : Format} (b sd : Bits f) : WP (Bits f × Bits f) :=
  fun Q =>
    NondetNormalFloat.copysign sd b fun cs =>
    NondetNormalFloat.add b cs fun t =>
    ofRat (-1 / 2) fun negHalf =>
    NondetNormalFloat.mul negHalf t fun q =>
    Q (t, q)

/-- **Theorem (No cancellation in `b + copysign(sd, b)` and exact `q = -0.5 * t`):**
Because `b` and `copysign(sd, b)` have the SAME sign, `|b + copysign(sd, b)| = |b| + sd ≥ |b|`
with **zero cancellation** across all 6 rounding modes and all MXCSR/FPCR states.
Moreover `q = mul (-0.5) t` is **100% EXACT** (`vq = -vt / 2 ≠ 0`). -/
theorem citardauq_no_cancellation {f : Format} {b sd : Bits f} {vb vsd : Rat}
    (he_bits : 3 ≤ f.exponentBits)
    (hb : b.toNormalRat? = some vb) (hsd : sd.toNormalRat? = some vsd)
    (hvsd_nn : 0 ≤ vsd)
    (hlo : 2 * minNormal f ≤ vb.abs + vsd)
    (hhi : vb.abs + vsd ≤ maxFinite f) :
    citardauqQ b sd fun (t, q) =>
      let vcs : Rat := if b.sign then -vsd else vsd
      ∃ vt vq : Rat,
        t.toNormalRat? = some vt ∧
        q.toNormalRat? = some vq ∧
        (vb + vcs).abs = vb.abs + vsd ∧
        (vt - (vb + vcs)).abs ≤ u f * (vb.abs + vsd) ∧
        (vt - (vb + vcs)).abs ≤ u f * vt.abs ∧
        vq = -vt / 2 ∧
        vq ≠ 0 ∧
        minNormal f ≤ vq.abs ∧ vq.abs ≤ maxFinite f ∧
        vb.abs + vsd ≤ 2 * (1 + u f) * vq.abs ∧
        (vt - (vb + vcs)).abs ≤ 2 * u f * vq.abs := by
  have hmn_pos : 0 < minNormal f := minNormal_pos f
  have hcs := Bits.toNormalRat?_copysign (y := b) hsd hvsd_nn
  let vcs : Rat := if b.sign then -vsd else vsd
  have hno_cancel : (vb + vcs).abs = vb.abs + vsd := by
    have ⟨hsn, hsp⟩ := Bits.toNormalRat?_sign hb
    by_cases hneg : vb < 0
    · simp only [vcs, hsn hneg, ↓reduceIte]; grind [Rat.abs]
    · by_cases hpos : 0 < vb
      · simp only [vcs, hsp hpos, Bool.false_eq_true, ↓reduceIte]; grind [Rat.abs]
      · have h0 : vb = 0 := by grind
        subst h0; cases hs : b.sign <;> simp only [vcs, hs, Bool.false_eq_true, ↓reduceIte] <;> grind [Rat.abs]
  unfold citardauqQ
  dsimp only [NondetNormalFloat.copysign, NondetFloatCore.copysign]
  obtain ⟨_, hbn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hb
  obtain ⟨_, hcsn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hcs
  wp_step
  obtain ⟨vt, ht_rat, ht_rel_ex, ht_rel_vt, ht_pos, ht_neg, _⟩ :=
    Rounds.normal_rel (by rw [hno_cancel]; grind) (by rw [hno_cancel]; exact hhi) ht
  have h2mn_rep : NormalRep f (2 * minNormal f) := by
    rw [show 2 * minNormal f = (2 : Rat) ^ (emin f + 1) by unfold minNormal; rw [zpow_add2, Rat.zpow_one]; grind]
    exact normalRep_zpow (emin f + 1) (by omega) (by have := emin_le_neg_two he_bits; have := emax_ge_three he_bits; omega)
  have hvt_ge_2mn : 2 * minNormal f ≤ vt.abs := by
    have hnv := NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp ht_rat
    unfold Rounds at ht; rw [hnv] at ht
    by_cases hpos : 0 < vb + vcs
    · have := (ht.2 (2 * minNormal f) h2mn_rep).1 (by rw [rat_abs_of_nonneg (Rat.le_of_lt hpos)] at hno_cancel; grind)
      rw [rat_abs_of_nonneg (Rat.le_of_lt (ht_pos hpos))]; exact this
    · have hneg : vb + vcs < 0 := by grind [Rat.abs]
      have := (ht.2 (-(2 * minNormal f)) (normalRep_neg h2mn_rep)).2 (by rw [rat_abs_of_nonpos (Rat.le_of_lt hneg)] at hno_cancel; grind)
      rw [rat_abs_of_nonpos (Rat.le_of_lt (ht_neg hneg))]; grind
  refine ofRat_exact (normalRep_neg_half he_bits) fun negHalf hnegHalf => ?_
  have hq_val_div : (-1 / 2) * vt = -vt / 2 := by rw [Rat.div_def, Rat.div_def]; grind
  have hvt_max : vt.abs ≤ maxFinite f := (NormalRep.bounds ⟨t, ht_rat⟩).2
  have hq_rep : NormalRep f ((-1 / 2) * vt) := by
    rw [show (-1 / 2) * vt = -(vt * (2 : Rat) ^ (-1 : Int)) by rw [Rat.zpow_neg, Rat.zpow_one, Rat.div_def]; grind]
    apply normalRep_neg; apply normalRep_mul_zpow ⟨t, ht_rat⟩ (-1)
    · right; rw [rat_abs_mul, rat_abs_of_nonneg (Rat.le_of_lt (rat_zpow_pos (-1))), Rat.zpow_neg, Rat.zpow_one]
      have : (2 : Rat)⁻¹ * 2 = 1 := Rat.inv_mul_cancel 2 (by decide)
      have := Rat.mul_le_mul_of_nonneg_right hvt_ge_2mn (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))); grind
    · rw [rat_abs_mul, rat_abs_of_nonneg (Rat.le_of_lt (rat_zpow_pos (-1))), Rat.zpow_neg, Rat.zpow_one]
      have : (2 : Rat)⁻¹ * 2 = 1 := Rat.inv_mul_cancel 2 (by decide)
      have := Rat.mul_le_mul_of_nonneg_left (show (2 : Rat)⁻¹ ≤ 1 by grind) (rat_abs_nonneg vt); grind
  wp_step using mul_exact_normal hnegHalf ht_rat rfl hq_rep; intro q hq
  let vq : Rat := (-1 / 2) * vt
  have hvt_eq_2vq : vt.abs = 2 * vq.abs := by
    have : vq.abs = vt.abs / 2 := by rw [show vq = -vt / 2 from hq_val_div, rat_abs_div, rat_abs_neg, rat_abs_of_nonneg (show (0 : Rat) ≤ 2 by decide)]
    rw [this, Rat.div_def]; grind
  have hvq_ge_mn : minNormal f ≤ vq.abs := by grind
  have hvq_ne : vq ≠ 0 := by intro h; rw [h, rat_abs_of_nonneg Rat.le_refl] at hvq_ge_mn; grind
  have hbound_sum : vb.abs + vsd ≤ 2 * (1 + u f) * vq.abs := by
    have := rat_abs_sub_le vt (vt - (vb + vcs))
    rw [show vt - (vt - (vb + vcs)) = vb + vcs by grind, hno_cancel, hvt_eq_2vq] at this
    rw [hvt_eq_2vq] at ht_rel_vt; grind
  exact ⟨vt, vq, ht_rat, hq, hno_cancel, hno_cancel ▸ ht_rel_ex, ht_rel_vt, hq_val_div, hvq_ne,
    hvq_ge_mn, by grind, hbound_sum, by rw [hvt_eq_2vq] at ht_rel_vt; grind⟩

/-! ## Section 4: Pure-`Rat` Residual & Vieta Error Algebra -/

private theorem u_bounds {u : Rat} (hu_pos : 0 < u) (hu_le : u ≤ (1 : Rat) / 4) :
    (1 + u) * (1 + u) ≤ (25 : Rat) / 16 ∧
    u * (2 + u) ≤ (9 : Rat) / 16 ∧
    4 * (1 + u) * u * u ≤ (5 : Rat) / 16 := by
  have h1 := mul_le_mul_nn (show 0 ≤ 1 + u by grind) (show 0 ≤ 1 + u by grind) (show 1 + u ≤ 5 / 4 by grind) (show 1 + u ≤ 5 / 4 by grind)
  have h2 := mul_le_mul_nn (Rat.le_of_lt hu_pos) (show 0 ≤ 2 + u by grind) hu_le (show 2 + u ≤ 9 / 4 by grind)
  have h3 := mul_le_mul_nn (show 0 ≤ 1 + u by grind) (Rat.le_of_lt hu_pos) (show 1 + u ≤ 5 / 4 by grind) hu_le
  have h4 := mul_le_mul_nn (Rat.mul_nonneg (show 0 ≤ 1 + u by grind) (Rat.le_of_lt hu_pos)) (Rat.le_of_lt hu_pos) h3 hu_le
  exact ⟨by grind, by grind, by grind⟩

private theorem div_err_bounds {u num denom r : Rat}
    (hu_pos : 0 < u) (hu_le : u ≤ (1 : Rat) / 4) (hd : denom ≠ 0)
    (herr : (r - num / denom).abs ≤ u * r.abs) :
    let δ := denom * r - num
    δ.abs ≤ u * (denom * r).abs ∧
    num * num ≤ (25 : Rat) / 16 * ((denom * r) * (denom * r)) ∧
    (2 * num * δ).abs ≤ (5 : Rat) / 2 * u * ((denom * r) * (denom * r)) ∧
    (δ * δ).abs ≤ (1 : Rat) / 4 * u * ((denom * r) * (denom * r)) := by
  intro δ
  have hδ_eq : δ = denom * (r - num / denom) := by
    simp only [δ, Rat.div_def]
    have : denom * (num * denom⁻¹) = num := by
      rw [Rat.mul_comm num denom⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel denom hd, Rat.one_mul]
    grind
  have hδ_le : δ.abs ≤ u * (denom * r).abs := by
    rw [hδ_eq, rat_abs_mul, rat_abs_mul]
    have := Rat.mul_le_mul_of_nonneg_left herr (rat_abs_nonneg denom); grind
  have hnum_le : num.abs ≤ (1 + u) * (denom * r).abs := by
    have := rat_abs_sub_le (denom * r) δ
    rw [show denom * r - δ = num by simp only [δ]; grind] at this; grind
  have h1u2 := (u_bounds hu_pos hu_le).1
  have hnum_sq : num * num ≤ (25 : Rat) / 16 * ((denom * r) * (denom * r)) := by
    have h1 := mul_le_mul_nn (rat_abs_nonneg num) (rat_abs_nonneg num) hnum_le hnum_le
    rw [← rat_sq_eq_abs_sq num] at h1
    have h2 : (1 + u) * (denom * r).abs * ((1 + u) * (denom * r).abs) =
        (1 + u) * (1 + u) * ((denom * r) * (denom * r)) := by rw [rat_sq_eq_abs_sq (denom * r)]; grind
    have h3 := Rat.mul_le_mul_of_nonneg_right h1u2 (rat_sq_nonneg (denom * r)); grind
  have ht2 : (2 * num * δ).abs ≤ (5 : Rat) / 2 * u * ((denom * r) * (denom * r)) := by
    rw [rat_abs_mul, rat_abs_mul, rat_abs_of_nonneg (show (0 : Rat) ≤ 2 by decide)]
    have h1 := mul_le_mul_nn (rat_abs_nonneg num) (rat_abs_nonneg δ) hnum_le hδ_le
    have h2 : 2 * ((1 + u) * (denom * r).abs * (u * (denom * r).abs)) =
        2 * (1 + u) * (u * ((denom * r) * (denom * r))) := by rw [rat_sq_eq_abs_sq (denom * r)]; grind
    have h3 := Rat.mul_le_mul_of_nonneg_right (show 2 * (1 + u) ≤ (5 : Rat) / 2 by grind)
      (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_sq_nonneg (denom * r)))
    grind
  have ht4 : (δ * δ).abs ≤ (1 : Rat) / 4 * u * ((denom * r) * (denom * r)) := by
    rw [rat_abs_mul]
    have h1 := mul_le_mul_nn (rat_abs_nonneg δ) (rat_abs_nonneg δ) hδ_le hδ_le
    have h2 : u * (denom * r).abs * (u * (denom * r).abs) = u * (u * ((denom * r) * (denom * r))) := by
      rw [rat_sq_eq_abs_sq (denom * r)]; grind
    have h3 := Rat.mul_le_mul_of_nonneg_right hu_le (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_sq_nonneg (denom * r)))
    grind
  exact ⟨hδ_le, hnum_sq, ht2, ht4⟩

/-- Core quadratic-in-`q` residual bound:
`|q² + b*q + a*c| ≤ 7 * u * q² + 3 * u * |a * c|`. -/
theorem citardauq_q_residual_bound {u va vb vc vdisc vsd vcs vt vq : Rat}
    (hu_pos : 0 < u) (hu_le : u ≤ (1 : Rat) / 4)
    (hvsd_nn : 0 ≤ vsd)
    (hvcs_sq : vcs * vcs = vsd * vsd)
    (hvcs_abs : vcs.abs = vsd)
    (hdisc_err : (vdisc - (vb * vb - 4 * va * vc)).abs ≤
      u * (2 + u) * (vb * vb - 4 * va * vc) + 4 * (1 + u) * u * u * (va * vc).abs)
    (hsd_err : (vsd * vsd - vdisc).abs ≤ u * (2 + u) * (vsd * vsd))
    (hvq_eq : vq = -vt / 2)
    (hsum_le : vb.abs + vsd ≤ 2 * (1 + u) * vq.abs)
    (hδt_le : (vt - (vb + vcs)).abs ≤ 2 * u * vq.abs) :
    (vq * vq + vb * vq + va * vc).abs ≤ 7 * u * (vq * vq) + 3 * u * (va * vc).abs := by
  let Δ : Rat := vb * vb - 4 * va * vc; let δt : Rat := vt - (vb + vcs)
  have h2vq : 2 * vq = -vt := by rw [hvq_eq, Rat.div_def]; grind
  have hid : 4 * (vq * vq + vb * vq + va * vc) =
      (vsd * vsd - vdisc) + (vdisc - Δ) + 2 * vcs * δt + δt * δt := by
    have h1 : 4 * (vq * vq + vb * vq + va * vc) = (2 * vq + vb) * (2 * vq + vb) - Δ := by simp only [Δ]; grind
    have h2 : 2 * vq + vb = -vcs - δt := by simp only [δt]; grind
    rw [h1, h2]; have h3 : (-vcs - δt) * (-vcs - δt) = vcs * vcs + 2 * vcs * δt + δt * δt := by grind
    rw [h3, hvcs_sq]; grind
  have htri : 4 * (vq * vq + vb * vq + va * vc).abs ≤
      (vsd * vsd - vdisc).abs + (vdisc - Δ).abs + (2 * vcs * δt).abs + (δt * δt).abs := by
    rw [← rat_abs_of_nonneg (show (0 : Rat) ≤ 4 by decide), ← rat_abs_mul, hid]
    have := rat_abs_add_le ((vsd * vsd - vdisc) + (vdisc - Δ) + 2 * vcs * δt) (δt * δt)
    have := rat_abs_add_le ((vsd * vsd - vdisc) + (vdisc - Δ)) (2 * vcs * δt)
    have := rat_abs_add_le (vsd * vsd - vdisc) (vdisc - Δ); grind
  have hsq_sum : vsd * vsd + vb * vb ≤ 4 * (1 + u) * (1 + u) * (vq * vq) := by
    have hcross := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 2 by decide) (rat_abs_nonneg vb)) hvsd_nn
    have h1 : vsd * vsd + vb * vb ≤ (vb.abs + vsd) * (vb.abs + vsd) := by rw [rat_sq_eq_abs_sq vb]; grind
    have h2 := mul_le_mul_nn (by have := rat_abs_nonneg vb; grind) (by have := rat_abs_nonneg vb; grind) hsum_le hsum_le
    rw [show (2 * (1 + u) * vq.abs) * (2 * (1 + u) * vq.abs) = 4 * (1 + u) * (1 + u) * (vq * vq) by
      rw [rat_sq_eq_abs_sq vq]; grind] at h2; grind
  have hu2u_nn : 0 ≤ u * (2 + u) := Rat.mul_nonneg (Rat.le_of_lt hu_pos) (by grind)
  have h1u2 := (u_bounds hu_pos hu_le).1
  have hterm12 : (vsd * vsd - vdisc).abs + (vdisc - Δ).abs ≤ 15 * u * (vq * vq) + 12 * u * (va * vc).abs := by
    have hΔ_le : Δ ≤ vb * vb + 4 * (va * vc).abs := by simp only [Δ]; have := rat_neg_le_abs (va * vc); grind
    have := Rat.mul_le_mul_of_nonneg_left hΔ_le hu2u_nn
    have := Rat.mul_le_mul_of_nonneg_left hsq_sum hu2u_nn
    have hc1 : 4 * (2 + u) * (1 + u) * (1 + u) ≤ 15 := by
      have := mul_le_mul_nn (show 0 ≤ 2 + u by grind) (rat_sq_nonneg (1 + u)) (show 2 + u ≤ 9 / 4 by grind) h1u2; grind
    have := Rat.mul_le_mul_of_nonneg_left hc1 (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_sq_nonneg vq))
    have hc2 : 4 * (2 + u) + 4 * (1 + u) * u ≤ 12 := by
      have := mul_le_mul_nn (show 0 ≤ 1 + u by grind) (Rat.le_of_lt hu_pos) (show 1 + u ≤ 5 / 4 by grind) hu_le; grind
    have := Rat.mul_le_mul_of_nonneg_right hc2 (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_abs_nonneg (va * vc)))
    grind
  have hterm3 : (2 * vcs * δt).abs ≤ 10 * u * (vq * vq) := by
    rw [rat_abs_mul, rat_abs_mul, rat_abs_of_nonneg (show (0 : Rat) ≤ 2 by decide), hvcs_abs]
    have h1 := mul_le_mul_nn hvsd_nn (rat_abs_nonneg δt) (show vsd ≤ 2 * (1 + u) * vq.abs by have := rat_abs_nonneg vb; grind) hδt_le
    have h2 : 2 * (2 * (1 + u) * vq.abs * (2 * u * vq.abs)) = 8 * (1 + u) * (u * (vq * vq)) := by rw [rat_sq_eq_abs_sq vq]; grind
    have := Rat.mul_le_mul_of_nonneg_right (show 8 * (1 + u) ≤ 10 by grind) (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_sq_nonneg vq))
    grind
  have hterm4 : (δt * δt).abs ≤ u * (vq * vq) := by
    rw [rat_abs_mul]
    have h1 := mul_le_mul_nn (rat_abs_nonneg δt) (rat_abs_nonneg δt) hδt_le hδt_le
    have h2 : 2 * u * vq.abs * (2 * u * vq.abs) = 4 * u * (u * (vq * vq)) := by rw [rat_sq_eq_abs_sq vq]; grind
    have := Rat.mul_le_mul_of_nonneg_right (show 4 * u ≤ 1 by grind) (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_sq_nonneg vq))
    grind
  have := Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_sq_nonneg vq); grind

/-- Universal scale equivalence for `q`:
`(1/16) * (b² + |ac|) ≤ q² ≤ 16 * (b² + |ac|)`. -/
theorem citardauq_q_scale_bounds {u va vb vc vdisc vsd vcs vt vq : Rat}
    (hu_pos : 0 < u) (hu_le : u ≤ (1 : Rat) / 4)
    (hΔ_nn : 0 ≤ vb * vb - 4 * va * vc)
    (hvdisc_nn : 0 ≤ vdisc) (hvsd_nn : 0 ≤ vsd)
    (hdisc_err : (vdisc - (vb * vb - 4 * va * vc)).abs ≤
      u * (2 + u) * (vb * vb - 4 * va * vc) + 4 * (1 + u) * u * u * (va * vc).abs)
    (hsd_err : (vsd * vsd - vdisc).abs ≤ u * (2 + u) * vdisc)
    (hno_cancel : (vb + vcs).abs = vb.abs + vsd)
    (ht_rel : (vt - (vb + vcs)).abs ≤ u * (vb.abs + vsd))
    (hvq_eq : vq = -vt / 2) :
    (1 : Rat) / 16 * (vb * vb + (va * vc).abs) ≤ vq * vq ∧
    vq * vq ≤ 16 * (vb * vb + (va * vc).abs) := by
  let Δ : Rat := vb * vb - 4 * va * vc
  have ⟨_, hu2u_le, h4u2_le⟩ := u_bounds hu_pos hu_le
  have hvt_eq : vt.abs = 2 * vq.abs := by
    rw [hvq_eq, rat_abs_div, rat_abs_neg, rat_abs_of_nonneg (show (0 : Rat) ≤ 2 by decide), Rat.div_def]; grind
  have hsum_nn : 0 ≤ vb.abs + vsd := by have := rat_abs_nonneg vb; grind
  have ht_err_le := Rat.le_trans ht_rel (Rat.mul_le_mul_of_nonneg_right hu_le hsum_nn)
  have hvt_lo : (3 : Rat) / 4 * (vb.abs + vsd) ≤ vt.abs := by
    have := rat_abs_sub_le vt (vt - (vb + vcs))
    rw [show vt - (vt - (vb + vcs)) = vb + vcs by grind, hno_cancel] at this; grind
  have hvt_hi : vt.abs ≤ (5 : Rat) / 4 * (vb.abs + vsd) := by
    have := rat_abs_add_le (vb + vcs) (vt - (vb + vcs))
    rw [show (vb + vcs) + (vt - (vb + vcs)) = vt by grind, hno_cancel] at this; grind
  have hvq_sq_lo : (9 : Rat) / 64 * (vb * vb + vsd * vsd) ≤ vq * vq := by
    have h1 := mul_le_mul_nn (show 0 ≤ (3 : Rat) / 8 * (vb.abs + vsd) by grind) (show 0 ≤ (3 : Rat) / 8 * (vb.abs + vsd) by grind)
      (show (3 : Rat) / 8 * (vb.abs + vsd) ≤ vq.abs by grind) (show (3 : Rat) / 8 * (vb.abs + vsd) ≤ vq.abs by grind)
    rw [← rat_sq_eq_abs_sq vq] at h1
    have := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 2 by decide) (rat_abs_nonneg vb)) hvsd_nn
    have : vb * vb + vsd * vsd ≤ (vb.abs + vsd) * (vb.abs + vsd) := by rw [rat_sq_eq_abs_sq vb]; grind
    grind
  have hvq_sq_hi : vq * vq ≤ (25 : Rat) / 32 * (vb * vb + vsd * vsd) := by
    have h1 := mul_le_mul_nn (rat_abs_nonneg vq) (rat_abs_nonneg vq)
      (show vq.abs ≤ (5 : Rat) / 8 * (vb.abs + vsd) by grind) (show vq.abs ≤ (5 : Rat) / 8 * (vb.abs + vsd) by grind)
    rw [← rat_sq_eq_abs_sq vq] at h1
    have : (vb.abs + vsd) * (vb.abs + vsd) ≤ 2 * (vb * vb + vsd * vsd) := by
      rw [rat_sq_eq_abs_sq vb]; have := rat_sq_nonneg (vb.abs - vsd); grind
    grind
  have hdu := Rat.mul_le_mul_of_nonneg_right hu2u_le hΔ_nn
  have hacu := Rat.mul_le_mul_of_nonneg_right h4u2_le (rat_abs_nonneg (va * vc))
  have hvdu := Rat.mul_le_mul_of_nonneg_right hu2u_le hvdisc_nn
  have := rat_sq_nonneg vb; have := rat_abs_nonneg (va * vc)
  constructor
  · by_cases hac_nn : 0 ≤ va * vc
    · have : 4 * (va * vc).abs ≤ vb * vb := by rw [rat_abs_of_nonneg hac_nn]; grind
      have := rat_sq_nonneg vsd; grind
    · have hΔ_eq : Δ = vb * vb + 4 * (va * vc).abs := by simp only [Δ]; rw [rat_abs_of_nonpos (by grind)]; grind
      have := rat_neg_le_abs (vdisc - Δ); have := rat_neg_le_abs (vsd * vsd - vdisc); grind
  · have := rat_neg_le_abs (va * vc); have := rat_le_abs (vdisc - Δ); have := rat_le_abs (vsd * vsd - vdisc)
    simp only [Δ] at *; grind

/-- Tight residual bound for `r₁ = q / a`:
`|a * r₁² + b * r₁ + c| ≤ 14 * u * (|a| * r₁² + |b| * |r₁| + |c|)`. -/
theorem citardauq_r1_residual {u va vb vc vq vr1 : Rat}
    (hu_pos : 0 < u) (hu_le : u ≤ (1 : Rat) / 4) (ha_ne : va ≠ 0)
    (hRq : (vq * vq + vb * vq + va * vc).abs ≤ 7 * u * (vq * vq) + 3 * u * (va * vc).abs)
    (hr1_err : (vr1 - vq / va).abs ≤ u * vr1.abs) :
    (va * (vr1 * vr1) + vb * vr1 + vc).abs ≤
      14 * u * (va.abs * (vr1 * vr1) + vb.abs * vr1.abs + vc.abs) := by
  let δ1 : Rat := va * vr1 - vq
  have ⟨hδ1_le, hvq_sq_le, ht2, ht4⟩ := div_err_bounds hu_pos hu_le ha_ne hr1_err
  have hid : va * (va * (vr1 * vr1) + vb * vr1 + vc) =
      (vq * vq + vb * vq + va * vc) + 2 * vq * δ1 + vb * δ1 + δ1 * δ1 := by simp only [δ1]; grind
  have htri : va.abs * (va * (vr1 * vr1) + vb * vr1 + vc).abs ≤
      (vq * vq + vb * vq + va * vc).abs + (2 * vq * δ1).abs + (vb * δ1).abs + (δ1 * δ1).abs := by
    rw [← rat_abs_mul, hid]
    have := rat_abs_add_le ((vq * vq + vb * vq + va * vc) + 2 * vq * δ1 + vb * δ1) (δ1 * δ1)
    have := rat_abs_add_le ((vq * vq + vb * vq + va * vc) + 2 * vq * δ1) (vb * δ1)
    have := rat_abs_add_le (vq * vq + vb * vq + va * vc) (2 * vq * δ1); grind
  have ht1 := Rat.mul_le_mul_of_nonneg_left hvq_sq_le (Rat.mul_nonneg (show (0 : Rat) ≤ 7 by decide) (Rat.le_of_lt hu_pos))
  have ht3 : (vb * δ1).abs ≤ u * vb.abs * (va * vr1).abs := by
    rw [rat_abs_mul]; have := Rat.mul_le_mul_of_nonneg_left hδ1_le (rat_abs_nonneg vb); grind
  have hcomb : va.abs * (va * (vr1 * vr1) + vb * vr1 + vc).abs ≤
      va.abs * (14 * u * (va.abs * (vr1 * vr1) + vb.abs * vr1.abs + vc.abs)) := by
    have := Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_sq_nonneg (va * vr1))
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_abs_nonneg vb)) (rat_abs_nonneg (va * vr1))
    have := Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_abs_nonneg (va * vc))
    have hsum_le : va.abs * (va * (vr1 * vr1) + vb * vr1 + vc).abs ≤
        14 * u * ((va * vr1) * (va * vr1)) + 14 * u * vb.abs * (va * vr1).abs + 14 * u * (va * vc).abs := by grind
    have hsq : (va * vr1) * (va * vr1) = va.abs * (va.abs * (vr1 * vr1)) := by
      rw [show (va * vr1) * (va * vr1) = (va * va) * (vr1 * vr1) by grind, rat_sq_eq_abs_sq va]; grind
    rw [hsq, rat_abs_mul va vr1, rat_abs_mul va vc] at hsum_le; grind
  exact rat_le_of_mul_le_mul_left (by grind [Rat.abs]) hcomb

/-- Tight residual bound for `r₂ = c / q` (ZERO cancellation even when `|4ac| ≪ b²`!):
`|a * r₂² + b * r₂ + c| ≤ 8 * u * (|a| * r₂² + |b| * |r₂| + |c|)`. -/
theorem citardauq_r2_residual {u va vb vc vq vr2 : Rat}
    (hu_pos : 0 < u) (hu_le : u ≤ (1 : Rat) / 4) (hq_ne : vq ≠ 0)
    (hRq : (vq * vq + vb * vq + va * vc).abs ≤ 7 * u * (vq * vq) + 3 * u * (va * vc).abs)
    (hr2_err : (vr2 - vc / vq).abs ≤ u * vr2.abs) :
    (va * (vr2 * vr2) + vb * vr2 + vc).abs ≤
      8 * u * (va.abs * (vr2 * vr2) + vb.abs * vr2.abs + vc.abs) := by
  let δ2 : Rat := vq * vr2 - vc
  have ⟨hδ2_le, hvc_sq_le, ht2', ht4'⟩ := div_err_bounds hu_pos hu_le hq_ne hr2_err
  have hid : (vq * vq) * (va * (vr2 * vr2) + vb * vr2 + vc) =
      vc * (vq * vq + vb * vq + va * vc) + 2 * va * vc * δ2 + vb * vq * δ2 + va * (δ2 * δ2) := by simp only [δ2]; grind
  have htri : (vq * vq) * (va * (vr2 * vr2) + vb * vr2 + vc).abs ≤
      vc.abs * (vq * vq + vb * vq + va * vc).abs + (2 * va * vc * δ2).abs + (vb * vq * δ2).abs + (va * (δ2 * δ2)).abs := by
    have hlhs : (vq * vq) * (va * (vr2 * vr2) + vb * vr2 + vc).abs =
        ((vq * vq) * (va * (vr2 * vr2) + vb * vr2 + vc)).abs := by
      rw [rat_abs_mul, rat_abs_of_nonneg (rat_sq_nonneg vq)]
    rw [hlhs, hid]
    have h1 := rat_abs_add_le (vc * (vq * vq + vb * vq + va * vc) + 2 * va * vc * δ2 + vb * vq * δ2) (va * (δ2 * δ2))
    have h2 := rat_abs_add_le (vc * (vq * vq + vb * vq + va * vc) + 2 * va * vc * δ2) (vb * vq * δ2)
    have h3 := rat_abs_add_le (vc * (vq * vq + vb * vq + va * vc)) (2 * va * vc * δ2)
    rw [rat_abs_mul vc] at h3
    exact Rat.le_trans h1 (Rat.add_le_add_right.mpr (Rat.le_trans h2 (Rat.add_le_add_right.mpr h3)))
  have ht1 : vc.abs * (vq * vq + vb * vq + va * vc).abs ≤
      7 * u * vc.abs * (vq * vq) + (75 : Rat) / 16 * u * va.abs * ((vq * vr2) * (vq * vr2)) := by
    have := Rat.mul_le_mul_of_nonneg_left hRq (rat_abs_nonneg vc)
    have h2 : vc.abs * (3 * u * (va * vc).abs) = 3 * u * va.abs * (vc * vc) := by rw [rat_abs_mul, rat_sq_eq_abs_sq vc]; grind
    have := Rat.mul_le_mul_of_nonneg_left hvc_sq_le (Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 3 by decide) (Rat.le_of_lt hu_pos)) (rat_abs_nonneg va))
    grind
  have ht2 : (2 * va * vc * δ2).abs ≤ (5 : Rat) / 2 * u * va.abs * ((vq * vr2) * (vq * vr2)) := by
    rw [show 2 * va * vc * δ2 = va * (2 * vc * δ2) by grind, rat_abs_mul]
    have := Rat.mul_le_mul_of_nonneg_left ht2' (rat_abs_nonneg va); grind
  have ht3 : (vb * vq * δ2).abs ≤ u * vb.abs * vq.abs * (vq * vr2).abs := by
    rw [rat_abs_mul, rat_abs_mul]; have := Rat.mul_le_mul_of_nonneg_left hδ2_le (Rat.mul_nonneg (rat_abs_nonneg vb) (rat_abs_nonneg vq)); grind
  have ht4 : (va * (δ2 * δ2)).abs ≤ (1 : Rat) / 4 * u * va.abs * ((vq * vr2) * (vq * vr2)) := by
    rw [rat_abs_mul]; have := Rat.mul_le_mul_of_nonneg_left ht4' (rat_abs_nonneg va); grind
  have hcomb : (vq * vq) * (va * (vr2 * vr2) + vb * vr2 + vc).abs ≤
      (vq * vq) * (8 * u * (va.abs * (vr2 * vr2) + vb.abs * vr2.abs + vc.abs)) := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_abs_nonneg va)) (rat_sq_nonneg (vq * vr2))
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_abs_nonneg vb)) (rat_abs_nonneg vq)) (rat_abs_nonneg (vq * vr2))
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_abs_nonneg vc)) (rat_sq_nonneg vq)
    have hsum_le : (vq * vq) * (va * (vr2 * vr2) + vb * vr2 + vc).abs ≤
        8 * u * va.abs * ((vq * vr2) * (vq * vr2)) + 8 * u * vb.abs * (vq.abs * (vq * vr2).abs) + 8 * u * vc.abs * (vq * vq) := by grind
    have hmul1 : vq.abs * (vq * vr2).abs = (vq * vq) * vr2.abs := by rw [rat_abs_mul, ← Rat.mul_assoc, ← rat_sq_eq_abs_sq vq]
    rw [show (vq * vr2) * (vq * vr2) = (vq * vq) * (vr2 * vr2) by grind, hmul1] at hsum_le; grind
  exact rat_le_of_mul_le_mul_left (by rw [rat_sq_eq_abs_sq]; exact Rat.mul_pos (by grind [Rat.abs]) (by grind [Rat.abs])) hcomb

/-- Vieta consistency bounds (product + unconditional sum + same-sign relative sum). -/
theorem citardauq_vieta {u va vb vc vq vr1 vr2 : Rat}
    (hu_pos : 0 < u) (hu_le : u ≤ (1 : Rat) / 4) (ha_ne : va ≠ 0) (hq_ne : vq ≠ 0)
    (hRq : (vq * vq + vb * vq + va * vc).abs ≤ 7 * u * (vq * vq) + 3 * u * (va * vc).abs)
    (hr1_q : (vr1 - vq / va).abs ≤ u * (vq / va).abs)
    (hr1_r : (vr1 - vq / va).abs ≤ u * vr1.abs)
    (hr2_q : (vr2 - vc / vq).abs ≤ u * (vc / vq).abs)
    (hr2_r : (vr2 - vc / vq).abs ≤ u * vr2.abs) :
    (vr1 * vr2 - vc / va).abs ≤ (2 + u) * u * (vc / va).abs ∧
    (vr1 + vr2 - (-vb / va)).abs ≤ 10 * u * (vr1.abs + vr2.abs) := by
  have hprod : (vr1 * vr2 - vc / va).abs ≤ (2 + u) * u * (vc / va).abs := by
    let e1 : Rat := vr1 - vq / va; let e2 : Rat := vr2 - vc / vq
    have hcancel : (vq / va) * (vc / vq) = vc / va := by
      simp only [Rat.div_def]; have h1 := Rat.mul_inv_cancel vq hq_ne
      calc vq * va⁻¹ * (vc * vq⁻¹) = (vq * vq⁻¹) * (vc * va⁻¹) := by grind
        _ = vc * va⁻¹ := by rw [h1, Rat.one_mul]
    have htri : (vr1 * vr2 - vc / va).abs ≤ ((vq / va) * e2).abs + ((vc / vq) * e1).abs + (e1 * e2).abs := by
      rw [show vr1 * vr2 - vc / va = (vq / va) * e2 + (vc / vq) * e1 + e1 * e2 by rw [← hcancel]; simp only [e1, e2]; grind]
      have := rat_abs_add_le ((vq / va) * e2 + (vc / vq) * e1) (e1 * e2)
      have := rat_abs_add_le ((vq / va) * e2) ((vc / vq) * e1); grind
    have hprod_abs : (vq / va).abs * (vc / vq).abs = (vc / va).abs := by rw [← rat_abs_mul, hcancel]
    have ht1 : ((vq / va) * e2).abs ≤ u * (vc / va).abs := by
      rw [rat_abs_mul]; have := Rat.mul_le_mul_of_nonneg_left hr2_q (rat_abs_nonneg (vq / va)); grind
    have ht2 : ((vc / vq) * e1).abs ≤ u * (vc / va).abs := by
      rw [rat_abs_mul]; have := Rat.mul_le_mul_of_nonneg_left hr1_q (rat_abs_nonneg (vc / vq)); grind
    have ht3 : (e1 * e2).abs ≤ u * u * (vc / va).abs := by
      rw [rat_abs_mul]; have := mul_le_mul_nn (rat_abs_nonneg e1) (rat_abs_nonneg e2) hr1_q hr2_q; grind
    grind
  have hsum : (vr1 + vr2 - (-vb / va)).abs ≤ 10 * u * (vr1.abs + vr2.abs) := by
    have haq : va * vq ≠ 0 := by intro h; cases Rat.mul_eq_zero.mp h with | inl h1 => exact ha_ne h1 | inr h2 => exact hq_ne h2
    have hsum_id : vq / va + vc / vq - (-vb / va) = (vq * vq + vb * vq + va * vc) / (va * vq) := by
      have ha1 := Rat.inv_mul_cancel va ha_ne; have hq1 := Rat.inv_mul_cancel vq hq_ne
      have h1 : (vq / va + vc / vq - (-vb / va)) * (va * vq) = vq * vq + vb * vq + va * vc := by
        simp only [Rat.div_def]
        have h1a : vq * va⁻¹ * (va * vq) = vq * vq := by rw [show vq * va⁻¹ * (va * vq) = vq * (va⁻¹ * va) * vq by grind, ha1, Rat.mul_one]
        have h1b : vc * vq⁻¹ * (va * vq) = va * vc := by rw [show vc * vq⁻¹ * (va * vq) = va * vc * (vq⁻¹ * vq) by grind, hq1, Rat.mul_one]
        have h1c : -vb * va⁻¹ * (va * vq) = -(vb * vq) := by rw [show -vb * va⁻¹ * (va * vq) = -(vb * (va⁻¹ * va) * vq) by grind, ha1, Rat.mul_one]
        grind
      conv => rhs; rw [← h1, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ haq, Rat.mul_one]
    have htri : (vr1 + vr2 - (-vb / va)).abs ≤
        (vr1 - vq / va).abs + (vr2 - vc / vq).abs + ((vq * vq + vb * vq + va * vc) / (va * vq)).abs := by
      rw [show vr1 + vr2 - (-vb / va) = (vr1 - vq / va) + (vr2 - vc / vq) + (vq * vq + vb * vq + va * vc) / (va * vq) by rw [← hsum_id]; grind]
      have := rat_abs_add_le ((vr1 - vq / va) + (vr2 - vc / vq)) ((vq * vq + vb * vq + va * vc) / (va * vq))
      have := rat_abs_add_le (vr1 - vq / va) (vr2 - vc / vq); grind
    have hva_pos : 0 < va.abs := by grind [Rat.abs]
    have hvq_pos : 0 < vq.abs := by grind [Rat.abs]
    have haq_pos : 0 < (va * vq).abs := by rw [rat_abs_mul]; exact Rat.mul_pos hva_pos hvq_pos
    have hRq_div : ((vq * vq + vb * vq + va * vc) / (va * vq)).abs ≤ 7 * u * (vq / va).abs + 3 * u * (vc / vq).abs := by
      refine rat_le_of_mul_le_mul_left haq_pos ?_
      rw [rat_abs_div, Rat.div_def, Rat.mul_comm _ (va * vq).abs⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt haq_pos), Rat.one_mul]
      have hqa : (va * vq).abs * (vq / va).abs = vq * vq := by
        rw [rat_abs_mul, rat_abs_div, Rat.div_def, rat_sq_eq_abs_sq vq]
        rw [show va.abs * vq.abs * (vq.abs * va.abs⁻¹) = (va.abs * va.abs⁻¹) * (vq.abs * vq.abs) by grind,
          Rat.mul_inv_cancel _ (Rat.ne_of_gt hva_pos), Rat.one_mul]
      have hcq : (va * vq).abs * (vc / vq).abs = (va * vc).abs := by
        rw [rat_abs_mul, rat_abs_div, Rat.div_def, rat_abs_mul va vc]
        rw [show va.abs * vq.abs * (vc.abs * vq.abs⁻¹) = (vq.abs * vq.abs⁻¹) * (va.abs * vc.abs) by grind,
          Rat.mul_inv_cancel _ (Rat.ne_of_gt hvq_pos), Rat.one_mul]
      grind
    have hrel54 (x y : Rat) (h : (x - y).abs ≤ u * x.abs) : y.abs ≤ (5 : Rat) / 4 * x.abs := by
      have := rat_abs_sub_le x (x - y); rw [show x - (x - y) = y by grind] at this
      have := Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right hu_le (rat_abs_nonneg x)); grind
    have := Rat.mul_le_mul_of_nonneg_left (hrel54 vr1 (vq / va) hr1_r) (Rat.mul_nonneg (show (0 : Rat) ≤ 7 by decide) (Rat.le_of_lt hu_pos))
    have := Rat.mul_le_mul_of_nonneg_left (hrel54 vr2 (vc / vq) hr2_r) (Rat.mul_nonneg (show (0 : Rat) ≤ 3 by decide) (Rat.le_of_lt hu_pos))
    have := Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_abs_nonneg vr1)
    have := Rat.mul_nonneg (Rat.le_of_lt hu_pos) (rat_abs_nonneg vr2); grind
  exact ⟨hprod, hsum⟩

/-! ## Section 5: Master Theorem — Full Correctness of Kahan / Citardauq Quadratic Solver -/

/-- Well-scaled normal input bundle for `kahanQuadratic`, expressed purely in terms of `(a, b, c)`
(no `Real.sqrt`, no internal intermediate variables!). Allows extreme regimes including `|4ac| ≪ b²`
and exact double roots `b² = 4ac`. -/
structure WellScaledQuadratic (f : Format) (va vb vc : Rat) : Prop where
  ha_ne : va ≠ 0
  hbc_ne : vb ≠ 0 ∨ vc ≠ 0
  hΔ_nn : 0 ≤ vb * vb - 4 * va * vc
  hb_lo : vb = 0 ∨ (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) ≤ vb * vb
  hac_lo : va * vc = 0 ∨ (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) ≤ (va * vc).abs
  hb_hi : vb * vb ≤ maxFinite f / 4
  hac_hi : 16 * (va * vc).abs ≤ maxFinite f
  hr1_lo : 16 * (minNormal f * minNormal f) * (va * va) ≤ vb * vb + (va * vc).abs
  hr1_hi : 16 * (vb * vb + (va * vc).abs) ≤ (maxFinite f * maxFinite f) * (va * va)
  hr2_lo : vc = 0 ∨ 16 * (minNormal f * minNormal f) * (vb * vb + (va * vc).abs) ≤ vc * vc
  hr2_hi : 16 * (vc * vc) ≤ (maxFinite f * maxFinite f) * (vb * vb + (va * vc).abs)

private theorem div_abs_bounds {x y : Rat} (lo hi : Rat) (hy : y ≠ 0) (hhi_nn : 0 ≤ hi)
    (hlo : lo * lo * (y * y) ≤ x * x) (hhi : x * x ≤ hi * hi * (y * y)) :
    lo ≤ (x / y).abs ∧ (x / y).abs ≤ hi := by
  have hy2 : 0 < y * y := by rw [rat_sq_eq_abs_sq]; exact Rat.mul_pos (by grind [Rat.abs]) (by grind [Rat.abs])
  have hsq : (x / y).abs * (x / y).abs * (y * y) = x * x := by
    rw [← rat_sq_eq_abs_sq (x / y), Rat.div_def]
    have hinv := Rat.inv_mul_cancel y hy
    rw [show x * y⁻¹ * (x * y⁻¹) * (y * y) = x * x * ((y⁻¹ * y) * (y⁻¹ * y)) by grind, hinv, Rat.mul_one, Rat.mul_one]
  exact ⟨le_of_sq_le (rat_abs_nonneg _) (Rat.le_of_mul_le_mul_right (by rwa [hsq]) hy2),
         le_of_sq_le hhi_nn (Rat.le_of_mul_le_mul_right (by rwa [hsq]) hy2)⟩

/-- **Master Theorem (`Kahan / Citardauq Quadratic Solver` under `NondetNormalFloat`):**
Simultaneously valid across **all 6 IEEE 754 rounding modes** and **all 65,536 x86-64 MXCSR ×
2,048 AArch64 FPCR states** (zero RNE/MXCSR/FTZ assumptions!) for every format with
`3 ≤ f.exponentBits` and `2 ≤ f.mantissaBitsWithoutImplicit` (covering `binary16`, `bfloat16`,
`binary32`, `binary64`, `binary128`).

Proves:
1. **Finiteness & normality:** Both `r₁ = q / a` and `r₂ = c / q` are finite normal floats
   (no NaN, no `±∞`, no division by zero, no subnormal flush failure).
2. **Tight backward error / residual for `r₁`:**
   `|a * r₁² + b * r₁ + c| ≤ 14 * u(f) * (|a| * r₁² + |b| * |r₁| + |c|)`.
3. **Tight backward error / residual for `r₂` (immune to `|4ac| ≪ b²` cancellation!):**
   `|a * r₂² + b * r₂ + c| ≤ 8 * u(f) * (|a| * r₂² + |b| * |r₂| + |c|)`.
4. **Vieta product consistency:**
   `|r₁ * r₂ - c / a| ≤ (2 + u(f)) * u(f) * |c / a|`.
5. **Vieta sum consistency:**
   `|r₁ + r₂ - (-b / a)| ≤ 10 * u(f) * (|r₁| + |r₂|)`. -/
theorem kahanQuadratic_correct {f : Format} {a b c : Bits f} {va vb vc : Rat}
    (he_bits : 3 ≤ f.exponentBits) (hm_bits : 2 ≤ f.mantissaBitsWithoutImplicit)
    (ha : a.toNormalRat? = some va) (hb : b.toNormalRat? = some vb) (hc : c.toNormalRat? = some vc)
    (hws : WellScaledQuadratic f va vb vc) :
    kahanQuadratic a b c fun (r1, r2) =>
      ∃ vr1 vr2 : Rat,
        r1.toNormalRat? = some vr1 ∧
        r2.toNormalRat? = some vr2 ∧
        (va * (vr1 * vr1) + vb * vr1 + vc).abs ≤
          14 * u f * (va.abs * (vr1 * vr1) + vb.abs * vr1.abs + vc.abs) ∧
        (va * (vr2 * vr2) + vb * vr2 + vc).abs ≤
          8 * u f * (va.abs * (vr2 * vr2) + vb.abs * vr2.abs + vc.abs) ∧
        (vr1 * vr2 - vc / va).abs ≤ (2 + u f) * u f * (vc / va).abs ∧
        (vr1 + vr2 - (-vb / va)).abs ≤ 10 * u f * (vr1.abs + vr2.abs) := by
  have hu_pos : 0 < u f := u_pos f; have hu_le : u f ≤ (1 : Rat) / 4 := u_le_quarter hm_bits
  have hmn_pos : 0 < minNormal f := minNormal_pos f; have hmf_ge : (8 : Rat) ≤ maxFinite f := maxFinite_ge_eight he_bits
  have hmn_le_q : minNormal f ≤ (1 : Rat) / 4 := by
    have h2 : (2 : Rat) ^ (-2 : Int) = (1 : Rat) / 4 := by rw [Rat.zpow_neg, Rat.div_def, Rat.one_mul]; rfl
    unfold minNormal; rw [← h2]; exact rat_zpow_mono (emin_le_neg_two he_bits)
  unfold kahanQuadratic
  wp_step using kahanDisc_mono _ (kahanDisc_spec he_bits hm_bits ha hb hc hws.hΔ_nn hws.hb_lo hws.hac_lo hws.hb_hi hws.hac_hi)
  rintro disc ⟨vdisc, hdisc, hvdisc_nn, hvdisc_le, _, _, hdisc_err⟩
  have hsd_wp : NondetNormalFloat.sqrt disc fun sd =>
      ∃ vsd : Rat, sd.toNormalRat? = some vsd ∧ 0 ≤ vsd ∧
        (vsd * vsd - vdisc).abs ≤ u f * (2 + u f) * vdisc ∧
        (vsd * vsd - vdisc).abs ≤ u f * (2 + u f) * (vsd * vsd) := by
    by_cases hv0 : vdisc = 0
    · subst hv0; obtain ⟨_, hdiscn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hdisc
      wp_step using WPTactic.Normal.round1_of_normVal? hdiscn; intro sd hsd_rnd
      exact ⟨0, Rounds.exact_normal (normalRep_zero f) hsd_rnd, Rat.le_refl,
        by rw [Rat.mul_zero, Rat.sub_self, rat_abs_of_nonneg Rat.le_refl]; grind,
        by rw [Rat.mul_zero, Rat.sub_self, rat_abs_of_nonneg Rat.le_refl]; grind⟩
    · have hv_pos : 0 < vdisc := by grind
      have hdiscn : disc.normVal? = some (.fin false vdisc) := by
        rw [← (Bits.toNormalRat?_sign hdisc).2 hv_pos]; exact NondetNormalFloat.Bits.toNormalRat?_eq_some_iff.mp hdisc
      wp_step; · exact hv0
      have hv_ge_mn : minNormal f ≤ vdisc := by
        have := (NormalRep.bounds ⟨disc, hdisc⟩).1.resolve_left hv0; rwa [rat_abs_of_nonneg hvdisc_nn] at this
      have hlo_sq : minNormal f * minNormal f ≤ vdisc :=
        Rat.le_trans (by simpa using Rat.mul_le_mul_of_nonneg_left (show minNormal f ≤ 1 by grind) (Rat.le_of_lt hmn_pos)) hv_ge_mn
      have hhi_sq : vdisc ≤ maxFinite f * maxFinite f :=
        Rat.le_trans hvdisc_le (by simpa using Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ maxFinite f by grind) (show 0 ≤ maxFinite f by grind))
      obtain ⟨vsd, _, hsd_rat, hvsd_ge, _, herr1, herr2⟩ := SqrtRounds.normal_sq_rel hlo_sq hhi_sq hsd
      exact ⟨vsd, hsd_rat, by grind, herr1, herr2⟩
  wp_step using WPTactic.Normal.sqrt_mono _ hsd_wp
  rintro sd ⟨vsd, hsd, hvsd_nn, hsd_err_disc, hsd_err_sq⟩
  have ⟨_, hu2u_le, h4u2_le⟩ := u_bounds hu_pos hu_le
  have ht_sum_lo : 2 * minNormal f ≤ vb.abs + vsd := by
    have h4mn2_eq : 4 * (minNormal f * minNormal f) = (2 : Rat) ^ (2 * emin f + 2) := by
      unfold minNormal; rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) by decide, ← zpow_add2, ← zpow_add2]; congr 1; omega
    by_cases hvb0 : vb = 0
    · have hvc_ne := hws.hbc_ne.resolve_left (fun h => h hvb0)
      have hac_ne : va * vc ≠ 0 := by intro h; cases Rat.mul_eq_zero.mp h with | inl h1 => exact hws.ha_ne h1 | inr h2 => exact hvc_ne h2
      have hΔ_eq : vb * vb - 4 * va * vc = 4 * (va * vc).abs := by
        have := hws.hΔ_nn; rw [hvb0] at this; rw [hvb0, rat_abs_of_nonpos (by grind)]; grind
      have hac_lo' := hws.hac_lo.resolve_left hac_ne
      have := Rat.mul_le_mul_of_nonneg_right hu2u_le (show 0 ≤ vb * vb - 4 * va * vc by exact hws.hΔ_nn)
      have := Rat.mul_le_mul_of_nonneg_right h4u2_le (rat_abs_nonneg (va * vc))
      have := Rat.mul_le_mul_of_nonneg_right hu2u_le hvdisc_nn
      have := rat_neg_le_abs (vdisc - (vb * vb - 4 * va * vc)); have := rat_neg_le_abs (vsd * vsd - vdisc)
      have h6 : 4 * (minNormal f * minNormal f) ≤ (1 : Rat) / 2 * (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) := by
        rw [h4mn2_eq, show (1 : Rat) / 2 = (2 : Rat) ^ (-1 : Int) by rw [Rat.zpow_neg, Rat.zpow_one, Rat.div_def, Rat.one_mul], ← zpow_add2]
        exact rat_zpow_mono (by have := emin_le_neg_two he_bits; omega)
      have := le_of_sq_le hvsd_nn (show (2 * minNormal f) * (2 * minNormal f) ≤ vsd * vsd by have := rat_abs_nonneg (va * vc); grind)
      have := rat_abs_nonneg vb; grind
    · have hvb_lo' := hws.hb_lo.resolve_left hvb0
      have h4mn2_le : 4 * (minNormal f * minNormal f) ≤ (2 : Rat) ^ (emin f + 2 * (f.mantissaBitsWithoutImplicit : Int) + 1) := by
        rw [h4mn2_eq]; exact rat_zpow_mono (by have := emin_le_neg_two he_bits; omega)
      have := le_of_sq_le (rat_abs_nonneg vb) (show (2 * minNormal f) * (2 * minNormal f) ≤ vb.abs * vb.abs by rw [← rat_sq_eq_abs_sq vb]; grind)
      grind
  have ht_sum_hi : vb.abs + vsd ≤ maxFinite f := by
    have hvb_le : vb.abs ≤ maxFinite f / 4 := by
      have hge2 : maxFinite f / 4 ≤ (maxFinite f / 4) * (maxFinite f / 4) := by
        simpa using Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ maxFinite f / 4 by grind) (show 0 ≤ maxFinite f / 4 by grind)
      exact le_of_sq_le (by grind) (by rw [← rat_sq_eq_abs_sq vb]; have := hws.hb_hi; grind)
    have hvsd_le : vsd ≤ (3 : Rat) / 4 * maxFinite f := by
      have := Rat.mul_le_mul_of_nonneg_right hu2u_le hvdisc_nn; have := rat_le_abs (vsd * vsd - vdisc)
      have hge : 2 * maxFinite f ≤ ((3 : Rat) / 4 * maxFinite f) * ((3 : Rat) / 4 * maxFinite f) := by
        have := Rat.mul_le_mul_of_nonneg_left (show (9 : Rat) / 2 ≤ (9 : Rat) / 16 * maxFinite f by grind) (show 0 ≤ maxFinite f by grind); grind
      exact le_of_sq_le (by grind) (by grind)
    grind
  have hq_wp := citardauq_no_cancellation he_bits hb hsd hvsd_nn ht_sum_lo ht_sum_hi
  have hq_step {P : Bits f → Prop} (h : ∀ p : Bits f × Bits f, _ → P p.2) :
      NondetNormalFloat.copysign sd b fun cs => NondetNormalFloat.add b cs fun t =>
      ofRat (-1 / 2) fun negHalf => NondetNormalFloat.mul negHalf t P :=
    (by intro Q Q' hm; unfold citardauqQ; wp_mono : WP.Mono (citardauqQ b sd)) h hq_wp
  wp_step using hq_step
  rintro ⟨t, q⟩ ⟨vt, vq, ht, hq, hno_cancel, ht_rel_ex, _, hvq_eq, hvq_ne, _, _, hsum_le, hδt_le⟩
  let vcs : Rat := if b.sign then -vsd else vsd
  have hvcs_sq : vcs * vcs = vsd * vsd := by cases hs : b.sign <;> simp only [vcs, hs, Bool.false_eq_true, ↓reduceIte] <;> grind
  have hvcs_abs : vcs.abs = vsd := by
    cases hs : b.sign <;> simp [vcs, hs, rat_abs_of_nonneg hvsd_nn]
  have hRq := citardauq_q_residual_bound hu_pos hu_le hvsd_nn hvcs_sq hvcs_abs hdisc_err hsd_err_sq hvq_eq hsum_le hδt_le
  have ⟨hvq_scale_lo, hvq_scale_hi⟩ := citardauq_q_scale_bounds hu_pos hu_le hws.hΔ_nn
    hvdisc_nn hvsd_nn hdisc_err hsd_err_disc hno_cancel ht_rel_ex hvq_eq
  have ⟨hr1_lo, hr1_hi⟩ := div_abs_bounds (x := vq) (minNormal f) (maxFinite f) hws.ha_ne (by grind)
    (by have := hws.hr1_lo; grind) (by have := hws.hr1_hi; grind)
  obtain ⟨_, hqn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hq
  obtain ⟨_, han⟩ := WPTactic.Normal.normVal?_of_toNormalRat? ha
  obtain ⟨_, hcn⟩ := WPTactic.Normal.normVal?_of_toNormalRat? hc
  wp_step; · exact hws.ha_ne
  obtain ⟨vr1, hr1_rat, hr1_q, hr1_r, _, _, _⟩ := Rounds.normal_rel hr1_lo hr1_hi hr1
  wp_step; · exact hvq_ne
  have ⟨vr2, hr2_rat, hr2_q, hr2_r⟩ : ∃ vr2 : Rat, r2.toNormalRat? = some vr2 ∧
      (vr2 - vc / vq).abs ≤ u f * (vc / vq).abs ∧ (vr2 - vc / vq).abs ≤ u f * vr2.abs := by
    by_cases hvc0 : vc = 0
    · subst hvc0; simp only [show (0 : Rat) / vq = 0 by simp [Rat.div_def]] at hr2 ⊢
      exact ⟨0, Rounds.exact_normal (normalRep_zero f) hr2,
        by rw [Rat.sub_self, rat_abs_of_nonneg Rat.le_refl]; grind,
        by rw [Rat.sub_self, rat_abs_of_nonneg Rat.le_refl]; grind⟩
    · have ⟨hr2_lo, hr2_hi⟩ := div_abs_bounds (x := vc) (minNormal f) (maxFinite f) hvq_ne (by grind)
        (by have := hws.hr2_lo.resolve_left hvc0; have := Rat.mul_le_mul_of_nonneg_left hvq_scale_hi (rat_sq_nonneg (minNormal f)); grind)
        (by have := hws.hr2_hi; have := Rat.mul_le_mul_of_nonneg_left hvq_scale_lo (rat_sq_nonneg (maxFinite f)); grind)
      obtain ⟨vr2, hr2_rat, hr2_q, hr2_r, _, _, _⟩ := Rounds.normal_rel hr2_lo hr2_hi hr2
      exact ⟨vr2, hr2_rat, hr2_q, hr2_r⟩
  have ⟨hvp, hvs⟩ := citardauq_vieta hu_pos hu_le hws.ha_ne hvq_ne hRq hr1_q hr1_r hr2_q hr2_r
  exact ⟨vr1, vr2, hr1_rat, hr2_rat,
    citardauq_r1_residual hu_pos hu_le hws.ha_ne hRq hr1_r,
    citardauq_r2_residual hu_pos hu_le hvq_ne hRq hr2_r, hvp, hvs⟩

/-! ## Concrete IEEE 754 Format Corollaries (`binary64` & `binary32`) -/

/-- IEEE 754 `binary64` (`F64`) instantiation of `kahanQuadratic_correct` (`u = 2^(-52)`),
valid simultaneously across all 6 rounding modes and all MXCSR/FPCR states. -/
theorem kahanQuadratic_binary64 {a b c : F64} {va vb vc : Rat}
    (ha : a.toNormalRat? = some va) (hb : b.toNormalRat? = some vb) (hc : c.toNormalRat? = some vc)
    (hws : WellScaledQuadratic Format.binary64 va vb vc) :
    kahanQuadratic a b c fun (r1, r2) =>
      ∃ vr1 vr2 : Rat,
        r1.toNormalRat? = some vr1 ∧
        r2.toNormalRat? = some vr2 ∧
        (va * (vr1 * vr1) + vb * vr1 + vc).abs ≤
          14 * u Format.binary64 * (va.abs * (vr1 * vr1) + vb.abs * vr1.abs + vc.abs) ∧
        (va * (vr2 * vr2) + vb * vr2 + vc).abs ≤
          8 * u Format.binary64 * (va.abs * (vr2 * vr2) + vb.abs * vr2.abs + vc.abs) ∧
        (vr1 * vr2 - vc / va).abs ≤ (2 + u Format.binary64) * u Format.binary64 * (vc / va).abs ∧
        (vr1 + vr2 - (-vb / va)).abs ≤ 10 * u Format.binary64 * (vr1.abs + vr2.abs) :=
  kahanQuadratic_correct (by decide) (by decide) ha hb hc hws

/-- IEEE 754 `binary32` (`F32`) instantiation of `kahanQuadratic_correct` (`u = 2^(-23)`),
valid simultaneously across all 6 rounding modes and all MXCSR/FPCR states. -/
theorem kahanQuadratic_binary32 {a b c : F32} {va vb vc : Rat}
    (ha : a.toNormalRat? = some va) (hb : b.toNormalRat? = some vb) (hc : c.toNormalRat? = some vc)
    (hws : WellScaledQuadratic Format.binary32 va vb vc) :
    kahanQuadratic a b c fun (r1, r2) =>
      ∃ vr1 vr2 : Rat,
        r1.toNormalRat? = some vr1 ∧
        r2.toNormalRat? = some vr2 ∧
        (va * (vr1 * vr1) + vb * vr1 + vc).abs ≤
          14 * u Format.binary32 * (va.abs * (vr1 * vr1) + vb.abs * vr1.abs + vc.abs) ∧
        (va * (vr2 * vr2) + vb * vr2 + vc).abs ≤
          8 * u Format.binary32 * (va.abs * (vr2 * vr2) + vb.abs * vr2.abs + vc.abs) ∧
        (vr1 * vr2 - vc / va).abs ≤ (2 + u Format.binary32) * u Format.binary32 * (vc / va).abs ∧
        (vr1 + vr2 - (-vb / va)).abs ≤ 10 * u Format.binary32 * (vr1.abs + vr2.abs) :=
  kahanQuadratic_correct (by decide) (by decide) ha hb hc hws

end KahanQuadratic
