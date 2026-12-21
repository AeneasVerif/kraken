/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetExactFloat
public import Kraken.Float.NondetExactNormalFloat
public import Kraken.Float.NondetFlushFloat
public import Kraken.Float.NondetExactBridge
public import Kraken.Float.FloatModelLattice

/-!
# ExactSubnormal: Gradual-Underflow Exactness & Lattice Separation

Format-polymorphic (`∀ f : Format`) verification of gradual-underflow exact arithmetic on
`NondetExactFloat`:
1. Subnormal fixed-point lattice exactness (`subnormal_add_exact`, `subnormal_sub_exact`).
2. Exact gradual-underflow Sterbenz's lemma (`sterbenz_representable`, `exact_sterbenz`,
   `exact_sterbenz_transfers_to_nondetFloat`).
3. Exact power-of-two scaling (`exact_ldexp_pow2`).
4. Strict 3-way separation (`sterbenz_normal_inputs_exact_subnormal`,
   `sterbenz_normal_inputs_fails_exactNormal`, `sterbenz_normal_inputs_flushes_to_zero`).
-/

@[expose] public section

namespace Kraken.Float.Examples.ExactSubnormal

open Float.Model (Format)
open ExactFloat (minQExp maxQExp)
open NondetFloatCore (Bits Val Representable minNormal maxFinite emin)
open NondetExactBridge

/-! ## Helper Lemmas -/

private theorem minQExp_le_maxQExp (f : Format) : minQExp f ≤ maxQExp f := by
  have := minQExp_eq f; have := bias_pos f; unfold maxQExp emin at *; omega

private theorem nat_le_of_mul_le {m n : Nat} {c : Rat} (hc : 0 < c)
    (h : (m : Rat) * c ≤ (n : Rat) * c) : m ≤ n :=
  Nat.le_of_not_lt fun hlt => by
    have := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hlt) hc; grind

private theorem subnormal_rep_int_mul {f : Format} {a : Bits f} {q : Rat}
    (ha : a.toRat? = some q) (hlt : q.abs < minNormal f) :
    ∃ m : Int, m.natAbs < 2 ^ f.mantissaBitsWithoutImplicit ∧
      q = (m : Rat) * (2 : Rat) ^ f.minExponent := by
  by_cases h0 : q = 0
  · exact ⟨0, Nat.two_pow_pos _, by simp [h0]⟩
  · cases hs : a.isSubnormal
    · have := bits_normal_zero_or_ge_minNormal
        (bits_toNormalRat?_eq_some_iff_not_subnormal.mpr ⟨hs, ha⟩); grind
    · obtain ⟨he0, _⟩ := Bool.and_eq_true_iff.mp hs
      have hv := bits_toRat?_eq_some_iff.mp ha
      simp only [Bits.val, beq_iff_eq.mp he0 ▸ zero_exp_ne_neg_one f,
        Bool.false_eq_true, ↓reduceIte, he0, Val.fin.injEq] at hv
      exact ⟨if a.sign then -(a.mant.toNat : Int) else a.mant.toNat,
        by cases a.sign <;> simpa using a.mant.isLt, by rw [signed_nat_mul]; exact hv.2.symm⟩

private theorem pos_canonical_rep {f : Format} {q : Rat}
    (hq : Representable f q) (hpos : 0 < q) :
    ∃ (m : Nat) (e : Int),
      m < 2 ^ f.mantissaBits ∧ minQExp f ≤ e ∧ e ≤ maxQExp f ∧
      (e = minQExp f ∨ 2 ^ f.mantissaBitsWithoutImplicit ≤ m) ∧
      (m : Rat) * (2 : Rat) ^ e = q := by
  obtain ⟨a, ha⟩ := hq
  have hv := bits_toRat?_eq_some_iff.mp ha
  have := two_pow_expBits f
  have := two_pow_mantBits f
  have hmin := minQExp_eq f
  have := bias_pos f
  have := a.mant.isLt
  have := a.exp.isLt
  unfold Bits.val at hv
  cases he1 : (a.exp == -1#_)
  · simp only [he1, Bool.false_eq_true, ↓reduceIte, bits_sign_of_toRat?_pos ha hpos] at hv
    cases he0 : (a.exp == 0#_)
    · simp only [he0, Bool.false_eq_true, ↓reduceIte, Val.fin.injEq] at hv
      have : 1 ≤ a.exp.toNat := Nat.pos_of_ne_zero fun h0 => by simp [BitVec.toNat_eq, h0] at he0
      have : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := fun h => beq_eq_false_iff_ne.mp he1
        (BitVec.eq_of_toNat_eq (h.trans (neg_one_toNat _ (by have := f.he; omega)).symm))
      exact ⟨2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat,
        (a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit,
        by omega, by unfold emin at hmin; omega, by unfold maxQExp; omega,
        Or.inr (Nat.le_add_right _ _), hv.2⟩
    · simp only [he0, ↓reduceIte, Val.fin.injEq] at hv
      exact ⟨a.mant.toNat, minQExp f, by omega, Int.le_refl _, minQExp_le_maxQExp f,
        Or.inl rfl, hv.2⟩
  · simp only [he1, ↓reduceIte] at hv; split at hv <;> cases hv

private theorem rat_zpow_succ (e : Int) : (2 : Rat) ^ (e + 1) = 2 * (2 : Rat) ^ e := by
  rw [Rat.zpow_add (by decide), Rat.zpow_one, Rat.mul_comm]

private theorem sterbenz_rep_le {f : Format} {ma mb : Nat} {ea eb : Int}
    (hma : ma < 2 ^ f.mantissaBits) (hmb : mb < 2 ^ f.mantissaBits)
    (hea1 : minQExp f ≤ ea) (hea2 : ea ≤ maxQExp f)
    (hebc : eb = minQExp f ∨ 2 ^ f.mantissaBitsWithoutImplicit ≤ mb) (hle : ea ≤ eb)
    (hlo : ((mb : Rat) * (2 : Rat) ^ eb) / 2 ≤ (ma : Rat) * (2 : Rat) ^ ea) :
    Representable f ((ma : Rat) * (2 : Rat) ^ ea - (mb : Rat) * (2 : Rat) ^ eb) := by
  by_cases heq : ea = eb
  · subst heq
    refine (exact_representable_iff f _).mp ⟨(ma : Int) - mb, ea, by omega, hea1, hea2, ?_⟩
    rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast]; grind
  · have hqb_lo : (2 : Rat) ^ ((f.mantissaBitsWithoutImplicit : Int) + eb) ≤
        (mb : Rat) * (2 : Rat) ^ eb := by
      rw [← rat_pow2_mul]
      exact Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (hebc.resolve_left (by omega)))
        (Rat.le_of_lt (rat_zpow_pos eb))
    have hqa_hi : (ma : Rat) * (2 : Rat) ^ ea < (2 : Rat) ^ ((f.mantissaBits : Int) + ea) := by
      rw [← rat_pow2_mul]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hma) (rat_zpow_pos ea)
    let k : Int := (f.mantissaBitsWithoutImplicit : Int) + eb - 1
    have hhalf := rat_zpow_succ k
    rw [show k + 1 = (f.mantissaBitsWithoutImplicit : Int) + eb by omega] at hhalf
    have hexp : k < (f.mantissaBits : Int) + ea := Decidable.byContradiction fun hge => by
      have := rat_zpow_mono (e1 := (f.mantissaBits : Int) + ea) (e2 := k) (by omega); grind
    have heb_eq : eb = ea + 1 := by unfold Format.mantissaBits at hexp; dsimp [k] at hexp; omega
    subst heb_eq
    have : mb ≤ ma := nat_le_of_mul_le (rat_zpow_pos ea) (by rw [rat_zpow_succ ea] at hlo; grind)
    refine (exact_representable_iff f _).mp ⟨(ma : Int) - 2 * mb, ea, by omega, hea1, hea2, ?_⟩
    rw [rat_zpow_succ ea, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast,
      Rat.intCast_natCast]; grind

/-! ## 1. Subnormal Fixed-Point Lattice Exactness -/

/-- Addition of any two subnormal (or zero) finite floats is always exact on `NondetExactFloat`. -/
theorem subnormal_add_exact {f : Format} {a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb)
    (hqa : qa.abs < minNormal f) (hqb : qb.abs < minNormal f) :
    NondetExactFloat.add a b (fun r => r.toRat? = some (qa + qb)) := by
  obtain ⟨ma, hma, rfl⟩ := subnormal_rep_int_mul ha hqa
  obtain ⟨mb, hmb, rfl⟩ := subnormal_rep_int_mul hb hqb
  refine ⟨_, _, ha, hb, (exact_representable_iff f _).mp ⟨ma + mb, minQExp f,
    by have := two_pow_mantBits f; omega, Int.le_refl _, minQExp_le_maxQExp f, ?_⟩,
    fun _ hr => hr⟩
  rw [Rat.intCast_add, Rat.add_mul]; rfl

/-- Subtraction of any two subnormal (or zero) finite floats is always exact on
`NondetExactFloat`. -/
theorem subnormal_sub_exact {f : Format} {a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb)
    (hqa : qa.abs < minNormal f) (hqb : qb.abs < minNormal f) :
    NondetExactFloat.sub a b (fun r => r.toRat? = some (qa - qb)) := by
  simpa [NondetExactFloat.sub, Rat.sub_eq_add_neg] using
    subnormal_add_exact ha (bits_neg_toRat? hb) hqa (by simpa [Rat.abs_neg] using hqb)

/-! ## 2. Exact Gradual-Underflow Sterbenz's Lemma -/

/-- Representability core of Sterbenz's lemma under gradual underflow (normals and subnormals). -/
theorem sterbenz_representable {f : Format} {qa qb : Rat}
    (ha : Representable f qa) (hb : Representable f qb)
    (h0 : 0 ≤ qb) (hlo : qb / 2 ≤ qa) (hhi : qa ≤ 2 * qb) :
    Representable f (qa - qb) := by
  by_cases hbz : qb = 0
  · subst hbz; rw [show qa = 0 by grind, Rat.sub_self]; exact representable_zero f
  · obtain ⟨ma, ea, hma, hea1, hea2, heac, rfl⟩ := pos_canonical_rep ha (by grind)
    obtain ⟨mb, eb, hmb, heb1, heb2, hebc, rfl⟩ := pos_canonical_rep hb (by grind)
    by_cases hle : ea ≤ eb
    · exact sterbenz_rep_le hma hmb hea1 hea2 hebc hle hlo
    · obtain ⟨r, hr⟩ := sterbenz_rep_le hmb hma heb1 heb2 heac (by omega) (by grind)
      exact ⟨r.neg, by simpa [Rat.neg_sub] using bits_neg_toRat? hr⟩

/-- **Exact Gradual-Underflow Sterbenz's Lemma**: for finite `a, b` with `0 ≤ qb`,
`qb / 2 ≤ qa`, and `qa ≤ 2 * qb`, `NondetExactFloat.sub a b` succeeds with exact value
`qa - qb`. -/
theorem exact_sterbenz {f : Format} {a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb)
    (h0 : 0 ≤ qb) (hlo : qb / 2 ≤ qa) (hhi : qa ≤ 2 * qb) :
    NondetExactFloat.sub a b (fun r => r.toRat? = some (qa - qb)) :=
  ⟨qa, -qb, ha, bits_neg_toRat? hb,
    by simpa [Rat.sub_eq_add_neg] using sterbenz_representable ⟨a, ha⟩ ⟨b, hb⟩ h0 hlo hhi,
    fun _ hr => by simpa [Rat.sub_eq_add_neg] using hr⟩

/-- Via `FloatModelLattice`, `exact_sterbenz` transfers to `NondetFloat.sub` across all 6 rounding
modes on gradual-underflow hardware. -/
theorem exact_sterbenz_transfers_to_nondetFloat {f : Format} {a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb)
    (h0 : 0 ≤ qb) (hlo : qb / 2 ≤ qa) (hhi : qa ≤ 2 * qb) :
    NondetFloat.sub a b (fun r => r.toRat? = some (qa - qb)) :=
  FloatModelLattice.exact_imp_float_sub a b _ (exact_sterbenz ha hb h0 hlo hhi)

/-! ## 3. Exact Subnormal-to-Normal Scaling -/

/-- Multiplying any finite `a : Bits f` by `2^k` (`k : Nat`) is exact on `NondetExactFloat`
whenever `|qa * 2^k| ≤ maxFinite f`. -/
theorem exact_ldexp_pow2 {f : Format} {a b : Bits f} {qa : Rat} (k : Nat)
    (ha : a.toRat? = some qa) (hb : b.toRat? = some ((2 : Rat) ^ (k : Int)))
    (hbound : (qa * (2 : Rat) ^ (k : Int)).abs ≤ maxFinite f) :
    NondetExactFloat.mul a b (fun r => r.toRat? = some (qa * (2 : Rat) ^ (k : Int))) := by
  refine ⟨qa, (2 : Rat) ^ (k : Int), ha, hb, ?_, fun _ hr => hr⟩
  obtain ⟨m, e, hhi, he1, _, rfl⟩ := (exact_representable_iff f qa).mpr ⟨a, ha⟩
  dsimp only; rw [Rat.mul_assoc, ← Rat.zpow_add (by decide)] at hbound ⊢
  by_cases hle : e + k ≤ maxQExp f
  · exact (exact_representable_iff f _).mp ⟨m, e + k, hhi, by omega, hle, rfl⟩
  · let m' : Int := m * ((2 ^ (e + k - maxQExp f).toNat : Nat) : Int)
    have hval : (m : Rat) * (2 : Rat) ^ (e + k) = (m' : Rat) * (2 : Rat) ^ maxQExp f := by
      simp only [m', Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc, rat_pow2_mul]
      congr 2; omega
    rw [hval] at hbound ⊢
    have hpos := rat_zpow_pos (maxQExp f)
    rw [← signed_natAbs_mul] at hbound
    have hnn := Rat.mul_nonneg (a := (m'.natAbs : Rat)) Rat.natCast_nonneg (Rat.le_of_lt hpos)
    have hbound' : (m'.natAbs : Rat) * (2 : Rat) ^ maxQExp f ≤ maxFinite f := by
      split at hbound <;> simpa [Rat.abs_of_nonneg hnn] using hbound
    have := nat_le_of_mul_le hpos hbound'; have := Nat.two_pow_pos f.mantissaBits
    exact (exact_representable_iff f _).mp
      ⟨m', maxQExp f, by omega, minQExp_le_maxQExp f, Int.le_refl _, rfl⟩

/-! ## 4. Strict 3-Way Separation: Exact vs ExactNormal vs Flush -/

/-- Normal bit pattern representing `minNormal f + 2^f.minExponent`. -/
def minNormalPlusUlp (f : Format) : Bits f :=
  packBits f false (BitVec.ofNat f.exponentBits 1)
    (BitVec.ofNat f.mantissaBitsWithoutImplicit 1)

theorem minNormalPlusUlp_toRat? (f : Format) :
    (minNormalPlusUlp f).toRat? = some (minNormal f + (2 : Rat) ^ f.minExponent) := by
  rw [minNormalPlusUlp, packBits_ofNat_toRat? f false (e := 1) (m := 1)
    (by have := two_pow_expBits f; have := bias_pos f; omega)
    (Nat.one_lt_two_pow (by have := f.hm; omega))]
  simp only [Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true]
  rw [show ((1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit = f.minExponent by
      rw [minExponent_eq]; unfold emin; omega,
    Rat.natCast_add, Rat.add_mul, rat_pow2_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
  congr 2; unfold minNormal; rw [minExponent_eq]; congr 1; omega

theorem minNormalPlusUlp_toNormalRat? (f : Format) :
    (minNormalPlusUlp f).toNormalRat? = some (minNormal f + (2 : Rat) ^ f.minExponent) := by
  rw [bits_toNormalRat?_eq_some_iff_bounds]
  refine ⟨minNormalPlusUlp_toRat? f, Or.inr ?_⟩
  have := minNormal_pos f; have := rat_zpow_pos f.minExponent
  rw [Rat.abs_of_nonneg (by grind)]; grind

/-- On the normal Sterbenz pair `a = minNormal f + 2^f.minExponent`, `b = minNormal f`,
`NondetExactFloat.sub` succeeds with the exact nonzero subnormal `2^f.minExponent`. -/
theorem sterbenz_normal_inputs_exact_subnormal (f : Format) :
    NondetExactFloat.sub (minNormalPlusUlp f) (minNormalBits f false)
      (fun r => r.toRat? = some ((2 : Rat) ^ f.minExponent)) := by
  have := minNormal_pos f
  have := rat_zpow_pos f.minExponent
  have := minSubnormal_lt_minNormal f
  have h := exact_sterbenz (minNormalPlusUlp_toRat? f) (by simpa using minNormalBits_toRat? f false)
    (by grind) (by grind) (by grind)
  simpa [show minNormal f + (2 : Rat) ^ f.minExponent - minNormal f =
    (2 : Rat) ^ f.minExponent by grind] using h

/-- On the same normal Sterbenz pair, `NondetExactNormalFloat.sub` fails (`False`) because the
exact difference `2^f.minExponent` is subnormal. -/
theorem sterbenz_normal_inputs_fails_exactNormal (f : Format) :
    ¬ NondetExactNormalFloat.sub (minNormalPlusUlp f) (minNormalBits f false) (fun _ => True) := by
  rintro ⟨_, _, ha, hb, hrep, _⟩
  rw [minNormalPlusUlp_toNormalRat? f] at ha
  rw [bits_neg_toNormalRat? (by simpa using minNormalBits_toNormalRat? f false)] at hb
  cases ha; cases hb; dsimp only at hrep
  rw [show minNormal f + (2 : Rat) ^ f.minExponent + -minNormal f =
    (2 : Rat) ^ f.minExponent by grind, normalRep_iff] at hrep
  have hpos := rat_zpow_pos f.minExponent; have := minSubnormal_lt_minNormal f
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hpos)] at hrep; grind

/-- On the same normal Sterbenz pair, `NondetFlushFloat.sub` (`DAZ = FTZ = 1`) flushes the exact
difference `2^f.minExponent` to `0`. -/
theorem sterbenz_normal_inputs_flushes_to_zero (f : Format) :
    NondetFlushFloat.sub (minNormalPlusUlp f) (minNormalBits f false)
      (fun r => r.toRat? = some 0) := by
  have ha := bits_toNormalRat?_eq_some_iff_normVal?.mp (minNormalPlusUlp_toNormalRat? f)
  rw [show (minNormalPlusUlp f).sign = false from (packBits_fields f false _ _).1] at ha
  have hb := bits_toNormalRat?_eq_some_iff_normVal?.mp
    (bits_neg_toNormalRat? (by simpa using minNormalBits_toNormalRat? f false))
  rw [(bits_neg_fields _).1,
    show (minNormalBits f false).sign = false from (packBits_fields f false _ _).1] at hb
  simp only [NondetFlushFloat.sub, NondetFlushFloat.add, NondetFlushFloat.flushVal,
    ha, hb, Option.getD_some, Val.add, NondetFlushFloat.realize, NondetFlushFloat.Rounds]
  intro r hr
  rw [show minNormal f + (2 : Rat) ^ f.minExponent + -minNormal f =
    (2 : Rat) ^ f.minExponent by grind] at hr
  have hpos := rat_zpow_pos f.minExponent
  have := minSubnormal_lt_afterTinyBound f
  have := minSubnormal_lt_minNormal f
  have := minNormal_le_one f
  have := one_lt_maxFinite f
  cases hrv : r.normVal? with
  | none => simp [hrv] at hr
  | some v => cases v with
    | nan => simp [hrv] at hr
    | inf _ => simp only [hrv] at hr; grind
    | fin s rv =>
      simp only [hrv, Rat.abs_of_nonneg (Rat.le_of_lt hpos)] at hr
      rw [hr.2.elim (fun _ => by grind) And.left] at hrv
      simp [Bits.toRat?, bits_val_of_normVal?_eq_some hrv]

end Kraken.Float.Examples.ExactSubnormal

end
