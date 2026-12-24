/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.RNEPortaFloatLattice
public import Kraken.Float.NondetFloat
public import Kraken.Float.NextFloat

/-!
# Overflow-Safe `midpoint`, ULP-Shrinking Bisection, and C++20 `std::lerp`

Formally verifies:
1. Boldo–Melquiond overflow-safe `midpoint` (`midpoint_bounded_no_overflow`) and ULP-shrinking
   bisection termination (`bisection_strict_progress`) under `RNEPortaFloat`, plus a concrete
   `F32` overflow witness for naive `(a + b) / 2` (`naive_avg_overflows_f32`).
2. C++20 `std::lerp` (Herring P0811R3) endpoint exactness (`lerp_endpoint_zero`,
   `lerp_endpoint_one`), consistency (`lerp_consistency`), and monotonicity (`lerp_monotone_in_t`)
   under `RNEPortaFloat`, plus concrete `F32` counterexamples for naive formulas
   (`naive_lerp_fails_endpoint_one_f32`, `naive_lerp_fails_consistency_f32`).
-/

@[expose] public section

namespace Kraken.Float.Examples.LerpMidpoint

open Float.Model NextFloat
open NondetFloatCore hiding Format
open SpecEval (roundsModeEval)

/-! ## Section 1: ULP Order Rank & `RNEPortaFloat` Helper Lemmas -/

/-- Signed ULP order rank of a bit pattern (`-0` and `+0` both map to `0`). -/
def ulpRank {f : Format} (a : Bits f) : Int :=
  if a.sign then -(magNat a : Int) else (magNat a : Int)

section Helpers

variable {f : Format}

private theorem rat_pow2_pos (n : Nat) : (0 : Rat) < (2 : Rat) ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih (by decide)

theorem rat_zpow_pos' (e : Int) : (0 : Rat) < (2 : Rat) ^ e := by
  cases e with
  | ofNat n => exact rat_pow2_pos n
  | negSucc n => exact Rat.inv_pos.mpr (rat_pow2_pos (n + 1))

theorem halfMaxUlp_pos (f : Format) : 0 < RNEPortaFloat.halfMaxUlp f := rat_zpow_pos' _

theorem magVal_strictMono {k₁ k₂ : Nat} (h : k₁ < k₂) : magVal f k₁ < magVal f k₂ := by
  induction h with
  | refl => exact magVal_lt_succ f k₁
  | @step m _ ih => have := magVal_lt_succ f m; grind

theorem magVal_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) : magVal f k₁ ≤ magVal f k₂ := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Rat.le_refl
  · exact Rat.le_of_lt (magVal_strictMono hlt)

theorem toRat?_eq_val {a : Bits f} {q : Rat} (ha : a.toRat? = some q) :
    q = if a.sign then -magVal f (magNat a) else magVal f (magNat a) :=
  Option.some.inj <| ha ▸ bits_toRat?_of_magNat_lt ((bits_toRat?_isSome_iff_magNat_lt a).mp ⟨q, ha⟩)

theorem val_fin_toRat? {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) :
    a.toRat? = some q := by simp [Bits.toRat?, h]

theorem toRat?_val_fin {a : Bits f} {q : Rat} (h : a.toRat? = some q) :
    ∃ s, a.val = .fin s q := by grind [Bits.toRat?]

theorem rep_of_val_fin {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) :
    Representable f q := ⟨a, val_fin_toRat? h⟩

theorem rep_zero (f : Format) : Representable f 0 := by
  refine ⟨Bits.zero f false, ?_⟩
  have h0 := bits_zero_magNat f false
  have h := bits_toRat?_of_magNat_lt
    (h0 ▸ Nat.lt_trans (Nat.two_pow_pos _) (infMag_pos f) : magNat (Bits.zero f false) < infMag f)
  rw [h0, magVal_zero] at h; simpa [Bits.zero, Bits.sign] using h

theorem abs_le_maxFinite_of_rep {q : Rat} (hq : Representable f q) : q.abs ≤ maxFinite f := by
  rcases hq with ⟨a, ha⟩
  have hlt := (bits_toRat?_isSome_iff_magNat_lt a).mp ⟨q, ha⟩
  have hle : magVal f (magNat a) ≤ maxFinite f := magVal_maxFinite f ▸ magVal_mono (by omega)
  rw [toRat?_eq_val ha]
  cases a.sign <;> simp [Rat.abs_of_nonneg (magVal_nonneg f _), Rat.abs_neg, hle]

theorem maxFinite_pos (f : Format) : 0 < maxFinite f := by
  rw [← magVal_maxFinite f]
  have := infMag_pos f; have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  exact magVal_pos (by omega)

theorem ulpRank_lt_iff {a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb) : ulpRank a < ulpRank b ↔ qa < qb := by
  rw [toRat?_eq_val ha, toRat?_eq_val hb]; unfold ulpRank
  have := magVal_nonneg f (magNat a); have := magVal_nonneg f (magNat b)
  cases a.sign <;> cases b.sign <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> intro h
  · exact magVal_strictMono (by omega)
  · exact Classical.byContradiction fun _ => by
      have := magVal_mono (f := f) (by omega : magNat b ≤ magNat a); grind
  · omega
  · grind
  · rcases (by omega : 0 < magNat a ∨ 0 < magNat b) with hp | hp <;>
      · have := magVal_pos (f := f) hp; grind
  · exact Classical.byContradiction fun _ => by
      rw [show magNat a = 0 by omega, show magNat b = 0 by omega, magVal_zero] at h; grind
  · have := magVal_strictMono (f := f) (by omega : magNat b < magNat a); grind
  · exact Classical.byContradiction fun _ => by
      have := magVal_mono (f := f) (by omega : magNat a ≤ magNat b); grind

theorem ulpRank_eq_iff {a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb) : ulpRank a = ulpRank b ↔ qa = qb := by
  have := ulpRank_lt_iff ha hb; have := ulpRank_lt_iff hb ha; grind

theorem ulpRank_le_iff {a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb) : ulpRank a ≤ ulpRank b ↔ qa ≤ qb := by
  have := ulpRank_lt_iff ha hb; have := ulpRank_eq_iff ha hb; grind

private theorem numBits_gt_one (f : Format) : 1 < f.numBits := by
  have := f.he; have := f.hm; unfold Format.numBits; omega

private theorem neg_sign (a : Bits f) : a.neg.sign = !a.sign := by
  have := numBits_gt_one f; unfold Bits.sign Bits.neg Bits.signMask
  simp [BitVec.msb_xor, BitVec.msb_intMin, show 0 < f.numBits by omega]

private theorem minSub_sign (f : Format) : (Bits.minSubnormal f).sign = false := by
  have := numBits_gt_one f
  unfold Bits.minSubnormal Bits.sign; rw [BitVec.msb_eq_decide]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ f.numBits),
    Nat.not_le.mpr (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ (f.numBits - 1))]

theorem exists_pos_bits_of_magNat (f : Format) :
    ∀ m : Nat, m < infMag f → ∃ a : Bits f, a.sign = false ∧ magNat a = m
  | 0, _ => ⟨Bits.zero f false, by simp [Bits.zero, Bits.sign], bits_zero_magNat f false⟩
  | 1, _ => ⟨Bits.minSubnormal f, minSub_sign f, bits_minSubnormal_magNat f⟩
  | m + 2, hm => by
    obtain ⟨a, hsa, hma⟩ := exists_pos_bits_of_magNat f (m + 1) (by omega)
    have ⟨hs', hm'⟩ := nextUpIEEE_pos_sign_magNat hsa (by omega) (by omega)
    exact ⟨a.nextUpIEEE, hs', by omega⟩

theorem exists_bits_of_ulpRank (f : Format) (k : Int) (hk : k.natAbs < infMag f) :
    ∃ c : Bits f, ∃ qc, c.toRat? = some qc ∧ ulpRank c = k := by
  obtain ⟨a, hsa, hma⟩ := exists_pos_bits_of_magNat f k.natAbs hk
  by_cases hkn : k < 0
  · refine ⟨a.neg, _, bits_toRat?_of_magNat_lt (by rw [bits_neg_magNat, hma]; exact hk), ?_⟩
    unfold ulpRank; rw [neg_sign, hsa, bits_neg_magNat, hma]
    simp only [Bool.not_false, ↓reduceIte]; omega
  · refine ⟨a, _, bits_toRat?_of_magNat_lt (by rw [hma]; exact hk), ?_⟩
    unfold ulpRank; rw [hsa, hma]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem exists_between_of_ulpRank_gap {a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb) (hgap : 2 ≤ ulpRank b - ulpRank a) :
    ∃ c : Bits f, ∃ qc, c.toRat? = some qc ∧ qa < qc ∧ qc < qb := by
  have := (bits_toRat?_isSome_iff_magNat_lt a).mp ⟨qa, ha⟩
  have := (bits_toRat?_isSome_iff_magNat_lt b).mp ⟨qb, hb⟩
  have hk_abs : (ulpRank a + 1).natAbs < infMag f := by
    unfold ulpRank at hgap ⊢
    cases hsa : a.sign <;> cases hsb : b.sign <;> simp [hsa, hsb] at hgap ⊢ <;> omega
  obtain ⟨c, qc, hc, hrc⟩ := exists_bits_of_ulpRank f (ulpRank a + 1) hk_abs
  exact ⟨c, qc, hc, (ulpRank_lt_iff ha hc).mp (by omega), (ulpRank_lt_iff hc hb).mp (by omega)⟩

theorem mant_mod_two_eq_raw (a : Bits f) : a.mant.toNat % 2 = a.raw.toNat % 2 := by
  unfold Bits.mant UnpackedFloat.unpackMantissa
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd _ (Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 f.hm))

theorem adjacent_mant_parity_ne {a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb) (hadj : ulpRank b = ulpRank a + 1) :
    a.mant.toNat % 2 ≠ b.mant.toNat % 2 := by
  have _ := hb; have hltA := (bits_toRat?_isSome_iff_magNat_lt a).mp ⟨qa, ha⟩
  have hnum := numBits_gt_one f
  have h2 : 1 < 2 ^ f.numBits := Nat.one_lt_two_pow (by omega)
  have hnb2 : 2 ∣ 2 ^ f.numBits :=
    Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (by omega))
  by_cases hza : magNat a = 0
  · have hmb : magNat b = 1 ∧ b.sign = false := by
      unfold ulpRank at hadj
      cases hsa : a.sign <;> cases hsb : b.sign <;> simp [hsa, hsb, hza] at hadj ⊢ <;> omega
    rw [((bits_magNat_eq_zero_iff a).mp hza).2,
      bits_ext_sign_magNat (hmb.2.trans (minSub_sign f).symm)
        (hmb.1.trans (bits_minSubnormal_magNat f).symm),
      mant_mod_two_eq_raw]
    simp [Bits.minSubnormal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  · by_cases hzb : magNat b = 0
    · have hma : magNat a = 1 ∧ a.sign = true := by
        unfold ulpRank at hadj
        cases hsa : a.sign <;> cases hsb : b.sign <;> simp [hsa, hsb, hzb] at hadj ⊢ <;> omega
      rw [((bits_magNat_eq_zero_iff b).mp hzb).2,
        bits_ext_sign_magNat (a := a) (b := (Bits.minSubnormal f).neg)
          (by rw [hma.2, neg_sign, minSub_sign]; rfl)
          (by rw [hma.1, bits_neg_magNat, bits_minSubnormal_magNat]),
        mant_mod_two_eq_raw]
      have hlsb : (Bits.minSubnormal f).neg.raw.getLsbD 0 = true := by
        unfold Bits.minSubnormal Bits.neg Bits.signMask
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_intMin]; simp [show 0 < f.numBits by omega]; omega
      rw [BitVec.getLsbD, Nat.testBit_zero] at hlsb; simp [decide_eq_true_eq.mp hlsb]
    · have hsame : a.sign = b.sign := by
        unfold ulpRank at hadj
        cases hsa : a.sign <;> cases hsb : b.sign <;> simp [hsa, hsb] at hadj ⊢ <;> omega
      have hnext : b = a.nextUpIEEE := by
        cases hsa : a.sign
        · have ⟨hs', _⟩ := nextUpIEEE_pos_sign_magNat hsa (by omega) hltA
          exact bits_ext_sign_magNat (by rw [← hsame, hsa, hs'])
            (by unfold ulpRank at hadj; simp [hsa, ← hsame] at hadj; omega)
        · have ⟨hs', _⟩ := nextUpIEEE_neg_sign_magNat hsa (by omega)
          exact bits_ext_sign_magNat (by rw [← hsame, hsa, hs'])
            (by unfold ulpRank at hadj; simp [hsa, ← hsame] at hadj; omega)
      rw [mant_mod_two_eq_raw, mant_mod_two_eq_raw, hnext,
        nextUpIEEE_of_pos_mag (by omega) (fun h => by rw [h, bits_inf_magNat] at hltA; omega)]
      have h1 : (1#f.numBits).toNat = 1 := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
      rcases hnb2 with ⟨k, hk⟩
      cases a.sign <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [BitVec.toNat_add, h1, Nat.mod_mod_of_dvd _ ⟨k, hk⟩]; omega
      · rw [BitVec.toNat_sub, h1, Nat.mod_mod_of_dvd _ ⟨k, hk⟩, hk]; omega

theorem rounds_fin_of_abs_le {q : Rat} {zs : Option Bool} {r : Bits f}
    (hr : RNEPortaFloat.Rounds f q zs r) (h : q.abs ≤ maxFinite f) :
    ∃ s rv, r.val = .fin s rv := by
  have hno : ¬RNEPortaFloat.Overflows f q := by
    unfold RNEPortaFloat.Overflows; have := halfMaxUlp_pos f; grind
  unfold RNEPortaFloat.Rounds at hr
  cases hv : r.val with
  | nan => simp [hv] at hr
  | inf s => simp [hv] at hr; exact absurd hr.2 hno
  | fin s rv => exact ⟨s, rv, rfl⟩

theorem rounds_exact {q : Rat} {zs : Option Bool} {r : Bits f}
    (hr : RNEPortaFloat.Rounds f q zs r) (hq : Representable f q) : ∃ s, r.val = .fin s q := by
  obtain ⟨s, rv, hv⟩ := rounds_fin_of_abs_le hr (abs_le_maxFinite_of_rep hq)
  unfold RNEPortaFloat.Rounds at hr; simp only [hv] at hr
  have := (hr.2.2 q hq).1; have := Rat.abs_nonneg (x := rv - q)
  have habs0 : (rv - q).abs = 0 := by grind
  exact ⟨s, (by unfold Rat.abs at habs0; split at habs0 <;> grind : rv = q) ▸ hv⟩

private theorem inf_sign_of_rep {q y : Rat} (hy : Representable f y)
    (hov : RNEPortaFloat.Overflows f q) : (y ≤ q → 0 < q) ∧ (q ≤ y → q < 0) := by
  have := maxFinite_pos f; have := halfMaxUlp_pos f
  have hyabs := abs_le_maxFinite_of_rep hy
  unfold RNEPortaFloat.Overflows at hov; unfold Rat.abs at hov hyabs
  split at hov <;> split at hyabs <;> grind

theorem rounds_ge_of_rep {q y : Rat} {zs : Option Bool} {r : Bits f}
    (hr : RNEPortaFloat.Rounds f q zs r) (hy : Representable f y) (h : y ≤ q) :
    match r.val with | .fin _ rv => y ≤ rv | .inf false => True | _ => False := by
  unfold RNEPortaFloat.Rounds at hr
  cases hv : r.val with
  | nan => simp [hv] at hr
  | inf s =>
    simp only [hv] at hr
    have hpos := (inf_sign_of_rep hy hr.2).1 h
    have hs : s = false := by
      rw [hr.1]; unfold RNEPortaFloat.signRNE; simp [show ¬(q < 0) by grind, hpos]
    rw [hs]; trivial
  | fin _ _ =>
    simp only [hv] at hr
    have hle := (hr.2.2 y hy).1; unfold Rat.abs at hle; split at hle <;> split at hle <;> grind

theorem rounds_le_of_rep {q y : Rat} {zs : Option Bool} {r : Bits f}
    (hr : RNEPortaFloat.Rounds f q zs r) (hy : Representable f y) (h : q ≤ y) :
    match r.val with | .fin _ rv => rv ≤ y | .inf true => True | _ => False := by
  unfold RNEPortaFloat.Rounds at hr
  cases hv : r.val with
  | nan => simp [hv] at hr
  | inf s =>
    simp only [hv] at hr
    have hs : s = true := by
      rw [hr.1]; unfold RNEPortaFloat.signRNE; simp [(inf_sign_of_rep hy hr.2).2 h]
    rw [hs]; trivial
  | fin _ _ =>
    simp only [hv] at hr
    have hle := (hr.2.2 y hy).1; unfold Rat.abs at hle; split at hle <;> split at hle <;> grind

theorem rounds_mono_fin {q₁ q₂ : Rat} {zs₁ zs₂ : Option Bool} {r₁ r₂ : Bits f}
    {s₁ s₂ : Bool} {v₁ v₂ : Rat}
    (hr₁ : RNEPortaFloat.Rounds f q₁ zs₁ r₁) (hr₂ : RNEPortaFloat.Rounds f q₂ zs₂ r₂)
    (hv₁ : r₁.val = .fin s₁ v₁) (hv₂ : r₂.val = .fin s₂ v₂) (hq : q₁ ≤ q₂) : v₁ ≤ v₂ := by
  exact Classical.byContradiction fun hlt => by
    unfold RNEPortaFloat.Rounds at hr₁ hr₂; simp only [hv₁] at hr₁; simp only [hv₂] at hr₂
    have h1 := (hr₁.2.2 v₂ (rep_of_val_fin hv₂)).1; have h2 := (hr₂.2.2 v₁ (rep_of_val_fin hv₁)).1
    have heq : q₁ = q₂ ∧ 2 * q₁ = v₁ + v₂ := by
      unfold Rat.abs at h1 h2; split at h1 <;> split at h1 <;> split at h2 <;> split at h2 <;> grind
    have := (hr₁.2.2 v₂ (rep_of_val_fin hv₂)).2
      (by unfold Rat.abs; split <;> split <;> grind) (by grind)
    have := (hr₂.2.2 v₁ (rep_of_val_fin hv₁)).2
      (by unfold Rat.abs; split <;> split <;> grind) (by grind)
    have hrlt := (ulpRank_lt_iff (val_fin_toRat? hv₂) (val_fin_toRat? hv₁)).mpr (by grind)
    by_cases hgap : 2 ≤ ulpRank r₁ - ulpRank r₂
    · obtain ⟨c, qc, hc, _, _⟩ :=
        exists_between_of_ulpRank_gap (val_fin_toRat? hv₂) (val_fin_toRat? hv₁) hgap
      have hmid := (hr₁.2.2 qc ⟨c, hc⟩).1
      unfold Rat.abs at hmid; split at hmid <;> split at hmid <;> grind
    · have := adjacent_mant_parity_ne (val_fin_toRat? hv₂) (val_fin_toRat? hv₁) (by omega); omega

private theorem rat_mul_nonpos {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have := Rat.mul_nonneg ha (by grind : 0 ≤ -b); grind

private theorem rat_mul_le_right_nonneg {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have := Rat.mul_nonneg (by grind : 0 ≤ b - a) hc; grind

private theorem rat_mul_le_right_nonpos {a b c : Rat} (hab : a ≤ b) (hc : c ≤ 0) :
    b * c ≤ a * c := by
  have := rat_mul_nonpos (by grind : 0 ≤ b - a) hc; grind

private theorem signed_abs {s : Bool} {x : Rat} (hx : 0 ≤ x) : (if s then -x else x).abs = x := by
  cases s <;> simp only [↓reduceIte, Bool.false_eq_true, Rat.abs_neg, Rat.abs_of_nonneg hx]

private theorem rounds_fin_bounds {q lo hi : Rat} {zs : Option Bool} {r : Bits f}
    (hr : RNEPortaFloat.Rounds f q zs r) (hlo : Representable f lo) (hhi : Representable f hi)
    (h1 : lo ≤ q) (h2 : q ≤ hi) : ∃ s v, r.val = .fin s v ∧ lo ≤ v ∧ v ≤ hi := by
  have hloM := abs_le_maxFinite_of_rep hlo; have hhiM := abs_le_maxFinite_of_rep hhi
  obtain ⟨s, v, hv⟩ := rounds_fin_of_abs_le hr
    (by unfold Rat.abs at hloM hhiM ⊢; split at hloM <;> split at hhiM <;> split <;> grind)
  have hge := rounds_ge_of_rep hr hlo h1; rw [hv] at hge
  have hle := rounds_le_of_rep hr hhi h2; rw [hv] at hle
  exact ⟨s, v, hv, hge, hle⟩

end Helpers

/-! ## Section 1b: Representability & Comparison Helpers -/

section RepAndCmp

variable {f : Format}

private theorem four_le_pow_exp (f : Format) : 4 ≤ 2 ^ f.exponentBits := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) f.he

private theorem two_le_pow_exp_pred (f : Format) : 2 ≤ 2 ^ (f.exponentBits - 1) :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by have := f.he; omega : 1 ≤ f.exponentBits - 1)

private theorem two_mul_bias (f : Format) : 2 * f.exponentBias = 2 ^ f.exponentBits - 2 := by
  have h := Nat.pow_succ 2 (f.exponentBits - 1)
  rw [Nat.succ_eq_add_one, show f.exponentBits - 1 + 1 = f.exponentBits by have := f.he; omega] at h
  have := two_le_pow_exp_pred f
  show 2 * (2 ^ (f.exponentBits - 1) - 1) = 2 ^ f.exponentBits - 2; omega

private theorem rat_two_mul_zpow (e : Int) : (2 : Rat) * (2 : Rat) ^ e = (2 : Rat) ^ (1 + e) := by
  simpa using (Rat.zpow_add (q := (2 : Rat)) (m := 1) (n := e) (by decide)).symm

private theorem rat_two_pow_mul_zpow (n : Nat) (e : Int) :
    ((2 ^ n : Nat) : Rat) * (2 : Rat) ^ e = (2 : Rat) ^ ((n : Int) + e) := by
  induction n generalizing e with
  | zero => simp
  | succ k ih =>
    rw [show ((2 ^ (k + 1) : Nat) : Rat) = ((2 ^ k : Nat) : Rat) * 2 by
        rw [Nat.pow_succ]; push_cast; rfl,
      Rat.mul_assoc, rat_two_mul_zpow, ih (1 + e)]
    congr 1; omega

private theorem rat_half_mul_zpow (e : Int) : ((2 : Rat) ^ e) / 2 = (2 : Rat) ^ (e - 1) := by
  rw [Rat.div_def, show (2 : Rat)⁻¹ = (2 : Rat) ^ (-1 : Int) from by decide +kernel,
    ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Int.add_neg_eq_sub]

private theorem rat_zpow_le {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ (2 : Rat) ^ b := by
  have hpow : ∀ n : Nat, (1 : Rat) ≤ (2 : Rat) ^ n := fun n => by
    induction n with
    | zero => decide +kernel
    | succ k ih =>
      rw [Rat.pow_succ]
      exact Rat.le_trans (by decide +kernel) (rat_mul_le_right_nonneg ih (by decide +kernel))
  have h1 := rat_mul_le_right_nonneg (hpow (b - a).toNat) (Rat.le_of_lt (rat_zpow_pos' a))
  rw [Rat.one_mul, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)] at h1
  rwa [show ((b - a).toNat : Int) + a = b by omega] at h1

private theorem maxFinite_half_eq (f : Format) :
    maxFinite f / 2 = ((2 * 2 ^ f.mantissaBitsWithoutImplicit - 1 : Nat) : Rat) *
      (2 : Rat) ^ ((f.exponentBias : Int) - 1 - f.mantissaBitsWithoutImplicit) := by
  unfold maxFinite emax
  rw [show 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit by
      rw [show f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 by
          unfold Format.mantissaBits; omega,
        Nat.pow_succ, Nat.mul_comm],
    Rat.div_def, Rat.mul_assoc, ← Rat.div_def, rat_half_mul_zpow]
  congr 1; congr 1; omega

private theorem toNat_neg_one (w : Nat) (hw : 1 < 2 ^ w) : (-1#w).toNat = 2 ^ w - 1 := by
  simp [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]

private theorem beq_zero_iff {w : Nat} (x : BitVec w) : (x == 0#w) = decide (x.toNat = 0) := by
  by_cases h : x.toNat = 0
  · simp [BitVec.eq_of_toNat_eq (by simp [h] : x.toNat = (0#w).toNat)]
  · have hne : x ≠ 0#w := fun hh => h (by rw [hh]; simp)
    simp [beq_eq_false_iff_ne.mpr hne, h]

private theorem rep_of_pack (f : Format) (s : Bool) (e m : Nat)
    (he : e < 2 ^ f.exponentBits - 1) (hm : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    let mag : Rat :=
      if e = 0 then (m : Rat) * (2 : Rat) ^ f.minExponent
      else ((2 ^ f.mantissaBitsWithoutImplicit + m : Nat) : Rat) *
        (2 : Rat) ^ ((e : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)
    Representable f (if s then -mag else mag) := by
  intro mag
  let c : Bits f := ⟨UnpackedFloat.packComponents f (if s then .negative else .positive)
    (BitVec.ofNat f.exponentBits e) (BitVec.ofNat f.mantissaBitsWithoutImplicit m)⟩
  refine ⟨c, ?_⟩
  have hsign : c.sign = s := by
    unfold Bits.sign c UnpackedFloat.packComponents; cases s <;> simp [BitVec.msb_append] <;> decide
  have hexp : c.exp.toNat = e := by
    rw [show c.exp = BitVec.ofNat f.exponentBits e from UnpackedFloat.unpackExponent_packComponents,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmant : c.mant.toNat = m := by
    rw [show c.mant = BitVec.ofNat f.mantissaBitsWithoutImplicit m from
      UnpackedFloat.unpackMantissa_packComponents, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  have hne_all1 : (c.exp == -1#f.exponentBits) = false := beq_eq_false_iff_ne.mpr fun h => by
    have htn := congrArg BitVec.toNat h; have := four_le_pow_exp f
    rw [hexp, toNat_neg_one _ (by omega)] at htn; omega
  unfold Bits.toRat? Bits.val
  simp only [hne_all1, Bool.false_eq_true, ↓reduceIte, hsign, beq_zero_iff, hexp, hmant]
  dsimp only [mag]; by_cases h0 : e = 0 <;> simp [h0]

private theorem rep_sub (s : Bool) {m : Nat} (hm : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    Representable f (if s then -((m : Rat) * (2 : Rat) ^ f.minExponent)
      else (m : Rat) * (2 : Rat) ^ f.minExponent) := by
  simpa only [↓reduceIte] using rep_of_pack f s 0 m (by have := four_le_pow_exp f; omega) hm

private theorem rep_norm (s : Bool) {e m : Nat} (he0 : e ≠ 0)
    (he : e < 2 ^ f.exponentBits - 1) (hm : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    Representable f (if s then
        -(((2 ^ f.mantissaBitsWithoutImplicit + m : Nat) : Rat) *
          (2 : Rat) ^ ((e : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit))
      else ((2 ^ f.mantissaBitsWithoutImplicit + m : Nat) : Rat) *
        (2 : Rat) ^ ((e : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)) := by
  simpa only [he0, ↓reduceIte] using rep_of_pack f s e m he hm

private theorem rep_of_eq {x y : Rat} (h : Representable f x) (heq : x = y) :
    Representable f y := heq ▸ h

theorem format_minExponent_eq (f : Format) :
    f.minExponent = 1 - (f.exponentBias : Int) - (f.mantissaBitsWithoutImplicit : Int) := by
  unfold Format.minExponent Format.mantissaBits Format.exponentBias
  rw [Int.ofNat_sub Nat.one_le_two_pow]; push_cast; omega

theorem rep_neg {q : Rat} (hq : Representable f q) : Representable f (-q) := by
  rcases hq with ⟨a, ha⟩
  have h := bits_toRat?_of_magNat_lt
    (by rw [bits_neg_magNat]; exact (bits_toRat?_isSome_iff_magNat_lt a).mp ⟨q, ha⟩)
  rw [neg_sign, bits_neg_magNat] at h
  exact ⟨a.neg, by rw [h, toRat?_eq_val ha]; cases a.sign <;> simp⟩

theorem rep_one (f : Format) : Representable f 1 := by
  have := two_mul_bias f; have := two_le_pow_exp_pred f
  have hb : f.exponentBias = 2 ^ (f.exponentBits - 1) - 1 := rfl
  refine rep_of_eq (rep_norm false (e := f.exponentBias) (m := 0) (by omega) (by omega)
    (Nat.two_pow_pos _)) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, rat_two_pow_mul_zpow]
  rw [show (f.mantissaBitsWithoutImplicit : Int) + ((f.exponentBias : Int) - f.exponentBias -
    f.mantissaBitsWithoutImplicit) = 0 by omega]; decide

theorem rep_half (f : Format) : Representable f (1 / 2) := by
  have := two_mul_bias f; have := two_le_pow_exp_pred f
  have hb : f.exponentBias = 2 ^ (f.exponentBits - 1) - 1 := rfl
  by_cases hb1 : f.exponentBias = 1
  · refine rep_of_eq (rep_sub false (m := 2 ^ (f.mantissaBitsWithoutImplicit - 1))
      (Nat.pow_lt_pow_right (by decide) (by have := f.hm; omega))) ?_
    simp only [Bool.false_eq_true, ↓reduceIte, rat_two_pow_mul_zpow]
    rw [show ((f.mantissaBitsWithoutImplicit - 1 : Nat) : Int) + f.minExponent = -1 by
      rw [format_minExponent_eq]; have := f.hm; omega]; decide +kernel
  · refine rep_of_eq (rep_norm false (e := f.exponentBias - 1) (m := 0) (by omega) (by omega)
      (Nat.two_pow_pos _)) ?_
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, rat_two_pow_mul_zpow]
    rw [show (f.mantissaBitsWithoutImplicit : Int) +
      (((f.exponentBias - 1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) = -1 by
      omega]; decide +kernel

theorem rep_half_maxFinite (f : Format) : Representable f (maxFinite f / 2) := by
  have := four_le_pow_exp f; have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have := two_mul_bias f
  refine rep_of_eq (rep_norm false (e := 2 ^ f.exponentBits - 3)
    (m := 2 ^ f.mantissaBitsWithoutImplicit - 1) (by omega) (by omega) (by omega)) ?_
  simp only [Bool.false_eq_true, ↓reduceIte]; rw [maxFinite_half_eq]
  congr 1; · congr 1; omega
  · congr 1; omega

theorem cmpPred_le_iff {a b : Bits f} {sa sb : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb) :
    RNEPortaFloat.cmpPred .le a b = true ↔ qa ≤ qb := by
  unfold RNEPortaFloat.cmpPred RNEPortaFloat.compare CmpPred.holds CmpPred.le
  rw [ha, hb]; unfold Val.cmp
  by_cases h1 : qa < qb <;> by_cases h2 : qb < qa <;> simp [h1, h2] <;> grind

theorem cmpPred_eq_iff {a b : Bits f} {sa sb : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb) :
    RNEPortaFloat.cmpPred .eq a b = true ↔ qa = qb := by
  unfold RNEPortaFloat.cmpPred RNEPortaFloat.compare CmpPred.holds CmpPred.eq
  rw [ha, hb]; unfold Val.cmp
  by_cases h1 : qa < qb <;> by_cases h2 : qb < qa <;> simp [h1, h2] <;> grind

theorem isNaN_false_of_val_fin {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) :
    a.isNaN = false :=
  (bits_not_isNaN_iff_magNat a).mpr
    (Nat.le_of_lt ((bits_toRat?_isSome_iff_magNat_lt a).mp ⟨q, val_fin_toRat? h⟩))

theorem isNaN_false_of_val_inf {a : Bits f} {s : Bool} (h : a.val = .inf s) :
    a.isNaN = false := by
  unfold Bits.val at h; unfold Bits.isNaN
  cases he : (a.exp == -1#f.exponentBits)
  · simp
  · simp only [he, ↓reduceIte] at h
    cases hm : (a.mant == 0#f.mantissaBitsWithoutImplicit)
    · simp [hm] at h
    · simp [beq_iff_eq.mp hm]

private theorem minMax_of_fin_fin {max : Bool} {b x : Bits f} {sb sx : Bool} {qb qx : Rat}
    {Q : Bits f → Prop} (hb : b.val = .fin sb qb) (hx : x.val = .fin sx qx)
    (h1 : (if max then qx ≤ qb else qb ≤ qx) → Q b)
    (h2 : (if max then qb ≤ qx else qx ≤ qb) → Q x) : RNEPortaFloat.minMax max b x Q := by
  unfold RNEPortaFloat.minMax RNEPortaFloat.compare
  rw [isNaN_false_of_val_fin hb, isNaN_false_of_val_fin hx, hb, hx]
  unfold Val.cmp; simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : qb < qx
  · cases max <;> simp [hlt]
    · exact h1 (by grind)
    · exact h2 (by grind)
  · by_cases hgt : qx < qb
    · cases max <;> simp [hlt, hgt]
      · exact h2 (by grind)
      · exact h1 (by grind)
    · cases max <;> simp [hlt, hgt] <;> exact ⟨h1 (by grind), h2 (by grind)⟩

theorem min_of_fin_fin {b x : Bits f} {sb sx : Bool} {qb qx : Rat} {Q : Bits f → Prop}
    (hb : b.val = .fin sb qb) (hx : x.val = .fin sx qx)
    (h1 : qb ≤ qx → Q b) (h2 : qx ≤ qb → Q x) : RNEPortaFloat.min b x Q :=
  minMax_of_fin_fin (max := false) hb hx h1 h2

theorem min_of_fin_posInf {b x : Bits f} {sb : Bool} {qb : Rat} {Q : Bits f → Prop}
    (hb : b.val = .fin sb qb) (hx : x.val = .inf false) (hQ : Q b) :
    RNEPortaFloat.min b x Q := by
  unfold RNEPortaFloat.min RNEPortaFloat.minMax RNEPortaFloat.compare
  rw [isNaN_false_of_val_fin hb, isNaN_false_of_val_inf hx, hb, hx]; unfold Val.cmp; simp [hQ]

theorem max_of_fin_fin {b x : Bits f} {sb sx : Bool} {qb qx : Rat} {Q : Bits f → Prop}
    (hb : b.val = .fin sb qb) (hx : x.val = .fin sx qx)
    (h1 : qx ≤ qb → Q b) (h2 : qb ≤ qx → Q x) : RNEPortaFloat.max b x Q :=
  minMax_of_fin_fin (max := true) hb hx h1 h2

private theorem sign_of_val_fin {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) :
    a.sign = s := by
  unfold Bits.val at h
  split at h
  · split at h <;> cases h
  · exact (Val.fin.inj h).1

theorem val_neg_fin {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) :
    a.neg.val = .fin (!s) (-q) := by
  have ha := val_fin_toRat? h
  have h1 := bits_toRat?_of_magNat_lt
    (by rw [bits_neg_magNat]; exact (bits_toRat?_isSome_iff_magNat_lt a).mp ⟨q, ha⟩)
  rw [neg_sign, bits_neg_magNat] at h1
  obtain ⟨s', hs'⟩ := toRat?_val_fin (q := -q) (by rw [h1, toRat?_eq_val ha]; cases a.sign <;> simp)
  rwa [show s' = !s by rw [← sign_of_val_fin hs', neg_sign, sign_of_val_fin h]] at hs'

theorem rne_add_fin {a b : Bits f} {sa sb : Bool} {qa qb : Rat} {Q : Bits f → Prop}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (h : ∀ r, RNEPortaFloat.Rounds f (qa + qb) (if sa = sb then some sa else none) r → Q r) :
    RNEPortaFloat.add a b Q := by
  unfold RNEPortaFloat.add RNEPortaFloat.realize; rw [ha, hb]; exact h

theorem rne_sub_fin {a b : Bits f} {sa sb : Bool} {qa qb : Rat} {Q : Bits f → Prop}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (h : ∀ r, RNEPortaFloat.Rounds f (qa + -qb) (if sa = !sb then some sa else none) r → Q r) :
    RNEPortaFloat.sub a b Q :=
  rne_add_fin ha (val_neg_fin hb) h

theorem rne_mul_fin {a b : Bits f} {sa sb : Bool} {qa qb : Rat} {Q : Bits f → Prop}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (h : ∀ r, RNEPortaFloat.Rounds f (qa * qb) (some (sa ^^ sb)) r → Q r) :
    RNEPortaFloat.mul a b Q := by
  unfold RNEPortaFloat.mul RNEPortaFloat.realize; rw [ha, hb]; exact h

theorem val_abs_fin {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) :
    a.abs.val = .fin false q.abs := by
  have hqeq := toRat?_eq_val (val_fin_toRat? h)
  have hnn := magVal_nonneg f (magNat a); have hsign := sign_of_val_fin h
  have habs_eq : a.abs = if a.sign then a.neg else a := by
    rcases a with ⟨raw⟩
    unfold Bits.abs Bits.neg Bits.sign Bits.signMask; have := numBits_gt_one f
    cases hs : raw.msb <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hlast : i = f.numBits - 1
      · subst hlast
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
          BitVec.getLsbD_intMin, (BitVec.msb_eq_getLsbD_last raw).symm, hs,
          show f.numBits - 1 + 1 = f.numBits by omega, decide_true, Bool.not_true,
          Bool.and_false, Bool.xor_true]
      · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
          BitVec.getLsbD_intMin, hi, show i + 1 ≠ f.numBits by omega, decide_true,
          decide_false, Bool.not_false, Bool.and_true, Bool.xor_false])
  rw [habs_eq]
  cases hsa : a.sign
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Rat.abs_of_nonneg (by rw [hqeq, hsa]; exact hnn), h, ← hsign, hsa]
  · simp only [↓reduceIte]
    have : q ≤ 0 := by rw [hqeq, hsa]; grind
    rw [show q.abs = -q by unfold Rat.abs; split <;> grind, val_neg_fin h, ← hsign, hsa]; rfl

private theorem fin_components {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) :
    a.sign = s ∧ a.exp.toNat < 2 ^ f.exponentBits - 1 ∧
    a.mant.toNat < 2 ^ f.mantissaBitsWithoutImplicit ∧
    q = if s then
          -(if a.exp.toNat = 0 then (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent
            else ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
              (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit))
        else
          (if a.exp.toNat = 0 then (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent
            else ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
              (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias -
                f.mantissaBitsWithoutImplicit)) := by
  have he4 := four_le_pow_exp f; unfold Bits.val at h
  cases he : (a.exp == -1#f.exponentBits)
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hs, hq⟩ := Val.fin.inj h
    have he_lt : a.exp.toNat < 2 ^ f.exponentBits - 1 := by
      have := a.exp.isLt
      have : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := fun heq =>
        (beq_eq_false_iff_ne.mp he) <| BitVec.eq_of_toNat_eq <| by
          rw [toNat_neg_one _ (by omega), heq]
      omega
    rw [hs, beq_zero_iff] at hq
    refine ⟨hs, he_lt, a.mant.isLt, ?_⟩
    rw [← hq]; cases s <;> by_cases h0 : a.exp.toNat = 0 <;> simp [h0]
  · simp only [he, ↓reduceIte] at h; split at h <;> cases h

theorem rep_two_mul_of_abs_le {q : Rat} (hq : Representable f q) (hle : q.abs ≤ maxFinite f / 2) :
    Representable f (2 * q) := by
  rcases hq with ⟨a, ha⟩; obtain ⟨s, hv⟩ := toRat?_val_fin ha
  obtain ⟨_, he_lt, hm_lt, hq_eq⟩ := fin_components hv
  have := four_le_pow_exp f; have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have hme := format_minExponent_eq f
  by_cases he0 : a.exp.toNat = 0
  · simp only [he0, ↓reduceIte] at hq_eq
    by_cases h2m : 2 * a.mant.toNat < 2 ^ f.mantissaBitsWithoutImplicit
    · exact rep_of_eq (rep_sub s h2m) (by rw [hq_eq]; cases s <;> push_cast <;> grind)
    · refine rep_of_eq (rep_norm s (e := 1)
        (m := 2 * a.mant.toNat - 2 ^ f.mantissaBitsWithoutImplicit)
        (by omega) (by omega) (by omega)) ?_
      rw [show 2 ^ f.mantissaBitsWithoutImplicit +
          (2 * a.mant.toNat - 2 ^ f.mantissaBitsWithoutImplicit) = 2 * a.mant.toNat by omega,
        show ((1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit =
          f.minExponent by omega, hq_eq]
      cases s <;> push_cast <;> grind
  · simp only [he0, ↓reduceIte] at hq_eq
    have he_lt2 : a.exp.toNat + 1 < 2 ^ f.exponentBits - 1 :=
      Classical.byContradiction fun hge => by
        have := two_mul_bias f
        have hmag_ge := rat_mul_le_right_nonneg
          (Rat.natCast_le_natCast.mpr (by omega : 2 ^ f.mantissaBitsWithoutImplicit ≤
            2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat))
          (Rat.le_of_lt (rat_zpow_pos' ((a.exp.toNat : Int) - f.exponentBias -
            f.mantissaBitsWithoutImplicit)))
        rw [rat_two_pow_mul_zpow, show (f.mantissaBitsWithoutImplicit : Int) +
          ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) =
          f.exponentBias by omega] at hmag_ge
        have hhalf_lt := Rat.mul_lt_mul_of_pos_right
          (Rat.natCast_lt_natCast.mpr (by omega : 2 * 2 ^ f.mantissaBitsWithoutImplicit - 1 <
            2 * 2 ^ f.mantissaBitsWithoutImplicit))
          (rat_zpow_pos' ((f.exponentBias : Int) - 1 - f.mantissaBitsWithoutImplicit))
        rw [← maxFinite_half_eq, Rat.natCast_mul, Rat.mul_assoc, rat_two_pow_mul_zpow,
          show (f.mantissaBitsWithoutImplicit : Int) +
            ((f.exponentBias : Int) - 1 - f.mantissaBitsWithoutImplicit) =
            (f.exponentBias : Int) - 1 by omega, show ((2 : Nat) : Rat) = 2 from rfl,
          rat_two_mul_zpow,
          show 1 + ((f.exponentBias : Int) - 1) = f.exponentBias by omega] at hhalf_lt
        have hqabs : q.abs = ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
            (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) := by
          rw [hq_eq]
          exact signed_abs (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos' _)))
        grind
    refine rep_of_eq (rep_norm s (e := a.exp.toNat + 1) (m := a.mant.toNat)
      (by omega) he_lt2 hm_lt) ?_
    rw [show (2 : Rat) ^ (((a.exp.toNat + 1 : Nat) : Int) - f.exponentBias -
        f.mantissaBitsWithoutImplicit) = 2 * (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias -
        f.mantissaBitsWithoutImplicit) by rw [rat_two_mul_zpow]; congr 1; omega, hq_eq]
    cases s <;> grind

private theorem fin_exp_le_one {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) (he : a.exp.toNat ≤ 1) :
    ∃ m : Nat, m < 2 * 2 ^ f.mantissaBitsWithoutImplicit ∧
      q = if s then -((m : Rat) * (2 : Rat) ^ f.minExponent)
          else (m : Rat) * (2 : Rat) ^ f.minExponent := by
  obtain ⟨_, _, hm_lt, hq_eq⟩ := fin_components h; have hme := format_minExponent_eq f
  by_cases he0 : a.exp.toNat = 0
  · exact ⟨a.mant.toNat, by omega, by simpa [he0] using hq_eq⟩
  · have he1 : a.exp.toNat = 1 := by omega
    refine ⟨2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat, by omega, ?_⟩
    simp only [he1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at hq_eq
    rwa [show ((1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit =
      f.minExponent by omega] at hq_eq

theorem abs_le_half_maxFinite_of_exp_le_one {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) (he : a.exp.toNat ≤ 1) : q.abs ≤ maxFinite f / 2 := by
  obtain ⟨m, hm, rfl⟩ := fin_exp_le_one h he
  have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have : 1 ≤ f.exponentBias := by
    have := two_le_pow_exp_pred f; show 1 ≤ 2 ^ (f.exponentBits - 1) - 1; omega
  have hme := format_minExponent_eq f
  rw [signed_abs (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos' _))), hme,
    maxFinite_half_eq]
  have h1 := rat_mul_le_right_nonneg
    (Rat.natCast_le_natCast.mpr (by omega : m ≤ 2 * 2 ^ f.mantissaBitsWithoutImplicit - 1))
    (Rat.le_of_lt (rat_zpow_pos' ((1 : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)))
  have h2 := rat_mul_le_right_nonneg
    (rat_zpow_le (a := 1 - (f.exponentBias : Int) - f.mantissaBitsWithoutImplicit)
      (b := (f.exponentBias : Int) - 1 - f.mantissaBitsWithoutImplicit) (by omega))
    (Rat.natCast_nonneg (a := 2 * 2 ^ f.mantissaBitsWithoutImplicit - 1))
  grind

theorem rep_div_two_of_exp_ge_two {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) (he : 2 ≤ a.exp.toNat) : Representable f (q / 2) := by
  obtain ⟨_, he_lt, hm_lt, hq_eq⟩ := fin_components h
  simp only [show a.exp.toNat ≠ 0 by omega, ↓reduceIte] at hq_eq
  refine rep_of_eq (rep_norm s (e := a.exp.toNat - 1) (m := a.mant.toNat)
    (by omega) (by omega) hm_lt) ?_
  rw [show (2 : Rat) ^ (((a.exp.toNat - 1 : Nat) : Int) - f.exponentBias -
      f.mantissaBitsWithoutImplicit) = (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias -
      f.mantissaBitsWithoutImplicit) / 2 by rw [rat_half_mul_zpow]; congr 1; omega, hq_eq]
  cases s <;> grind

theorem rep_div_two_of_gt_half_maxFinite {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) (hgt : maxFinite f / 2 < q.abs) : Representable f (q / 2) :=
  rep_div_two_of_exp_ge_two h <| Classical.byContradiction fun _ => by
    have := abs_le_half_maxFinite_of_exp_le_one h (by omega); grind

theorem rep_div_two_or_odd_sub {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) :
    Representable f (q / 2) ∨
    ∃ k : Nat, k < 2 ^ f.mantissaBitsWithoutImplicit ∧
      q = (if s then -(((2 * k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent)
           else ((2 * k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent) ∧
      Representable f (if s then -((k : Rat) * (2 : Rat) ^ f.minExponent)
                       else (k : Rat) * (2 : Rat) ^ f.minExponent) ∧
      Representable f (if s then -(((k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent)
                       else ((k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent) := by
  by_cases he2 : 2 ≤ a.exp.toNat
  · exact Or.inl (rep_div_two_of_exp_ge_two h he2)
  · obtain ⟨m, hm_bnd, hqm⟩ := fin_exp_le_one h (by omega)
    have hp := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
    have := four_le_pow_exp f; have hme := format_minExponent_eq f
    have hrep_nat : ∀ n : Nat, n ≤ 2 ^ f.mantissaBitsWithoutImplicit →
        Representable f (if s then -((n : Rat) * (2 : Rat) ^ f.minExponent)
                         else (n : Rat) * (2 : Rat) ^ f.minExponent) := fun n hn => by
      by_cases hlt : n < 2 ^ f.mantissaBitsWithoutImplicit
      · exact rep_sub s hlt
      · obtain rfl : n = 2 ^ f.mantissaBitsWithoutImplicit := by omega
        refine rep_of_eq (rep_norm s (e := 1) (m := 0) (by omega) (by omega) hp) ?_
        rw [Nat.add_zero, show ((1 : Nat) : Int) - f.exponentBias -
          f.mantissaBitsWithoutImplicit = f.minExponent by omega]
    by_cases hpar : m % 2 = 0
    · left
      have hm2 : (m : Rat) = 2 * ((m / 2 : Nat) : Rat) := by
        simpa [Rat.natCast_mul] using congrArg (Nat.cast (R := Rat)) (show m = 2 * (m / 2) by omega)
      exact rep_of_eq (hrep_nat (m / 2) (by omega)) (by rw [hqm, hm2]; cases s <;> grind)
    · right
      refine ⟨m / 2, by omega, ?_, hrep_nat _ (by omega), hrep_nat _ (by omega)⟩
      rw [hqm, ← show m = 2 * (m / 2) + 1 by omega]

theorem fin_eq_int_mul_minSub {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) :
    ∃ n : Int, q = (n : Rat) * (2 : Rat) ^ f.minExponent := by
  obtain ⟨_, _, _, hq_eq⟩ := fin_components h; have hme := format_minExponent_eq f
  have hnat : ∃ m : Nat, q = if s then -((m : Rat) * (2 : Rat) ^ f.minExponent)
      else (m : Rat) * (2 : Rat) ^ f.minExponent := by
    by_cases he0 : a.exp.toNat = 0
    · exact ⟨a.mant.toNat, by simpa [he0] using hq_eq⟩
    · refine ⟨(2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat) * 2 ^ (a.exp.toNat - 1), ?_⟩
      simp only [he0, ↓reduceIte] at hq_eq
      rw [show (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) =
        ((2 ^ (a.exp.toNat - 1) : Nat) : Rat) * (2 : Rat) ^ f.minExponent by
        rw [rat_two_pow_mul_zpow, hme]; congr 1; omega, ← Rat.mul_assoc] at hq_eq
      rw [hq_eq, Rat.natCast_mul]
  rcases hnat with ⟨m, rfl⟩
  cases s
  · exact ⟨m, by simp [Rat.intCast_natCast]⟩
  · exact ⟨-(m : Int), by simp [Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul]⟩

end RepAndCmp

private theorem encodeRat_val_fin {f : Format} {q : Rat} (hq : Representable f q) :
    ∃ s, (Bits.encodeRat f q).val = .fin s q :=
  toRat?_val_fin (bits_encodeRat_toRat? hq)

/-! ## Section 2: Boldo–Melquiond Overflow-Safe `midpoint` & ULP-Shrinking Bisection -/

/-- Boldo–Melquiond overflow-safe `midpoint` in `RNEPortaFloat`.
    Uses `(a + b) / 2` when `a, b` have opposite signs or `|a|, |b| ≤ maxFinite / 2`,
    and `a / 2 + b / 2` otherwise. -/
def midpointProg {f : Format} (a b : Bits f) (Q : Bits f → Prop) : Prop :=
  let half : Bits f := Bits.encodeRat f (1 / 2)
  let halfMax : Bits f := Bits.encodeRat f (maxFinite f / 2)
  if a.sign ≠ b.sign ∨
      (RNEPortaFloat.cmpPred .le a.abs halfMax ∧ RNEPortaFloat.cmpPred .le b.abs halfMax) then
    RNEPortaFloat.add a b fun s => RNEPortaFloat.mul s half Q
  else
    RNEPortaFloat.mul a half fun ha =>
      RNEPortaFloat.mul b half fun hb =>
        RNEPortaFloat.add ha hb Q

section MidpointProofs

variable {f : Format}

private theorem val_sign_bounds {a : Bits f} {sa : Bool} {qa : Rat} (ha : a.val = .fin sa qa) :
    (a.sign = true → qa ≤ 0) ∧ (a.sign = false → 0 ≤ qa) := by
  have hq := toRat?_eq_val (val_fin_toRat? ha); have := magVal_nonneg f (magNat a)
  cases hsa : a.sign <;> simp only [hsa, Bool.false_eq_true, ↓reduceIte] at hq <;> grind

private theorem int_lt_of_mul_zpow {m n e : Int}
    (h : (m : Rat) * (2 : Rat) ^ e < (n : Rat) * (2 : Rat) ^ e) : m < n :=
  Classical.byContradiction fun hge => by
    have := rat_mul_le_right_nonneg (Rat.intCast_le_intCast.mpr (by omega : n ≤ m))
      (Rat.le_of_lt (rat_zpow_pos' e))
    grind

private theorem int_eq_of_mul_zpow {m n e : Int}
    (h : (m : Rat) * (2 : Rat) ^ e = (n : Rat) * (2 : Rat) ^ e) : m = n := by
  have h1 : ¬m < n := fun hlt => by
    have := Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr hlt) (rat_zpow_pos' e); grind
  have h2 : ¬n < m := fun hlt => by
    have := Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr hlt) (rat_zpow_pos' e); grind
  omega

private theorem bits_neg_mant (a : Bits f) : a.neg.mant = a.mant := by
  unfold Bits.mant UnpackedFloat.unpackMantissa Bits.neg Bits.signMask
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hnum : i + 1 ≠ f.numBits := by have := f.he; unfold Format.numBits; omega
  simp [hi, BitVec.getLsbD_xor, BitVec.getLsbD_intMin, hnum]

private theorem rounds_neg {q : Rat} {zs : Option Bool} {r : Bits f} {s : Bool} {v : Rat}
    (hr : RNEPortaFloat.Rounds f q zs r) (hv : r.val = .fin s v) :
    RNEPortaFloat.Rounds f (-q) (some (!s)) r.neg := by
  unfold RNEPortaFloat.Rounds at hr ⊢
  simp only [hv, val_neg_fin hv] at hr ⊢
  refine ⟨?_, ?_, ?_⟩
  · unfold RNEPortaFloat.signRNE
    by_cases h1 : q < 0
    · have hs : s = true := by rw [hr.1]; unfold RNEPortaFloat.signRNE; simp [h1]
      simp [hs, show ¬(-q < 0) by grind, show 0 < -q by grind]
    · by_cases h2 : 0 < q
      · have hs : s = false := by rw [hr.1]; unfold RNEPortaFloat.signRNE; simp [h1, h2]
        simp [hs, show -q < 0 by grind]
      · simp [show -q = 0 by grind]
  · unfold RNEPortaFloat.Overflows at *; rw [Rat.abs_neg]; exact hr.2.1
  · intro y hy
    have h := hr.2.2 (-y) (rep_neg hy)
    have h1 : (-v - -q).abs = (v - q).abs := by rw [show -v - -q = -(v - q) by grind, Rat.abs_neg]
    have h2 : (y - -q).abs = (-y - q).abs := by rw [show y - -q = -(-y - q) by grind, Rat.abs_neg]
    refine ⟨by rw [h1, h2]; exact h.1, fun heq hne => ?_⟩
    rw [bits_neg_mant]; exact h.2 (by rw [← h1, ← h2]; exact heq) (by grind)

private theorem bits_eq_of_val_fin_ne_zero {a b : Bits f} {sa sb : Bool} {q : Rat}
    (ha : a.val = .fin sa q) (hb : b.val = .fin sb q) (hq : q ≠ 0) : a = b := by
  have hr := (ulpRank_eq_iff (val_fin_toRat? ha) (val_fin_toRat? hb)).mpr rfl
  have ha0 : magNat a ≠ 0 := fun h0 => hq <| by
    have := toRat?_eq_val (val_fin_toRat? ha)
    rw [h0, magVal_zero] at this; cases a.sign <;> grind
  unfold ulpRank at hr
  cases hsa : a.sign <;> cases hsb : b.sign <;> simp [hsa, hsb] at hr
  · exact bits_ext_sign_magNat (by rw [hsa, hsb]) (by omega)
  · omega
  · omega
  · exact bits_ext_sign_magNat (by rw [hsa, hsb]) (by omega)

private theorem fin_nat_minSub_eq {a : Bits f} {sa : Bool} {q : Rat} {n : Nat}
    (ha : a.val = .fin sa q)
    (hq : q = if sa then -((n : Rat) * (2 : Rat) ^ f.minExponent)
              else (n : Rat) * (2 : Rat) ^ f.minExponent) :
    (a.exp.toNat = 0 → a.mant.toNat = n) ∧
    (a.exp.toNat = 1 → 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat = n) ∧
    (2 ≤ a.exp.toNat →
      (2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat) * 2 ^ (a.exp.toNat - 1) = n) := by
  obtain ⟨_, _, _, hq_eq⟩ := fin_components ha; have hme := format_minExponent_eq f
  have hmul : ∀ m : Nat, (if sa then -((m : Rat) * (2 : Rat) ^ f.minExponent)
      else (m : Rat) * (2 : Rat) ^ f.minExponent) = q → m = n := fun m hm => by
    rw [hq] at hm
    have heq : ((m : Int) : Rat) * (2 : Rat) ^ f.minExponent =
        ((n : Int) : Rat) * (2 : Rat) ^ f.minExponent := by
      cases sa <;> simp only [Bool.false_eq_true, ↓reduceIte, Rat.intCast_natCast] at hm ⊢ <;> grind
    have := int_eq_of_mul_zpow heq; omega
  refine ⟨fun he0 => by simp only [he0, ↓reduceIte] at hq_eq; exact hmul _ hq_eq.symm,
    fun he1 => by
      simp only [he1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte,
        show ((1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit =
          f.minExponent by omega] at hq_eq
      exact hmul _ hq_eq.symm,
    fun he2 => by
      simp only [show a.exp.toNat ≠ 0 by omega, ↓reduceIte] at hq_eq
      rw [show (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) =
        ((2 ^ (a.exp.toNat - 1) : Nat) : Rat) * (2 : Rat) ^ f.minExponent by
        rw [rat_two_pow_mul_zpow, hme]; congr 1; omega, ← Rat.mul_assoc, ← Rat.natCast_mul] at hq_eq
      exact hmul _ hq_eq.symm⟩

private theorem odd_minSub_props {a : Bits f} {sa : Bool} {q : Rat} {k : Nat}
    (ha : a.val = .fin sa q)
    (hq : q = if sa then -(((2 * k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent)
              else ((2 * k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent) :
    a.exp.toNat ≤ 1 ∧ a.mant.toNat % 2 = 1 := by
  have ⟨h0, h1, h2⟩ := fin_nat_minSub_eq ha hq
  have hle1 : a.exp.toNat ≤ 1 := Classical.byContradiction fun hge => by
    have hodd := h2 (by omega)
    rcases Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1)
      (Nat.pow_dvd_pow 2 (by omega : 1 ≤ a.exp.toNat - 1)) with ⟨j, hj⟩
    rw [hj, ← Nat.mul_assoc, Nat.mul_right_comm] at hodd; omega
  refine ⟨hle1, ?_⟩
  by_cases he0 : a.exp.toNat = 0
  · have := h0 he0; omega
  · have := h1 (by omega)
    rcases Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 f.hm) with ⟨j, hj⟩; omega

private theorem mant_even_of_two_mul_minSub {c : Bits f} {sc : Bool} {q : Rat} {n : Nat}
    (hc : c.val = .fin sc q) (hn : n ≤ 2 ^ f.mantissaBitsWithoutImplicit)
    (hq : q = if sc then -(((2 * n : Nat) : Rat) * (2 : Rat) ^ f.minExponent)
              else ((2 * n : Nat) : Rat) * (2 : Rat) ^ f.minExponent) :
    c.mant.toNat % 2 = 0 := by
  have ⟨h0, h1, h2⟩ := fin_nat_minSub_eq hc hq
  by_cases he0 : c.exp.toNat = 0
  · have := h0 he0; omega
  · by_cases he1 : c.exp.toNat = 1
    · have := h1 he1
      rcases Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 f.hm) with ⟨j, hj⟩; omega
    · have heven := h2 (by omega)
      have hle := Nat.mul_le_mul_left (2 ^ f.mantissaBitsWithoutImplicit + c.mant.toNat)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ c.exp.toNat - 1))
      omega

private theorem rounds_gt_of_mid {a r : Bits f} {sa sr : Bool} {qa qc q qr : Rat} {zs : Option Bool}
    (ha : a.val = .fin sa qa) (hc : Representable f qc) (hr : RNEPortaFloat.Rounds f q zs r)
    (hvr : r.val = .fin sr qr) (hge : qa ≤ qr) (hac : qa < qc)
    (hmid : qa + qc < 2 * q ∨ (qa + qc = 2 * q ∧ qa ≠ 0 ∧ a.mant.toNat % 2 = 1)) : qa < qr :=
  Classical.byContradiction fun hle => by
    have hreq : qr = qa := by grind
    unfold RNEPortaFloat.Rounds at hr; simp only [hvr] at hr
    have hopt := hr.2.2 qc hc
    rcases hmid with hlt | ⟨heq, hne0, hodd⟩
    · have h1 := hopt.1; unfold Rat.abs at h1; split at h1 <;> split at h1 <;> grind
    · have heven := hopt.2 (by unfold Rat.abs; split <;> split <;> grind) (by grind)
      have hbit := bits_eq_of_val_fin_ne_zero (hreq ▸ hvr) ha hne0
      rw [hbit] at heven; omega

private theorem rounds_lt_of_mid {b r : Bits f} {sb sr : Bool} {qb qc q qr : Rat} {zs : Option Bool}
    (hb : b.val = .fin sb qb) (hc : Representable f qc) (hr : RNEPortaFloat.Rounds f q zs r)
    (hvr : r.val = .fin sr qr) (hle : qr ≤ qb) (hcb : qc < qb)
    (hmid : 2 * q < qc + qb ∨ (2 * q = qc + qb ∧ qb ≠ 0 ∧ b.mant.toNat % 2 = 1)) : qr < qb := by
  have h := rounds_gt_of_mid (val_neg_fin hb) (rep_neg hc) (rounds_neg hr hvr) (val_neg_fin hvr)
    (by grind) (by grind) (by rw [bits_neg_mant]; rcases hmid with h1 | ⟨h1, h2, h3⟩ <;> grind)
  grind

private theorem midpoint_half_sum_pos {a b ha' hb' : Bits f} {sa sb sha : Bool}
    {qa qb qha : Rat} {za zb : Option Bool}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb) (hab : qa ≤ qb)
    (hsa' : a.sign = false) (hgtb : maxFinite f / 2 < qb.abs)
    (hha : RNEPortaFloat.Rounds f (qa * (1 / 2)) za ha')
    (hhb : RNEPortaFloat.Rounds f (qb * (1 / 2)) zb hb')
    (hvha : ha'.val = .fin sha qha) :
    ∃ shb, hb'.val = .fin shb (qb / 2) ∧ qa ≤ qha + qb / 2 ∧ qha + qb / 2 ≤ qb := by
  obtain ⟨shb, hvhb⟩ := rounds_exact (by rwa [show qb * (1 / 2) = qb / 2 by grind] at hhb)
    (rep_div_two_of_gt_half_maxFinite hb hgtb)
  have hle_ab : qha ≤ qb / 2 := rounds_mono_fin hha hhb hvha hvhb (by grind)
  refine ⟨shb, hvhb, ?_, by grind⟩
  rcases rep_div_two_or_odd_sub ha with hrep | ⟨k, _, hqa, hrepK, _⟩
  · obtain ⟨_, hv'⟩ := rounds_exact (by rwa [show qa * (1 / 2) = qa / 2 by grind] at hha) hrep
    rw [hvha] at hv'; cases hv'; grind
  · obtain rfl : sa = false := by rw [← sign_of_val_fin ha, hsa']
    simp only [Bool.false_eq_true, ↓reduceIte] at hqa hrepK
    have hu := rat_zpow_pos' f.minExponent
    have hqha_ge : (k : Rat) * (2 : Rat) ^ f.minExponent ≤ qha := by
      have h := rounds_ge_of_rep hha hrepK (by rw [hqa]; push_cast; grind); rw [hvha] at h; exact h
    obtain ⟨nb, hqb⟩ := fin_eq_int_mul_minSub hb
    have hqb_gt : qa < qb := by
      have hle1 := (odd_minSub_props ha (by simpa using hqa)).1
      have hq_abs := abs_le_half_maxFinite_of_exp_le_one ha hle1
      unfold Rat.abs at hgtb hq_abs; split at hgtb <;> split at hq_abs <;> grind
    have hlt := int_lt_of_mul_zpow (m := (2 * k + 1 : Nat)) (n := nb)
      (by rw [Rat.intCast_natCast, ← hqa, ← hqb]; exact hqb_gt)
    have hle_qb : (((2 * k + 2 : Nat) : Int) : Rat) * (2 : Rat) ^ f.minExponent ≤ qb := by
      rw [hqb]
      exact rat_mul_le_right_nonneg (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt hu)
    rw [Rat.intCast_natCast] at hle_qb; push_cast at hle_qb hqa; grind

/-- Boldo–Melquiond overflow-safe `midpoint`: for finite `a ≤ b`, `midpointProg a b` never
    overflows and returns a finite `m` with `qa ≤ qm ≤ qb`. -/
theorem midpoint_bounded_no_overflow {a b : Bits f} {sa sb : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb) (hab : qa ≤ qb) :
    midpointProg a b fun m => ∃ sm qm, m.val = .fin sm qm ∧ qa ≤ qm ∧ qm ≤ qb := by
  obtain ⟨_, hhalf⟩ := encodeRat_val_fin (rep_half f)
  obtain ⟨_, hhmax⟩ := encodeRat_val_fin (rep_half_maxFinite f)
  have hrepA := rep_of_val_fin ha; have hrepB := rep_of_val_fin hb
  have hrep0 := rep_zero f; have hsa := val_sign_bounds ha; have hsb := val_sign_bounds hb
  unfold midpointProg; dsimp only; split
  · rename_i hcond
    refine rne_add_fin ha hb fun s hs => ?_
    rcases hcond with hdiff | ⟨hleA, hleB⟩
    · have : qa ≤ 0 ∧ 0 ≤ qb := by cases ha' : a.sign <;> cases hb' : b.sign <;> grind
      obtain ⟨_, qs, hvs, _, _⟩ := rounds_fin_bounds hs hrepA hrepB (by grind) (by grind)
      exact rne_mul_fin hvs hhalf fun m hm => rounds_fin_bounds hm hrepA hrepB (by grind) (by grind)
    · have h2a := rep_two_mul_of_abs_le hrepA ((cmpPred_le_iff (val_abs_fin ha) hhmax).mp hleA)
      have h2b := rep_two_mul_of_abs_le hrepB ((cmpPred_le_iff (val_abs_fin hb) hhmax).mp hleB)
      obtain ⟨_, qs, hvs, _, _⟩ := rounds_fin_bounds hs h2a h2b (by grind) (by grind)
      exact rne_mul_fin hvs hhalf fun m hm => rounds_fin_bounds hm hrepA hrepB (by grind) (by grind)
  · rename_i hnot
    have hsame : a.sign = b.sign := by grind
    have hgt : maxFinite f / 2 < qa.abs ∨ maxFinite f / 2 < qb.abs := by
      have := cmpPred_le_iff (val_abs_fin ha) hhmax
      have := cmpPred_le_iff (val_abs_fin hb) hhmax; grind
    refine rne_mul_fin ha hhalf fun ha' hha => rne_mul_fin hb hhalf fun hb' hhb => ?_
    cases hsa' : a.sign
    · have h0a := hsa.2 hsa'
      have hgtb : maxFinite f / 2 < qb.abs := by
        unfold Rat.abs at hgt ⊢; split at hgt <;> split at hgt <;> grind
      obtain ⟨_, _, hvha, _, _⟩ := rounds_fin_bounds hha hrep0 hrepA (by grind) (by grind)
      obtain ⟨_, hvhb, h1, h2⟩ := midpoint_half_sum_pos ha hb hab hsa' hgtb hha hhb hvha
      exact rne_add_fin hvha hvhb fun m hm => rounds_fin_bounds hm hrepA hrepB h1 h2
    · have hb0 := hsb.1 (hsame ▸ hsa')
      have hgta : maxFinite f / 2 < (-qa).abs := by
        rw [Rat.abs_neg]; unfold Rat.abs at hgt ⊢; split at hgt <;> split at hgt <;> grind
      obtain ⟨_, _, hvhb, _, _⟩ := rounds_fin_bounds hhb hrepB hrep0 (by grind) (by grind)
      have hneg_b : b.neg.sign = false := by rw [neg_sign, ← hsame, hsa']; rfl
      have hhb' := rounds_neg hhb hvhb; rw [show -(qb * (1 / 2)) = -qb * (1 / 2) by grind] at hhb'
      obtain ⟨_, _, hvha_n, _, _⟩ := rounds_fin_bounds hha hrepA hrep0 (by grind) (by grind)
      have hha' := rounds_neg hha hvha_n; rw [show -(qa * (1 / 2)) = -qa * (1 / 2) by grind] at hha'
      obtain ⟨sha_neg, hvha_neg, h1, h2⟩ := midpoint_half_sum_pos (val_neg_fin hb) (val_neg_fin ha)
        (by grind) hneg_b hgta hhb' hha' (val_neg_fin hvhb)
      have hvha : ha'.val = .fin (!sha_neg) (qa / 2) := by
        have h := val_neg_fin hvha_neg
        have heq : ha'.neg.neg = ha' := by
          rcases ha' with ⟨raw⟩; unfold Bits.neg Bits.signMask; simp [BitVec.xor_assoc]
        rw [heq, show -(-qa / 2) = qa / 2 by grind] at h; exact h
      exact rne_add_fin hvha hvhb fun m hm => rounds_fin_bounds hm hrepA hrepB (by grind) (by grind)

private theorem bisect_opp_gt {a b s m : Bits f} {sa sb ss sm : Bool} {qa qb qs qm : Rat}
    {zs zm : Option Bool} (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (hqa0 : qa ≤ 0) (_hqb0 : 0 ≤ qb)
    (hgap : ∃ c : Bits f, ∃ qc, c.toRat? = some qc ∧ qa < qc ∧ qc < qb)
    (hs : RNEPortaFloat.Rounds f (qa + qb) zs s) (hvs : s.val = .fin ss qs) (hqs_ge : qa ≤ qs)
    (hm : RNEPortaFloat.Rounds f (qs * (1 / 2)) zm m) (hvm : m.val = .fin sm qm) (hge : qa ≤ qm) :
    qa < qm := by
  rcases hgap with ⟨c, qc, hc, hac, hcb⟩
  have hu := rat_zpow_pos' f.minExponent
  by_cases hqa_eq0 : qa = 0
  · obtain ⟨nb, hqb⟩ := fin_eq_int_mul_minSub hb
    obtain ⟨nc, hqc⟩ := fin_eq_int_mul_minSub (toRat?_val_fin hc).choose_spec
    have := int_lt_of_mul_zpow (m := 0) (n := nc) (e := f.minExponent)
      (by simpa [hqa_eq0, hqc] using hac)
    have := int_lt_of_mul_zpow (m := nc) (n := nb) (by rw [← hqc, ← hqb]; exact hcb)
    obtain ⟨_, hv'⟩ := rounds_exact (by rwa [hqa_eq0, Rat.zero_add] at hs) (rep_of_val_fin hb)
    rw [hvs] at hv'; have hqs_eq : qs = qb := (Val.fin.inj hv').2
    have hmin_rep : Representable f ((2 : Rat) ^ f.minExponent) := by
      simpa using rep_sub (f := f) false (m := 1) (Nat.one_lt_two_pow (by have := f.hm; omega))
    have hmin_le : (2 : Rat) ^ f.minExponent ≤ qs * (1 / 2) := by
      have := rat_mul_le_right_nonneg (Rat.intCast_le_intCast.mpr (by omega : (2 : Int) ≤ nb))
        (Rat.le_of_lt hu)
      rw [hqs_eq, hqb]; grind
    have := rounds_ge_of_rep hm hmin_rep hmin_le; rw [hvm] at this; grind
  · by_cases hqs0 : 0 ≤ qs
    · have := rounds_ge_of_rep hm (rep_zero f) (by grind); rw [hvm] at this; grind
    · rcases rep_div_two_or_odd_sub ha with hrep | ⟨k, _, hqa, hrepK, _⟩
      · have := rounds_ge_of_rep hm hrep (by grind); rw [hvm] at this; grind
      · obtain rfl : sa = true := by
          have := sign_of_val_fin ha; have := val_sign_bounds ha; cases ha' : a.sign <;> grind
        simp only [↓reduceIte] at hqa hrepK
        refine rounds_gt_of_mid ha hrepK hm hvm hge (by rw [hqa]; push_cast; grind) ?_
        by_cases hk0 : k = 0
        · by_cases hqeq : qs = qa
          · exact Or.inr ⟨by rw [hqeq, hqa, hk0]; push_cast; grind, hqa_eq0,
              (odd_minSub_props ha (by simpa using hqa)).2⟩
          · exact Or.inl (by rw [hqa, hk0] at hqs_ge hqeq ⊢; push_cast at hqs_ge hqeq ⊢; grind)
        · have hk1 : (2 : Rat) ^ f.minExponent ≤ (k : Rat) * (2 : Rat) ^ f.minExponent := by
            simpa using rat_mul_le_right_nonneg
              (Rat.natCast_le_natCast.mpr (by omega : 1 ≤ k)) (Rat.le_of_lt hu)
          exact Or.inl (by rw [hqa] at hqs_ge ⊢; push_cast at hqs_ge ⊢; grind)

private theorem bisect_small_gt {a b s : Bits f} {sa sb ss : Bool} {qa qb qs : Rat}
    {zs : Option Bool} {k : Nat} (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (hleA : qa.abs ≤ maxFinite f / 2) (hleB : qb.abs ≤ maxFinite f / 2)
    (hgap : ∃ c : Bits f, ∃ qc, c.toRat? = some qc ∧ qa < qc ∧ qc < qb)
    (hs : RNEPortaFloat.Rounds f (qa + qb) zs s) (hvs : s.val = .fin ss qs) (hqs_gt : 2 * qa < qs)
    (hqs : qs = if ss then -(((2 * k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent)
                else ((2 * k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent)
    (hrepHi : Representable f (if ss then -((k : Rat) * (2 : Rat) ^ f.minExponent)
                               else ((k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent)) :
    qa < (if ss then -(((k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent)
          else (k : Rat) * (2 : Rat) ^ f.minExponent) := by
  rcases hgap with ⟨c, qc, hc, hac, hcb⟩
  obtain ⟨na, hqa⟩ := fin_eq_int_mul_minSub ha
  obtain ⟨nc, hqc⟩ := fin_eq_int_mul_minSub (toRat?_val_fin hc).choose_spec
  obtain ⟨nb, hqb⟩ := fin_eq_int_mul_minSub hb
  have := int_lt_of_mul_zpow (m := na) (n := nc) (by rw [← hqa, ← hqc]; exact hac)
  have := int_lt_of_mul_zpow (m := nc) (n := nb) (by rw [← hqc, ← hqb]; exact hcb)
  let u := (2 : Rat) ^ f.minExponent; have hu := rat_zpow_pos' f.minExponent
  let nlo : Int := if ss then -((k + 1 : Nat) : Int) else (k : Int)
  have hlo_eq : (if ss then -(((k + 1 : Nat) : Rat) * u) else (k : Rat) * u) = (nlo : Rat) * u := by
    cases ss <;> simp [nlo, Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul]
  have hhi_eq : (if ss then -((k : Rat) * u) else ((k + 1 : Nat) : Rat) * u) =
      ((nlo + 1 : Int) : Rat) * u := by
    cases ss <;> simp [nlo, Rat.intCast_neg, Rat.intCast_natCast] <;> push_cast <;> grind
  have hns_gt : 2 * na < 2 * nlo + 1 := int_lt_of_mul_zpow (e := f.minExponent) (by
    have h1 : ((2 * nlo + 1 : Int) : Rat) * u = qs := by
      cases ss <;> simp only [nlo, Bool.false_eq_true, ↓reduceIte] <;> rw [hqs] <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> grind
    rw [h1, show ((2 * na : Int) : Rat) * u = 2 * qa by rw [hqa]; push_cast; grind]; exact hqs_gt)
  by_cases heq : na = nlo
  · exfalso
    have hhi_abs : ((if ss then -((k : Rat) * u) else ((k + 1 : Nat) : Rat) * u)).abs ≤
        maxFinite f / 2 := by
      have h1 : qa ≤ ((nlo + 1 : Int) : Rat) * u := by
        rw [hqa]
        exact rat_mul_le_right_nonneg (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt hu)
      have h2 : ((nlo + 1 : Int) : Rat) * u ≤ qb := by
        rw [hqb]
        exact rat_mul_le_right_nonneg (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt hu)
      rw [hhi_eq]; unfold Rat.abs at hleA hleB ⊢
      split at hleA <;> split at hleB <;> split <;> grind
    have hge2 := rounds_ge_of_rep hs (rep_two_mul_of_abs_le hrepHi hhi_abs) (by
      rw [hhi_eq, hqa, hqb]
      have := rat_mul_le_right_nonneg
        (Rat.intCast_le_intCast.mpr (by omega : 2 * (nlo + 1) ≤ na + nb)) (Rat.le_of_lt hu)
      push_cast at this ⊢; grind)
    rw [hvs] at hge2
    have : qs < 2 * ((nlo + 1 : Int) : Rat) * u := by
      cases ss <;> simp only [nlo, Bool.false_eq_true, ↓reduceIte] <;> rw [hqs] <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> grind
    rw [hhi_eq] at hge2; grind
  · rw [hqa, hlo_eq]; exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega)) hu

private theorem bisect_large_pos {a b ha' m : Bits f} {sa sb sha sm : Bool}
    {qa qb qha qm : Rat} {za zm : Option Bool}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (hgap : 2 ≤ ulpRank b - ulpRank a) (hsa' : a.sign = false) (hsb' : b.sign = false)
    (hgtb : maxFinite f / 2 < qb.abs)
    (hha : RNEPortaFloat.Rounds f (qa * (1 / 2)) za ha') (hvha : ha'.val = .fin sha qha)
    (hm : RNEPortaFloat.Rounds f (qha + qb / 2) zm m) (hvm : m.val = .fin sm qm)
    (hge : qa ≤ qm) (hle : qm ≤ qb) : qa < qm ∧ qm < qb := by
  obtain ⟨c, qc, hc, hac, hcb⟩ :=
    exists_between_of_ulpRank_gap (val_fin_toRat? ha) (val_fin_toRat? hb) hgap
  rcases rep_div_two_or_odd_sub ha with hrep | ⟨k, hk, hqa, hrepK, hrepK1⟩
  · obtain ⟨_, hv'⟩ := rounds_exact (by rwa [show qa * (1 / 2) = qa / 2 by grind] at hha) hrep
    rw [hvha] at hv'; obtain rfl : qha = qa / 2 := (Val.fin.inj hv').2
    exact ⟨rounds_gt_of_mid ha ⟨c, hc⟩ hm hvm hge hac (Or.inl (by grind)),
      rounds_lt_of_mid hb ⟨c, hc⟩ hm hvm hle hcb (Or.inl (by grind))⟩
  · obtain rfl : sa = false := by rw [← sign_of_val_fin ha, hsa']
    simp only [Bool.false_eq_true, ↓reduceIte] at hqa hrepK hrepK1
    let u := (2 : Rat) ^ f.minExponent; have hu : 0 < u := rat_zpow_pos' f.minExponent
    have hqha_ge : (k : Rat) * u ≤ qha := by
      have h := rounds_ge_of_rep hha hrepK (by rw [hqa]; push_cast; grind); rw [hvha] at h; exact h
    have hqha_le : qha ≤ ((k + 1 : Nat) : Rat) * u := by
      have h := rounds_le_of_rep hha hrepK1 (by rw [hqa]; push_cast; grind); rw [hvha] at h; exact h
    have hltB := (bits_toRat?_isSome_iff_magNat_lt b).mp ⟨qb, val_fin_toRat? hb⟩
    have hr_abs : (ulpRank b - 1).natAbs < infMag f := by
      unfold ulpRank at hgap ⊢; simp [hsa', hsb'] at hgap ⊢; omega
    obtain ⟨cm, qcm, hcm, hrcm⟩ := exists_bits_of_ulpRank f (ulpRank b - 1) hr_abs
    have hlt_acm := (ulpRank_lt_iff (val_fin_toRat? ha) hcm).mp (by omega)
    have hlt_cmb := (ulpRank_lt_iff hcm (val_fin_toRat? hb)).mp (by omega)
    obtain ⟨ncm, hqcm⟩ := fin_eq_int_mul_minSub (toRat?_val_fin hcm).choose_spec
    obtain ⟨nb, hqb⟩ := fin_eq_int_mul_minSub hb
    have := int_lt_of_mul_zpow (m := (2 * k + 1 : Nat)) (n := ncm)
      (by rw [Rat.intCast_natCast, ← hqa, ← hqcm]; exact hlt_acm)
    have := int_lt_of_mul_zpow (m := ncm) (n := nb) (by rw [← hqcm, ← hqb]; exact hlt_cmb)
    have hle_cm : (((2 * k + 2 : Nat) : Int) : Rat) * u ≤ qcm := by
      rw [hqcm]
      exact rat_mul_le_right_nonneg (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt hu)
    have hle_qb : (((2 * k + 3 : Nat) : Int) : Rat) * u ≤ qb := by
      rw [hqb]
      exact rat_mul_le_right_nonneg (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt hu)
    rw [Rat.intCast_natCast] at hle_cm hle_qb; push_cast at hle_cm hle_qb
    have hrep2 : Representable f (((2 * k + 2 : Nat) : Rat) * u) := by
      by_cases hlt1 : 2 * k + 2 < 2 ^ f.mantissaBitsWithoutImplicit
      · simpa using rep_sub (f := f) false hlt1
      · by_cases hlt2 : 2 * k + 2 < 2 * 2 ^ f.mantissaBitsWithoutImplicit
        · refine rep_of_eq (rep_norm false (e := 1)
            (m := 2 * k + 2 - 2 ^ f.mantissaBitsWithoutImplicit)
            (by omega) (by have := four_le_pow_exp f; omega) (by omega)) ?_
          simp only [Bool.false_eq_true, ↓reduceIte, u,
            show 2 ^ f.mantissaBitsWithoutImplicit +
              (2 * k + 2 - 2 ^ f.mantissaBitsWithoutImplicit) = 2 * k + 2 by omega]
          rw [show ((1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit =
            f.minExponent by rw [format_minExponent_eq]; omega]
        · have he2 : 2 < 2 ^ f.exponentBits - 1 := by
            obtain ⟨_, he_lt, _, _⟩ := fin_components hb
            have : 2 ≤ b.exp.toNat := Classical.byContradiction fun hlt => by
              have := abs_le_half_maxFinite_of_exp_le_one hb (by omega); grind
            omega
          refine rep_of_eq (rep_norm false (e := 2) (m := 0) (by omega) he2 (Nat.two_pow_pos _)) ?_
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, u]
          rw [show (2 : Rat) ^
              (((2 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) =
            2 * (2 : Rat) ^ f.minExponent by
            rw [rat_two_mul_zpow, format_minExponent_eq]; congr 1; omega,
            show 2 * k + 2 = 2 * 2 ^ f.mantissaBitsWithoutImplicit by omega, Rat.natCast_mul]
          grind
    refine ⟨?_, ?_⟩
    · refine rounds_gt_of_mid ha hrep2 hm hvm hge
        (by rw [hqa]; dsimp only [u] at hu ⊢; push_cast; grind) ?_
      by_cases hstrict : qa + ((2 * k + 2 : Nat) : Rat) * u < 2 * (qha + qb / 2)
      · exact Or.inl hstrict
      · exact Or.inr ⟨by rw [hqa]; dsimp only [u] at *; push_cast at *; grind,
          by
            have hpos : (2 : Rat) ^ f.minExponent ≤ qa := by
              rw [hqa]
              simpa using rat_mul_le_right_nonneg
                (Rat.natCast_le_natCast.mpr (by omega : 1 ≤ 2 * k + 1)) (Rat.le_of_lt hu)
            dsimp only [u] at hu; grind,
          (odd_minSub_props ha (by simpa using hqa)).2⟩
    · refine rounds_lt_of_mid hb ⟨cm, hcm⟩ hm hvm hle hlt_cmb ?_
      by_cases hstrict : 2 * (qha + qb / 2) < qcm + qb
      · exact Or.inl hstrict
      · obtain ⟨scm, hvcm⟩ := toRat?_val_fin hcm
        obtain rfl : scm = false := by
          have := sign_of_val_fin hvcm; have := val_sign_bounds hvcm
          have := (val_sign_bounds ha).2 hsa'; cases hcs : cm.sign <;> grind
        have heven := mant_even_of_two_mul_minSub hvcm (n := k + 1) (by omega)
          (by
            simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [u] at hqha_le hle_cm
            have hmul : 2 * (((k + 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent) =
                ((2 * (k + 1) : Nat) : Rat) * (2 : Rat) ^ f.minExponent := by
              rw [← Rat.mul_assoc, Rat.natCast_mul]; rfl
            have h2k : ((2 * (k + 1) : Nat) : Rat) = 2 * (k : Rat) + 2 := by push_cast; grind
            rw [h2k] at hmul ⊢; grind)
        have hpar := adjacent_mant_parity_ne hcm (val_fin_toRat? hb) (by omega)
        exact Or.inr ⟨by grind,
          by have := maxFinite_pos f; unfold Rat.abs at hgtb; split at hgtb <;> grind, by omega⟩

/-- ULP-shrinking bisection progress: for finite `a < b` with at least one float strictly between
    them (`ulpRank b - ulpRank a ≥ 2`), `midpointProg a b` returns a finite `m` with `qa < qm < qb`
    and `ulpRank a < ulpRank m < ulpRank b`. -/
theorem bisection_strict_progress {a b : Bits f} {sa sb : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (hab : qa < qb) (hgap : 2 ≤ ulpRank b - ulpRank a) :
    midpointProg a b fun m =>
      ∃ sm qm, m.val = .fin sm qm ∧ qa < qm ∧ qm < qb ∧
        ulpRank a < ulpRank m ∧ ulpRank m < ulpRank b := by
  obtain ⟨_, hhalf⟩ := encodeRat_val_fin (rep_half f)
  obtain ⟨_, hhmax⟩ := encodeRat_val_fin (rep_half_maxFinite f)
  obtain ⟨c, qc, hc, hac, hcb⟩ :=
    exists_between_of_ulpRank_gap (val_fin_toRat? ha) (val_fin_toRat? hb) hgap
  have hrepA := rep_of_val_fin ha; have hrepB := rep_of_val_fin hb
  have hrepC : Representable f qc := ⟨c, hc⟩; have hrep0 := rep_zero f
  have hsa := val_sign_bounds ha; have hsb := val_sign_bounds hb
  have finish : ∀ {m : Bits f} {sm : Bool} {qm : Rat},
      m.val = .fin sm qm → qa < qm → qm < qb →
      ∃ sm qm, m.val = .fin sm qm ∧ qa < qm ∧ qm < qb ∧
        ulpRank a < ulpRank m ∧ ulpRank m < ulpRank b := fun hvm h1 h2 =>
    ⟨_, _, hvm, h1, h2,
      (ulpRank_lt_iff (val_fin_toRat? ha) (val_fin_toRat? hvm)).mpr h1,
      (ulpRank_lt_iff (val_fin_toRat? hvm) (val_fin_toRat? hb)).mpr h2⟩
  unfold midpointProg; dsimp only; split
  · rename_i hcond
    refine rne_add_fin ha hb fun s hs => ?_
    rcases hcond with hdiff | ⟨hleA, hleB⟩
    · have hqa0 : qa ≤ 0 ∧ 0 ≤ qb := by cases ha' : a.sign <;> cases hb' : b.sign <;> grind
      obtain ⟨_, qs, hvs, _, _⟩ := rounds_fin_bounds hs hrepA hrepB (by grind) (by grind)
      refine rne_mul_fin hvs hhalf fun m hm => ?_
      obtain ⟨_, qm, hvm, hge, hle⟩ := rounds_fin_bounds hm hrepA hrepB (by grind) (by grind)
      have h1 := bisect_opp_gt ha hb hqa0.1 hqa0.2 ⟨c, qc, hc, hac, hcb⟩ hs hvs
        (by grind) hm hvm hge
      have hs_n := rounds_neg hs hvs; rw [show -(qa + qb) = -qb + -qa by grind] at hs_n
      have hm_n := rounds_neg hm hvm; rw [show -(qs * (1 / 2)) = -qs * (1 / 2) by grind] at hm_n
      have h2 := bisect_opp_gt (val_neg_fin hb) (val_neg_fin ha) (by grind) (by grind)
        ⟨c.neg, -qc, val_fin_toRat? (val_neg_fin (toRat?_val_fin hc).choose_spec),
          by grind, by grind⟩
        hs_n (val_neg_fin hvs) (by grind) hm_n (val_neg_fin hvm) (by grind)
      exact finish hvm h1 (by grind)
    · have hleA' := (cmpPred_le_iff (val_abs_fin ha) hhmax).mp hleA
      have hleB' := (cmpPred_le_iff (val_abs_fin hb) hhmax).mp hleB
      have h2a := rep_two_mul_of_abs_le hrepA hleA'
      have h2b := rep_two_mul_of_abs_le hrepB hleB'
      have h2c := rep_two_mul_of_abs_le hrepC
        (by unfold Rat.abs at hleA' hleB' ⊢; split at hleA' <;> split at hleB' <;> split <;> grind)
      obtain ⟨ss, qs, hvs, hqs_ge, hqs_le⟩ := rounds_fin_bounds hs h2a h2b (by grind) (by grind)
      have hqs_gt : 2 * qa < qs := Classical.byContradiction fun h => by
        have heq : qs = 2 * qa := by grind
        unfold RNEPortaFloat.Rounds at hs; simp only [hvs] at hs
        have h1 := (hs.2.2 (2 * qc) h2c).1
        unfold Rat.abs at h1; split at h1 <;> split at h1 <;> grind
      have hqs_lt : qs < 2 * qb := Classical.byContradiction fun h => by
        have heq : qs = 2 * qb := by grind
        unfold RNEPortaFloat.Rounds at hs; simp only [hvs] at hs
        have h1 := (hs.2.2 (2 * qc) h2c).1
        unfold Rat.abs at h1; split at h1 <;> split at h1 <;> grind
      refine rne_mul_fin hvs hhalf fun m hm => ?_
      rcases rep_div_two_or_odd_sub hvs with hrep | ⟨k, _, hqs, hrepK, hrepK1⟩
      · obtain ⟨_, hvm⟩ := rounds_exact (by rwa [show qs * (1 / 2) = qs / 2 by grind] at hm) hrep
        exact finish hvm (by grind) (by grind)
      · let u := (2 : Rat) ^ f.minExponent; have hu := rat_zpow_pos' f.minExponent
        let lo := if ss then -(((k + 1 : Nat) : Rat) * u) else (k : Rat) * u
        let hi := if ss then -((k : Rat) * u) else ((k + 1 : Nat) : Rat) * u
        have hrepLo : Representable f lo := by cases ss; exact hrepK; exact hrepK1
        have hrepHi : Representable f hi := by cases ss; exact hrepK1; exact hrepK
        obtain ⟨_, qm, hvm, hmlo, hmhi⟩ := rounds_fin_bounds hm hrepLo hrepHi
          (by cases ss <;> simp only [lo, Bool.false_eq_true, ↓reduceIte] <;> rw [hqs] <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> grind)
          (by cases ss <;> simp only [hi, Bool.false_eq_true, ↓reduceIte] <;> rw [hqs] <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> grind)
        have h1 := bisect_small_gt ha hb hleA' hleB' ⟨c, qc, hc, hac, hcb⟩ hs hvs hqs_gt hqs hrepHi
        have hs_n := rounds_neg hs hvs; rw [show -(qa + qb) = -qb + -qa by grind] at hs_n
        have h2 := bisect_small_gt (val_neg_fin hb) (val_neg_fin ha)
          (by rwa [Rat.abs_neg]) (by rwa [Rat.abs_neg])
          ⟨c.neg, -qc, val_fin_toRat? (val_neg_fin (toRat?_val_fin hc).choose_spec),
            by grind, by grind⟩
          hs_n (val_neg_fin hvs) (by grind)
          (by cases ss <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                at hqs ⊢ <;> rw [hqs] <;> grind)
          (by cases ss <;> simpa [lo, u] using rep_neg hrepLo)
        have h2' : hi < qb := by
          cases ss <;>
            simp only [hi, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              at h2 ⊢ <;>
            grind
        exact finish hvm (by grind) (by grind)
  · rename_i hnot
    have hsame : a.sign = b.sign := by grind
    have hgt : maxFinite f / 2 < qa.abs ∨ maxFinite f / 2 < qb.abs := by
      have := cmpPred_le_iff (val_abs_fin ha) hhmax
      have := cmpPred_le_iff (val_abs_fin hb) hhmax; grind
    refine rne_mul_fin ha hhalf fun ha' hha => rne_mul_fin hb hhalf fun hb' hhb => ?_
    cases hsa' : a.sign
    · have h0a := hsa.2 hsa'
      have hgtb : maxFinite f / 2 < qb.abs := by
        unfold Rat.abs at hgt ⊢; split at hgt <;> split at hgt <;> grind
      obtain ⟨_, _, hvha, _, _⟩ := rounds_fin_bounds hha hrep0 hrepA (by grind) (by grind)
      obtain ⟨_, hvhb, h1, h2⟩ := midpoint_half_sum_pos ha hb (Rat.le_of_lt hab) hsa'
        hgtb hha hhb hvha
      refine rne_add_fin hvha hvhb fun m hm => ?_
      obtain ⟨_, _, hvm, hge, hle⟩ := rounds_fin_bounds hm hrepA hrepB h1 h2
      obtain ⟨hgt_a, hlt_b⟩ := bisect_large_pos ha hb hgap hsa' (hsame ▸ hsa') hgtb
        hha hvha hm hvm hge hle
      exact finish hvm hgt_a hlt_b
    · have hb0 := hsb.1 (hsame ▸ hsa')
      have hgta : maxFinite f / 2 < (-qa).abs := by
        rw [Rat.abs_neg]; unfold Rat.abs at hgt ⊢; split at hgt <;> split at hgt <;> grind
      obtain ⟨_, qhb, hvhb, _, _⟩ := rounds_fin_bounds hhb hrepB hrep0 (by grind) (by grind)
      have hneg_b : b.neg.sign = false := by rw [neg_sign, ← hsame, hsa']; rfl
      have hneg_a : a.neg.sign = false := by rw [neg_sign, hsa']; rfl
      have hhb' := rounds_neg hhb hvhb; rw [show -(qb * (1 / 2)) = -qb * (1 / 2) by grind] at hhb'
      obtain ⟨_, _, hvha_n, _, _⟩ := rounds_fin_bounds hha hrepA hrep0 (by grind) (by grind)
      have hha' := rounds_neg hha hvha_n; rw [show -(qa * (1 / 2)) = -qa * (1 / 2) by grind] at hha'
      obtain ⟨sha_neg, hvha_neg, h1, h2⟩ := midpoint_half_sum_pos (val_neg_fin hb) (val_neg_fin ha)
        (by grind) hneg_b hgta hhb' hha' (val_neg_fin hvhb)
      have hvha : ha'.val = .fin (!sha_neg) (qa / 2) := by
        have h := val_neg_fin hvha_neg
        have heq : ha'.neg.neg = ha' := by
          rcases ha' with ⟨raw⟩; unfold Bits.neg Bits.signMask; simp [BitVec.xor_assoc]
        rw [heq, show -(-qa / 2) = qa / 2 by grind] at h; exact h
      refine rne_add_fin hvha hvhb fun m hm => ?_
      obtain ⟨_, _, hvm, hge, hle⟩ := rounds_fin_bounds hm hrepA hrepB (by grind) (by grind)
      have hm_n := rounds_neg hm hvm; rw [show -(qa / 2 + qhb) = -qhb + -qa / 2 by grind] at hm_n
      have hgap_n : 2 ≤ ulpRank a.neg - ulpRank b.neg := by
        unfold ulpRank at hgap ⊢
        rw [hneg_a, hneg_b, bits_neg_magNat, bits_neg_magNat]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hsa', ← hsame, hsa'] at hgap; simp only [↓reduceIte] at hgap; omega
      obtain ⟨hgt1, hlt1⟩ := bisect_large_pos (val_neg_fin hb) (val_neg_fin ha) hgap_n
        hneg_b hneg_a hgta hhb' (val_neg_fin hvhb) hm_n (val_neg_fin hvm)
        (by grind) (by grind)
      exact finish hvm (by grind) (by grind)

end MidpointProofs

private theorem eval_add {a b c : F32} {Q : F32 → Prop}
    (h : (match a.val.add b.val with
      | .fin q zs => roundsModeEval .binary32 .rne q zs == c | _ => false) = true)
    (hQ : Q c) : RNEPortaFloat.add a b Q := by
  unfold RNEPortaFloat.add RNEPortaFloat.realize
  cases hv : a.val.add b.val with
  | fin q zs =>
    rw [hv] at h; intro r hr
    rwa [(RNEPortaFloatLattice.rounds_iff_eval ..).mp hr |>.trans (beq_iff_eq.mp h)]
  | _ => simp [hv] at h

private theorem eval_sub {a b c : F32} {Q : F32 → Prop}
    (h : (match a.val.add b.neg.val with
      | .fin q zs => roundsModeEval .binary32 .rne q zs == c | _ => false) = true)
    (hQ : Q c) : RNEPortaFloat.sub a b Q := eval_add h hQ

private theorem eval_mul {a b c : F32} {Q : F32 → Prop}
    (h : (match a.val.mul b.val with
      | .fin s q => roundsModeEval .binary32 .rne q (some s) == c | _ => false) = true)
    (hQ : Q c) : RNEPortaFloat.mul a b Q := by
  unfold RNEPortaFloat.mul RNEPortaFloat.realize
  cases hv : a.val.mul b.val with
  | fin s q =>
    rw [hv] at h; intro r hr
    rwa [(RNEPortaFloatLattice.rounds_iff_eval ..).mp hr |>.trans (beq_iff_eq.mp h)]
  | _ => simp [hv] at h

/-- Concrete `F32` witness: naive `(a + b) / 2` overflows to `+∞` at `a = b = maxFinite F32`. -/
theorem naive_avg_overflows_f32 :
    let a := Bits.maxFinite Format.binary32 false
    let two := Bits.encodeRat Format.binary32 2
    RNEPortaFloat.add a a fun s =>
      RNEPortaFloat.div s two fun m => m = Bits.inf Format.binary32 false := by
  refine eval_add (c := Bits.inf .binary32 false) (by decide +kernel) ?_
  unfold RNEPortaFloat.div RNEPortaFloat.realize
  rw [show (Bits.inf .binary32 false).val.div (Bits.encodeRat .binary32 2).val = .inf false by
    decide +kernel]
  rfl

/-! ## Section 3: C++20 `std::lerp` (Herring P0811R3) -/

/-- C++20 `std::lerp` (Herring P0811R3) for `t ∈ [0, 1]` under `RNEPortaFloat`. -/
def lerpProg {f : Format} (a b t : Bits f) (Q : Bits f → Prop) : Prop :=
  let zero := Bits.zero f false
  let one := Bits.encodeRat f 1
  if (RNEPortaFloat.cmpPred .le a zero ∧ RNEPortaFloat.cmpPred .le zero b) ∨
     (RNEPortaFloat.cmpPred .le zero a ∧ RNEPortaFloat.cmpPred .le b zero) then
    RNEPortaFloat.sub one t fun om =>
      RNEPortaFloat.mul om a fun p =>
        RNEPortaFloat.mul t b fun q =>
          RNEPortaFloat.add p q Q
  else if RNEPortaFloat.cmpPred .eq t one then
    Q b
  else
    RNEPortaFloat.sub b a fun d =>
      RNEPortaFloat.mul t d fun p =>
        RNEPortaFloat.add a p fun x =>
          if RNEPortaFloat.cmpPred .le a b then
            RNEPortaFloat.min b x Q
          else
            RNEPortaFloat.max b x Q

private theorem zero_val_fin (f : Format) : ∃ s, (Bits.zero f false).val = .fin s 0 := by
  simpa [bits_encodeRat_zero] using encodeRat_val_fin (rep_zero f)

private theorem cmpPred_eq_false_of_ne {f : Format} {a b : Bits f} {sa sb : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb) (hne : qa ≠ qb) :
    RNEPortaFloat.cmpPred .eq a b = false := by
  cases h : RNEPortaFloat.cmpPred .eq a b
  · rfl
  · exact absurd ((cmpPred_eq_iff ha hb).mp h) hne

private theorem rne_add_exact {f : Format} {a b : Bits f} {sa sb : Bool} {qa qb v : Rat}
    {Q : Bits f → Prop} (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (heq : qa + qb = v) (hrep : Representable f v) (h : ∀ r sr, r.val = .fin sr v → Q r) :
    RNEPortaFloat.add a b Q :=
  rne_add_fin ha hb fun r hr => let ⟨sr, hv⟩ := rounds_exact (heq ▸ hr) hrep; h r sr hv

private theorem rne_sub_exact {f : Format} {a b : Bits f} {sa sb : Bool} {qa qb v : Rat}
    {Q : Bits f → Prop} (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (heq : qa + -qb = v) (hrep : Representable f v) (h : ∀ r sr, r.val = .fin sr v → Q r) :
    RNEPortaFloat.sub a b Q :=
  rne_sub_fin ha hb fun r hr => let ⟨sr, hv⟩ := rounds_exact (heq ▸ hr) hrep; h r sr hv

private theorem rne_mul_exact {f : Format} {a b : Bits f} {sa sb : Bool} {qa qb v : Rat}
    {Q : Bits f → Prop} (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (heq : qa * qb = v) (hrep : Representable f v) (h : ∀ r sr, r.val = .fin sr v → Q r) :
    RNEPortaFloat.mul a b Q :=
  rne_mul_fin ha hb fun r hr => let ⟨sr, hv⟩ := rounds_exact (heq ▸ hr) hrep; h r sr hv

private theorem min_of_ge {f : Format} {b x : Bits f} {sb : Bool} {qb qx lo : Rat}
    {zs : Option Bool} {Q : Bits f → Prop} (hb : b.val = .fin sb qb) (hlo : Representable f lo)
    (hx : RNEPortaFloat.Rounds f qx zs x) (hle : lo ≤ qx)
    (hB : (∀ sx v, x.val = .fin sx v → qb ≤ v) → Q b)
    (hX : ∀ sx v, x.val = .fin sx v → v ≤ qb → Q x) : RNEPortaFloat.min b x Q := by
  have hge := rounds_ge_of_rep hx hlo hle
  cases hv : x.val with
  | nan => rw [hv] at hge; exact False.elim hge
  | inf sx =>
    rw [hv] at hge; cases sx
    · exact min_of_fin_posInf hb hv (hB fun _ _ h => by rw [hv] at h; cases h)
    · exact False.elim hge
  | fin sx v =>
    exact min_of_fin_fin hb hv (fun h => hB fun _ _ h' => by rw [hv] at h'; cases h'; exact h)
      (fun h => hX sx v hv h)

private theorem opp_signs_of_cmp {f : Format} {a b z : Bits f} {sa sb sz : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb) (hz : z.val = .fin sz 0) :
    ((RNEPortaFloat.cmpPred .le a z = true ∧ RNEPortaFloat.cmpPred .le z b = true) ∨
     (RNEPortaFloat.cmpPred .le z a = true ∧ RNEPortaFloat.cmpPred .le b z = true)) ↔
    (qa ≤ 0 ∧ 0 ≤ qb) ∨ (0 ≤ qa ∧ qb ≤ 0) := by
  rw [cmpPred_le_iff ha hz, cmpPred_le_iff hz hb, cmpPred_le_iff hz ha, cmpPred_le_iff hb hz]

/-- C++20 `std::lerp` exactness at `t = 0`: `lerp(a, b, 0) = a` for all finite `a, b`. -/
theorem lerp_endpoint_zero {f : Format} {a b t : Bits f} {sa sb st : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb) (ht : t.val = .fin st 0) :
    lerpProg a b t fun r => ∃ sr, r.val = .fin sr qa := by
  obtain ⟨_, hz⟩ := zero_val_fin f; obtain ⟨_, h1⟩ := encodeRat_val_fin (rep_one f)
  have hrepA := rep_of_val_fin ha; have hrep0 := rep_zero f
  unfold lerpProg; dsimp only; split
  · exact rne_sub_exact h1 ht (by grind) (rep_one f) fun _ _ hvom =>
      rne_mul_exact hvom ha (by grind) hrepA fun _ _ hvp =>
        rne_mul_exact ht hb (by grind) hrep0 fun _ _ hvq =>
          rne_add_exact hvp hvq (by grind) hrepA fun _ _ hv => ⟨_, hv⟩
  · rename_i hnot
    simp only [cmpPred_eq_false_of_ne ht h1 (by grind), Bool.false_eq_true, ↓reduceIte]
    refine rne_sub_fin hb ha fun d hd => ?_
    have hsame : (0 < qa ∧ 0 < qb) ∨ (qa < 0 ∧ qb < 0) := by
      have := opp_signs_of_cmp ha hb hz; grind
    have haM := abs_le_maxFinite_of_rep hrepA
    have hbM := abs_le_maxFinite_of_rep (rep_of_val_fin hb)
    obtain ⟨_, _, hvd⟩ := rounds_fin_of_abs_le hd
      (by unfold Rat.abs at haM hbM ⊢; split at haM <;> split at hbM <;> split <;> grind)
    refine rne_mul_exact ht hvd (by grind) hrep0 fun _ _ hvp =>
      rne_add_exact ha hvp (by grind) hrepA fun _ _ hvx => ?_
    split
    · rename_i hle; have := (cmpPred_le_iff ha hb).mp hle
      exact min_of_fin_fin hb hvx (fun _ => ⟨sb, by rwa [show qb = qa by grind] at hb⟩)
        (fun _ => ⟨_, hvx⟩)
    · have := cmpPred_le_iff ha hb
      exact max_of_fin_fin hb hvx (fun _ => by grind) (fun _ => ⟨_, hvx⟩)

/-- C++20 `std::lerp` exactness at `t = 1`: `lerp(a, b, 1) = b` for all finite `a, b`. -/
theorem lerp_endpoint_one {f : Format} {a b t : Bits f} {sa sb st : Bool} {qa qb : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb) (ht : t.val = .fin st 1) :
    lerpProg a b t fun r => ∃ sr, r.val = .fin sr qb := by
  obtain ⟨_, h1⟩ := encodeRat_val_fin (rep_one f)
  have hrepB := rep_of_val_fin hb; have hrep0 := rep_zero f
  unfold lerpProg; dsimp only; split
  · exact rne_sub_exact h1 ht (by grind) hrep0 fun _ _ hvom =>
      rne_mul_exact hvom ha (by grind) hrep0 fun _ _ hvp =>
        rne_mul_exact ht hb (by grind) hrepB fun _ _ hvq =>
          rne_add_exact hvp hvq (by grind) hrepB fun _ _ hv => ⟨_, hv⟩
  · simp only [(cmpPred_eq_iff ht h1).mpr rfl, ↓reduceIte]; exact ⟨sb, hb⟩

/-- C++20 `std::lerp` consistency: `lerp(a, a, t) = a` for all finite `a` and `t ∈ [0, 1]`. -/
theorem lerp_consistency {f : Format} {a b t : Bits f} {sa sb st : Bool} {qa qt : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qa) (ht : t.val = .fin st qt)
    (ht0 : 0 ≤ qt) (ht1 : qt ≤ 1) :
    lerpProg a b t fun r => ∃ sr, r.val = .fin sr qa := by
  obtain ⟨_, hz⟩ := zero_val_fin f; obtain ⟨_, h1⟩ := encodeRat_val_fin (rep_one f)
  have hrepA := rep_of_val_fin ha; have hrep0 := rep_zero f
  unfold lerpProg; dsimp only; split
  · rename_i hopp
    obtain rfl : qa = 0 := by have := (opp_signs_of_cmp ha hb hz).mp hopp; grind
    refine rne_sub_fin h1 ht fun om hom => ?_
    obtain ⟨_, _, hvom, _, _⟩ := rounds_fin_bounds hom hrep0 (rep_one f) (by grind) (by grind)
    exact rne_mul_exact hvom ha (by grind) hrep0 fun _ _ hvp =>
      rne_mul_exact ht hb (by grind) hrep0 fun _ _ hvq =>
        rne_add_exact hvp hvq (by grind) hrep0 fun _ _ hv => ⟨_, hv⟩
  · split
    · exact ⟨sb, hb⟩
    · refine rne_sub_exact hb ha (by grind) hrep0 fun _ _ hvd =>
        rne_mul_exact ht hvd (by grind) hrep0 fun _ _ hvp =>
          rne_add_exact ha hvp (by grind) hrepA fun _ _ hvx => ?_
      simp only [(cmpPred_le_iff ha hb).mpr Rat.le_refl, ↓reduceIte]
      exact min_of_fin_fin hb hvx (fun _ => ⟨sb, hb⟩) (fun _ => ⟨_, hvx⟩)

/-- C++20 `std::lerp` monotonicity in `t`: for any finite `a ≤ b` and `0 ≤ t₁ ≤ t₂ ≤ 1`,
    `lerp(a, b, t₁) ≤ lerp(a, b, t₂)` (and both results are finite). -/
theorem lerp_monotone_in_t {f : Format} {a b t₁ t₂ : Bits f} {sa sb st₁ st₂ : Bool}
    {qa qb qt₁ qt₂ : Rat}
    (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (ht₁ : t₁.val = .fin st₁ qt₁) (ht₂ : t₂.val = .fin st₂ qt₂)
    (hab : qa ≤ qb) (ht0 : 0 ≤ qt₁) (ht12 : qt₁ ≤ qt₂) (ht1 : qt₂ ≤ 1) :
    lerpProg a b t₁ fun r₁ =>
      lerpProg a b t₂ fun r₂ =>
        ∃ s₁ v₁ s₂ v₂, r₁.val = .fin s₁ v₁ ∧ r₂.val = .fin s₂ v₂ ∧ v₁ ≤ v₂ := by
  obtain ⟨_, hz⟩ := zero_val_fin f; obtain ⟨_, h1⟩ := encodeRat_val_fin (rep_one f)
  have hrepA := rep_of_val_fin ha; have hrepB := rep_of_val_fin hb
  have hrep0 := rep_zero f; have hrep1 := rep_one f
  have haM := abs_le_maxFinite_of_rep hrepA; have hbM := abs_le_maxFinite_of_rep hrepB
  unfold lerpProg; dsimp only
  by_cases hopp : (RNEPortaFloat.cmpPred .le a (Bits.zero f false) = true ∧
      RNEPortaFloat.cmpPred .le (Bits.zero f false) b = true) ∨
      (RNEPortaFloat.cmpPred .le (Bits.zero f false) a = true ∧
      RNEPortaFloat.cmpPred .le b (Bits.zero f false) = true)
  · simp only [hopp, ↓reduceIte]
    have hqa0 : qa ≤ 0 ∧ 0 ≤ qb := by have := (opp_signs_of_cmp ha hb hz).mp hopp; grind
    refine rne_sub_fin h1 ht₁ fun om₁ hom₁ => ?_
    obtain ⟨_, qom₁, hvom₁, hqom₁0, hqom₁1⟩ :=
      rounds_fin_bounds hom₁ hrep0 hrep1 (by grind) (by grind)
    refine rne_mul_fin hvom₁ ha fun p₁ hp₁ => ?_
    obtain ⟨_, qp₁, hvp₁, _, _⟩ := rounds_fin_bounds hp₁ hrepA hrep0
      (by have := rat_mul_le_right_nonpos hqom₁1 hqa0.1; grind) (rat_mul_nonpos hqom₁0 hqa0.1)
    refine rne_mul_fin ht₁ hb fun q₁ hq₁ => ?_
    obtain ⟨_, qq₁, hvq₁, _, _⟩ := rounds_fin_bounds hq₁ hrep0 hrepB
      (Rat.mul_nonneg ht0 hqa0.2)
      (by have := rat_mul_le_right_nonneg (by grind : qt₁ ≤ 1) hqa0.2; grind)
    refine rne_add_fin hvp₁ hvq₁ fun r₁ hr₁ => ?_
    obtain ⟨sr₁, vr₁, hvr₁, _, _⟩ := rounds_fin_bounds hr₁ hrepA hrepB (by grind) (by grind)
    refine rne_sub_fin h1 ht₂ fun om₂ hom₂ => ?_
    obtain ⟨_, qom₂, hvom₂, hqom₂0, _⟩ := rounds_fin_bounds hom₂ hrep0 hrep1 (by grind) (by grind)
    have hqom_le := rounds_mono_fin hom₂ hom₁ hvom₂ hvom₁ (by grind)
    refine rne_mul_fin hvom₂ ha fun p₂ hp₂ => ?_
    have hp₂_le := rat_mul_le_right_nonpos hqom_le hqa0.1
    obtain ⟨_, qp₂, hvp₂, _, _⟩ := rounds_fin_bounds hp₂ hrepA hrep0
      (by have := rat_mul_le_right_nonpos hqom₁1 hqa0.1; grind) (rat_mul_nonpos hqom₂0 hqa0.1)
    have := rounds_mono_fin hp₁ hp₂ hvp₁ hvp₂ hp₂_le
    refine rne_mul_fin ht₂ hb fun q₂ hq₂ => ?_
    obtain ⟨_, qq₂, hvq₂, _, _⟩ := rounds_fin_bounds hq₂ hrep0 hrepB
      (Rat.mul_nonneg (by grind) hqa0.2) (by have := rat_mul_le_right_nonneg ht1 hqa0.2; grind)
    have := rounds_mono_fin hq₁ hq₂ hvq₁ hvq₂ (rat_mul_le_right_nonneg ht12 hqa0.2)
    refine rne_add_fin hvp₂ hvq₂ fun r₂ hr₂ => ?_
    obtain ⟨sr₂, vr₂, hvr₂, _, _⟩ := rounds_fin_bounds hr₂ hrepA hrepB (by grind) (by grind)
    exact ⟨sr₁, vr₁, sr₂, vr₂, hvr₁, hvr₂, rounds_mono_fin hr₁ hr₂ hvr₁ hvr₂ (by grind)⟩
  · simp only [hopp, ↓reduceIte]
    have hsame : (0 < qa ∧ 0 < qb) ∨ (qa < 0 ∧ qb < 0) := by
      have := opp_signs_of_cmp ha hb hz; grind
    have hd_abs : (qb + -qa).abs ≤ maxFinite f := by
      unfold Rat.abs at haM hbM ⊢; split at haM <;> split at hbM <;> split <;> grind
    by_cases ht1_eq : qt₁ = 1
    · simp only [(cmpPred_eq_iff ht₁ h1).mpr ht1_eq,
        (cmpPred_eq_iff ht₂ h1).mpr (by grind), ↓reduceIte]
      exact ⟨sb, qb, sb, qb, hb, hb, Rat.le_refl⟩
    · simp only [cmpPred_eq_false_of_ne ht₁ h1 ht1_eq, Bool.false_eq_true, ↓reduceIte,
        (cmpPred_le_iff ha hb).mpr hab]
      refine rne_sub_fin hb ha fun d₁ hd₁ => ?_
      obtain ⟨_, qd₁, hvd₁⟩ := rounds_fin_of_abs_le hd₁ hd_abs
      have hqd₁0 : 0 ≤ qd₁ := by
        have h := rounds_ge_of_rep hd₁ hrep0 (by grind); rw [hvd₁] at h; exact h
      refine rne_mul_fin ht₁ hvd₁ fun p₁ hp₁ => ?_
      obtain ⟨_, qp₁, hvp₁, hqp₁0, _⟩ := rounds_fin_bounds hp₁ hrep0 (rep_of_val_fin hvd₁)
        (Rat.mul_nonneg ht0 hqd₁0)
        (by have := rat_mul_le_right_nonneg (by grind : qt₁ ≤ 1) hqd₁0; grind)
      refine rne_add_fin ha hvp₁ fun x₁ hx₁ => ?_
      by_cases ht2_eq : qt₂ = 1
      · simp only [(cmpPred_eq_iff ht₂ h1).mpr ht2_eq, ↓reduceIte]
        exact min_of_ge hb hrepA hx₁ (by grind) (fun _ => ⟨sb, qb, sb, qb, hb, hb, Rat.le_refl⟩)
          (fun sx v hv hle => ⟨sx, v, sb, qb, hv, hb, hle⟩)
      · simp only [cmpPred_eq_false_of_ne ht₂ h1 ht2_eq, Bool.false_eq_true, ↓reduceIte]
        have hcont : ∀ (r₁ : Bits f) s₁ v₁, r₁.val = .fin s₁ v₁ → v₁ ≤ qb →
            (∀ sx₁ qx₁, x₁.val = .fin sx₁ qx₁ → v₁ ≤ qx₁) →
            RNEPortaFloat.sub b a fun d₂ => RNEPortaFloat.mul t₂ d₂ fun p₂ =>
              RNEPortaFloat.add a p₂ fun x₂ => RNEPortaFloat.min b x₂ fun r₂ =>
                ∃ s₁ v₁ s₂ v₂, r₁.val = .fin s₁ v₁ ∧ r₂.val = .fin s₂ v₂ ∧ v₁ ≤ v₂ := by
          intro r₁ s₁ v₁ hvr₁ hv₁_leb hv₁_lex₁
          refine rne_sub_fin hb ha fun d₂ hd₂ => ?_
          obtain ⟨_, qd₂, hvd₂⟩ := rounds_fin_of_abs_le hd₂ hd_abs
          have hqd_eq : qd₁ = qd₂ := by
            have := rounds_mono_fin hd₁ hd₂ hvd₁ hvd₂ Rat.le_refl
            have := rounds_mono_fin hd₂ hd₁ hvd₂ hvd₁ Rat.le_refl; grind
          refine rne_mul_fin ht₂ hvd₂ fun p₂ hp₂ => ?_
          obtain ⟨_, qp₂, hvp₂, _, _⟩ := rounds_fin_bounds hp₂ hrep0 (rep_of_val_fin hvd₂)
            (Rat.mul_nonneg (by grind) (by grind))
            (by have := rat_mul_le_right_nonneg ht1 (by grind : 0 ≤ qd₂); grind)
          have := rounds_mono_fin hp₁ hp₂ hvp₁ hvp₂ (hqd_eq ▸ rat_mul_le_right_nonneg ht12 hqd₁0)
          refine rne_add_fin ha hvp₂ fun x₂ hx₂ =>
            min_of_ge hb hrepA hx₂ (by grind) (fun _ => ⟨s₁, v₁, sb, qb, hvr₁, hb, hv₁_leb⟩)
              (fun sx₂ qx₂ hvx₂ _ => ?_)
          have hx₁_fin : ∃ sx₁ qx₁, x₁.val = .fin sx₁ qx₁ := by
            unfold RNEPortaFloat.Rounds at hx₁ hx₂; simp only [hvx₂] at hx₂
            have hno₁ : ¬RNEPortaFloat.Overflows f (qa + qp₁) := by
              have hno₂ := hx₂.2.1; have := halfMaxUlp_pos f
              unfold RNEPortaFloat.Overflows at hno₂ ⊢; unfold Rat.abs at hno₂ haM ⊢
              split at haM <;> split at hno₂ <;> split <;> grind
            cases hvx₁' : x₁.val with
            | nan => simp [hvx₁'] at hx₁
            | inf _ => simp [hvx₁'] at hx₁; exact absurd hx₁.2 hno₁
            | fin sx₁ qx₁ => exact ⟨sx₁, qx₁, rfl⟩
          obtain ⟨sx₁, qx₁, hvx₁⟩ := hx₁_fin
          have := rounds_mono_fin hx₁ hx₂ hvx₁ hvx₂ (by grind)
          have := hv₁_lex₁ sx₁ qx₁ hvx₁
          exact ⟨s₁, v₁, sx₂, qx₂, hvr₁, hvx₂, by grind⟩
        exact min_of_ge hb hrepA hx₁ (by grind) (hcont b sb qb hb Rat.le_refl)
          (fun sx v hv hle => hcont x₁ sx v hv hle fun _ _ h => by
            rw [hv] at h; cases h; exact Rat.le_refl)

/-- Concrete `F32` witness: naive `a + t * (b - a)` violates `lerp(a, b, 1) = b`. -/
theorem naive_lerp_fails_endpoint_one_f32 :
    let a : F32 := ⟨0x3f800000#32⟩
    let b : F32 := ⟨0x32800000#32⟩
    let one : F32 := ⟨0x3f800000#32⟩
    RNEPortaFloat.sub b a fun d =>
      RNEPortaFloat.mul one d fun p =>
        RNEPortaFloat.add a p fun r => r ≠ b ∧ r.val ≠ b.val :=
  eval_sub (c := ⟨0xbf800000#32⟩) (by decide +kernel) <|
  eval_mul (c := ⟨0xbf800000#32⟩) (by decide +kernel) <|
  eval_add (c := ⟨0x00000000#32⟩) (by decide +kernel) ⟨by decide, by decide +kernel⟩

/-- Concrete `F32` witness: naive `(1 - t) * a + t * a` violates consistency `lerp(a, a, t) = a`. -/
theorem naive_lerp_fails_consistency_f32 :
    let a : F32 := ⟨0x3fffffff#32⟩
    let t : F32 := ⟨0x3e7fffff#32⟩
    let one : F32 := ⟨0x3f800000#32⟩
    RNEPortaFloat.sub one t fun om =>
      RNEPortaFloat.mul om a fun p =>
        RNEPortaFloat.mul t a fun q =>
          RNEPortaFloat.add p q fun r => r ≠ a ∧ r.val ≠ a.val :=
  eval_sub (c := ⟨0x3f400000#32⟩) (by decide +kernel) <|
  eval_mul (c := ⟨0x3fbfffff#32⟩) (by decide +kernel) <|
  eval_mul (c := ⟨0x3efffffe#32⟩) (by decide +kernel) <|
  eval_add (c := ⟨0x3ffffffe#32⟩) (by decide +kernel) ⟨by decide, by decide +kernel⟩

end Kraken.Float.Examples.LerpMidpoint

end
