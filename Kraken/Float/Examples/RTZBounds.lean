/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ArchFloatCore
public import Kraken.Float.RNEPortaFloat

/-!
# RTZBounds: `RTZ`/`RDN` Safety for `[0, 1)` RNG Scaling, LUT Indexing & Normalization

Formally proves that IEEE 754 directed rounding (`.rtz`, `.rdn`) provides a positive safety
guarantee for `[0, 1)` RNG scaling, LUT indexing, and range normalization that `RNE` violates.
-/

@[expose] public section

namespace RTZBounds

open NondetFloatCore ArchFloatCore
open Float.Model.Format (binary32)

/-! ## Helper Lemmas on `Rat` and `Bits` -/

private theorem two_zpow_pos (z : Int) : (0 : Rat) < (2 : Rat) ^ z :=
  Rat.zpow_pos (by decide)

private theorem rat_nat_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ b := by
  simp [Rat.le_iff]
  omega

private theorem rat_int_lt {a b : Int} (h : (a : Rat) < b) : a < b := by
  simp [Rat.lt_iff] at h
  exact h

private theorem rat_two_pow_eq (k : Nat) : ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Rat.pow_succ, ← ih]
    grind

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem rat_div_lt_one {a b : Rat} (ha : a < b) (hb : 0 < b) : a / b < 1 := by
  have h := Rat.mul_lt_mul_of_pos_right ha (Rat.inv_pos.mpr hb)
  rw [Rat.mul_inv_cancel b (by grind)] at h
  rwa [Rat.div_def]

private theorem zpow_two_mono {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ (2 : Rat) ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, b = a + k := ⟨(b - a).toNat, by omega⟩
  rw [Rat.zpow_add (by decide)]
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ (k : Int) := by
    rw [Rat.zpow_natCast, ← rat_two_pow_eq]
    exact rat_nat_le Nat.one_le_two_pow
  simpa using Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (two_zpow_pos a))

private theorem rat_mul_zpow_le (a b : Nat) (x y : Int) (hab : a ≤ b) (hxy : x ≤ y) :
    (a : Rat) * (2 : Rat) ^ x ≤ (b : Rat) * (2 : Rat) ^ y :=
  Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (rat_nat_le hab) (Rat.le_of_lt (two_zpow_pos x)))
    (Rat.mul_le_mul_of_nonneg_left (zpow_two_mono hxy) (rat_nat_le (Nat.zero_le b)))

private theorem bits_val_fin_nonneg {f : Format} {r : Bits f} {rv : Rat}
    (hv : r.val = .fin false rv) : 0 ≤ rv := by
  simp only [Bits.val] at hv
  split at hv
  · split at hv <;> simp at hv
  · rcases Val.fin.inj hv with ⟨hs, rfl⟩
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Rat.mul_nonneg (rat_nat_le (Nat.zero_le _)) (Rat.le_of_lt (two_zpow_pos _))
    · have : (0 : Rat) < (2 : Rat) ^ f.mantissaBitsWithoutImplicit := Rat.pow_pos (by decide)
      have : (0 : Rat) ≤ (r.mant.toNat : Rat) := rat_nat_le (Nat.zero_le _)
      exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (two_zpow_pos _))

private theorem representable_zero_of_fin {f : Format} {r : Bits f} {s : Bool} {rv : Rat}
    (hv : r.val = .fin s rv) : Representable f 0 := by
  have hexp : (0#f.exponentBits == -1#f.exponentBits) = false := by
    have hrne : r.exp ≠ -1#f.exponentBits := by
      intro h
      simp [Bits.val, h] at hv
      split at hv <;> simp at hv
    have hpos : 0 < f.exponentBits := by
      cases h : f.exponentBits with
      | zero =>
        exact absurd (BitVec.eq_of_toNat_eq (by
          have := r.exp.isLt
          have := (-1#f.exponentBits).isLt
          simp [h] at *
          omega)) hrne
      | succ _ => omega
    refine beq_false_of_ne fun heq => ?_
    have htn := congrArg BitVec.toNat heq
    have h2 : 1 < 2 ^ f.exponentBits := Nat.one_lt_two_pow (by omega)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, BitVec.toNat_neg, Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt h2) Nat.one_pos)] at htn
    omega
  exact ⟨Bits.zero f false, by
    simp [Bits.toRat?, Bits.val, Bits.zero, Bits.sign, Bits.exp, Bits.mant,
      Float.Model.UnpackedFloat.unpackExponent, Float.Model.UnpackedFloat.unpackMantissa, hexp]⟩

/-! ## 1. Non-Negative Magnitude Shrinking under `.rtz` and `.rdn` -/

/-- Under `.rtz`, rounding any `q ≥ 0` always yields a finite float `r` with `0 ≤ rv ≤ q`. -/
theorem roundsMode_rtz_le_of_nonneg (f : Format) {q : Rat} {zs : Option Bool} {r : Bits f}
    (hq : 0 ≤ q) (hr : RoundsMode f .rtz q zs r) :
    ∃ s rv, r.val = .fin s rv ∧ 0 ≤ rv ∧ rv ≤ q := by
  unfold RoundsMode at hr
  cases hv : r.val with
  | nan => simp [hv] at hr
  | inf s => simp [hv, OverflowsToInf] at hr
  | fin s rv =>
    simp [hv] at hr
    rcases hr with ⟨hsign, _, habs, _⟩
    refine ⟨s, rv, rfl, ?_, by grind [Rat.abs]⟩
    by_cases hq0 : 0 < q
    · simp [SignExact, Rat.not_lt.mpr hq, hq0] at hsign
      subst hsign
      exact bits_val_fin_nonneg hv
    · grind [Rat.abs]

/-- Under `.rdn`, rounding any `q ≥ 0` always yields a finite float `r` with `0 ≤ rv ≤ q`. -/
theorem roundsMode_rdn_le_of_nonneg (f : Format) {q : Rat} {zs : Option Bool} {r : Bits f}
    (hq : 0 ≤ q) (hr : RoundsMode f .rdn q zs r) :
    ∃ s rv, r.val = .fin s rv ∧ 0 ≤ rv ∧ rv ≤ q := by
  unfold RoundsMode at hr
  cases hv : r.val with
  | nan => simp [hv] at hr
  | inf s =>
    simp [hv, OverflowsToInf] at hr
    have : 0 ≤ maxFinite f :=
      Rat.mul_nonneg (rat_nat_le (Nat.zero_le _)) (Rat.le_of_lt (two_zpow_pos _))
    grind
  | fin s rv =>
    simp [hv] at hr
    exact ⟨s, rv, rfl, hr.2.2.2 0 (representable_zero_of_fin hv) hq, hr.2.2.1⟩

/-- Under `.rtz`, `0 ≤ q < bound` strictly preserves `0 ≤ rv < bound`. -/
theorem roundsMode_rtz_lt_of_lt_rep (f : Format) {q bound : Rat} {zs : Option Bool} {r : Bits f}
    (hq : 0 ≤ q) (hlt : q < bound) (_hrep : Representable f bound)
    (hr : RoundsMode f .rtz q zs r) :
    ∃ s rv, r.val = .fin s rv ∧ 0 ≤ rv ∧ rv < bound :=
  let ⟨s, rv, hv, h0, _⟩ := roundsMode_rtz_le_of_nonneg f hq hr
  ⟨s, rv, hv, h0, by grind⟩

/-- Under `.rdn`, `0 ≤ q < bound` strictly preserves `0 ≤ rv < bound`. -/
theorem roundsMode_rdn_lt_of_lt_rep (f : Format) {q bound : Rat} {zs : Option Bool} {r : Bits f}
    (hq : 0 ≤ q) (hlt : q < bound) (_hrep : Representable f bound)
    (hr : RoundsMode f .rdn q zs r) :
    ∃ s rv, r.val = .fin s rv ∧ 0 ≤ rv ∧ rv < bound :=
  let ⟨s, rv, hv, h0, _⟩ := roundsMode_rdn_le_of_nonneg f hq hr
  ⟨s, rv, hv, h0, by grind⟩

/-! ## 2. Uniform `[0, 1)` RNG Scaling Safety -/

private theorem unit_rat_bounds {k u : Nat} (hu : u < 2 ^ k) :
    0 ≤ (u : Rat) / (2 : Rat) ^ k ∧ (u : Rat) / (2 : Rat) ^ k < 1 := by
  have hden : (0 : Rat) < (2 : Rat) ^ k := Rat.pow_pos (by decide)
  refine ⟨rat_div_nonneg (rat_nat_le (Nat.zero_le _)) hden, rat_div_lt_one ?_ hden⟩
  rw [← rat_two_pow_eq]
  simp [Rat.lt_iff]
  exact Int.ofNat_lt.mpr hu

/-- For ANY integer width `k` (even `k = 32 > 24` or `k = 64 > 53`) and `u < 2 ^ k`,
rounding `u / 2 ^ k` under `.rtz` ALWAYS yields a finite float strictly in `[0, 1)`. -/
theorem rtz_uniform_unit_lt_one (f : Format) (k u : Nat) (hu : u < 2 ^ k)
    (zs : Option Bool) (r : Bits f)
    (hr : RoundsMode f .rtz ((u : Rat) / (2 : Rat) ^ k) zs r) :
    ∃ s rv, r.val = .fin s rv ∧ 0 ≤ rv ∧ rv < 1 :=
  let ⟨h0, _⟩ := unit_rat_bounds hu
  let ⟨s, rv, hv, hrv0, _⟩ := roundsMode_rtz_le_of_nonneg f h0 hr
  ⟨s, rv, hv, hrv0, by grind⟩

/-- Same `[0, 1)` uniform RNG scaling safety under `.rdn`. -/
theorem rdn_uniform_unit_lt_one (f : Format) (k u : Nat) (hu : u < 2 ^ k)
    (zs : Option Bool) (r : Bits f)
    (hr : RoundsMode f .rdn ((u : Rat) / (2 : Rat) ^ k) zs r) :
    ∃ s rv, r.val = .fin s rv ∧ 0 ≤ rv ∧ rv < 1 :=
  let ⟨h0, _⟩ := unit_rat_bounds hu
  let ⟨s, rv, hv, hrv0, _⟩ := roundsMode_rdn_le_of_nonneg f h0 hr
  ⟨s, rv, hv, hrv0, by grind⟩

/-! ## 3. Lookup-Table Index In-Bounds Safety -/

/-- Value-level LUT indexing safety: multiplying any finite `x ∈ [0, 1)` by a representable
table size `N ≥ 1` under `.rtz` and truncating via `ratTrunc` ALWAYS yields `0 ≤ idx < N`. -/
theorem rtz_lut_index_in_bounds (f : Format) (x nBits : Bits f) (sx sn : Bool)
    (qx : Rat) (N : Nat)
    (hx : x.val = .fin sx qx) (hx0 : 0 ≤ qx) (hx1 : qx < 1)
    (hN : 1 ≤ N) (_hNrep : Representable f (N : Rat)) (hnBits : nBits.val = .fin sn (N : Rat)) :
    realizeMode f .rtz false false (Bits.defaultNaN f false) (x.val.mul nBits.val)
      (fun r => ∃ sr rv, r.val = .fin sr rv ∧ 0 ≤ ratTrunc rv ∧ ratTrunc rv < (N : Int)) := by
  have hmul : (x.val.mul nBits.val).exact = .fin (qx * N) (some (sx ^^ sn)) := by
    simp [hx, hnBits, Val.mul, Val.exact]
  rw [hmul]
  intro r hr
  simp only [RoundsWithFlush, Bool.false_eq_true, ↓reduceIte] at hr
  have hNpos : (0 : Rat) < N := by
    simp [Rat.lt_iff]
    omega
  have hprod_lt : qx * N < N := by
    simpa using Rat.mul_lt_mul_of_pos_right hx1 hNpos
  rcases roundsMode_rtz_le_of_nonneg f (Rat.mul_nonneg hx0 (Rat.le_of_lt hNpos)) hr with
    ⟨sr, rv, hv, hrv0, _⟩
  refine ⟨sr, rv, hv, ?_, ?_⟩ <;> simp only [ratTrunc, hrv0, ↓reduceIte]
  · have := rat_int_lt (a := 0) (b := rv.floor + 1) (by
      have := Rat.lt_floor_add_one rv
      grind)
    omega
  · exact rat_int_lt (by
      have := Rat.floor_le rv
      grind)

/-- WP-level lookup-table index computation under `.rtz`: multiply `x * nBits` under `.rtz`
and truncate to an integer index via `ratTrunc`. -/
def rtzLutIndexProg (f : Format) (x nBits : Bits f) : WP Int :=
  fun Q =>
    realizeMode f .rtz false false (Bits.defaultNaN f false) (x.val.mul nBits.val)
      (fun prod =>
        match prod.val with
        | .fin _ rv => Q (ratTrunc rv)
        | _ => False)

/-- WP soundness of `rtzLutIndexProg`: for any `x ∈ [0, 1)` and representable `N ≥ 1`,
every execution produces an in-bounds index `0 ≤ idx < N`. -/
theorem rtzLutIndexProg_sound (f : Format) (x nBits : Bits f) (sx sn : Bool)
    (qx : Rat) (N : Nat)
    (hx : x.val = .fin sx qx) (hx0 : 0 ≤ qx) (hx1 : qx < 1)
    (hN : 1 ≤ N) (hNrep : Representable f (N : Rat)) (hnBits : nBits.val = .fin sn (N : Rat)) :
    rtzLutIndexProg f x nBits (fun idx => 0 ≤ idx ∧ idx < (N : Int)) := by
  have h := rtz_lut_index_in_bounds f x nBits sx sn qx N hx hx0 hx1 hN hNrep hnBits
  unfold rtzLutIndexProg
  rw [show (x.val.mul nBits.val).exact = .fin (qx * N) (some (sx ^^ sn)) by
    simp [hx, hnBits, Val.mul, Val.exact]] at h ⊢
  intro prod hprod
  rcases h prod hprod with ⟨_, _, hv, hi0, hiN⟩
  simp [hv, hi0, hiN]

/-! ## 4. Concrete `RNE` Out-of-Bounds Failure Witnesses & Directed Normalization -/

private theorem f32_not_overflows {q : Rat} (hq : q.abs < 100000000) :
    ¬ RNEPortaFloat.Overflows binary32 q := by
  unfold RNEPortaFloat.Overflows RNEPortaFloat.halfMaxUlp maxFinite emax
  simp only [Float.Model.Format.mantissaBits, Float.Model.Format.exponentBias]
  have := rat_mul_zpow_le (2 ^ (23 + 1) - 1) (2 ^ (23 + 1) - 1) 100
    (((2 ^ (8 - 1) - 1 : Nat) : Int) - (23 : Nat)) (Nat.le_refl _) (by decide)
  have := two_zpow_pos (((2 ^ (8 - 1) - 1 : Nat) : Int) - (23 : Nat) - 1)
  have : (100000000 : Rat) ≤ ((2 ^ (23 + 1) - 1 : Nat) : Rat) * (2 : Rat) ^ (100 : Int) := by grind
  grind

private theorem f32_fin_bounds {r : F32} {rv : Rat} (hv : r.val = .fin false rv)
    (e : Nat) (he : 127 ≤ e)
    (hlo : ((2 ^ 24 - 1 : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 151) < rv)
    (hhi : rv < ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 149)) :
    rv = ((2 ^ 23 + r.mant.toNat : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 150) := by
  simp only [Bits.val] at hv
  split at hv
  · split at hv <;> simp at hv
  · rcases Val.fin.inj hv with ⟨hsign, hrv⟩
    have hm : r.mant.toNat < 2 ^ 23 := r.mant.isLt
    rw [← hrv, hsign] at hlo hhi ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hlo hhi ⊢
    split at hlo
    · have := rat_mul_zpow_le r.mant.toNat (2 ^ 23) binary32.minExponent (-25)
        (Nat.le_of_lt hm) (by decide)
      have := rat_mul_zpow_le (2 ^ 24 - 1) (2 ^ 24 - 1) (-24) ((e : Int) - 151)
        (Nat.le_refl _) (by omega)
      grind
    · rename_i hne0
      have hbias : (binary32.exponentBias : Int) = 127 := by decide
      have hexp : (r.exp.toNat : Int) - 127 - (23 : Nat) = (r.exp.toNat : Int) - 150 := by omega
      simp only [hbias, binary32, hne0, hexp] at hlo hhi ⊢
      have he_eq : r.exp.toNat = e := by
        by_cases hlt : r.exp.toNat < e
        · have := rat_mul_zpow_le (2 ^ 23 + r.mant.toNat) (2 ^ 24 - 1)
            ((r.exp.toNat : Int) - 150) ((e : Int) - 151) (by omega) (by omega)
          grind
        · by_cases hgt : e < r.exp.toNat
          · have := rat_mul_zpow_le (2 ^ 23) (2 ^ 23 + r.mant.toNat)
              ((e : Int) - 149) ((r.exp.toNat : Int) - 150) (by omega) (by omega)
            grind
          · omega
      rw [he_eq]
      grind

private theorem rne_f32_exact {q : Rat} {zs : Option Bool} {r : F32} (x : F32)
    (hx : x.val = .fin false q) (hr : RNEPortaFloat.Rounds binary32 q zs r)
    (hq : q.abs < 100000000 := by decide) :
    ∃ s, r.val = .fin s q := by
  unfold RNEPortaFloat.Rounds at hr
  cases hv : r.val with
  | nan => simp [hv] at hr
  | inf s =>
    simp [hv] at hr
    exact absurd hr.2 (f32_not_overflows hq)
  | fin s rv =>
    simp [hv] at hr
    have := (hr.2.2 q ⟨x, by simp [Bits.toRat?, hx]⟩).1
    exact ⟨s, congrArg (Val.fin s) (by grind [Rat.abs])⟩

private theorem rne_f32_fin_pos {q : Rat} {r : F32} (h0 : 0 < q) (hhi : q < 100000000)
    (hr : RNEPortaFloat.Rounds binary32 q (some false) r) :
    ∃ rv, r.val = .fin false rv ∧
      ∀ y, Representable binary32 y →
        (rv - q).abs ≤ (y - q).abs ∧
        ((y - q).abs = (rv - q).abs → rv ≠ y → r.mant.toNat % 2 = 0) := by
  unfold RNEPortaFloat.Rounds at hr
  cases hv : r.val with
  | nan => simp [hv] at hr
  | inf s =>
    simp [hv] at hr
    exact absurd hr.2 (f32_not_overflows (by grind [Rat.abs]))
  | fin s rv =>
    simp [hv] at hr
    have hs : s = false := by
      rw [hr.1]
      unfold RNEPortaFloat.signRNE
      split <;> grind
    subst hs
    exact ⟨rv, rfl, hr.2.2⟩

/-- Concrete `F32` bit-pattern for `1.0f`. -/
def oneF32 : F32 := ⟨0x3f800000#32⟩

/-- Concrete `F32` bit-pattern for `1024.0f`. -/
def lutSizeF32 : F32 := ⟨0x44800000#32⟩

/-- Concrete `F32` bit-pattern for `-1.0f`. -/
def negOneF32 : F32 := ⟨0xbf800000#32⟩

/-- Concrete `F32` bit-pattern for `2^24 - 1 = 16777215.0f`. -/
def pow24Sub1F32 : F32 := ⟨0x4b7fffff#32⟩

/-- Concrete `F32` bit-pattern for `2^24 = 16777216.0f`. -/
def pow24F32 : F32 := ⟨0x4b800000#32⟩

private theorem f32_val (x : F32) (e m : Nat) (q : Rat)
    (h : x.sign = false ∧ x.exp.toNat = e ∧ x.mant.toNat = m ∧ e ≠ 0 ∧ e ≠ 255 := by decide)
    (hq : ((2 ^ 23 + m : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 150) = q := by grind) :
    x.val = .fin false q := by
  rcases h with ⟨hs, he, hm, he0, he255⟩
  have h1 : (x.exp == -1#8) = false := beq_false_of_ne fun h =>
    he255 (he ▸ by simpa using congrArg BitVec.toNat h)
  have h0 : (x.exp == 0#8) = false := beq_false_of_ne fun h =>
    he0 (he ▸ by simpa using congrArg BitVec.toNat h)
  simp only [Bits.val, hs, h1, h0, Bool.false_eq_true, ↓reduceIte, Val.fin.injEq, true_and,
    he, hm, binary32, Float.Model.Format.exponentBias]
  have hexp : (e : Int) - ((2 ^ (8 - 1) - 1 : Nat) : Int) - (23 : Nat) = (e : Int) - 150 := by omega
  rw [hexp]
  grind

private theorem oneF32_val : oneF32.val = .fin false 1 := f32_val _ 127 0 1
private theorem lutSizeF32_val : lutSizeF32.val = .fin false 1024 := f32_val _ 137 0 1024
private theorem pow24F32_val : pow24F32.val = .fin false 16777216 := f32_val _ 151 0 16777216

/-- Witness 1 (`RNE` RNG scaling failure): for `u = 2^32 - 1` (`u < 2^32`), rounding
`u / 2^32` in `F32` under `RNEPortaFloat.ofRat` ALWAYS rounds UP to `1.0f` (violating `[0, 1)`!). -/
theorem rne_uniform_unit_rounds_to_one_f32 :
    RNEPortaFloat.ofRat (f := binary32)
      (((2 ^ 32 - 1 : Nat) : Rat) / (2 : Rat) ^ 32)
      (fun r => r.val = .fin false 1) := by
  intro r hr
  rcases rne_f32_fin_pos (by grind) (by grind) hr with ⟨rv, hv, hmin⟩
  have hdist := (hmin 1 ⟨oneF32, by simp [Bits.toRat?, oneF32_val]⟩).1
  have hbounds : 4294967294 / 4294967296 ≤ rv ∧ rv ≤ 1 := by grind [Rat.abs]
  have hrv := f32_fin_bounds hv 127 (by omega) (by grind) (by grind)
  have hm0 : r.mant.toNat = 0 := by
    by_cases hm : r.mant.toNat = 0
    · exact hm
    · have := rat_mul_zpow_le (2 ^ 23 + 1) (2 ^ 23 + r.mant.toNat)
        ((127 : Int) - 150) ((127 : Int) - 150) (by omega) (Int.le_refl _)
      grind
  rw [hv, hrv, hm0]
  congr 1
  grind

/-- Downstream LUT out-of-bounds crash under `RNE`: scaling `u = 2^32 - 1` by `2^-32` and
multiplying by `N = 1024` yields `1024`, so `ratTrunc` produces index `1024` (out of bounds!). -/
theorem rne_uniform_lut_oob_f32 :
    RNEPortaFloat.ofRat (f := binary32)
      (((2 ^ 32 - 1 : Nat) : Rat) / (2 : Rat) ^ 32)
      (fun uFloat =>
        RNEPortaFloat.mul uFloat lutSizeF32
          (fun prod => ∃ s, prod.val = .fin s 1024 ∧ ratTrunc 1024 = 1024)) := by
  intro uFloat hu
  have hmul : (uFloat.val.mul lutSizeF32.val).exact = .fin 1024 (some false) := by
    simp [rne_uniform_unit_rounds_to_one_f32 uFloat hu, lutSizeF32_val, Val.mul, Val.exact]
  unfold RNEPortaFloat.mul
  rw [hmul]
  intro prod hprod
  let ⟨s, hs⟩ := rne_f32_exact lutSizeF32 lutSizeF32_val hprod
  exact ⟨s, hs, by decide⟩

/-- Witness 2 (`RNE` range-normalization / histogram-binning bug): for `lo = -1.0f < x = 2^24 - 1
< hi = 2^24`, computing `(x - lo) / (hi - lo)` under `RNEPortaFloat` evaluates to `1.0f` because
`hi - lo = 2^24 + 1` ties-to-even DOWN to `2^24`. -/
theorem rne_range_normalize_reaches_one_f32 :
    RNEPortaFloat.sub pow24Sub1F32 negOneF32 (fun num =>
      RNEPortaFloat.sub pow24F32 negOneF32 (fun den =>
        RNEPortaFloat.div num den (fun res => ∃ s, res.val = .fin s 1))) := by
  have hneg1 : negOneF32.neg.val = .fin false 1 := f32_val _ 127 0 1
  have hsub1 : pow24Sub1F32.val = .fin false 16777215 := f32_val _ 150 8388607 16777215
  have hnum_id : pow24Sub1F32.val.add negOneF32.neg.val = .fin 16777216 (some false) := by
    simp [hsub1, hneg1, Val.add]
    grind
  have hden_id : pow24F32.val.add negOneF32.neg.val = .fin 16777217 (some false) := by
    simp [pow24F32_val, hneg1, Val.add]
    grind
  unfold RNEPortaFloat.sub RNEPortaFloat.add
  rw [hnum_id]
  intro num hnum
  rcases rne_f32_exact pow24F32 pow24F32_val hnum with ⟨snum, hnum_val⟩
  rw [hden_id]
  intro den hden
  have hden_val : den.val = .fin false 16777216 := by
    rcases rne_f32_fin_pos (by decide) (by decide) hden with ⟨dv, hv, hmin⟩
    have hcmp := hmin 16777216 ⟨pow24F32, by simp [Bits.toRat?, pow24F32_val]⟩
    have hbounds : (16777216 : Rat) ≤ dv ∧ dv ≤ 16777218 := by
      have := hcmp.1
      grind [Rat.abs]
    have hdv := f32_fin_bounds hv 151 (by omega) (by grind) (by grind)
    have hmle : den.mant.toNat ≤ 1 := by
      by_cases hgt : den.mant.toNat ≤ 1
      · exact hgt
      · have := rat_mul_zpow_le (2 ^ 23 + 2) (2 ^ 23 + den.mant.toNat)
          ((151 : Int) - 150) ((151 : Int) - 150) (by omega) (Int.le_refl _)
        grind
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmle with hm0 | hm1
    · rw [hv, hdv, hm0]
      congr 1
      grind
    · rw [hm1] at hdv
      have := hcmp.2 (by grind [Rat.abs]) (by grind)
      omega
  have hdiv : (num.val.div den.val).exact = .fin 1 (some (snum ^^ false)) := by
    simp [hnum_val, hden_val, Val.div, Val.exact]
    grind
  unfold RNEPortaFloat.div
  rw [hdiv]
  intro res hres
  exact rne_f32_exact oneF32 oneF32_val hres

/-- Directed-rounding fix for range normalization (format-polymorphic): for any `lo ≤ x < hi`
with `hi - lo ≤ maxFinite f`, rounding `x - lo` under `.rtz`, `hi - lo` under `.rup`, and their
quotient `num / den` under `.rtz` ALWAYS produces a finite float strictly in `[0, 1)`. -/
theorem directed_range_normalize_lt_one (f : Format) {lo x hi : Rat}
    (hlo : lo ≤ x) (hhi : x < hi) (hmax : hi - lo ≤ maxFinite f)
    {zsn zsd zsq : Option Bool} {num den res : Bits f}
    (hnum : RoundsMode f .rtz (x - lo) zsn num)
    (hden : RoundsMode f .rup (hi - lo) zsd den)
    (hres : ∀ snum nv sden dv, num.val = .fin snum nv → den.val = .fin sden dv →
      RoundsMode f .rtz (nv / dv) zsq res) :
    ∃ sr rv, res.val = .fin sr rv ∧ 0 ≤ rv ∧ rv < 1 := by
  rcases roundsMode_rtz_le_of_nonneg f (by grind) hnum with ⟨snum, nv, hnv_val, hnv0, _⟩
  unfold RoundsMode at hden
  cases hdv_val : den.val with
  | nan => simp [hdv_val] at hden
  | inf s =>
    simp [hdv_val, OverflowsToInf] at hden
    exact absurd hden.2 (Rat.not_lt.mpr hmax)
  | fin sden dv =>
    simp [hdv_val] at hden
    rcases hden with ⟨_, _, _, _⟩
    have hdv_pos : 0 < dv := by grind
    have := rat_div_lt_one (a := nv) (by grind) hdv_pos
    rcases roundsMode_rtz_le_of_nonneg f (rat_div_nonneg hnv0 hdv_pos)
      (hres snum nv sden dv hnv_val hdv_val) with ⟨sr, rv, hv, hrv0, _⟩
    exact ⟨sr, rv, hv, hrv0, by grind⟩

end RTZBounds

end
