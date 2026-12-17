/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.WireShard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.MixedPrecCert`: Verified `X_f32 + delta_j` Mixed-Precision Certification Theory

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) theory for two-tier mixed-precision Stage-2
certification (`X_f32 + delta_j` fast path + exact `X_f64` fallback):
1. **`fcvt_s_to_d_exact`**: Exact IEEE-754 `binary32` (`BitVec 32`) value interpretation
   `f32ValRat` and exact widening `f32ToF64 : BitVec 32 → BitVec 64` (normal, subnormal,
   signed zero), proving `f64IsFinite (f32ToF64 x) = true ∧ f64ValRat (f32ToF64 x) = f32ValRat x`
   for every finite `binary32` `x`.
2. **`pow2_scale_exact`**: Exact power-of-2 column scaling `s_j = 2^{e_j}` preserves
   `iv_dot_f32_enclosure`: `|s_j * s_hat - ⟨X_j, θ⟩| ≤ |s_j| * E_dot + δ_j * τ`.
3. **Two-Tier Soundness for All 3 Penalty Kinds**:
   - `bwen_coord_conj_x32_fast_sound` & `bwen_block_x32_fast_sound` (`BWEN`)
   - `sgl_group_conj_x32_fast_sound` (`GROUP_SGL`)
   - `elitist_argmax_prune_sound` & `elitist_block_x32_pruned_sound` (`ELITIST`)
4. **`unified_weak_duality_mixed_prec`**: Lifts mixed-precision per-block enclosures (fast
   `X_f32 + delta_j` blocks + exact `X_f64` fallback blocks) directly into `BwenProbOptCertified`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := Int) (· + ·) := ⟨Int.add_assoc⟩
private local instance : Std.Commutative (α := Int) (· + ·) := ⟨Int.add_comm⟩

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem r_le_add_of_nn_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at h

private theorem r_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ c + b := by
  have h1 := Rat.add_le_add_right (c := b).mpr h
  rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_bracket_of_abs {s x e v_lo v_hi : Rat}
    (habs : (s - x).abs ≤ e) (hlo : v_lo ≤ s - e) (hhi : s + e ≤ v_hi) :
    v_lo ≤ x ∧ x ≤ v_hi := by
  have ⟨h1, h2⟩ := rat_abs_le_iff.mp habs
  constructor
  · have h3 : s - e ≤ x := by
      have := r_sub_le (Rat.le_refl (a := s)) h2
      rw [Rat.sub_eq_add_neg s (s - x), r_neg_sub, Rat.sub_eq_add_neg x s,
        Rat.add_comm s (x + -s), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at this
      exact this
    exact Rat.le_trans hlo h3
  · have h3 : x ≤ s + e := by
      have := Rat.add_le_add_left (c := s).mpr (Rat.neg_le_neg h1)
      rw [Rat.neg_neg, r_neg_sub, Rat.sub_eq_add_neg, Rat.add_comm s (x + -s),
        Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at this
      exact this
    exact Rat.le_trans h3 hhi

/-! ## 1. Exact IEEE-754 `binary32` → `binary64` Widening (`fcvt_s_to_d_exact`) -/

/-- Sign bit of an IEEE-754 `binary32` word (`bit 31`). -/
@[expose] public def f32Sign (b : BitVec 32) : Bool := b.getLsbD 31

/-- Biased 8-bit exponent field of an IEEE-754 `binary32` word (`bits 30..23`). -/
@[expose] public def f32Exp (b : BitVec 32) : Nat := ((b >>> 23) &&& 0xFF#32).toNat

/-- 23-bit significand fraction field of an IEEE-754 `binary32` word (`bits 22..0`). -/
@[expose] public def f32Mant (b : BitVec 32) : Nat := (b &&& 0x7FFFFF#32).toNat

/-- Exact `BitVec 32` finiteness check (`expBits < 0xFF`). -/
@[expose] public def f32IsFinite (b : BitVec 32) : Bool := ((b >>> 23) &&& 0xFF#32) < 0xFF#32

/-- Direct closed-form rational magnitude of a finite `BitVec 32`. -/
@[expose] public def f32MagRat (b : BitVec 32) : Rat :=
  let e := f32Exp b
  let m := f32Mant b
  if e == 0 then (m : Rat) * pow2Z (-149)
  else ((2 ^ 23 + m : Nat) : Rat) * pow2Z ((e : Int) - 150)

/-- Direct closed-form rational value of a finite `BitVec 32`. -/
@[expose] public def f32ValRat (b : BitVec 32) : Rat :=
  if f32Sign b then -f32MagRat b else f32MagRat b

/-- Pack `(sign, exp, mant)` bitfields into an IEEE-754 `binary64` word (`1 + 11 + 52 = 64`). -/
@[expose] public def packF64Bits (s : Bool) (e m : Nat) : BitVec 64 :=
  (BitVec.ofBool s ++ BitVec.ofNat 11 e) ++ BitVec.ofNat 52 m

/-- Exact IEEE-754 `binary32 → binary64` widening (`fcvt.d.s` / `cvtss2sd`), covering normals,
subnormals (normalized into normal `binary64`), signed zeros, and `±Inf`/NaN. -/
@[expose] public def f32ToF64 (b : BitVec 32) : BitVec 64 :=
  let s := f32Sign b
  let e := f32Exp b
  let m := f32Mant b
  if e == 255 then
    packF64Bits s 2047 (m * 2 ^ 29)
  else if e == 0 then
    if m == 0 then
      packF64Bits s 0 0
    else
      let k := Nat.log2 m
      packF64Bits s (k + 874) ((m - 2 ^ k) * 2 ^ (52 - k))
  else
    packF64Bits s (e + 896) (m * 2 ^ 29)

public section

private theorem f64Sign_packF64Bits (s : Bool) (e m : Nat) :
    f64Sign (packF64Bits s e m) = s := by
  unfold f64Sign packF64Bits
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  cases s <;> rfl

private theorem nat_testBit_eq_false_of_lt {n i : Nat} (h : n < 2 ^ i) :
    Nat.testBit n i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

private theorem f64Exp_packF64Bits (s : Bool) {e m : Nat} (he : e < 2048) :
    f64Exp (packF64Bits s e m) = e := by
  unfold f64Exp packF64Bits
  have hbv : (((BitVec.ofBool s ++ BitVec.ofNat 11 e) ++ BitVec.ofNat 52 m) >>> 52) &&& 0x7FF#64 =
      BitVec.ofNat 64 e := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_ofNat]
    by_cases h11 : i < 11
    · have h52 : ¬(52 + i < 52) := Nat.not_lt.mpr (Nat.le_add_right 52 i)
      have hmask : Nat.testBit 2047 i = true := by
        have : 2047 = 2 ^ 11 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h11
      simp [h52, h11, hi, hmask]
    · have hmask : Nat.testBit 2047 i = false := by
        have : 2047 = 2 ^ 11 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h11
      have he_bit : Nat.testBit e i = false :=
        nat_testBit_eq_false_of_lt (Nat.lt_of_lt_of_le he
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt h11)))
      simp [hmask, he_bit]
  rw [hbv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans he (by decide))

private theorem f64Mant_packF64Bits (s : Bool) (e : Nat) {m : Nat} (hm : m < 2 ^ 52) :
    f64Mant (packF64Bits s e m) = m := by
  unfold f64Mant packF64Bits
  have hbv : ((BitVec.ofBool s ++ BitVec.ofNat 11 e) ++ BitVec.ofNat 52 m) &&&
      0x000FFFFFFFFFFFFF#64 = BitVec.ofNat 64 m := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_ofNat]
    by_cases h52 : i < 52
    · have hmask : Nat.testBit 4503599627370495 i = true := by
        have : 4503599627370495 = 2 ^ 52 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h52
      simp [h52, hi, hmask]
    · have hmask : Nat.testBit 4503599627370495 i = false := by
        have : 4503599627370495 = 2 ^ 52 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h52
      have hm_bit : Nat.testBit m i = false :=
        nat_testBit_eq_false_of_lt
          (Nat.lt_of_lt_of_le hm
            (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt h52)))
      simp [hmask, hm_bit]
  rw [hbv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hm (by decide))

private theorem f64IsFinite_packF64Bits (s : Bool) {e m : Nat} (he : e < 2047) :
    f64IsFinite (packF64Bits s e m) = true := by
  rw [f64IsFinite_iff_exp_lt, f64Exp_packF64Bits s (Nat.lt_trans he (by decide))]
  exact he

private theorem f32Mant_lt (b : BitVec 32) : f32Mant b < 2 ^ 23 := by
  unfold f32Mant
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem f32IsFinite_iff_exp_lt (b : BitVec 32) :
    f32IsFinite b = true ↔ f32Exp b < 255 := by
  unfold f32IsFinite f32Exp
  simp [BitVec.lt_def]

private theorem natCast_two_pow (k : Nat) : ((2 ^ k : Nat) : Rat) = pow2Nat k :=
  (pow2Nat_eq_natCast k).symm

/-- `f32ToF64` preserves the IEEE-754 sign bit for every `BitVec 32`. -/
public theorem f32ToF64_sign (x : BitVec 32) :
    f64Sign (f32ToF64 x) = f32Sign x := by
  unfold f32ToF64
  dsimp only
  split
  · exact f64Sign_packF64Bits _ _ _
  · split
    · split
      · exact f64Sign_packF64Bits _ _ _
      · exact f64Sign_packF64Bits _ _ _
    · exact f64Sign_packF64Bits _ _ _

/-- **Exact IEEE-754 `binary32 → binary64` Widening (`fcvt_s_to_d_exact`, `<= std3`):**
For every finite `binary32` `x` (normal, subnormal, or signed zero), `f32ToF64 x` is a finite
`binary64` with the exact same rational value `f64ValRat (f32ToF64 x) = f32ValRat x`. -/
public theorem fcvt_s_to_d_exact (x : BitVec 32) (hx : f32IsFinite x = true) :
    f64IsFinite (f32ToF64 x) = true ∧ f64ValRat (f32ToF64 x) = f32ValRat x := by
  have hexp_lt : f32Exp x < 255 := (f32IsFinite_iff_exp_lt x).mp hx
  have hmant_lt : f32Mant x < 2 ^ 23 := f32Mant_lt x
  have hne255 : (f32Exp x == 255) = false := beq_false_of_ne (Nat.ne_of_lt hexp_lt)
  have hmag : f64IsFinite (f32ToF64 x) = true ∧ f64MagRat (f32ToF64 x) = f32MagRat x := by
    unfold f32ToF64
    dsimp only
    rw [hne255]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases he0 : f32Exp x = 0
    · have he0b : (f32Exp x == 0) = true := beq_iff_eq.mpr he0
      simp only [he0b, ↓reduceIte]
      by_cases hm0 : f32Mant x = 0
      · have hm0b : (f32Mant x == 0) = true := beq_iff_eq.mpr hm0
        simp only [hm0b, ↓reduceIte]
        refine ⟨f64IsFinite_packF64Bits _ (by decide), ?_⟩
        unfold f64MagRat f32MagRat
        dsimp only
        rw [f64Exp_packF64Bits _ (by decide), f64Mant_packF64Bits _ _ (by decide), he0, hm0]
        simp only [beq_self_eq_true, ↓reduceIte, Rat.natCast_ofNat, Rat.zero_mul]
      · have hm0b : (f32Mant x == 0) = false := beq_false_of_ne hm0
        simp only [hm0b, Bool.false_eq_true, ↓reduceIte]
        have hlo : 2 ^ Nat.log2 (f32Mant x) ≤ f32Mant x := Nat.log2_self_le hm0
        have hhi : f32Mant x < 2 ^ (Nat.log2 (f32Mant x) + 1) := Nat.lt_log2_self
        have hk_le : Nat.log2 (f32Mant x) ≤ 22 := by
          by_cases hk : Nat.log2 (f32Mant x) ≤ 22
          · exact hk
          · exfalso
            have hp : 2 ^ 23 ≤ 2 ^ Nat.log2 (f32Mant x) :=
              Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hk)
            exact Nat.not_lt.mpr (Nat.le_trans hp hlo) hmant_lt
        have hk_le52 : Nat.log2 (f32Mant x) ≤ 52 := Nat.le_trans hk_le (by decide)
        have hm64_lt : (f32Mant x - 2 ^ Nat.log2 (f32Mant x)) *
            2 ^ (52 - Nat.log2 (f32Mant x)) < 2 ^ 52 := by
          have hsub : f32Mant x - 2 ^ Nat.log2 (f32Mant x) < 2 ^ Nat.log2 (f32Mant x) := by
            rw [Nat.pow_succ, Nat.mul_two] at hhi
            exact Nat.sub_lt_left_of_lt_add hlo hhi
          have hmul : (f32Mant x - 2 ^ Nat.log2 (f32Mant x)) *
              2 ^ (52 - Nat.log2 (f32Mant x)) <
              2 ^ Nat.log2 (f32Mant x) * 2 ^ (52 - Nat.log2 (f32Mant x)) :=
            Nat.mul_lt_mul_of_pos_right hsub (Nat.pow_pos (by decide))
          rwa [← Nat.pow_add, Nat.add_sub_of_le hk_le52] at hmul
        have he64_lt : Nat.log2 (f32Mant x) + 874 < 2047 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right hk_le 874) (by decide)
        refine ⟨f64IsFinite_packF64Bits _ he64_lt, ?_⟩
        unfold f64MagRat f32MagRat
        dsimp only
        rw [f64Exp_packF64Bits _ (Nat.lt_trans he64_lt (by decide)),
          f64Mant_packF64Bits _ _ hm64_lt, he0b]
        have he64_ne : (Nat.log2 (f32Mant x) + 874 == 0) = false :=
          beq_false_of_ne (Nat.ne_of_gt (Nat.add_pos_right _ (by decide)))
        simp only [he64_ne, Bool.false_eq_true, ↓reduceIte]
        have hnat_eq : 2 ^ 52 + (f32Mant x - 2 ^ Nat.log2 (f32Mant x)) *
            2 ^ (52 - Nat.log2 (f32Mant x)) =
            f32Mant x * 2 ^ (52 - Nat.log2 (f32Mant x)) := by
          have h52 : 2 ^ 52 = 2 ^ Nat.log2 (f32Mant x) * 2 ^ (52 - Nat.log2 (f32Mant x)) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hk_le52]
          rw [h52, ← Nat.add_mul, Nat.add_sub_of_le hlo]
        rw [hnat_eq, Rat.natCast_mul, natCast_two_pow, ← pow2Z_ofNat (52 - Nat.log2 (f32Mant x))]
        rw [Rat.mul_assoc, ← pow2Z_add]
        have hexp_eq : ((52 - Nat.log2 (f32Mant x) : Nat) : Int) +
            (((Nat.log2 (f32Mant x) + 874 : Nat) : Int) - 1075) = -149 := by
          rw [Int.ofNat_sub hk_le52, Int.natCast_add]
          simp only [Int.sub_eq_add_neg]
          calc (52 : Int) + -(Nat.log2 (f32Mant x) : Int) +
                ((Nat.log2 (f32Mant x) : Int) + 874 + -1075)
              = (-(Nat.log2 (f32Mant x) : Int) + (Nat.log2 (f32Mant x) : Int)) +
                ((52 : Int) + 874 + -1075) := by ac_rfl
            _ = -149 := by rw [Int.add_left_neg, Int.zero_add]; decide
        rw [hexp_eq]
    · have he0b : (f32Exp x == 0) = false := beq_false_of_ne he0
      simp only [he0b, Bool.false_eq_true, ↓reduceIte]
      have hm64_lt : f32Mant x * 2 ^ 29 < 2 ^ 52 := by
        have hmul : f32Mant x * 2 ^ 29 < 2 ^ 23 * 2 ^ 29 :=
          Nat.mul_lt_mul_of_pos_right hmant_lt (Nat.pow_pos (by decide))
        simpa using hmul
      have he64_lt : f32Exp x + 896 < 2047 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right hexp_lt 896) (by decide)
      refine ⟨f64IsFinite_packF64Bits _ he64_lt, ?_⟩
      unfold f64MagRat f32MagRat
      dsimp only
      rw [f64Exp_packF64Bits _ (Nat.lt_trans he64_lt (by decide)),
        f64Mant_packF64Bits _ _ hm64_lt, he0b]
      have he64_ne : (f32Exp x + 896 == 0) = false :=
        beq_false_of_ne (Nat.ne_of_gt (Nat.add_pos_right _ (by decide)))
      simp only [he64_ne, Bool.false_eq_true, ↓reduceIte]
      have hnat_eq : 2 ^ 52 + f32Mant x * 2 ^ 29 = (2 ^ 23 + f32Mant x) * 2 ^ 29 := by
        rw [Nat.add_mul]
      rw [hnat_eq, Rat.natCast_mul, natCast_two_pow, ← pow2Z_ofNat 29]
      rw [Rat.mul_assoc, ← pow2Z_add]
      have hexp_eq : ((29 : Nat) : Int) + (((f32Exp x + 896 : Nat) : Int) - 1075) =
          (f32Exp x : Int) - 150 := by
        rw [Int.natCast_add]; simp only [Int.sub_eq_add_neg]
        calc ((29 : Nat) : Int) + ((f32Exp x : Int) + ((896 : Nat) : Int) + -1075)
            = (f32Exp x : Int) + (((29 : Nat) : Int) + ((896 : Nat) : Int) + -1075) := by ac_rfl
          _ = (f32Exp x : Int) + -150 := rfl
      rw [hexp_eq]
  refine ⟨hmag.1, ?_⟩
  unfold f64ValRat f32ValRat
  rw [f32ToF64_sign x, hmag.2]

/-! ## 2. Exact Power-of-2 Column Scaling (`pow2_scale_exact`) -/

public theorem dot_vecScale_left {n : Nat} (c : Rat) (u v : RVec n) :
    dot (vecScale c u) v = c * dot u v := by
  unfold dot vecScale
  rw [← finSum_mul_left]
  exact finSum_congr fun i => Rat.mul_assoc c (u i) (v i)

public theorem pow2Z_abs (e : Int) : (pow2Z e).abs = pow2Z e := by
  rw [rat_abs_eq]
  have hp : 0 ≤ pow2Z e := Rat.le_of_lt (pow2Z_pos e)
  simp [hp]

/-- General scaled mixed-precision dot-product error bound:
if `‖x_j - s_j • xt_j‖₂ ≤ δ_j`, `‖θ‖₂ ≤ τ`, and `|s_hat - ⟨xt_j, θ⟩| ≤ E_dot`, then
`|s_j * s_hat - ⟨x_j, θ⟩| ≤ |s_j| * E_dot + δ_j * τ`. -/
public theorem scaled_dot_f32_err {n : Nat} {x_j xt_j theta : RVec n}
    {s_j tau delta s_hat err_dot : Rat}
    (htau0 : 0 ≤ tau) (htau : normSq theta ≤ ratSq tau)
    (hdelta0 : 0 ≤ delta) (hdelta : normSq (vecSub x_j (vecScale s_j xt_j)) ≤ ratSq delta)
    (hdot : (s_hat - dot xt_j theta).abs ≤ err_dot) :
    (s_j * s_hat - dot x_j theta).abs ≤ s_j.abs * err_dot + delta * tau := by
  have hcs := cauchy_schwarz_sq (vecSub x_j (vecScale s_j xt_j)) theta
  have hsq : ratSq (dot (vecSub x_j (vecScale s_j xt_j)) theta) ≤ ratSq (delta * tau) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hdelta (normSq_nonneg theta)
    have h2 := Rat.mul_le_mul_of_nonneg_left htau (ratSq_nonneg delta)
    have heq : ratSq delta * ratSq tau = ratSq (delta * tau) := by unfold ratSq; ac_rfl
    rw [← heq]; exact Rat.le_trans hcs (Rat.le_trans h1 h2)
  have hq : (dot (vecSub x_j (vecScale s_j xt_j)) theta).abs ≤ delta * tau :=
    rat_abs_le_of_sq_le (Rat.mul_nonneg hdelta0 htau0) hsq
  have hsplit : s_j * s_hat - dot x_j theta =
      s_j * (s_hat - dot xt_j theta) + -dot (vecSub x_j (vecScale s_j xt_j)) theta := by
    rw [dot_vecSub_left, dot_vecScale_left, r_mul_sub, r_neg_sub, Rat.sub_eq_add_neg,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    calc s_j * s_hat + -dot x_j theta
        = s_j * s_hat + -dot x_j theta + (-(s_j * dot xt_j theta) + s_j * dot xt_j theta) := by
            rw [Rat.neg_add_cancel, Rat.add_zero]
      _ = s_j * s_hat + -(s_j * dot xt_j theta) + (s_j * dot xt_j theta + -dot x_j theta) := by
            ac_rfl
  have htri := rat_abs_add_le (s_j * (s_hat - dot xt_j theta))
    (-dot (vecSub x_j (vecScale s_j xt_j)) theta)
  rw [← hsplit, rat_abs_mul, rat_abs_neg] at htri
  have hmul := Rat.mul_le_mul_of_nonneg_left hdot (rat_abs_nonneg s_j)
  exact Rat.le_trans htri (r_add_le hmul hq)

/-- **Exact Power-of-2 Column Scaling (`pow2_scale_exact`, `<= std3`):**
For an exact power-of-2 column scale `s_j = 2^{e_j}`, if `‖x_j - s_j • xt_j‖₂ ≤ δ_j`,
`‖θ‖₂ ≤ τ`, and `|s_hat - ⟨xt_j, θ⟩| ≤ E_dot`, then:
1. `|s_j * s_hat - ⟨x_j, θ⟩| ≤ |s_j| * E_dot + δ_j * τ` (with `|s_j| = s_j = 2^{e_j}`), and
2. any interval `[v_lo, v_hi]` enclosing `s_j * s_hat ± err_tot` with
   `s_j * E_dot + δ_j * τ ≤ err_tot` encloses `⟨x_j, θ⟩` (`iv_dot_f32_enclosure` preserved!). -/
public theorem pow2_scale_exact {n : Nat} {x_j xt_j theta : RVec n}
    (e_j : Int) {tau delta s_hat err_dot err_tot v_lo v_hi : Rat}
    (htau0 : 0 ≤ tau) (htau : normSq theta ≤ ratSq tau)
    (hdelta0 : 0 ≤ delta) (hdelta : normSq (vecSub x_j (vecScale (pow2Z e_j) xt_j)) ≤ ratSq delta)
    (hdot : (s_hat - dot xt_j theta).abs ≤ err_dot)
    (herr_tot : (pow2Z e_j).abs * err_dot + delta * tau ≤ err_tot)
    (hlo : v_lo ≤ pow2Z e_j * s_hat - err_tot)
    (hhi : pow2Z e_j * s_hat + err_tot ≤ v_hi) :
    (pow2Z e_j * s_hat - dot x_j theta).abs ≤ (pow2Z e_j).abs * err_dot + delta * tau ∧
    v_lo ≤ dot x_j theta ∧ dot x_j theta ≤ v_hi := by
  have herr := scaled_dot_f32_err htau0 htau hdelta0 hdelta hdot
  have hbd : (pow2Z e_j * s_hat - dot x_j theta).abs ≤ err_tot := Rat.le_trans herr herr_tot
  exact ⟨herr, r_bracket_of_abs hbd hlo hhi⟩

/-! ## 3. Two-Tier Soundness Theorems for All 3 Penalty Kinds -/

/-- Exact 1D half-line conjugate upper bound matching `bwen_half_conj_hi`
(`bwen_checker.h:220-264`): upper bounds `sup_{a ≤ x, hiSat b x} (c * x - (rho / 2) * x²)` for any
`c ≤ c_hi`, `0 ≤ a`, `0 ≤ rho`. Returns `none` iff unbounded (`rho = 0`, `b = none`, `0 < c_hi`). -/
@[expose] public def halfConjHi (c_hi rho a : Rat) (b : Option Rat) : Option Rat :=
  if rho == 0 then
    match b with
    | none => if c_hi ≤ 0 then some (c_hi * a) else none
    | some bVal => if 0 ≤ c_hi then some (c_hi * bVal) else some (c_hi * a)
  else
    if c_hi ≤ rho * a then
      some (c_hi * a - (rho / 2) * ratSq a)
    else
      match b with
      | some bVal =>
        if rho * bVal ≤ c_hi then some (c_hi * bVal - (rho / 2) * ratSq bVal)
        else some (ratSq c_hi / (2 * rho))
      | none => some (ratSq c_hi / (2 * rho))

/-- Soundness of `halfConjHi` for any `c ≤ c_hi`, `0 ≤ rho`, `0 ≤ a ≤ x`, and `hiSat b x`. -/
public theorem halfConjHi_sound {c c_hi rho a C : Rat} {b : Option Rat}
    (hrho : 0 ≤ rho) (hc : c ≤ c_hi) (ha : 0 ≤ a)
    (hres : halfConjHi c_hi rho a b = some C) :
    ∀ x : Rat, a ≤ x → hiSat b x → c * x - (rho / 2) * ratSq x ≤ C := by
  intro x hax hbx
  unfold halfConjHi at hres
  by_cases hr0 : rho = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte] at hres
    have hq0 : ((0 : Rat) / 2) * ratSq x = 0 := by
      rw [Rat.div_def, Rat.zero_mul, Rat.zero_mul]
    rw [hq0, r_sub_zero]
    have hx0 : 0 ≤ x := Rat.le_trans ha hax
    cases b with
    | none =>
      by_cases hc0 : c_hi ≤ 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        have h1 := Rat.mul_le_mul_of_nonneg_right hc hx0
        have h2 := Rat.mul_le_mul_of_nonneg_left hax (r_neg_nonneg hc0)
        rw [Rat.neg_mul, Rat.neg_mul] at h2
        have h3 := Rat.neg_le_neg h2; rw [Rat.neg_neg, Rat.neg_neg] at h3
        exact Rat.le_trans h1 h3
      · simp [hc0] at hres
    | some bVal =>
      dsimp only [hiSat] at hbx
      by_cases hc0 : 0 ≤ c_hi
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        have h1 := Rat.mul_le_mul_of_nonneg_right hc hx0
        have h2 := Rat.mul_le_mul_of_nonneg_left hbx hc0
        exact Rat.le_trans h1 h2
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        have h1 := Rat.mul_le_mul_of_nonneg_right hc hx0
        have h2 := Rat.mul_le_mul_of_nonneg_left hax
          (r_neg_nonneg (Rat.le_of_lt (Rat.not_le.mp hc0)))
        rw [Rat.neg_mul, Rat.neg_mul] at h2
        have h3 := Rat.neg_le_neg h2; rw [Rat.neg_neg, Rat.neg_neg] at h3
        exact Rat.le_trans h1 h3
  · have hr0b : (rho == 0) = false := beq_false_of_ne hr0
    have hrpos : 0 < rho := Rat.not_le.mp fun hle => hr0 (Rat.le_antisymm hle hrho)
    simp only [hr0b, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hlo : c_hi ≤ rho * a
    · simp only [hlo, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      exact halfConj_fenchel_ineq_lo hrho hc ha hax hlo
    · simp only [hlo, ↓reduceIte] at hres
      have hcpos : 0 ≤ c_hi :=
        Rat.le_trans (Rat.mul_nonneg hrho ha) (Rat.le_of_lt (Rat.not_le.mp hlo))
      cases b with
      | none =>
        simp only [Option.some.injEq] at hres; subst hres
        exact halfConj_fenchel_ineq_quad hrpos hc (Rat.le_trans ha hax)
      | some bVal =>
        dsimp only [hiSat] at hbx
        by_cases hhi : rho * bVal ≤ c_hi
        · simp only [hhi, ↓reduceIte, Option.some.injEq] at hres; subst hres
          exact halfConj_fenchel_ineq_hi hrho hc (Rat.le_trans ha hax) hbx hhi
        · simp only [hhi, ↓reduceIte, Option.some.injEq] at hres; subst hres
          exact halfConj_fenchel_ineq_quad hrpos hc (Rat.le_trans ha hax)

/-- Interval coordinate conjugate upper bound matching `bwen_coord_conj_hi_p`
(`bwen_checker.h:270-301`) on an interval `[v_lo, v_hi]` enclosing `X_jᵀ θ`. Evaluates only
non-empty half-lines `z ≥ 0` and `-z ≥ 0`, taking their maximum when both are non-empty. -/
@[expose] public noncomputable def coordConjHi (P : UnifiedProb) (j : Fin P.p) (v_lo v_hi : Rat) :
    Option Rat :=
  let posNonEmpty : Bool :=
    match P.hi j with
    | none => true
    | some h => decide (0 ≤ h)
  let negNonEmpty : Bool :=
    match P.lo j with
    | none => true
    | some l => decide (l ≤ 0)
  let posOpt : Option Rat :=
    if posNonEmpty then
      let aPos : Rat := match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0
      halfConjHi (v_hi - P.lamPos j) (P.rho j) aPos (P.hi j)
    else none
  let negOpt : Option Rat :=
    if negNonEmpty then
      let aNeg : Rat := match P.hi j with | none => 0 | some h => if h ≤ 0 then -h else 0
      let bNeg : Option Rat := match P.lo j with | none => none | some l => some (-l)
      halfConjHi (-v_lo - P.lamNeg j) (P.rho j) aNeg bNeg
    else none
  match posNonEmpty, negNonEmpty with
  | true, true =>
    match posOpt, negOpt with
    | some cp, some cn => some (if cp ≤ cn then cn else cp)
    | _, _ => none
  | true, false => posOpt
  | false, true => negOpt
  | false, false => none

/-- Full soundness of `coordConjHi` on any interval `[v_lo, v_hi]` containing `v`:
if `coordConjHi P j v_lo v_hi = some C`, then `ω_j^*(v) ≤ C`. -/
public theorem coordConjHi_sound (P : UnifiedProb) (j : Fin P.p) {v v_lo v_hi C : Rat}
    (hv_lo : v_lo ≤ v) (hv_hi : v ≤ v_hi)
    (hres : coordConjHi P j v_lo v_hi = some C) :
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → v * z ≤ P.penCoord j z + C := by
  let posNonEmpty : Bool := match P.hi j with | none => true | some h => decide (0 ≤ h)
  let negNonEmpty : Bool := match P.lo j with | none => true | some l => decide (l ≤ 0)
  let aPos : Rat := match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0
  let aNeg : Rat := match P.hi j with | none => 0 | some h => if h ≤ 0 then -h else 0
  let bNeg : Option Rat := match P.lo j with | none => none | some l => some (-l)
  have haPos0 : 0 ≤ aPos := by
    dsimp only [aPos]; cases P.lo j with
    | none => decide
    | some l =>
      by_cases h0 : 0 ≤ l
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]; exact Rat.le_refl
  have haNeg0 : 0 ≤ aNeg := by
    dsimp only [aNeg]; cases P.hi j with
    | none => decide
    | some h =>
      by_cases h0 : h ≤ 0
      · simp only [h0, ↓reduceIte]; exact r_neg_nonneg h0
      · simp only [h0, ↓reduceIte]; exact Rat.le_refl
  have haPos_le : ∀ z : Rat, 0 ≤ z → loSat (P.lo j) z → aPos ≤ z := by
    intro z hz hlo; dsimp only [aPos]
    cases hl : P.lo j with
    | none => exact hz
    | some l =>
      rw [hl] at hlo; dsimp only [loSat] at hlo
      by_cases h0 : 0 ≤ l
      · simp only [h0, ↓reduceIte]; exact hlo
      · simp only [h0, ↓reduceIte]; exact hz
  have haNeg_le : ∀ y : Rat, 0 ≤ y → hiSat (P.hi j) (-y) → aNeg ≤ y := by
    intro y hy hhi; dsimp only [aNeg]
    cases hh : P.hi j with
    | none => exact hy
    | some h =>
      rw [hh] at hhi; dsimp only [hiSat] at hhi
      by_cases h0 : h ≤ 0
      · simp only [h0, ↓reduceIte]
        have := Rat.neg_le_neg hhi; rwa [Rat.neg_neg] at this
      · simp only [h0, ↓reduceIte]; exact hy
  have hbNeg_sat : ∀ y : Rat, loSat (P.lo j) (-y) → hiSat bNeg y := by
    intro y hlo; dsimp only [bNeg]
    cases hl : P.lo j with
    | none => trivial
    | some l =>
      rw [hl] at hlo; dsimp only [loSat, hiSat] at hlo ⊢
      have := Rat.neg_le_neg hlo; rwa [Rat.neg_neg] at this
  have hpos_empty : posNonEmpty = false → ∀ z : Rat, 0 ≤ z → hiSat (P.hi j) z → False := by
    intro hp z hz hhi; dsimp only [posNonEmpty] at hp
    cases hh : P.hi j with
    | none => simp [hh] at hp
    | some h =>
      rw [hh] at hp hhi; dsimp only [hiSat] at hhi
      exact (of_decide_eq_false hp) (Rat.le_trans hz hhi)
  have hneg_empty : negNonEmpty = false → ∀ y : Rat, 0 ≤ y → loSat (P.lo j) (-y) → False := by
    intro hn y hy hlo; dsimp only [negNonEmpty] at hn
    cases hl : P.lo j with
    | none => simp [hl] at hn
    | some l =>
      rw [hl] at hn hlo; dsimp only [loSat] at hlo
      have hny : -y ≤ 0 := by have := Rat.neg_le_neg hy; rwa [Rat.neg_zero] at this
      exact (of_decide_eq_false hn) (Rat.le_trans hlo hny)
  have hcp_le : v - P.lamPos j ≤ v_hi - P.lamPos j := r_sub_le hv_hi Rat.le_refl
  have hcn_le : -v - P.lamNeg j ≤ -v_lo - P.lamNeg j :=
    r_sub_le (Rat.neg_le_neg hv_lo) Rat.le_refl
  refine P.coordConj_split j v C ?_ ?_
  · intro z hz hlo hhi
    unfold coordConjHi at hres
    dsimp only at hres
    cases hp : (match P.hi j with | none => true | some h => decide (0 ≤ h)) with
    | false => exact False.elim (hpos_empty hp z hz hhi)
    | true =>
      cases hn : (match P.lo j with | none => true | some l => decide (l ≤ 0)) with
      | false =>
        simp only [hp, hn, ↓reduceIte] at hres
        exact halfConjHi_sound (P.hrho j) hcp_le haPos0 hres z (haPos_le z hz hlo) hhi
      | true =>
        simp only [hp, hn, ↓reduceIte] at hres
        cases hpo : halfConjHi (v_hi - P.lamPos j) (P.rho j)
            (match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0) (P.hi j) with
        | none => simp [hpo] at hres
        | some cp =>
          cases hno : halfConjHi (-v_lo - P.lamNeg j) (P.rho j)
              (match P.hi j with | none => 0 | some h => if h ≤ 0 then -h else 0)
              (match P.lo j with | none => none | some l => some (-l)) with
          | none => simp [hpo, hno] at hres
          | some cn =>
            simp only [hpo, hno, Option.some.injEq] at hres
            have h1 := halfConjHi_sound (P.hrho j) hcp_le haPos0 hpo z (haPos_le z hz hlo) hhi
            have hle : cp ≤ C := by rw [← hres]; split; assumption; exact Rat.le_refl
            exact Rat.le_trans h1 hle
  · intro y hy hlo hhi
    unfold coordConjHi at hres
    dsimp only at hres
    cases hn : (match P.lo j with | none => true | some l => decide (l ≤ 0)) with
    | false => exact False.elim (hneg_empty hn y hy hlo)
    | true =>
      cases hp : (match P.hi j with | none => true | some h => decide (0 ≤ h)) with
      | false =>
        simp only [hp, hn, ↓reduceIte] at hres
        exact halfConjHi_sound (P.hrho j) hcn_le haNeg0 hres y
          (haNeg_le y hy hhi) (hbNeg_sat y hlo)
      | true =>
        simp only [hp, hn, ↓reduceIte] at hres
        cases hpo : halfConjHi (v_hi - P.lamPos j) (P.rho j)
            (match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0) (P.hi j) with
        | none => simp [hpo] at hres
        | some cp =>
          cases hno : halfConjHi (-v_lo - P.lamNeg j) (P.rho j)
              (match P.hi j with | none => 0 | some h => if h ≤ 0 then -h else 0)
              (match P.lo j with | none => none | some l => some (-l)) with
          | none => simp [hpo, hno] at hres
          | some cn =>
            simp only [hpo, hno, Option.some.injEq] at hres
            have h1 := halfConjHi_sound (P.hrho j) hcn_le haNeg0 hno y
              (haNeg_le y hy hhi) (hbNeg_sat y hlo)
            have hle : cn ≤ C := by
              rw [← hres]; split
              · exact Rat.le_refl
              · exact Rat.le_of_lt (Rat.not_le.mp ‹_›)
            exact Rat.le_trans h1 hle

/-- **Tier-1 `BWEN` Mixed-Precision Fast-Path Coordinate Soundness (`<= std3`):**
If `v_lo ≤ ⟨X_j, θ⟩ ≤ v_hi` (from `iv_dot_f32_enclosure`) and `coordConjHi` evaluates to `0` on
`[v_lo, v_hi]`, then `ω_j^*(X_jᵀ θ) ≤ 0` — exact Tier-1 certification without touching `X_f64`! -/
public theorem bwen_coord_conj_x32_fast_sound (P : UnifiedProb) (θ : RVec P.n) (j : Fin P.p)
    {v_lo v_hi : Rat}
    (henc : v_lo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ v_hi)
    (hzero : coordConjHi P j v_lo v_hi = some 0) :
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → P.xtVec θ j * z ≤ P.penCoord j z + 0 :=
  coordConjHi_sound P j henc.1 henc.2 hzero

/-- Block-level `BWEN` mixed-precision fast-path soundness: if every coordinate `j ∈ g` passes
`coordConjHi P j (v_lo j) (v_hi j) = some 0` on its `X_f32 + delta_j` enclosure, then
`P.BlockConjBound g (P.xtVec θ) 0`. -/
public theorem bwen_block_x32_fast_sound (P : UnifiedProb) (θ : RVec P.n) (g : Fin P.effNg)
    (v_lo v_hi : RVec P.p)
    (hkind : P.gKind g = .bwen ∨ P.gWeight g = 0)
    (henc : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      v_lo j ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ v_hi j)
    (hzero : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      coordConjHi P j (v_lo j) (v_hi j) = some 0) :
    P.BlockConjBound g (P.xtVec θ) 0 := by
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  rw [← h0sum]
  exact P.blockConj_bwen g (P.xtVec θ) (fun _ => 0) hkind fun j h1 h2 =>
    bwen_coord_conj_x32_fast_sound P θ j (henc j h1 h2) (hzero j h1 h2)

/-- **Tier-2 `GROUP_SGL` Mixed-Precision Fast-Path Soundness (`<= std3`):**
If for every `j ∈ g`, `v_lo j ≤ ⟨X_j, θ⟩ ≤ v_hi j` (from `iv_dot_f32_enclosure`), `sHi j` bounds
`max(0, v_hi j - λ_j⁺, -v_lo j - λ_j⁻)`, and `∑_{j ∈ g} (sHi j)² ≤ w_g²`, then
`Ω_g^*(X_gᵀ θ) ≤ 0` (`P.BlockConjBound g (P.xtVec θ) 0`, i.e., `= 0` whenever `0` is box-feasible)
without touching `X_f64`! -/
public theorem sgl_group_conj_x32_fast_sound (P : UnifiedProb) (θ : RVec P.n) (g : Fin P.effNg)
    (v_lo v_hi sHi : RVec P.p) (hkind : P.gKind g = .groupSgl)
    (henc : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      v_lo j ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ v_hi j)
    (hsHi : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      0 ≤ sHi j ∧ v_hi j - P.lamPos j ≤ sHi j ∧ -v_lo j - P.lamNeg j ≤ sHi j)
    (hnorm : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (sHi j)) ≤ ratSq (P.gWeight g)) :
    P.BlockConjBound g (P.xtVec θ) 0 := by
  refine P.blockConj_groupSgl_pure g (P.xtVec θ) sHi hkind (fun j h1 h2 => ?_) hnorm
  have ⟨hlo, hhi⟩ := henc j h1 h2
  have ⟨h0, hp, hn⟩ := hsHi j h1 h2
  exact ⟨h0, Rat.le_trans (r_sub_le hhi Rat.le_refl) hp,
    Rat.le_trans (r_sub_le (Rat.neg_le_neg hlo) Rat.le_refl) hn⟩

/-- **Tier-2 `ELITIST` Argmax Pruning Lemma (`<= std3`):**
For an `ELITIST` block `g` with per-coordinate soft-thresholded magnitudes `s j ∈ [s_lo j, s_hi j]`,
suppose `M_lo` is witnessed by some kept coordinate `k0 ∈ g` (`keep k0 = true ∧ M_lo ≤ s_lo k0`),
every pruned coordinate (`keep j = false`) satisfies `s_hi j ≤ M_lo`, and `uMax` upper-bounds `s k`
over ONLY the kept coordinates (`keep k = true`, recomputed in exact `f64`). Then `uMax`
upper-bounds `s j` across the ENTIRE block `g` — pruned coordinates can be safely omitted! -/
public theorem elitist_argmax_prune_sound {p : Nat} {g0 g1 : Nat}
    (s s_lo s_hi : RVec p) (keep : Fin p → Bool) {M_lo uMax : Rat}
    (henc : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → s_lo j ≤ s j ∧ s j ≤ s_hi j)
    (hwit : ∃ k0 : Fin p, g0 ≤ k0.val ∧ k0.val < g1 ∧ keep k0 = true ∧ M_lo ≤ s_lo k0)
    (hprune : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → keep j = false → s_hi j ≤ M_lo)
    (hkept : ∀ k : Fin p, g0 ≤ k.val → k.val < g1 → keep k = true → s k ≤ uMax) :
    ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → s j ≤ uMax := by
  obtain ⟨k0, hk0_1, hk0_2, hk0_keep, hk0_lo⟩ := hwit
  have hM_le : M_lo ≤ uMax :=
    Rat.le_trans hk0_lo (Rat.le_trans (henc k0 hk0_1 hk0_2).1 (hkept k0 hk0_1 hk0_2 hk0_keep))
  intro j hj1 hj2
  cases hkj : keep j with
  | true => exact hkept j hj1 hj2 hkj
  | false =>
    exact Rat.le_trans (henc j hj1 hj2).2 (Rat.le_trans (hprune j hj1 hj2 hkj) hM_le)

private theorem abs_ratSoftAsym_le_of_bounds {lp ln v s : Rat}
    (hs0 : 0 ≤ s) (hp : v - lp ≤ s) (hn : -v - ln ≤ s) :
    (ratSoftAsym lp ln v).abs ≤ s := by
  unfold ratSoftAsym
  by_cases hgt : lp < v
  · simp only [hgt, ↓reduceIte, rat_abs_eq]
    have hnn : 0 ≤ v - lp := by
      have := r_sub_le (Rat.le_of_lt hgt) (Rat.le_refl (a := lp)); rwa [Rat.sub_self] at this
    rw [ite_eq_left hnn]; exact hp
  · by_cases hlt : v < -ln
    · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq]
      have hneg : ¬(0 ≤ v + ln) := fun h => by
        have h1 := r_sub_le h (Rat.le_refl (a := ln))
        rw [Rat.sub_eq_add_neg, Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc,
          Rat.add_neg_cancel, Rat.add_zero] at h1
        exact Rat.not_le.mpr hlt h1
      rw [ite_eq_right hneg, Rat.neg_add, ← Rat.sub_eq_add_neg]; exact hn
    · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq, ite_eq_left (Rat.le_refl (a := (0 : Rat)))]
      exact hs0

/-- **Block-Level `ELITIST` Mixed-Precision Pruned Soundness (`<= std3`):**
Combines `elitist_argmax_prune_sound` with `UnifiedProb.blockConj_elitist`: pruned coordinates
(`keep j = false`) are bounded via their `X_f32 + delta_j` interval `[v_lo j, v_hi j]` below
`M_lo`, while only kept coordinates (`keep k = true`) are recomputed in exact `f64` to obtain
`uMax`, certifying `P.BlockConjBound g (P.xtVec θ) (ratSq uMax / (2 * P.gWeight g))`! -/
public theorem elitist_block_x32_pruned_sound (P : UnifiedProb) (θ : RVec P.n) (g : Fin P.effNg)
    (s_lo s_hi : RVec P.p) (keep : Fin P.p → Bool) {M_lo uMax : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g) (huMax0 : 0 ≤ uMax)
    (henc : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      s_lo j ≤ (ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.xtVec θ j)).abs ∧
      (ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.xtVec θ j)).abs ≤ s_hi j)
    (hwit : ∃ k0 : Fin P.p, P.g0 g ≤ k0.val ∧ k0.val < P.g1 g ∧ keep k0 = true ∧ M_lo ≤ s_lo k0)
    (hprune : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → keep j = false → s_hi j ≤ M_lo)
    (hkept : ∀ k : Fin P.p, P.g0 g ≤ k.val → k.val < P.g1 g → keep k = true →
      (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤ uMax) :
    P.BlockConjBound g (P.xtVec θ) (ratSq uMax / (2 * P.gWeight g)) := by
  let u : RVec P.p := fun j => ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.xtVec θ j)
  have hu_le : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → (u j).abs ≤ uMax :=
    elitist_argmax_prune_sound (fun j => (u j).abs) s_lo s_hi keep henc hwit hprune hkept
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  have hbound := P.blockConj_elitist g (P.xtVec θ) u (fun _ => 0) hkind hgw huMax0 hu_le
    fun j _ _ z _ _ => by
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      have hrho_nn : 0 ≤ (P.rho j / 2) * ratSq z :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg z)
      have hvu : -P.lamNeg j ≤ P.xtVec θ j - u j ∧ P.xtVec θ j - u j ≤ P.lamPos j := by
        dsimp only [u]; unfold ratSoftAsym
        by_cases hgt : P.lamPos j < P.xtVec θ j
        · simp only [hgt, ↓reduceIte]
          have heq : P.xtVec θ j - (P.xtVec θ j - P.lamPos j) = P.lamPos j := by
            rw [Rat.sub_eq_add_neg, r_neg_sub, Rat.sub_eq_add_neg, Rat.add_comm, Rat.add_assoc,
              Rat.neg_add_cancel, Rat.add_zero]
          rw [heq]
          exact ⟨Rat.le_trans (by have := Rat.neg_le_neg hln; rwa [Rat.neg_zero] at this) hlp,
            Rat.le_refl⟩
        · by_cases hlt : P.xtVec θ j < -P.lamNeg j
          · simp only [hgt, hlt, ↓reduceIte]
            have heq : P.xtVec θ j - (P.xtVec θ j + P.lamNeg j) = -P.lamNeg j := by
              rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc,
                Rat.add_neg_cancel, Rat.zero_add]
            rw [heq]
            exact ⟨Rat.le_refl,
              Rat.le_trans (by have := Rat.neg_le_neg hln; rwa [Rat.neg_zero] at this) hlp⟩
          · simp only [hgt, hlt, ↓reduceIte, r_sub_zero]
            exact ⟨Rat.not_lt.mp hlt, Rat.not_lt.mp hgt⟩
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      by_cases hz : 0 ≤ z
      · by_cases hz0 : z ≤ 0
        · have hzEq : z = 0 := Rat.le_antisymm hz0 hz
          subst hzEq
          simp only [ratSq, Rat.le_refl, ↓reduceIte, Rat.mul_zero, Rat.add_zero, Rat.neg_zero]
        · simp only [hz, hz0, ↓reduceIte]
          have h1 := Rat.mul_le_mul_of_nonneg_right hvu.2 hz
          rw [Rat.mul_zero, Rat.add_zero, Rat.add_zero]
          exact Rat.le_trans h1 (r_le_add_of_nn_right hrho_nn)
      · have hz' : z ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hz)
        simp only [hz, hz', ↓reduceIte]
        have hneg_vu : -(P.xtVec θ j - u j) ≤ P.lamNeg j := by
          have := Rat.neg_le_neg hvu.1; rwa [Rat.neg_neg] at this
        have h1 := Rat.mul_le_mul_of_nonneg_right hneg_vu (r_neg_nonneg hz')
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h1
        rw [Rat.mul_zero, Rat.zero_add, Rat.add_zero]
        exact Rat.le_trans h1 (r_le_add_of_nn_right hrho_nn)
  rwa [h0sum, Rat.add_zero] at hbound

/-- Helper linking an `X_f32 + delta_j` interval `[v_lo, v_hi]` directly to the upper bound
`s_hi` on `|ratSoftAsym (lamPos j) (lamNeg j) (xtVec θ j)|` for `elitist_block_x32_pruned_sound`. -/
public theorem elitist_soft_abs_hi_of_enc (P : UnifiedProb) (θ : RVec P.n) (j : Fin P.p)
    {v_lo v_hi s_hi : Rat}
    (henc : v_lo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ v_hi)
    (hs0 : 0 ≤ s_hi) (hp : v_hi - P.lamPos j ≤ s_hi) (hn : -v_lo - P.lamNeg j ≤ s_hi) :
    (ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.xtVec θ j)).abs ≤ s_hi :=
  abs_ratSoftAsym_le_of_bounds hs0
    (Rat.le_trans (r_sub_le henc.2 Rat.le_refl) hp)
    (Rat.le_trans (r_sub_le (Rat.neg_le_neg henc.1) Rat.le_refl) hn)

/-! ## 4. Master Mixed-Precision Weak Duality (`unified_weak_duality_mixed_prec`) -/

/-- **Master Mixed-Precision Weak Duality (`unified_weak_duality_mixed_prec`, `<= std3`):**
Lifts mixed-precision per-block conjugate enclosures — where blocks with `fastBlock g = true` are
certified on the Tier-1 `X_f32 + delta_j` fast path (`C_f32 g`) and remaining active/borderline
blocks (`fastBlock g = false`) are certified in exact `X_f64` (`C_f64 g`) — directly into
`BwenProbOptCertified`! -/
public theorem unified_weak_duality_mixed_prec (P : UnifiedProb)
    {β : RVec P.p} {sβ : Fin P.effNg → Rat} {θ : RVec P.n}
    {P_hi dual_fit_lo C_tot_hi D_lo gap_hi : Rat}
    (fastBlock : Fin P.effNg → Bool) (C_f32 C_f64 : Fin P.effNg → Rat)
    (hβ : P.BoxFeas β) (hsβ : P.NormBounds β sβ)
    (hPhi : P.unifiedObj β sβ ≤ P_hi)
    (hDualFit : dual_fit_lo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hFast : ∀ g : Fin P.effNg, fastBlock g = true → P.BlockConjBound g (P.xtVec θ) (C_f32 g))
    (hExact : ∀ g : Fin P.effNg, fastBlock g = false → P.BlockConjBound g (P.xtVec θ) (C_f64 g))
    (hCtot : finSum (fun g : Fin P.effNg => if fastBlock g then C_f32 g else C_f64 g) ≤ C_tot_hi)
    (hDlo : D_lo ≤ dual_fit_lo - C_tot_hi)
    (hGap : P_hi - D_lo ≤ gap_hi) :
    BwenProbOptCertified P β sβ θ P_hi D_lo gap_hi := by
  let C_mix : Fin P.effNg → Rat := fun g => if fastBlock g then C_f32 g else C_f64 g
  have hC_mix : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C_mix g) := fun g => by
    dsimp only [C_mix]
    cases hf : fastBlock g with
    | true => simp only [↓reduceIte]; exact hFast g hf
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hExact g hf
  have hDlo_exact : D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C_mix :=
    Rat.le_trans hDlo (r_sub_le hDualFit hCtot)
  refine ⟨hβ, hsβ, hPhi, hGap, ?_, ?_⟩
  · intro β' s' hβ' hs'
    have hwd := P.weak_duality hβ' hs' hC_mix
    have hDle : D_lo ≤ P.unifiedObj β' s' := Rat.le_trans hDlo_exact hwd
    have hsph := P.dual_gap_sphere hβ' hs' hC_mix
    exact ⟨Rat.le_trans (r_sub_le hPhi hDle) hGap,
      Rat.le_trans hsph (r_sub_le Rat.le_refl hDlo_exact)⟩
  · intro βstar sStar hstar hsStar hmin
    have hsph := P.dual_gap_sphere hstar hsStar hC_mix
    have hObjLe : P.unifiedObj βstar sStar ≤ P_hi := Rat.le_trans hmin hPhi
    have hDiffLe : P.unifiedObj βstar sStar - (dot P.y θ - (1 / 2) * normSq θ - finSum C_mix) ≤
        gap_hi := Rat.le_trans (r_sub_le hObjLe hDlo_exact) hGap
    have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hsph hDiffLe) (by decide : (0 : Rat) ≤ 2)
    rwa [Rat.div_def, Rat.one_mul, ← Rat.mul_assoc,
      Rat.mul_inv_cancel 2 (by decide), Rat.one_mul] at h2

/-- Multi-core sharded mixed-precision corollary: composes per-shard mixed-precision (`X_f32` fast
blocks + `X_f64` fallback blocks) into `BwenProbOptCertified` via
`unified_weak_duality_of_shards`. -/
public theorem unified_weak_duality_mixed_prec_sharded (P : UnifiedProb) {T : Nat}
    (sp : ShardPartition P.effNg T)
    {β : RVec P.p} {sβ : Fin P.effNg → Rat} {θ : RVec P.n}
    {P_hi dual_fit_lo D_lo gap_hi : Rat}
    (fastBlock : Fin P.effNg → Bool) (C_f32 C_f64 : Fin P.effNg → Rat) (shardC : Fin T → Rat)
    (hβ : P.BoxFeas β) (hsβ : P.NormBounds β sβ)
    (hPhi : P.unifiedObj β sβ ≤ P_hi)
    (hDualFit : dual_fit_lo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hFast : ∀ g : Fin P.effNg, fastBlock g = true → P.BlockConjBound g (P.xtVec θ) (C_f32 g))
    (hExact : ∀ g : Fin P.effNg, fastBlock g = false → P.BlockConjBound g (P.xtVec θ) (C_f64 g))
    (hShardSum : ∀ t : Fin T,
      rangeSum (sp.start t) (sp.stop t)
        (fun g : Fin P.effNg => if fastBlock g then C_f32 g else C_f64 g) ≤ shardC t)
    (hDlo : D_lo ≤ dual_fit_lo - finSum shardC)
    (hGap : P_hi - D_lo ≤ gap_hi) :
    BwenProbOptCertified P β sβ θ P_hi D_lo gap_hi := by
  let C_mix : Fin P.effNg → Rat := fun g => if fastBlock g then C_f32 g else C_f64 g
  have hC_mix : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C_mix g) := fun g => by
    dsimp only [C_mix]
    cases hf : fastBlock g with
    | true => simp only [↓reduceIte]; exact hFast g hf
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hExact g hf
  exact unified_weak_duality_of_shards P sp hβ hsβ hPhi hDualFit
    (fun t => ShardConjBound.of_blockBounds (fun g _ _ => hC_mix g) (hShardSum t))
    hDlo hGap

end

/-! ## 5. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 f32ToF64_sign
#assert_std3 fcvt_s_to_d_exact
#assert_std3 dot_vecScale_left
#assert_std3 pow2Z_abs
#assert_std3 scaled_dot_f32_err
#assert_std3 pow2_scale_exact
#assert_std3 halfConjHi_sound
#assert_std3 coordConjHi_sound
#assert_std3 bwen_coord_conj_x32_fast_sound
#assert_std3 bwen_block_x32_fast_sound
#assert_std3 sgl_group_conj_x32_fast_sound
#assert_std3 elitist_argmax_prune_sound
#assert_std3 elitist_block_x32_pruned_sound
#assert_std3 elitist_soft_abs_hi_of_enc
#assert_std3 unified_weak_duality_mixed_prec
#assert_std3 unified_weak_duality_mixed_prec_sharded

end LeanQbe.T.Examples.NumOpt.Spec
