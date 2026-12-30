/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.StepExportV3
public import LeanQbe.T.Examples.BRep.Ref.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# Pure Mathematical Soundness, Exact `Rat`/`Int` `S6` Semantics & `StepExportV3` Round-Trip
  (`BRep/Proofs/StepImportMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`):
1. **`stepImp_parse_fixed_s6_exact`**: Exact mathematical equivalence in `Rat` / `Int` for
   ISO 10303-21 decimal & scientific-notation real literals (exact half-away-from-zero rounding to
   `10^-6` mm + strict overflow & syntax rejection).
2. **`stepImp_parse_fixed_s6_roundtrip_stepV3`**: Exact round-trip invertibility with
   `StepExportV3`'s `S6` formatter (`stepV3FixedI64Bytes false v`) for every `|v| ≤ stepImpMaxS6`.

Companion module `BRep/Proofs/StepImportGraphMath.lean` proves items 3–5:
3. **`stepImpFindEntity_iff_mem`** & **`stepImp_index_entities_sound_and_total`**: Binary search
   exactness over sorted entity tables, strict sortedness + in-bounds payload slice soundness,
   and totality on valid framed ISO 10303-21 streams with sufficient capacity.
4. **`stepImp_extract_scene_total_and_sound`**: Complete scene extraction soundness
   (`StepImpSceneValid`) & totality from valid indexed entity graphs + sufficient output buffers.
5. **`stepImp_roundtrip_stepV3_canonical`**: `StepExportV3` → `StepImport` framing and concrete
   15-entity canonical scene round-trip (`stepImpCanonicalRoundtripBytes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Arithmetic, Digit-List & `Rat` Exact Rounding Lemmas -/

private theorem pow10_pos (n : Nat) : 0 < 10 ^ n :=
  Nat.pow_pos (by decide)

private theorem pow10_ne_zero (n : Nat) : 10 ^ n ≠ 0 :=
  Nat.ne_of_gt (pow10_pos n)

private theorem intCast_natCast_rat (n : Nat) : ((n : Int) : Rat) = (n : Rat) := rfl

private theorem natCast_rat_ne_zero {n : Nat} (hn : n ≠ 0) : (n : Rat) ≠ 0 := by
  intro h0
  have h1 : ((n : Int) : Rat) = ((0 : Int) : Rat) := h0
  have hInt : (n : Int) = 0 := Rat.intCast_inj.mp h1
  omega

private theorem natCast_rat_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  change ((0 : Int) : Rat) < ((n : Int) : Rat)
  exact Rat.intCast_lt_intCast.mpr (by omega)

private theorem natCast_rat_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  change ((0 : Int) : Rat) ≤ ((n : Int) : Rat)
  exact Rat.intCast_le_intCast.mpr (by omega)

private theorem natCast_rat_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  change ((a : Int) : Rat) ≤ ((b : Int) : Rat)
  exact Rat.intCast_le_intCast.mpr (by omega)

private theorem natCast_rat_mul (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  change (((a * b : Nat) : Int) : Rat) = ((a : Int) : Rat) * ((b : Int) : Rat)
  rw [Int.natCast_mul, Rat.intCast_mul]

private theorem natCast_rat_add (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  change (((a + b : Nat) : Int) : Rat) = ((a : Int) : Rat) + ((b : Int) : Rat)
  rw [Int.natCast_add, Rat.intCast_add]

private theorem rat_div_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem rat_num_div_den_eq (r : Rat) : (r.num : Rat) / (r.den : Rat) = r := by
  have h1 : Rat.divInt r.num r.den = r := Rat.num_divInt_den r
  rw [Rat.divInt_eq_div] at h1
  exact h1

private theorem stepImpDivPow10_eq (sig k : Nat) :
    stepImpDivPow10 sig k = sig / 10 ^ k := by
  induction k generalizing sig with
  | zero => simp [stepImpDivPow10]
  | succ k ih =>
    simp only [stepImpDivPow10, ih, Nat.div_div_eq_div_mul, Nat.pow_succ']

public theorem stepImpMulPow10Checked_ok_iff {sig k : Nat} (hSig : sig ≤ stepImpMaxS6) :
    (sig * 10 ^ k ≤ stepImpMaxS6 → stepImpMulPow10Checked sig k = some (sig * 10 ^ k)) ∧
    (sig * 10 ^ k > stepImpMaxS6 → stepImpMulPow10Checked sig k = none) := by
  induction k generalizing sig with
  | zero =>
    constructor
    · intro _; simp [stepImpMulPow10Checked]
    · intro hGt; simp at hGt; omega
  | succ k ih =>
    have hM : stepImpMaxS6 = 999999999999999999 := rfl
    have hD : stepImpMaxS6Div10 = 99999999999999999 := rfl
    have hPow : sig * 10 * 10 ^ k = sig * 10 ^ (k + 1) := by
      rw [Nat.mul_assoc, Nat.pow_succ']
    constructor
    · intro hLe
      have h10 : 10 ^ (k + 1) ≥ 10 := by
        rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 10 (pow10_pos k)
      have hS10 : sig * 10 ≤ stepImpMaxS6 :=
        Nat.le_trans (Nat.mul_le_mul_left sig h10) hLe
      have hNotGt : ¬ (sig > stepImpMaxS6Div10) := by omega
      simp only [stepImpMulPow10Checked, hNotGt, ↓reduceIte]
      rw [← hPow] at hLe ⊢
      exact (ih hS10).1 hLe
    · intro hGt
      unfold stepImpMulPow10Checked
      by_cases hBig : sig > stepImpMaxS6Div10
      · simp [hBig]
      · simp only [hBig, ↓reduceIte]
        have hS10 : sig * 10 ≤ stepImpMaxS6 := by omega
        rw [← hPow] at hGt
        exact (ih hS10).2 hGt

private theorem rat_num_div_den_of_eq {r : Rat} {a b : Nat} (hb : b > 0)
    (h : r = (a : Rat) / (b : Rat)) :
    (if r.num ≤ 0 then 0 else r.num.toNat / r.den) = a / b := by
  have hb0 : (b : Rat) ≠ 0 := natCast_rat_ne_zero (Nat.ne_of_gt hb)
  have hrDenPos : 0 < r.den := r.den_pos
  have hrDenNe : (r.den : Rat) ≠ 0 := natCast_rat_ne_zero (Nat.ne_of_gt hrDenPos)
  have hNumDen : (r.num : Rat) / (r.den : Rat) = (a : Rat) / (b : Rat) := by
    rw [rat_num_div_den_eq, h]
  have hCrossRat : (r.num : Rat) * (b : Rat) = (a : Rat) * (r.den : Rat) := by
    have h1 := congrArg (fun x => x * (b : Rat) * (r.den : Rat)) hNumDen
    grind
  have hCrossInt : r.num * (b : Int) = (a : Int) * (r.den : Int) := by
    have hCast : ((r.num * (b : Int) : Int) : Rat) = (((a : Int) * (r.den : Int) : Int) : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_mul]; exact hCrossRat
    exact Rat.intCast_inj.mp hCast
  by_cases hle : r.num ≤ 0
  · simp only [hle, ↓reduceIte]
    have hProdLe : r.num * (b : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg b)
    have hAR : (a : Int) * (r.den : Int) ≤ 0 := hCrossInt ▸ hProdLe
    have ha0 : a = 0 := by
      by_cases ha : a = 0
      · exact ha
      · have hpos : (0 : Int) < (a : Int) * (r.den : Int) :=
          Int.mul_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero ha)) (Int.natCast_pos.mpr hrDenPos)
        omega
    simp [ha0]
  · simp only [hle, ↓reduceIte]
    have hNatEq : r.num.toNat * b = a * r.den := by
      have : ((r.num.toNat * b : Nat) : Int) = ((a * r.den : Nat) : Int) := by
        simp only [Int.natCast_mul]
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ r.num)]
        exact hCrossInt
      exact Int.ofNat.inj this
    have h1 : (r.num.toNat * b) / (r.den * b) = r.num.toNat / r.den :=
      Nat.mul_div_mul_right r.num.toNat r.den hb
    have h2 : (a * r.den) / (b * r.den) = a / b :=
      Nat.mul_div_mul_right a b hrDenPos
    rw [← h1, hNatEq, Nat.mul_comm r.den b, h2]

public theorem stepImpRoundHalfAwayNat_div (a b : Nat) (hb : b > 0) :
    stepImpRoundHalfAwayNat ((a : Rat) / (b : Rat)) =
      (2 * a * 1000000 + b) / (2 * b) := by
  unfold stepImpRoundHalfAwayNat
  have hb0 : (b : Rat) ≠ 0 := natCast_rat_ne_zero (Nat.ne_of_gt hb)
  have hEq : (a : Rat) / (b : Rat) * (1000000 : Rat) + (1 : Rat) / (2 : Rat) =
      ((2 * a * 1000000 + b : Nat) : Rat) / ((2 * b : Nat) : Rat) := by
    rw [natCast_rat_add, natCast_rat_mul, natCast_rat_mul, natCast_rat_mul]
    grind
  exact rat_num_div_den_of_eq (by omega : 2 * b > 0) hEq

public theorem stepImpRoundHalfAwayNat_shift_zero (sig p tail : Nat)
    (htail : tail < 10 ^ p) (hp : p > 0) :
    stepImpRoundHalfAwayNat (((sig * 10 ^ p + tail : Nat) : Rat) / ((10 ^ (p + 6) : Nat) : Rat)) =
      sig + (if tail / 10 ^ (p - 1) ≥ 5 then 1 else 0) := by
  rw [stepImpRoundHalfAwayNat_div _ _ (pow10_pos (p + 6))]
  have hPow6 : 10 ^ (p + 6) = 10 ^ p * 1000000 := by rw [Nat.pow_add]
  have hNum : 2 * (sig * 10 ^ p + tail) * 1000000 + 10 ^ (p + 6) =
      (2 * (sig * 10 ^ p + tail) + 10 ^ p) * 1000000 := by
    rw [hPow6]; omega
  have hDen : 2 * 10 ^ (p + 6) = (2 * 10 ^ p) * 1000000 := by
    rw [hPow6]; omega
  rw [hNum, hDen, Nat.mul_div_mul_right _ _ (by decide : 0 < 1000000)]
  have hSplit : 2 * (sig * 10 ^ p + tail) + 10 ^ p =
      (2 * 10 ^ p) * sig + (2 * tail + 10 ^ p) := by
    have hM2 : (2 * 10 ^ p) * sig = 2 * (sig * 10 ^ p) := by
      rw [Nat.mul_assoc, Nat.mul_comm (10 ^ p) sig]
    omega
  rw [hSplit, Nat.mul_add_div (by have := pow10_pos p; omega)]
  have hP1 : 10 ^ p = 10 ^ (p - 1) * 10 := by
    cases p with
    | zero => omega
    | succ q => simp [Nat.pow_succ]
  have hPosP1 : 0 < 10 ^ (p - 1) := pow10_pos (p - 1)
  have hDivMod : tail = (tail / 10 ^ (p - 1)) * 10 ^ (p - 1) + tail % 10 ^ (p - 1) :=
    (Nat.div_add_mod' tail (10 ^ (p - 1))).symm
  have hRemLt : tail % 10 ^ (p - 1) < 10 ^ (p - 1) := Nat.mod_lt tail hPosP1
  by_cases h5 : tail / 10 ^ (p - 1) ≥ 5
  · simp only [h5, ↓reduceIte]
    have hT : tail ≥ 5 * 10 ^ (p - 1) := by
      have := Nat.mul_le_mul_right (10 ^ (p - 1)) h5; omega
    have hGe : 2 * tail + 10 ^ p ≥ 2 * 10 ^ p := by rw [hP1]; omega
    have hSub : 2 * tail + 10 ^ p = (2 * 10 ^ p) * 1 + (2 * tail - 10 ^ p) := by omega
    rw [hSub, Nat.mul_add_div (by have := pow10_pos p; omega),
      Nat.div_eq_of_lt (by omega : 2 * tail - 10 ^ p < 2 * 10 ^ p), Nat.add_zero]
  · simp only [h5, ↓reduceIte]
    have hD4 : tail / 10 ^ (p - 1) ≤ 4 := by omega
    have hT : tail < 5 * 10 ^ (p - 1) := by
      have := Nat.mul_le_mul_right (10 ^ (p - 1)) hD4; omega
    have hLt : 2 * tail + 10 ^ p < 2 * 10 ^ p := by rw [hP1]; omega
    rw [Nat.div_eq_of_lt hLt, Nat.add_zero]

public theorem stepImpRoundHalfAwayNat_shift_neg (sig k p tail : Nat)
    (hk : k > 0) (htail : tail < 10 ^ p) :
    stepImpRoundHalfAwayNat
      (((sig * 10 ^ p + tail : Nat) : Rat) / ((10 ^ (p + k + 6) : Nat) : Rat)) =
      sig / 10 ^ k + (if (sig / 10 ^ (k - 1)) % 10 ≥ 5 then 1 else 0) := by
  have hPow : 10 ^ (p + k + 6) = 10 ^ (p + k) * 1000000 := by rw [Nat.pow_add]
  rw [stepImpRoundHalfAwayNat_div _ _ (pow10_pos (p + k + 6))]
  have hNum : 2 * (sig * 10 ^ p + tail) * 1000000 + 10 ^ (p + k + 6) =
      (2 * (sig * 10 ^ p + tail) + 10 ^ (p + k)) * 1000000 := by
    rw [hPow]; omega
  have hDen : 2 * 10 ^ (p + k + 6) = (2 * 10 ^ (p + k)) * 1000000 := by
    rw [hPow]; omega
  rw [hNum, hDen, Nat.mul_div_mul_right _ _ (by decide : 0 < 1000000)]
  have hPkPos : 0 < 10 ^ (p + k) := pow10_pos (p + k)
  have hK1 : 10 ^ k = 10 ^ (k - 1) * 10 := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.pow_succ]
  have hSigDecomp : sig = (sig / 10 ^ k) * 10 ^ k + sig % 10 ^ k :=
    (Nat.div_add_mod' sig (10 ^ k)).symm
  have hRemDecomp : sig % 10 ^ k =
      ((sig / 10 ^ (k - 1)) % 10) * 10 ^ (k - 1) + sig % 10 ^ (k - 1) := by
    have h1 : (sig % 10 ^ k) / 10 ^ (k - 1) = (sig / 10 ^ (k - 1)) % 10 := by
      rw [hK1, Nat.mod_mul_right_div_self]
    have h2 : (sig % 10 ^ k) % 10 ^ (k - 1) = sig % 10 ^ (k - 1) := by
      rw [hK1, Nat.mod_mul_right_mod]
    have h3 := (Nat.div_add_mod' (sig % 10 ^ k) (10 ^ (k - 1))).symm
    rw [h1, h2] at h3; exact h3
  have hPowPK : 10 ^ (p + k) = 10 ^ k * 10 ^ p := by rw [Nat.pow_add, Nat.mul_comm]
  have hPowPK1 : 10 ^ (p + k) = 10 * (10 ^ (k - 1) * 10 ^ p) := by
    rw [hPowPK, hK1, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ p), ← Nat.mul_assoc,
      Nat.mul_comm _ 10]
  have hRemSmall : sig % 10 ^ (k - 1) < 10 ^ (k - 1) := Nat.mod_lt sig (pow10_pos (k - 1))
  have hTailBig : (sig % 10 ^ (k - 1)) * 10 ^ p + tail < 10 ^ (k - 1) * 10 ^ p := by
    have h1 : (sig % 10 ^ (k - 1) + 1) * 10 ^ p ≤ 10 ^ (k - 1) * 10 ^ p :=
      Nat.mul_le_mul_right (10 ^ p) hRemSmall
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hS : sig * 10 ^ p = (sig / 10 ^ k) * 10 ^ (p + k) + (sig % 10 ^ k) * 10 ^ p := by
    calc sig * 10 ^ p
        = ((sig / 10 ^ k) * 10 ^ k + sig % 10 ^ k) * 10 ^ p := by rw [← hSigDecomp]
      _ = (sig / 10 ^ k) * (10 ^ k * 10 ^ p) + (sig % 10 ^ k) * 10 ^ p := by
          rw [Nat.add_mul, Nat.mul_assoc]
      _ = (sig / 10 ^ k) * 10 ^ (p + k) + (sig % 10 ^ k) * 10 ^ p := by rw [← hPowPK]
  have hSplit : 2 * (sig * 10 ^ p + tail) + 10 ^ (p + k) =
      (2 * 10 ^ (p + k)) * (sig / 10 ^ k) +
        (2 * ((sig % 10 ^ k) * 10 ^ p + tail) + 10 ^ (p + k)) := by
    rw [hS]
    have hM2 : (2 * 10 ^ (p + k)) * (sig / 10 ^ k) = 2 * ((sig / 10 ^ k) * 10 ^ (p + k)) := by
      rw [Nat.mul_assoc, Nat.mul_comm (10 ^ (p + k)) (sig / 10 ^ k)]
    omega
  rw [hSplit, Nat.mul_add_div (by omega : 0 < 2 * 10 ^ (p + k))]
  have hSub : (sig % 10 ^ k) * 10 ^ p + tail =
      ((sig / 10 ^ (k - 1)) % 10) * (10 ^ (k - 1) * 10 ^ p) +
        ((sig % 10 ^ (k - 1)) * 10 ^ p + tail) := by
    calc (sig % 10 ^ k) * 10 ^ p + tail
        = (((sig / 10 ^ (k - 1)) % 10) * 10 ^ (k - 1) + sig % 10 ^ (k - 1)) * 10 ^ p + tail := by
          rw [← hRemDecomp]
      _ = ((sig / 10 ^ (k - 1)) % 10) * (10 ^ (k - 1) * 10 ^ p) +
            ((sig % 10 ^ (k - 1)) * 10 ^ p + tail) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  by_cases h5 : (sig / 10 ^ (k - 1)) % 10 ≥ 5
  · simp only [h5, ↓reduceIte]
    have h1 : ((sig / 10 ^ (k - 1)) % 10) * (10 ^ (k - 1) * 10 ^ p) ≥
        5 * (10 ^ (k - 1) * 10 ^ p) := Nat.mul_le_mul_right _ h5
    have hGe : 2 * ((sig % 10 ^ k) * 10 ^ p + tail) + 10 ^ (p + k) ≥ 2 * 10 ^ (p + k) := by
      rw [hSub, hPowPK1]; omega
    have hR : sig % 10 ^ k < 10 ^ k := Nat.mod_lt sig (pow10_pos k)
    have h1b : (sig % 10 ^ k + 1) * 10 ^ p ≤ 10 ^ k * 10 ^ p :=
      Nat.mul_le_mul_right (10 ^ p) hR
    rw [Nat.add_mul, Nat.one_mul, ← hPowPK] at h1b
    have hSubQ : 2 * ((sig % 10 ^ k) * 10 ^ p + tail) + 10 ^ (p + k) =
        (2 * 10 ^ (p + k)) * 1 + (2 * ((sig % 10 ^ k) * 10 ^ p + tail) - 10 ^ (p + k)) := by
      omega
    rw [hSubQ, Nat.mul_add_div (by omega : 0 < 2 * 10 ^ (p + k)),
      Nat.div_eq_of_lt (by omega : 2 * ((sig % 10 ^ k) * 10 ^ p + tail) - 10 ^ (p + k) <
        2 * 10 ^ (p + k)), Nat.add_zero]
  · simp only [h5, ↓reduceIte]
    have hLe4 : (sig / 10 ^ (k - 1)) % 10 ≤ 4 := by omega
    have h1 : ((sig / 10 ^ (k - 1)) % 10) * (10 ^ (k - 1) * 10 ^ p) ≤
        4 * (10 ^ (k - 1) * 10 ^ p) := Nat.mul_le_mul_right _ hLe4
    have hLt : 2 * ((sig % 10 ^ k) * 10 ^ p + tail) + 10 ^ (p + k) < 2 * 10 ^ (p + k) := by
      rw [hSub, hPowPK1]; omega
    rw [Nat.div_eq_of_lt hLt, Nat.add_zero]

public theorem stepImpRoundHalfAwayNat_shift_pos (sig sh : Nat) :
    stepImpRoundHalfAwayNat (((sig * 10 ^ sh : Nat) : Rat) / ((1000000 : Nat) : Rat)) =
      sig * 10 ^ sh := by
  rw [stepImpRoundHalfAwayNat_div _ _ (by decide : 0 < 1000000)]
  have h : 2 * (sig * 10 ^ sh) * 1000000 + 1000000 =
      (2 * 1000000) * (sig * 10 ^ sh) + 1000000 := by omega
  rw [h, Nat.mul_add_div (by decide : 0 < 2 * 1000000)]
  simp

public theorem stepImpRoundHalfAwayS6_of_nonneg {q : Rat} (hq : 0 ≤ q) (neg : Bool) :
    stepImpRoundHalfAwayS6 (if neg then -q else q) =
      let m := stepImpRoundHalfAwayNat q
      if neg && m != 0 then -(m : Int) else (m : Int) := by
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    unfold stepImpRoundHalfAwayS6
    have hnot : ¬ (q < 0) := by grind
    simp [hnot]
  · simp only [↓reduceIte, Bool.true_and]
    unfold stepImpRoundHalfAwayS6
    by_cases hq0 : q = 0
    · subst hq0
      have hm0 : stepImpRoundHalfAwayNat (0 : Rat) = 0 := by
        have h := stepImpRoundHalfAwayNat_div 0 1 (by decide)
        have h01 : ((0 : Nat) : Rat) / ((1 : Nat) : Rat) = (0 : Rat) := by grind
        rw [h01] at h; simpa using h
      simp [hm0]
    · have hlt : -q < 0 := by grind
      have hnn : -(-q) = q := Rat.neg_neg q
      simp only [hlt, ↓reduceIte, hnn]
      cases hm : stepImpRoundHalfAwayNat q with
      | zero => simp
      | succ n => simp

/-! ## 2. Scanner Exactness & `stepImp_parse_fixed_s6_exact` -/

public def StepImpScanInv (st : StepImpRealScan) (nFrac : Nat) (totalVal : Nat) : Prop :=
  st.sigLen ≤ 18 ∧
  (st.sigLen = 0 → st.sig = 0 ∧ totalVal = 0 ∧ st.extra = 0) ∧
  (st.sigLen > 0 → 10 ^ (st.sigLen - 1) ≤ st.sig ∧ st.sig < 10 ^ st.sigLen) ∧
  (st.extra = 0 → st.roundDg = 0) ∧
  (st.extra > 0 → st.sigLen = 18) ∧
  (st.sigLen > 0 → st.lsdExp = (st.extra : Int) - (nFrac : Int)) ∧
  ∃ tail : Nat,
    tail < 10 ^ st.extra ∧
    totalVal = st.sig * 10 ^ st.extra + tail ∧
    (st.extra > 0 → st.roundDg = tail / 10 ^ (st.extra - 1))

public theorem stepImpScanInv_step_int {st : StepImpRealScan} {tot dg : Nat}
    (hInv : StepImpScanInv st 0 tot) (hDg : dg < 10) :
    let st' : StepImpRealScan :=
      if st.sigLen == 0 then
        if dg != 0 then
          { st with
            pos := st.pos + 1, intDigits := st.intDigits + 1,
            sig := dg, sigLen := 1, lsdExp := 0 }
        else { st with pos := st.pos + 1, intDigits := st.intDigits + 1 }
      else if st.sigLen < 18 then
        { st with
          pos := st.pos + 1, intDigits := st.intDigits + 1,
          sig := st.sig * 10 + dg, sigLen := st.sigLen + 1 }
      else
        { st with
          pos := st.pos + 1, intDigits := st.intDigits + 1,
          roundDg := if st.extra == 0 then dg else st.roundDg,
          extra := st.extra + 1, lsdExp := st.lsdExp + 1 }
    StepImpScanInv st' 0 (tot * 10 + dg) := by
  dsimp only
  unfold StepImpScanInv
  rcases hInv with ⟨hLen, hZero, hPos, hRd0, hExt, hExp, tail, hTailLt, hTot, hRd⟩
  by_cases hSL0 : st.sigLen = 0
  · have hEq0 : (st.sigLen == 0) = true := by simp [hSL0]
    rcases hZero hSL0 with ⟨hS0, hT0, hE0⟩
    by_cases hD0 : dg = 0
    · simp only [hEq0, ↓reduceIte, hD0, bne_self_eq_false, Bool.false_eq_true]
      exact ⟨by omega, fun _ => ⟨hS0, by omega, hE0⟩, fun h => by omega,
        fun _ => hRd0 hE0, fun h => by omega, fun h => by omega,
        0, pow10_pos st.extra, by simp [hS0, hT0], fun h => by omega⟩
    · have hDne : (dg != 0) = true := by cases dg with | zero => contradiction | succ _ => rfl
      simp only [hEq0, hDne, ↓reduceIte]
      exact ⟨by decide, fun h => by omega, fun _ => ⟨by omega, by omega⟩,
        fun _ => hRd0 hE0, fun h => by omega, fun _ => by rw [hE0]; omega,
        0, by simp [hE0], by simp [hT0, hE0], fun h => by omega⟩
  · have hEq0 : (st.sigLen == 0) = false := by simp [hSL0]
    by_cases hLt18 : st.sigLen < 18
    · have hE0 : st.extra = 0 := by
        by_cases hne : st.extra = 0
        · exact hne
        · exact absurd (hExt (Nat.pos_of_ne_zero hne)) (by omega)
      have hTail0 : tail = 0 := by simp [hE0] at hTailLt; omega
      have hTotS : tot = st.sig := by simpa [hE0, hTail0] using hTot
      rcases hPos (Nat.pos_of_ne_zero hSL0) with ⟨hLo, hHi⟩
      simp only [hEq0, Bool.false_eq_true, ↓reduceIte, hLt18]
      refine ⟨by omega, fun h => by omega, ?_, fun _ => hRd0 hE0, fun h => by omega,
        fun _ => by have := hExp (Nat.pos_of_ne_zero hSL0); simpa [hE0] using this,
        0, by simp [hE0], by simp [hE0, hTotS], fun h => by omega⟩
      intro _
      have hPow1 : 10 ^ st.sigLen = 10 ^ (st.sigLen - 1) * 10 := by
        cases h : st.sigLen with
        | zero => omega
        | succ m => simp [Nat.pow_succ]
      have hPow2 : 10 ^ (st.sigLen + 1) = 10 ^ st.sigLen * 10 := Nat.pow_succ 10 st.sigLen
      exact ⟨by rw [Nat.add_sub_cancel, hPow1]; omega, by rw [hPow2]; omega⟩
    · have hSL18 : st.sigLen = 18 := by omega
      simp only [hEq0, Bool.false_eq_true, ↓reduceIte, hLt18]
      refine ⟨by omega, fun h => by omega, fun _ => hPos (by omega),
        fun h => by omega, fun _ => hSL18, fun _ => by have := hExp (by omega); omega,
        tail * 10 + dg, ?_, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [hTot, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc]
      · intro _
        by_cases hE0 : st.extra = 0
        · have hTail0 : tail = 0 := by simp [hE0] at hTailLt; omega
          simp [hE0, hTail0]
        · have hEne : (st.extra == 0) = false := by simp [hE0]
          simp only [hEne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          have hP : 10 ^ st.extra = 10 ^ (st.extra - 1) * 10 := by
            cases h : st.extra with
            | zero => omega
            | succ m => simp [Nat.pow_succ]
          rw [hRd (Nat.pos_of_ne_zero hE0), hP, Nat.mul_comm (10 ^ (st.extra - 1)) 10,
            ← Nat.div_div_eq_div_mul, Nat.mul_comm tail 10, Nat.mul_add_div (by decide : 0 < 10),
            Nat.div_eq_of_lt hDg, Nat.add_zero]

public theorem stepImpScanInv_step_frac {st : StepImpRealScan} {nFrac tot dg : Nat}
    (hInv : StepImpScanInv st nFrac tot) (hDg : dg < 10) :
    let fp' : Int := (nFrac : Int) + 1
    let st' : StepImpRealScan :=
      if st.sigLen == 0 then
        if dg != 0 then
          { st with pos := st.pos + 1, sig := dg, sigLen := 1, lsdExp := -fp' }
        else { st with pos := st.pos + 1 }
      else if st.sigLen < 18 then
        { st with
          pos := st.pos + 1, sig := st.sig * 10 + dg,
          sigLen := st.sigLen + 1, lsdExp := st.lsdExp - 1 }
      else
        { st with
          pos := st.pos + 1,
          roundDg := if st.extra == 0 then dg else st.roundDg,
          extra := st.extra + 1 }
    StepImpScanInv st' (nFrac + 1) (tot * 10 + dg) := by
  dsimp only
  unfold StepImpScanInv
  rcases hInv with ⟨hLen, hZero, hPos, hRd0, hExt, hExp, tail, hTailLt, hTot, hRd⟩
  by_cases hSL0 : st.sigLen = 0
  · have hEq0 : (st.sigLen == 0) = true := by simp [hSL0]
    rcases hZero hSL0 with ⟨hS0, hT0, hE0⟩
    by_cases hD0 : dg = 0
    · simp only [hEq0, ↓reduceIte, hD0, bne_self_eq_false, Bool.false_eq_true]
      exact ⟨by omega, fun _ => ⟨hS0, by omega, hE0⟩, fun h => by omega,
        fun _ => hRd0 hE0, fun h => by omega, fun h => by omega,
        0, pow10_pos st.extra, by simp [hS0, hT0], fun h => by omega⟩
    · have hDne : (dg != 0) = true := by cases dg with | zero => contradiction | succ _ => rfl
      simp only [hEq0, hDne, ↓reduceIte]
      exact ⟨by decide, fun h => by omega, fun _ => ⟨by omega, by omega⟩,
        fun _ => hRd0 hE0, fun h => by omega, fun _ => by rw [hE0]; omega,
        0, by simp [hE0], by simp [hT0, hE0], fun h => by omega⟩
  · have hEq0 : (st.sigLen == 0) = false := by simp [hSL0]
    by_cases hLt18 : st.sigLen < 18
    · have hE0 : st.extra = 0 := by
        by_cases hne : st.extra = 0
        · exact hne
        · exact absurd (hExt (Nat.pos_of_ne_zero hne)) (by omega)
      have hTail0 : tail = 0 := by simp [hE0] at hTailLt; omega
      have hTotS : tot = st.sig := by simpa [hE0, hTail0] using hTot
      rcases hPos (Nat.pos_of_ne_zero hSL0) with ⟨hLo, hHi⟩
      simp only [hEq0, Bool.false_eq_true, ↓reduceIte, hLt18]
      refine ⟨by omega, fun h => by omega, ?_, fun _ => hRd0 hE0, fun h => by omega,
        fun _ => by have := hExp (Nat.pos_of_ne_zero hSL0); omega,
        0, by simp [hE0], by simp [hE0, hTotS], fun h => by omega⟩
      intro _
      have hPow1 : 10 ^ st.sigLen = 10 ^ (st.sigLen - 1) * 10 := by
        cases h : st.sigLen with
        | zero => omega
        | succ m => simp [Nat.pow_succ]
      have hPow2 : 10 ^ (st.sigLen + 1) = 10 ^ st.sigLen * 10 := Nat.pow_succ 10 st.sigLen
      exact ⟨by rw [Nat.add_sub_cancel, hPow1]; omega, by rw [hPow2]; omega⟩
    · have hSL18 : st.sigLen = 18 := by omega
      simp only [hEq0, Bool.false_eq_true, ↓reduceIte, hLt18]
      refine ⟨by omega, fun h => by omega, fun _ => hPos (by omega),
        fun h => by omega, fun _ => hSL18, fun _ => by have := hExp (by omega); omega,
        tail * 10 + dg, ?_, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [hTot, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc]
      · intro _
        by_cases hE0 : st.extra = 0
        · have hTail0 : tail = 0 := by simp [hE0] at hTailLt; omega
          simp [hE0, hTail0]
        · have hEne : (st.extra == 0) = false := by simp [hE0]
          simp only [hEne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          have hP : 10 ^ st.extra = 10 ^ (st.extra - 1) * 10 := by
            cases h : st.extra with
            | zero => omega
            | succ m => simp [Nat.pow_succ]
          rw [hRd (Nat.pos_of_ne_zero hE0), hP, Nat.mul_comm (10 ^ (st.extra - 1)) 10,
            ← Nat.div_div_eq_div_mul, Nat.mul_comm tail 10, Nat.mul_add_div (by decide : 0 < 10),
            Nat.div_eq_of_lt hDg, Nat.add_zero]

private theorem pow10Rat_eq_div_of_sub {e : Int} {p q : Nat} (h : e = (p : Int) - (q : Int)) :
    stepImpPow10Rat e = ((10 ^ p : Nat) : Rat) / ((10 ^ q : Nat) : Rat) := by
  unfold stepImpPow10Rat
  have hQNe : ((10 ^ q : Nat) : Rat) ≠ 0 := natCast_rat_ne_zero (pow10_ne_zero q)
  split
  · rename_i hge
    have hNat : e.toNat + q = p := by omega
    have hProd : ((10 ^ e.toNat : Nat) : Rat) * ((10 ^ q : Nat) : Rat) =
      ((10 ^ p : Nat) : Rat) := by
      rw [← natCast_rat_mul, ← Nat.pow_add, hNat]
    grind
  · rename_i hlt
    have hNat : (-e).toNat + p = q := by omega
    have hENe : ((10 ^ (-e).toNat : Nat) : Rat) ≠ 0 := natCast_rat_ne_zero (pow10_ne_zero _)
    have hProd : ((10 ^ (-e).toNat : Nat) : Rat) * ((10 ^ p : Nat) : Rat) =
      ((10 ^ q : Nat) : Rat) := by
      rw [← natCast_rat_mul, ← Nat.pow_add, hNat]
    grind

/-- **[HEADLINE MATH 1: Exact `Rat` / `Int` `S6` Real-Literal Equivalence]**
Given any `StepImpScanInv st nFrac magNum` produced by scanning decimal digits of an ISO 10303-21
real literal with sign `neg` and bounded exponent `eVal`, the pure-GPR shift + round step computes
the EXACT mathematically rounded value
`stepImpRoundHalfAwayS6 ((if neg then -1 else 1) * magNum * 10^(eVal - nFrac))` whenever the
rounded magnitude is `≤ stepImpMaxS6`, and rejects (`none`) iff it overflows `stepImpMaxS6`. -/
public theorem stepImp_parse_fixed_s6_exact
    {st : StepImpRealScan} {nFrac magNum : Nat} {eVal : Int} {neg : Bool}
    (hInv : StepImpScanInv st nFrac magNum) :
    let q : Rat :=
      let m := (magNum : Rat) * stepImpPow10Rat (eVal - (nFrac : Int))
      if neg then -m else m
    let rExact : Int := stepImpRoundHalfAwayS6 q
    let res : Option Int :=
      if st.sigLen == 0 then some 0
      else
        let shift : Int := st.lsdExp + eVal + 6
        let magOpt : Option Nat :=
          if shift > 0 then
            if st.sigLen == 18 || shift > 18 then none
            else stepImpMulPow10Checked st.sig shift.toNat
          else if shift == 0 then
            if st.roundDg ≥ 5 then
              if st.sig ≥ stepImpMaxS6 then none else some (st.sig + 1)
            else some st.sig
          else
            let k := (-shift).toNat
            if k ≥ 19 then some 0
            else
              let s := stepImpDivPow10 st.sig (k - 1)
              let qd := s / 10
              let rem := s % 10
              some (if rem ≥ 5 then qd + 1 else qd)
        magOpt.map fun (mag : Nat) => if neg && mag != 0 then -(mag : Int) else (mag : Int)
    (rExact.natAbs ≤ stepImpMaxS6 → res = some rExact) ∧
    (rExact.natAbs > stepImpMaxS6 → res = none) := by
  intro q rExact res
  rcases hInv with ⟨hLen, hZero, hPos, hRd0, hExt, hExp, tail, hTailLt, hTot, hRd⟩
  have hM : stepImpMaxS6 = 999999999999999999 := rfl
  let magRat : Rat := (magNum : Rat) * stepImpPow10Rat (eVal - (nFrac : Int))
  have hMagNn : 0 ≤ magRat := by
    have h1 : (0 : Rat) ≤ (magNum : Rat) := natCast_rat_nonneg magNum
    have h2 : (0 : Rat) ≤ stepImpPow10Rat (eVal - (nFrac : Int)) := by
      unfold stepImpPow10Rat
      split
      · exact natCast_rat_nonneg _
      · exact Rat.le_of_lt (rat_div_pos_of_pos (by decide) (natCast_rat_pos (pow10_pos _)))
    exact Rat.mul_nonneg h1 h2
  have hRExactEq : rExact =
      let m := stepImpRoundHalfAwayNat magRat
      if neg && m != 0 then -(m : Int) else (m : Int) :=
    stepImpRoundHalfAwayS6_of_nonneg hMagNn neg
  by_cases hSL0 : st.sigLen = 0
  · rcases hZero hSL0 with ⟨_, hM0, _⟩
    have hq0 : magRat = 0 := by simp [magRat, hM0]
    have hm0 : stepImpRoundHalfAwayNat magRat = 0 := by
      rw [hq0]
      have h := stepImpRoundHalfAwayNat_div 0 1 (by decide)
      have h01 : ((0 : Nat) : Rat) / ((1 : Nat) : Rat) = (0 : Rat) := by grind
      rw [h01] at h; simpa using h
    have hR0 : rExact = 0 := by simp [hRExactEq, hm0]
    have hRes0 : res = some 0 := by simp [res, hSL0]
    exact ⟨fun _ => by rw [hRes0, hR0], fun hGt => by rw [hR0] at hGt; simp at hGt⟩
  · have hSLPos : st.sigLen > 0 := Nat.pos_of_ne_zero hSL0
    rcases hPos hSLPos with ⟨hSigLo, hSigHi⟩
    have hExpEq : st.lsdExp = (st.extra : Int) - (nFrac : Int) := hExp hSLPos
    have hSigLeMax : st.sig ≤ stepImpMaxS6 := by
      have h18 : 10 ^ st.sigLen ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) hLen
      omega
    let shift : Int := st.lsdExp + eVal + 6
    by_cases hShPos : shift > 0
    · by_cases hBig : st.sigLen = 18 ∨ shift > 18
      · have hPowRel := pow10Rat_eq_div_of_sub (e := eVal - (nFrac : Int))
          (p := shift.toNat) (q := st.extra + 6) (by omega)
        have hMagGe : ((10 ^ 18 : Nat) : Rat) / (1000000 : Rat) ≤ magRat := by
          have hTGe : st.sig * 10 ^ st.extra ≤ magNum := by omega
          have hPow6 : 10 ^ (st.extra + 6) = 10 ^ st.extra * 1000000 := by rw [Nat.pow_add]
          have h10_18 : 10 ^ 18 ≤ st.sig * 10 ^ shift.toNat := by
            rcases hBig with h18 | hSh18
            · rw [h18] at hSigLo
              have h1 : 10 ^ 1 ≤ 10 ^ shift.toNat := Nat.pow_le_pow_right (by decide) (by omega)
              have h2 := Nat.mul_le_mul hSigLo h1
              simpa [← Nat.pow_add] using h2
            · have hSig1 : 1 ≤ st.sig := Nat.le_trans (pow10_pos _) hSigLo
              have h1 : 10 ^ 18 ≤ 10 ^ shift.toNat := Nat.pow_le_pow_right (by decide) (by omega)
              calc 10 ^ 18 = 1 * 10 ^ 18 := (Nat.one_mul _).symm
                _ ≤ st.sig * 10 ^ shift.toNat := Nat.mul_le_mul hSig1 h1
          have hStep : ((10 ^ 18 : Nat) : Rat) * ((10 ^ st.extra : Nat) : Rat) ≤
              (magNum : Rat) * ((10 ^ shift.toNat : Nat) : Rat) := by
            rw [← natCast_rat_mul, ← natCast_rat_mul]
            apply natCast_rat_le
            calc 10 ^ 18 * 10 ^ st.extra
                ≤ (st.sig * 10 ^ shift.toNat) * 10 ^ st.extra :=
                  Nat.mul_le_mul_right _ h10_18
              _ = (st.sig * 10 ^ st.extra) * 10 ^ shift.toNat := by
                  rw [Nat.mul_right_comm]
              _ ≤ magNum * 10 ^ shift.toNat := Nat.mul_le_mul_right _ hTGe
          have hEPos : (0 : Rat) < ((10 ^ st.extra : Nat) : Rat) := natCast_rat_pos (pow10_pos _)
          have h6Eq : ((1000000 : Nat) : Rat) = (1000000 : Rat) := by rfl
          have hDenPos : (0 : Rat) < ((10 ^ st.extra : Nat) : Rat) * (1000000 : Rat) :=
            Rat.mul_pos hEPos (by decide)
          have hInvPos : (0 : Rat) ≤ (((10 ^ st.extra : Nat) : Rat) * (1000000 : Rat))⁻¹ :=
            Rat.le_of_lt (Rat.inv_pos.mpr hDenPos)
          have hDivLe := Rat.mul_le_mul_of_nonneg_right hStep hInvPos
          have hLhs : ((10 ^ 18 : Nat) : Rat) * ((10 ^ st.extra : Nat) : Rat) *
              (((10 ^ st.extra : Nat) : Rat) * (1000000 : Rat))⁻¹ =
              ((10 ^ 18 : Nat) : Rat) / (1000000 : Rat) := by
            have hENe : ((10 ^ st.extra : Nat) : Rat) ≠ 0 := natCast_rat_ne_zero (pow10_ne_zero _)
            have h6Ne : (1000000 : Rat) ≠ 0 := by decide
            grind
          have hRhs : (magNum : Rat) * ((10 ^ shift.toNat : Nat) : Rat) *
              (((10 ^ st.extra : Nat) : Rat) * (1000000 : Rat))⁻¹ = magRat := by
            rw [show magRat = (magNum : Rat) * stepImpPow10Rat (eVal - (nFrac : Int)) from rfl,
              hPowRel, hPow6, natCast_rat_mul, h6Eq, Rat.div_def]
            grind
          rw [hLhs, hRhs] at hDivLe; exact hDivLe
        have hRndGe : stepImpRoundHalfAwayNat magRat ≥ 10 ^ 18 := by
          unfold stepImpRoundHalfAwayNat
          let sc : Rat := magRat * (1000000 : Rat) + (1 : Rat) / (2 : Rat)
          change (if sc.num ≤ 0 then 0 else sc.num.toNat / sc.den) ≥ 10 ^ 18
          have h10_18_pos : (0 : Rat) < ((10 ^ 18 : Nat) : Rat) := natCast_rat_pos (pow10_pos 18)
          have hScGe : ((10 ^ 18 : Nat) : Rat) + (1 : Rat) / (2 : Rat) ≤ sc := by
            have h1 : ((10 ^ 18 : Nat) : Rat) ≤ magRat * (1000000 : Rat) := by grind
            grind
          have hDenPos : (0 : Rat) < (sc.den : Rat) := natCast_rat_pos sc.den_pos
          have hNd : (sc.num : Rat) / (sc.den : Rat) = sc := rat_num_div_den_eq sc
          have hNumPos : 0 < sc.num := by
            have hScPos : (0 : Rat) < sc := by grind
            have hMulPos : (0 : Rat) < (sc.num : Rat) := by
              have h1 : sc * (sc.den : Rat) = (sc.num : Rat) := by
                have hDN : (sc.den : Rat) ≠ 0 := natCast_rat_ne_zero (Nat.ne_of_gt sc.den_pos)
                rw [← hNd]; grind
              rw [← h1]; exact Rat.mul_pos hScPos hDenPos
            exact Rat.intCast_lt_intCast.mp hMulPos
          have hNotLe : ¬ (sc.num ≤ 0) := by omega
          simp only [hNotLe, ↓reduceIte]
          have hMul : ((10 ^ 18 : Nat) : Rat) * (sc.den : Rat) ≤ (sc.num : Rat) := by
            have h1 : ((10 ^ 18 : Nat) : Rat) ≤ sc := by grind
            have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hDenPos)
            have hEqN : sc * (sc.den : Rat) = (sc.num : Rat) := by
              have hDN : (sc.den : Rat) ≠ 0 := natCast_rat_ne_zero (Nat.ne_of_gt sc.den_pos)
              rw [← hNd]; grind
            rwa [hEqN] at h2
          have hNatLe : 10 ^ 18 * sc.den ≤ sc.num.toNat := by
            have hInt : ((10 ^ 18 * sc.den : Nat) : Int) ≤ sc.num := by
              have hR : (((10 ^ 18 * sc.den : Nat) : Int) : Rat) ≤ (sc.num : Rat) := by
                change ((10 ^ 18 * sc.den : Nat) : Rat) ≤ (sc.num : Rat)
                rw [natCast_rat_mul]; exact hMul
              exact Rat.intCast_le_intCast.mp hR
            omega
          exact (Nat.le_div_iff_mul_le sc.den_pos).mpr hNatLe
        have hAbsGt : rExact.natAbs > stepImpMaxS6 := by
          rw [hRExactEq]; cases neg <;> simp <;> omega
        have hResNone : res = none := by
          have hB : (st.sigLen == 18 || decide (shift > 18)) = true := by
            rcases hBig with h18 | hS18
            · simp [h18]
            · simp [hS18]
          have hSL0F : (st.sigLen == 0) = false := by simp [hSL0]
          simp [res, hSL0F, shift, hShPos, hB]
        exact ⟨fun h => absurd h (by omega), fun _ => hResNone⟩
      · have hE0 : st.extra = 0 := by
          by_cases hne : st.extra = 0
          · exact hne
          · exact absurd (hExt (Nat.pos_of_ne_zero hne)) (by omega)
        have hTail0 : tail = 0 := by simp [hE0] at hTailLt; omega
        have hTotS : magNum = st.sig := by simpa [hE0, hTail0] using hTot
        have hPowRel := pow10Rat_eq_div_of_sub (e := eVal - (nFrac : Int))
          (p := shift.toNat) (q := 6) (by omega)
        have hMagEq : magRat =
          ((st.sig * 10 ^ shift.toNat : Nat) : Rat) / ((1000000 : Nat) : Rat) := by
          rw [show magRat = (magNum : Rat) * stepImpPow10Rat (eVal - (nFrac : Int)) from rfl,
            hTotS, hPowRel, natCast_rat_mul]
          have h6 : ((10 ^ 6 : Nat) : Rat) = ((1000000 : Nat) : Rat) := by decide
          rw [h6]; grind
        have hRndEq : stepImpRoundHalfAwayNat magRat = st.sig * 10 ^ shift.toNat := by
          rw [hMagEq]; exact stepImpRoundHalfAwayNat_shift_pos st.sig shift.toNat
        have hAbsEq : rExact.natAbs = st.sig * 10 ^ shift.toNat := by
          rw [hRExactEq, hRndEq]
          cases neg
          · exact Int.natAbs_natCast (st.sig * 10 ^ shift.toNat)
          · by_cases hz : st.sig * 10 ^ shift.toNat = 0
            · simp [hz]
            · have hne : (st.sig * 10 ^ shift.toNat != 0) = true := by
                cases h : st.sig * 10 ^ shift.toNat with | zero => contradiction | succ _ => rfl
              simp only [Bool.true_and, hne, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
        have hSL0F : (st.sigLen == 0) = false := by simp [hSL0]
        have hBF : (st.sigLen == 18 || decide (shift > 18)) = false := by
          simp [show st.sigLen ≠ 18 by omega, show ¬ (shift > 18) by omega]
        have hResEq : res = Option.map
            (fun (mag : Nat) => if neg && mag != 0 then -(mag : Int) else (mag : Int))
            (stepImpMulPow10Checked st.sig shift.toNat) := by
          dsimp only [res]
          simp only [hSL0F, Bool.false_eq_true, ↓reduceIte]
          change Option.map _ (if shift > 0 then
              if (st.sigLen == 18 || decide (shift > 18)) = true then none
              else stepImpMulPow10Checked st.sig shift.toNat
            else _) = _
          simp only [hShPos, hBF, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hLe
          rw [hAbsEq] at hLe
          have hCk := (stepImpMulPow10Checked_ok_iff hSigLeMax).1 hLe
          rw [hResEq, hCk, Option.map_some, hRExactEq, hRndEq]
        · intro hGt
          rw [hAbsEq] at hGt
          have hCk := (stepImpMulPow10Checked_ok_iff hSigLeMax).2 hGt
          rw [hResEq, hCk, Option.map_none]
    · by_cases hShZero : shift = 0
      · have hShEq : eVal - (nFrac : Int) = -((st.extra + 6 : Nat) : Int) := by omega
        have hMagEq : magRat =
            ((st.sig * 10 ^ st.extra +
              tail : Nat) : Rat) / ((10 ^ (st.extra + 6) : Nat) : Rat) := by
          rw [show magRat = (magNum : Rat) * stepImpPow10Rat (eVal - (nFrac : Int)) from rfl,
            hTot, hShEq]
          unfold stepImpPow10Rat
          have hNotGe : ¬ (-((st.extra + 6 : Nat) : Int) ≥ 0) := by omega
          simp only [hNotGe, ↓reduceIte, Int.neg_neg, Int.toNat_natCast]
          grind
        have hRndEq : stepImpRoundHalfAwayNat magRat =
            st.sig + (if st.roundDg ≥ 5 then 1 else 0) := by
          rw [hMagEq]
          by_cases hE0 : st.extra = 0
          · have hTail0 : tail = 0 := by simp [hE0] at hTailLt; omega
            have hRdZ : st.roundDg = 0 := hRd0 hE0
            simp only [hE0, hTail0, hRdZ, Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]
            have h6 : ((10 ^ 6 : Nat) : Rat) = ((1000000 : Nat) : Rat) := by decide
            rw [h6]
            have h0 := stepImpRoundHalfAwayNat_shift_pos st.sig 0
            simpa using h0
          · have hEPos : st.extra > 0 := Nat.pos_of_ne_zero hE0
            rw [stepImpRoundHalfAwayNat_shift_zero st.sig st.extra tail hTailLt hEPos, hRd hEPos]
        have hAbsEq : rExact.natAbs = st.sig + (if st.roundDg ≥ 5 then 1 else 0) := by
          rw [hRExactEq, hRndEq]
          cases neg
          · simp; omega
          · by_cases hz : st.sig + (if st.roundDg ≥ 5 then 1 else 0) = 0
            · simp [hz]
            · have hne : (st.sig + (if st.roundDg ≥ 5 then 1 else 0) != 0) = true := by
                cases h : st.sig + (if st.roundDg ≥ 5 then 1 else 0) with
                | zero => contradiction | succ _ => rfl
              simp [hne]; omega
        have hSL0F : (st.sigLen == 0) = false := by simp [hSL0]
        have hSh0T : (shift == 0) = true := by simp [hShZero]
        have hResEq : res = Option.map
            (fun (mag : Nat) => if neg && mag != 0 then -(mag : Int) else (mag : Int))
            (if st.roundDg ≥ 5 then
              if st.sig ≥ stepImpMaxS6 then none else some (st.sig + 1)
             else some st.sig) := by
          dsimp only [res]
          simp only [hSL0F, Bool.false_eq_true, ↓reduceIte]
          change Option.map _ (if shift > 0 then _ else if (shift == 0) = true then _ else _) = _
          simp only [hShPos, hSh0T, ↓reduceIte]
        by_cases hR5 : st.roundDg ≥ 5
        · by_cases hMaxHit : st.sig ≥ stepImpMaxS6
          · have hGt : rExact.natAbs > stepImpMaxS6 := by rw [hAbsEq]; simp [hR5]; omega
            exact ⟨fun h => absurd h (by omega), fun _ => by
              rw [hResEq]; simp only [hR5, hMaxHit, ↓reduceIte, Option.map_none]⟩
          · have hLe : rExact.natAbs ≤ stepImpMaxS6 := by rw [hAbsEq]; simp [hR5]; omega
            exact ⟨fun _ => by
              rw [hResEq]; simp only [hR5, hMaxHit, ↓reduceIte, Option.map_some, hRExactEq, hRndEq],
              fun h => absurd h (by omega)⟩
        · have hLe : rExact.natAbs ≤ stepImpMaxS6 := by rw [hAbsEq]; simp [hR5]; omega
          exact ⟨fun _ => by
            rw [hResEq]
            simp only [hR5, ↓reduceIte, Option.map_some, hRExactEq, hRndEq, Nat.add_zero],
            fun h => absurd h (by omega)⟩
      · have hShNeg : shift < 0 := by omega
        let k : Nat := (-shift).toNat
        have hkPos : k > 0 := by omega
        have hShEq : eVal - (nFrac : Int) = -((st.extra + k + 6 : Nat) : Int) := by omega
        have hMagEq : magRat =
            ((st.sig * 10 ^ st.extra + tail : Nat) : Rat) /
              ((10 ^ (st.extra + k + 6) : Nat) : Rat) := by
          rw [show magRat = (magNum : Rat) * stepImpPow10Rat (eVal - (nFrac : Int)) from rfl,
            hTot, hShEq]
          unfold stepImpPow10Rat
          have hNotGe : ¬ (-((st.extra + k + 6 : Nat) : Int) ≥ 0) := by omega
          simp only [hNotGe, ↓reduceIte, Int.neg_neg, Int.toNat_natCast]
          grind
        have hRndEq : stepImpRoundHalfAwayNat magRat =
            st.sig / 10 ^ k + (if (st.sig / 10 ^ (k - 1)) % 10 ≥ 5 then 1 else 0) := by
          rw [hMagEq]
          exact stepImpRoundHalfAwayNat_shift_neg st.sig k st.extra tail hkPos hTailLt
        have hSL0F : (st.sigLen == 0) = false := by simp [hSL0]
        have hSh0F : (shift == 0) = false := by simp [show shift ≠ 0 by omega]
        have hResEq : res = Option.map
            (fun (mag : Nat) => if neg && mag != 0 then -(mag : Int) else (mag : Int))
            (if k ≥ 19 then some 0
             else
               let s := stepImpDivPow10 st.sig (k - 1)
               some (if s % 10 ≥ 5 then s / 10 + 1 else s / 10)) := by
          dsimp only [res]
          simp only [hSL0F, Bool.false_eq_true, ↓reduceIte]
          change Option.map _ (if shift > 0 then _ else if (shift == 0) = true then _ else _) = _
          simp only [hShPos, hSh0F, Bool.false_eq_true, ↓reduceIte]
          rfl
        by_cases hk19 : k ≥ 19
        · have hSigLt18 : st.sig < 10 ^ 18 :=
            Nat.lt_of_lt_of_le hSigHi (Nat.pow_le_pow_right (by decide) hLen)
          have h10k : 10 ^ 18 ≤ 10 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h10k2 : 10 ^ 18 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          have hDiv1 : st.sig / 10 ^ (k - 1) = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hSigLt18 h10k)
          have hDiv2 : st.sig / 10 ^ k = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hSigLt18 h10k2)
          have hRnd0 : stepImpRoundHalfAwayNat magRat = 0 := by
            rw [hRndEq, hDiv1, hDiv2]; simp
          have hR0 : rExact = 0 := by simp [hRExactEq, hRnd0]
          have hRes0 : res = some 0 := by
            rw [hResEq]; simp [hk19]
          exact ⟨fun _ => by rw [hRes0, hR0], fun h => by rw [hR0] at h; simp at h⟩
        · have hDivEq : stepImpDivPow10 st.sig (k - 1) = st.sig / 10 ^ (k - 1) :=
            stepImpDivPow10_eq st.sig (k - 1)
          have hDiv10 : (st.sig / 10 ^ (k - 1)) / 10 = st.sig / 10 ^ k := by
            rw [Nat.div_div_eq_div_mul]
            cases hk : k with
            | zero => omega
            | succ k' => simp [Nat.pow_succ]
          have hRndLe : stepImpRoundHalfAwayNat magRat ≤ stepImpMaxS6 := by
            rw [hRndEq]
            have h10k : 10 ^ k ≥ 10 := by
              cases hk : k with
              | zero => omega
              | succ k' => rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 10 (pow10_pos k')
            have hQ : st.sig / 10 ^ k ≤ st.sig / 10 := Nat.div_le_div_left h10k (by decide)
            have hIfLe : (if (st.sig / 10 ^ (k - 1)) % 10 ≥ 5 then 1 else 0) ≤ 1 := by
              split <;> omega
            omega
          have hAbsLe : rExact.natAbs ≤ stepImpMaxS6 := by
            rw [hRExactEq]
            cases neg
            · simp; omega
            · by_cases hz : stepImpRoundHalfAwayNat magRat = 0
              · simp [hz]
              · have hne : (stepImpRoundHalfAwayNat magRat != 0) = true := by
                  cases h : stepImpRoundHalfAwayNat magRat with
                  | zero => contradiction | succ _ => rfl
                simp [hne]; omega
          exact ⟨fun _ => by
            rw [hResEq]; simp only [hk19, ↓reduceIte]
            rw [hDivEq, hDiv10, Option.map_some, hRExactEq, hRndEq]
            by_cases h5 : (st.sig / 10 ^ (k - 1)) % 10 ≥ 5
            · simp [h5]
            · simp [h5],
            fun h => absurd h (by omega)⟩

#assert_std3 stepImpMulPow10Checked_ok_iff
#assert_std3 stepImpRoundHalfAwayNat_div
#assert_std3 stepImpRoundHalfAwayNat_shift_zero
#assert_std3 stepImpRoundHalfAwayNat_shift_neg
#assert_std3 stepImpRoundHalfAwayNat_shift_pos
#assert_std3 stepImpRoundHalfAwayS6_of_nonneg
#assert_std3 stepImpScanInv_step_int
#assert_std3 stepImpScanInv_step_frac
#assert_std3 stepImp_parse_fixed_s6_exact

/-! ## 3. Exact `StepExportV3` `S6` Fixed-Point Round-Trip Invertibility -/

private theorem stepImpByteAt_append_left {xs ys : List UInt8} {i : Nat} (hi : i < xs.length) :
    stepImpByteAt (xs ++ ys) i = stepImpByteAt xs i := by
  unfold stepImpByteAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem stepImpByteAt_append_right {xs ys : List UInt8} {i : Nat} (hi : xs.length ≤ i) :
    stepImpByteAt (xs ++ ys) i = stepImpByteAt ys (i - xs.length) := by
  unfold stepImpByteAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem stepV3DecFixedBytes_len (d n : Nat) : (stepV3DecFixedBytes d n).length = d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp [stepV3DecFixedBytes, ih]

private theorem stepV3DecNatLenAux_bounds {fuel n : Nat} (hLt : n < 10 ^ fuel) :
    stepV3DecNatLenAux fuel n ≤ fuel ∧ n < 10 ^ stepV3DecNatLenAux fuel n := by
  induction fuel generalizing n with
  | zero => simp at hLt; simp [stepV3DecNatLenAux, hLt]
  | succ fuel ih =>
    unfold stepV3DecNatLenAux
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hDivLt : n / 10 < 10 ^ fuel := by rw [Nat.pow_succ] at hLt; omega
      rcases ih hDivLt with ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      rw [Nat.add_comm 1, Nat.pow_succ]; omega

private theorem stepV3DecNatLen_bounds {n : Nat} (hLt : n < 10 ^ 12) :
    1 ≤ stepV3DecNatLen n ∧ stepV3DecNatLen n ≤ 12 ∧ n < 10 ^ stepV3DecNatLen n := by
  unfold stepV3DecNatLen
  by_cases h10 : n < 10
  · simp [h10]
  · simp only [h10, ↓reduceIte]
    have hAuxEq : ∀ f1 f2 m, m < 10 ^ f1 →
        stepV3DecNatLenAux (f1 + f2) m = stepV3DecNatLenAux f1 m := by
      intro f1
      induction f1 with
      | zero =>
        intro f2 m hm; simp at hm; subst hm
        cases f2 with
        | zero => rfl
        | succ f2' => simp [stepV3DecNatLenAux]
      | succ f1 ih =>
        intro f2 m hm
        rw [Nat.succ_add]; unfold stepV3DecNatLenAux
        by_cases hm0 : m = 0
        · simp [hm0]
        · simp only [hm0, ↓reduceIte]
          rw [Nat.pow_succ] at hm
          rw [ih f2 (m / 10) (by omega)]
    have hEq12 : stepV3DecNatLenAux 21 n = stepV3DecNatLenAux 12 n := by
      simpa using hAuxEq 12 9 n hLt
    rw [hEq12]
    rcases stepV3DecNatLenAux_bounds hLt with ⟨hLe, hPow⟩
    have hPos : 1 ≤ stepV3DecNatLenAux 12 n := by
      cases h : stepV3DecNatLenAux 12 n with
      | zero => rw [h] at hPow; simp at hPow; omega
      | succ _ => omega
    exact ⟨hPos, hLe, hPow⟩

private theorem stepImpScanInt_step_digit {raw : List UInt8} {fuel d : Nat} {st : StepImpRealScan}
    (hLt : st.pos < raw.length) (hB : stepImpByteAt raw st.pos = 48 + d) (hD : d < 10)
    (hSL : st.sigLen < 18) :
    stepImpScanIntFuel raw (fuel + 1) st =
      stepImpScanIntFuel raw fuel
        (if st.sigLen == 0 then
          if d != 0 then
            { st with
              pos := st.pos + 1, intDigits := st.intDigits + 1,
              sig := d, sigLen := 1, lsdExp := 0 }
          else { st with pos := st.pos + 1, intDigits := st.intDigits + 1 }
         else
          { st with
            pos := st.pos + 1, intDigits := st.intDigits + 1,
            sig := st.sig * 10 + d, sigLen := st.sigLen + 1 }) := by
  conv => lhs; unfold stepImpScanIntFuel
  have h57 : 48 + d ≤ 57 := by omega
  simp only [hLt, ↓reduceIte, hB, show (decide (48 ≤ 48 + d) && decide (48 + d ≤ 57)) = true by
    simp [show 48 ≤ 48 + d by omega, h57], Nat.add_sub_cancel_left]
  by_cases h0 : (st.sigLen == 0) = true
  · simp [h0]
  · simp [h0, hSL]

private theorem stepImpScanInt_stop {raw : List UInt8} {fuel : Nat} {st : StepImpRealScan}
    (hStop : st.pos < raw.length →
      ¬ (48 ≤ stepImpByteAt raw st.pos ∧ stepImpByteAt raw st.pos ≤ 57)) :
    stepImpScanIntFuel raw fuel st = st := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    unfold stepImpScanIntFuel
    by_cases hlt : st.pos < raw.length
    · simp only [hlt, ↓reduceIte]
      have hnd := hStop hlt
      have hbf : (decide (48 ≤ stepImpByteAt raw st.pos) &&
          decide (stepImpByteAt raw st.pos ≤ 57)) = false := by
        by_cases h48 : 48 ≤ stepImpByteAt raw st.pos
        · simp [h48, show ¬ (stepImpByteAt raw st.pos ≤ 57) by omega]
        · simp [h48]
      simp [hbf]
    · simp [hlt]

private theorem stepImpScanFrac_stop {raw : List UInt8} {fuel : Nat} {fp : Int}
    {st : StepImpRealScan}
    (hStop : st.pos < raw.length →
      ¬ (48 ≤ stepImpByteAt raw st.pos ∧ stepImpByteAt raw st.pos ≤ 57)) :
    stepImpScanFracFuel raw fuel fp st = st := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    unfold stepImpScanFracFuel
    by_cases hlt : st.pos < raw.length
    · simp only [hlt, ↓reduceIte]
      have hnd := hStop hlt
      have hbf : (decide (48 ≤ stepImpByteAt raw st.pos) &&
          decide (stepImpByteAt raw st.pos ≤ 57)) = false := by
        by_cases h48 : 48 ≤ stepImpByteAt raw st.pos
        · simp [h48, show ¬ (stepImpByteAt raw st.pos ≤ 57) by omega]
        · simp [h48]
      simp [hbf]
    · simp [hlt]

private theorem stepImpScanInt_split {r : List UInt8} (f1 f2 : Nat) (s : StepImpRealScan) :
    stepImpScanIntFuel r (f1 + f2) s = stepImpScanIntFuel r f2 (stepImpScanIntFuel r f1 s) := by
  induction f1 generalizing s with
  | zero => simp [stepImpScanIntFuel]
  | succ f1 ih =>
    rw [Nat.succ_add]
    conv => lhs; unfold stepImpScanIntFuel
    conv => rhs; arg 3; unfold stepImpScanIntFuel
    by_cases hlt : s.pos < r.length
    · simp only [hlt, ↓reduceIte]
      by_cases hdg : (decide (48 ≤ stepImpByteAt r s.pos) &&
          decide (stepImpByteAt r s.pos ≤ 57)) = true
      · simp only [hdg, ↓reduceIte]; exact ih _
      · simp only [hdg, Bool.false_eq_true, ↓reduceIte]
        symm; exact stepImpScanInt_stop fun _ => by
          intro ⟨h48, h57⟩; simp [h48, h57] at hdg
    · simp only [hlt, ↓reduceIte]
      symm; exact stepImpScanInt_stop fun h => absurd h hlt

private theorem stepImpScanInt_agree {pfx t1 t2 : List UInt8} (k : Nat) (s : StepImpRealScan)
    (hBnd : s.pos + k ≤ pfx.length) :
    stepImpScanIntFuel (pfx ++ t1) k s = stepImpScanIntFuel (pfx ++ t2) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold stepImpScanIntFuel
    have hlt0 : s.pos < pfx.length := by omega
    have hlt1 : s.pos < (pfx ++ t1).length := by simp; omega
    have hlt2 : s.pos < (pfx ++ t2).length := by simp; omega
    have hBeq : stepImpByteAt (pfx ++ t1) s.pos = stepImpByteAt (pfx ++ t2) s.pos := by
      rw [stepImpByteAt_append_left hlt0, stepImpByteAt_append_left hlt0]
    simp only [hlt1, hlt2, hBeq, ↓reduceIte]
    by_cases hdg : (decide (48 ≤ stepImpByteAt (pfx ++ t2) s.pos) &&
        decide (stepImpByteAt (pfx ++ t2) s.pos ≤ 57)) = true
    · simp only [hdg, ↓reduceIte]
      apply ih
      by_cases h0 : (s.sigLen == 0) = true
      · simp only [h0, ↓reduceIte]
        by_cases hd : (stepImpByteAt (pfx ++ t2) s.pos - 48 != 0) = true <;>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h18 : s.sigLen < 18 <;> simp only [h18, ↓reduceIte] <;> omega
    · simp [hdg]

private theorem nat_mod_pow10_succ (d n : Nat) :
    (n / 10 % 10 ^ d) * 10 + n % 10 = n % 10 ^ (d + 1) := by
  have h1 : n % (10 * 10 ^ d) = n % 10 + 10 * ((n / 10) % 10 ^ d) := Nat.mod_mul
  rw [Nat.pow_succ, Nat.mul_comm (10 ^ d) 10, h1]; omega

private theorem stepImpScanInt_decFixed (d n : Nat) (pre tail : List UInt8) (fuel : Nat)
    (st : StepImpRealScan)
    (hPos : st.pos = pre.length) (hFuel : d ≤ fuel)
    (hSigLe : st.sigLen + d ≤ 18) (hExt0 : st.extra = 0)
    (hSigIff : st.sigLen = 0 ↔ st.sig = 0)
    (hExp0 : st.sigLen > 0 → st.lsdExp = 0)
    (hStop : tail ≠ [] → ¬ (48 ≤ stepImpByteAt tail 0 ∧ stepImpByteAt tail 0 ≤ 57)) :
    let raw := pre ++ stepV3DecFixedBytes d n ++ tail
    let st' := stepImpScanIntFuel raw fuel st
    st'.pos = pre.length + d ∧
    st'.intDigits = st.intDigits + d ∧
    st'.sig = st.sig * 10 ^ d + n % 10 ^ d ∧
    st'.sigLen ≤ st.sigLen + d ∧
    st'.extra = 0 ∧ st'.roundDg = st.roundDg ∧
    (st'.sigLen = 0 ↔ st'.sig = 0) ∧
    (st'.sigLen > 0 → st'.lsdExp = 0) := by
  induction d generalizing n pre tail fuel st with
  | zero =>
    dsimp only [stepV3DecFixedBytes]
    have hRaw : pre ++ [] ++ tail = pre ++ tail := by simp
    rw [hRaw]
    have hEq : stepImpScanIntFuel (pre ++ tail) fuel st = st := by
      apply stepImpScanInt_stop
      intro hlt
      rw [hPos] at hlt
      have htNe : tail ≠ [] := by intro h; simp [h] at hlt
      have hB : stepImpByteAt (pre ++ tail) st.pos = stepImpByteAt tail 0 := by
        rw [hPos, stepImpByteAt_append_right (Nat.le_refl _), Nat.sub_self]
      rw [hB]; exact hStop htNe
    rw [hEq, hPos]
    exact ⟨by omega, by omega, by simp [Nat.mod_one], by omega, hExt0, rfl, hSigIff, hExp0⟩
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      dsimp only [stepV3DecFixedBytes]
      have hAssoc : pre ++ (stepV3DecFixedBytes d (n / 10) ++ [UInt8.ofNat (48 + n % 10)]) ++ tail =
          pre ++ stepV3DecFixedBytes d (n / 10) ++ ([UInt8.ofNat (48 + n % 10)] ++ tail) := by
        simp [List.append_assoc]
      rw [hAssoc]
      let r := pre ++ stepV3DecFixedBytes d (n / 10) ++ ([UInt8.ofNat (48 + n % 10)] ++ tail)
      have hSplitF : fuel' + 1 = d + (fuel' - d + 1) := by omega
      change (stepImpScanIntFuel r (fuel' + 1) st).pos = _ ∧ _
      rw [hSplitF, stepImpScanInt_split d (fuel' - d + 1)]
      have hLenD : (pre ++ stepV3DecFixedBytes d (n / 10)).length = pre.length + d := by
        simp [stepV3DecFixedBytes_len]
      have hEqNil : stepImpScanIntFuel r d st =
          stepImpScanIntFuel (pre ++ stepV3DecFixedBytes d (n / 10) ++ []) d st :=
        stepImpScanInt_agree d st (by omega)
      have hFirst := ih (n / 10) pre [] d st hPos (Nat.le_refl d) (by omega) hExt0 hSigIff hExp0
        (fun h => absurd rfl h)
      dsimp only at hFirst
      rw [← hEqNil] at hFirst
      rcases hFirst with ⟨hp1, hi1, hs1, hsl1, he1, hr1, hsiff1, hexp1⟩
      let st1 := stepImpScanIntFuel r d st
      have hp1' : st1.pos = pre.length + d := hp1
      have hi1' : st1.intDigits = st.intDigits + d := hi1
      have hs1' : st1.sig = st.sig * 10 ^ d + (n / 10) % 10 ^ d := hs1
      have hsl1' : st1.sigLen ≤ st.sigLen + d := hsl1
      have he1' : st1.extra = 0 := he1
      have hr1' : st1.roundDg = st.roundDg := hr1
      have hsiff1' : st1.sigLen = 0 ↔ st1.sig = 0 := hsiff1
      have hexp1' : st1.sigLen > 0 → st1.lsdExp = 0 := hexp1
      have hDigLt : n % 10 < 10 := Nat.mod_lt n (by decide)
      have hPos1Lt : st1.pos < r.length := by simp [r, hp1', stepV3DecFixedBytes_len]
      have hByte1 : stepImpByteAt r st1.pos = 48 + n % 10 := by
        rw [show r = (pre ++ stepV3DecFixedBytes d (n / 10)) ++
          ([UInt8.ofNat (48 + n % 10)] ++ tail)
          from rfl, stepImpByteAt_append_right (by omega), hp1', hLenD, Nat.sub_self]
        change (UInt8.ofNat (48 + n % 10)).toNat = 48 + n % 10
        simp [UInt8.ofNat, UInt8.toNat, Nat.mod_eq_of_lt (by omega : 48 + n % 10 < 256)]
      change (stepImpScanIntFuel r (fuel' - d + 1) st1).pos = _ ∧ _
      rw [stepImpScanInt_step_digit hPos1Lt hByte1 hDigLt (by omega)]
      have hStopNext : ∀ s2 : StepImpRealScan, s2.pos = pre.length + (d + 1) →
          stepImpScanIntFuel r (fuel' - d) s2 = s2 := by
        intro s2 hs2p
        apply stepImpScanInt_stop
        intro hlt
        have hL : (pre ++ stepV3DecFixedBytes d (n / 10) ++ [UInt8.ofNat (48 + n % 10)]).length =
            pre.length + (d + 1) := by simp [stepV3DecFixedBytes_len]
        have hr2 : r = (pre ++ stepV3DecFixedBytes d (n / 10) ++ [UInt8.ofNat (48 + n % 10)]) ++
          tail := by
          simp [r, List.append_assoc]
        rw [hr2] at hlt ⊢
        have htNe : tail ≠ [] := by
          intro h; simp [h, hs2p, stepV3DecFixedBytes_len] at hlt
        rw [stepImpByteAt_append_right (by omega), hs2p, hL, Nat.sub_self]
        exact hStop htNe
      have hModComb : (st.sig * 10 ^ d + (n / 10) % 10 ^ d) * 10 + n % 10 =
          st.sig * 10 ^ (d + 1) + n % 10 ^ (d + 1) := by
        rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc, nat_mod_pow10_succ]
      by_cases hSL0 : st1.sigLen = 0
      · have hEq0 : (st1.sigLen == 0) = true := beq_iff_eq.mpr hSL0
        have hS1Z : st1.sig = 0 := hsiff1'.mp hSL0
        by_cases hD0 : n % 10 = 0
        · simp only [hEq0, ↓reduceIte, hD0, bne_self_eq_false, Bool.false_eq_true]
          rw [hStopNext _ (by dsimp only; omega)]
          dsimp only
          exact ⟨by omega, by omega, by rw [← hModComb, ← hs1', hS1Z, hD0], by omega, he1', hr1',
            hsiff1', hexp1'⟩
        · have hDne : (n % 10 != 0) = true := bne_iff_ne.mpr hD0
          simp only [hEq0, ↓reduceIte, hDne]
          rw [hStopNext _ (by dsimp only; omega)]
          dsimp only
          exact ⟨by omega, by omega, by rw [← hModComb, ← hs1', hS1Z]; omega, by omega, he1', hr1',
            ⟨fun h => by omega, fun h => absurd h hD0⟩, fun _ => rfl⟩
      · have hEq0 : (st1.sigLen == 0) = false := beq_eq_false_iff_ne.mpr hSL0
        have hS1Ne : st1.sig ≠ 0 := fun h => hSL0 (hsiff1'.mpr h)
        simp only [hEq0, Bool.false_eq_true, ↓reduceIte]
        rw [hStopNext _ (by dsimp only; omega)]
        dsimp only
        exact ⟨by omega, by omega, by rw [← hModComb, ← hs1'], by omega, he1', hr1',
          ⟨fun h => by omega, fun h => by omega⟩, fun _ => hexp1' (Nat.pos_of_ne_zero hSL0)⟩

private theorem stepImpScanFrac_split {r : List UInt8} (f1 f2 : Nat) (fp : Int)
    (s : StepImpRealScan) (hAdv : (stepImpScanFracFuel r f1 fp s).pos = s.pos + f1) :
    stepImpScanFracFuel r (f1 + f2) fp s =
      stepImpScanFracFuel r f2 (fp + (f1 : Int)) (stepImpScanFracFuel r f1 fp s) := by
  induction f1 generalizing fp s with
  | zero => simp [stepImpScanFracFuel]
  | succ f1 ih =>
    rw [Nat.succ_add]
    unfold stepImpScanFracFuel at hAdv
    conv => lhs; unfold stepImpScanFracFuel
    conv => rhs; arg 4; unfold stepImpScanFracFuel
    by_cases hlt : s.pos < r.length
    · simp only [hlt, ↓reduceIte] at hAdv ⊢
      by_cases hdg : (decide (48 ≤ stepImpByteAt r s.pos) &&
          decide (stepImpByteAt r s.pos ≤ 57)) = true
      · simp only [hdg, ↓reduceIte] at hAdv ⊢
        have hPosStep :
            (if s.sigLen == 0 then
              if stepImpByteAt r s.pos - 48 != 0 then
                { s with
                  pos := s.pos + 1, sig := stepImpByteAt r s.pos - 48, sigLen := 1,
                  lsdExp := -(fp + 1) }
              else { s with pos := s.pos + 1 }
            else if s.sigLen < 18 then
              { s with
                pos := s.pos + 1, sig := s.sig * 10 + (stepImpByteAt r s.pos - 48),
                sigLen := s.sigLen + 1, lsdExp := s.lsdExp - 1 }
            else
              { s with
                pos := s.pos + 1,
                roundDg := if s.extra == 0 then stepImpByteAt r s.pos - 48 else s.roundDg,
                extra := s.extra + 1 }).pos = s.pos + 1 := by
          by_cases h0 : (s.sigLen == 0) = true
          · simp only [h0, ↓reduceIte]
            by_cases hd : (stepImpByteAt r s.pos - 48 != 0) = true <;>
              simp only [hd, Bool.false_eq_true, ↓reduceIte]
          · simp only [h0, Bool.false_eq_true, ↓reduceIte]
            by_cases h18 : s.sigLen < 18 <;> simp only [h18, ↓reduceIte]
        have hRec := ih (fp + 1) _ (by rw [hPosStep]; omega)
        have hFpEq : fp + 1 + (f1 : Int) = fp + ((f1 + 1 : Nat) : Int) := by omega
        rw [← hFpEq]; exact hRec
      · simp only [hdg, Bool.false_eq_true, ↓reduceIte] at hAdv; omega
    · simp only [hlt, ↓reduceIte] at hAdv; omega

private theorem stepImpScanFrac_agree {pfx t1 t2 : List UInt8} (k : Nat) (fp : Int)
    (s : StepImpRealScan) (hBnd : s.pos + k ≤ pfx.length) :
    stepImpScanFracFuel (pfx ++ t1) k fp s = stepImpScanFracFuel (pfx ++ t2) k fp s := by
  induction k generalizing fp s with
  | zero => rfl
  | succ k ih =>
    unfold stepImpScanFracFuel
    have hlt0 : s.pos < pfx.length := by omega
    have hlt1 : s.pos < (pfx ++ t1).length := by simp; omega
    have hlt2 : s.pos < (pfx ++ t2).length := by simp; omega
    have hBeq : stepImpByteAt (pfx ++ t1) s.pos = stepImpByteAt (pfx ++ t2) s.pos := by
      rw [stepImpByteAt_append_left hlt0, stepImpByteAt_append_left hlt0]
    simp only [hlt1, hlt2, hBeq, ↓reduceIte]
    by_cases hdg : (decide (48 ≤ stepImpByteAt (pfx ++ t2) s.pos) &&
        decide (stepImpByteAt (pfx ++ t2) s.pos ≤ 57)) = true
    · simp only [hdg, ↓reduceIte]
      apply ih
      by_cases h0 : (s.sigLen == 0) = true
      · simp only [h0, ↓reduceIte]
        by_cases hd : (stepImpByteAt (pfx ++ t2) s.pos - 48 != 0) = true <;>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h18 : s.sigLen < 18 <;> simp only [h18, ↓reduceIte] <;> omega
    · simp [hdg]

private theorem stepImpScanFrac_step_digit {raw : List UInt8} {fuel d : Nat} {fp : Int}
    {st : StepImpRealScan}
    (hLt : st.pos < raw.length) (hB : stepImpByteAt raw st.pos = 48 + d) (hD : d < 10)
    (hSL : st.sigLen < 18) :
    stepImpScanFracFuel raw (fuel + 1) fp st =
      stepImpScanFracFuel raw fuel (fp + 1)
        (if st.sigLen == 0 then
          if d != 0 then
            { st with pos := st.pos + 1, sig := d, sigLen := 1, lsdExp := -(fp + 1) }
          else { st with pos := st.pos + 1 }
         else
          { st with
            pos := st.pos + 1, sig := st.sig * 10 + d,
            sigLen := st.sigLen + 1, lsdExp := st.lsdExp - 1 }) := by
  conv => lhs; unfold stepImpScanFracFuel
  have h57 : 48 + d ≤ 57 := by omega
  simp only [hLt, ↓reduceIte, hB, show (decide (48 ≤ 48 + d) && decide (48 + d ≤ 57)) = true by
    simp [show 48 ≤ 48 + d by omega, h57], Nat.add_sub_cancel_left]
  by_cases h0 : (st.sigLen == 0) = true
  · simp [h0]
  · simp [h0, hSL]

private theorem stepImpScanFrac_decFixed (d n : Nat) (pre tail : List UInt8) (fuel nF : Nat)
    (st : StepImpRealScan)
    (hPos : st.pos = pre.length) (hFuel : d ≤ fuel)
    (hSigLe : st.sigLen + d ≤ 18) (hExt0 : st.extra = 0)
    (hSigIff : st.sigLen = 0 ↔ st.sig = 0)
    (hExp : st.sigLen > 0 → st.lsdExp = -(nF : Int))
    (hStop : tail ≠ [] → ¬ (48 ≤ stepImpByteAt tail 0 ∧ stepImpByteAt tail 0 ≤ 57)) :
    let raw := pre ++ stepV3DecFixedBytes d n ++ tail
    let st' := stepImpScanFracFuel raw fuel (nF : Int) st
    st'.pos = pre.length + d ∧
    st'.sig = st.sig * 10 ^ d + n % 10 ^ d ∧
    st'.sigLen ≤ st.sigLen + d ∧
    st'.extra = 0 ∧ st'.roundDg = st.roundDg ∧
    (st'.sigLen = 0 ↔ st'.sig = 0) ∧
    (st'.sigLen > 0 → st'.lsdExp = -((nF + d : Nat) : Int)) := by
  induction d generalizing n pre tail fuel nF st with
  | zero =>
    dsimp only [stepV3DecFixedBytes]
    have hRaw : pre ++ [] ++ tail = pre ++ tail := by simp
    rw [hRaw]
    have hEq : stepImpScanFracFuel (pre ++ tail) fuel (nF : Int) st = st := by
      apply stepImpScanFrac_stop
      intro hlt
      rw [hPos] at hlt
      have htNe : tail ≠ [] := by intro h; simp [h] at hlt
      have hB : stepImpByteAt (pre ++ tail) st.pos = stepImpByteAt tail 0 := by
        rw [hPos, stepImpByteAt_append_right (Nat.le_refl _), Nat.sub_self]
      rw [hB]; exact hStop htNe
    rw [hEq, hPos]
    exact ⟨by omega, by simp [Nat.mod_one], by omega, hExt0, rfl, hSigIff, by simpa using hExp⟩
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      dsimp only [stepV3DecFixedBytes]
      have hAssoc : pre ++ (stepV3DecFixedBytes d (n / 10) ++ [UInt8.ofNat (48 + n % 10)]) ++ tail =
          pre ++ stepV3DecFixedBytes d (n / 10) ++ ([UInt8.ofNat (48 + n % 10)] ++ tail) := by
        simp [List.append_assoc]
      rw [hAssoc]
      let r := pre ++ stepV3DecFixedBytes d (n / 10) ++ ([UInt8.ofNat (48 + n % 10)] ++ tail)
      have hLenD : (pre ++ stepV3DecFixedBytes d (n / 10)).length = pre.length + d := by
        simp [stepV3DecFixedBytes_len]
      have hEqNil : stepImpScanFracFuel r d (nF : Int) st =
          stepImpScanFracFuel (pre ++ stepV3DecFixedBytes d (n / 10) ++ []) d (nF : Int) st :=
        stepImpScanFrac_agree d (nF : Int) st (by omega)
      have hFirst := ih (n / 10) pre [] d nF st hPos (Nat.le_refl d) (by omega) hExt0 hSigIff hExp
        (fun h => absurd rfl h)
      dsimp only at hFirst
      rw [← hEqNil] at hFirst
      rcases hFirst with ⟨hp1, hs1, hsl1, he1, hr1, hsiff1, hexp1⟩
      let st1 := stepImpScanFracFuel r d (nF : Int) st
      have hp1' : st1.pos = pre.length + d := hp1
      have hs1' : st1.sig = st.sig * 10 ^ d + (n / 10) % 10 ^ d := hs1
      have hsl1' : st1.sigLen ≤ st.sigLen + d := hsl1
      have he1' : st1.extra = 0 := he1
      have hr1' : st1.roundDg = st.roundDg := hr1
      have hsiff1' : st1.sigLen = 0 ↔ st1.sig = 0 := hsiff1
      have hexp1' : st1.sigLen > 0 → st1.lsdExp = -((nF + d : Nat) : Int) := hexp1
      have hSplitF : fuel' + 1 = d + (fuel' - d + 1) := by omega
      change (stepImpScanFracFuel r (fuel' + 1) (nF : Int) st).pos = _ ∧ _
      rw [hSplitF, stepImpScanFrac_split d (fuel' - d + 1) (nF : Int) st (by rw [hp1, hPos])]
      have hDigLt : n % 10 < 10 := Nat.mod_lt n (by decide)
      have hPos1Lt : st1.pos < r.length := by simp [r, hp1', stepV3DecFixedBytes_len]
      have hByte1 : stepImpByteAt r st1.pos = 48 + n % 10 := by
        rw [show r = (pre ++ stepV3DecFixedBytes d (n / 10)) ++
          ([UInt8.ofNat (48 + n % 10)] ++ tail)
          from rfl, stepImpByteAt_append_right (by omega), hp1', hLenD, Nat.sub_self]
        change (UInt8.ofNat (48 + n % 10)).toNat = 48 + n % 10
        simp [UInt8.ofNat, UInt8.toNat, Nat.mod_eq_of_lt (by omega : 48 + n % 10 < 256)]
      change (stepImpScanFracFuel r (fuel' - d + 1) ((nF : Int) + (d : Int)) st1).pos = _ ∧ _
      rw [stepImpScanFrac_step_digit hPos1Lt hByte1 hDigLt (by omega)]
      have hStopNext : ∀ (fp2 : Int) (s2 : StepImpRealScan), s2.pos = pre.length + (d + 1) →
          stepImpScanFracFuel r (fuel' - d) fp2 s2 = s2 := by
        intro fp2 s2 hs2p
        apply stepImpScanFrac_stop
        intro hlt
        have hL : (pre ++ stepV3DecFixedBytes d (n / 10) ++ [UInt8.ofNat (48 + n % 10)]).length =
            pre.length + (d + 1) := by simp [stepV3DecFixedBytes_len]
        have hr2 : r = (pre ++ stepV3DecFixedBytes d (n / 10) ++ [UInt8.ofNat (48 + n % 10)]) ++
          tail := by
          simp [r, List.append_assoc]
        rw [hr2] at hlt ⊢
        have htNe : tail ≠ [] := by
          intro h; simp [h, hs2p, stepV3DecFixedBytes_len] at hlt
        rw [stepImpByteAt_append_right (by omega), hs2p, hL, Nat.sub_self]
        exact hStop htNe
      have hModComb : (st.sig * 10 ^ d + (n / 10) % 10 ^ d) * 10 + n % 10 =
          st.sig * 10 ^ (d + 1) + n % 10 ^ (d + 1) := by
        rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc, nat_mod_pow10_succ]
      by_cases hSL0 : st1.sigLen = 0
      · have hEq0 : (st1.sigLen == 0) = true := beq_iff_eq.mpr hSL0
        have hS1Z : st1.sig = 0 := hsiff1'.mp hSL0
        by_cases hD0 : n % 10 = 0
        · simp only [hEq0, ↓reduceIte, hD0, bne_self_eq_false, Bool.false_eq_true]
          rw [hStopNext _ _ (by dsimp only; omega)]
          dsimp only
          exact ⟨by omega, by rw [← hModComb, ← hs1', hS1Z, hD0], by omega, he1', hr1',
            hsiff1', fun h => absurd h (by omega)⟩
        · have hDne : (n % 10 != 0) = true := bne_iff_ne.mpr hD0
          simp only [hEq0, ↓reduceIte, hDne]
          rw [hStopNext _ _ (by dsimp only; omega)]
          dsimp only
          exact ⟨by omega, by rw [← hModComb, ← hs1', hS1Z]; omega, by omega, he1', hr1',
            ⟨fun h => by omega, fun h => absurd h hD0⟩, fun _ => by omega⟩
      · have hEq0 : (st1.sigLen == 0) = false := beq_eq_false_iff_ne.mpr hSL0
        have hS1Ne : st1.sig ≠ 0 := fun h => hSL0 (hsiff1'.mpr h)
        simp only [hEq0, Bool.false_eq_true, ↓reduceIte]
        rw [hStopNext _ _ (by dsimp only; omega)]
        dsimp only
        exact ⟨by omega, by rw [← hModComb, ← hs1'], by omega, he1', hr1',
          ⟨fun h => by omega, fun h => by omega⟩,
          fun _ => by have := hexp1' (Nat.pos_of_ne_zero hSL0); omega⟩

private theorem stepImpParseFixedS6Core_noExp {raw : List UInt8} {neg : Bool}
    {pos1 : Nat} {st1 st2 : StepImpRealScan}
    (h0 : 0 < raw.length)
    (hSign : (if stepImpByteAt raw 0 == 45 then (true, 1)
              else if stepImpByteAt raw 0 == 43 then (false, 1) else (false, 0)) = (neg, pos1))
    (hInt : stepImpScanIntFuel raw (raw.length - pos1)
      { pos := pos1, intDigits := 0, sig := 0, sigLen := 0,
        roundDg := 0, extra := 0, lsdExp := 0 } = st1)
    (hIntPos : st1.intDigits ≠ 0)
    (hDot : st1.pos < raw.length ∧ stepImpByteAt raw st1.pos = 46)
    (hFrac : stepImpScanFracFuel raw (raw.length - (st1.pos + 1)) 0
      { st1 with pos := st1.pos + 1 } = st2)
    (hNoE : st2.pos < raw.length →
      stepImpByteAt raw st2.pos ≠ 69 ∧ stepImpByteAt raw st2.pos ≠ 101)
    (hZeroOrExact : st2.sigLen = 0 ∨ (st2.lsdExp = -6 ∧ st2.roundDg = 0)) :
    stepImpParseFixedS6Core raw 0 =
      some (if st2.sigLen = 0 then 0
            else if neg && st2.sig != 0 then -(st2.sig : Int) else (st2.sig : Int),
            st2.pos) := by
  unfold stepImpParseFixedS6Core
  have hNotGe : ¬ (0 ≥ raw.length) := by omega
  simp only [hNotGe, ↓reduceIte]
  rw [hSign]
  dsimp only
  rw [hInt]
  have hIntNe0 : (st1.intDigits == 0) = false := beq_eq_false_iff_ne.mpr hIntPos
  have hDotT : (decide (st1.pos < raw.length) && stepImpByteAt raw st1.pos == 46) = true := by
    simp [hDot.1, hDot.2]
  simp only [hIntNe0, Bool.false_eq_true, ↓reduceIte, hDotT]
  rw [hFrac]
  have hNoET : (decide (st2.pos < raw.length) &&
      (stepImpByteAt raw st2.pos == 69 || stepImpByteAt raw st2.pos == 101)) = false := by
    by_cases hlt : st2.pos < raw.length
    · rcases hNoE hlt with ⟨h69, h101⟩
      simp [beq_eq_false_iff_ne.mpr h69, beq_eq_false_iff_ne.mpr h101]
    · simp [hlt]
  simp only [hNoET, Bool.false_eq_true, ↓reduceIte]
  rcases hZeroOrExact with hSL0 | ⟨hExp, hRd0⟩
  · simp [hSL0]
  · by_cases hSL0 : st2.sigLen = 0
    · simp [hSL0]
    · have hSLF : (st2.sigLen == 0) = false := beq_eq_false_iff_ne.mpr hSL0
      simp only [hSLF, Bool.false_eq_true, ↓reduceIte, hExp, hRd0, hSL0]
      have hSh0 : (-6 : Int) + 0 + 6 = 0 := rfl
      simp only [hSh0, show ¬ ((0 : Int) > 0) by decide, show ((0 : Int) == 0) = true from rfl,
        show ¬ (0 ≥ 5) by decide, ↓reduceIte]

/-- **[HEADLINE MATH 2: Exact `StepExportV3` → `StepImport` `S6` Fixed-Point Round-Trip]**
For EVERY signed integer `v : Int` in exact `S6` bounds (`-(stepImpMaxS6 : Int) ≤ v ≤ stepImpMaxS6`)
and ANY STEP delimiter tail (not starting with ASCII digit, `'.'`, `'E'`, or `'e'`),
`stepImpParseFixedS6Core` recovers the EXACT integer `v` and exact formatted byte length of
`StepExportV3`'s `stepV3FixedI64Bytes false v` (`scale_pow10 = 6`). -/
public theorem stepImp_parse_fixed_s6_roundtrip_stepV3 (v : Int) (tail : List UInt8)
    (hLo : -(stepImpMaxS6 : Int) ≤ v) (hHi : v ≤ (stepImpMaxS6 : Int))
    (hTail : tail ≠ [] →
      let c := stepImpByteAt tail 0
      ¬ (48 ≤ c ∧ c ≤ 57) ∧ c ≠ 46 ∧ c ≠ 69 ∧ c ≠ 101) :
    stepImpParseFixedS6Core (stepV3FixedI64Bytes false v ++ tail) 0 =
      some (v, (stepV3FixedI64Bytes false v).length) := by
  have hM : stepImpMaxS6 = 999999999999999999 := rfl
  by_cases hv0 : v = 0
  · subst hv0
    have hBytes : stepV3FixedI64Bytes false 0 = [UInt8.ofNat 48, UInt8.ofNat 46] := by decide
    rw [hBytes]
    let raw0 := [UInt8.ofNat 48, UInt8.ofNat 46] ++ tail
    have hInt0 : stepImpScanIntFuel raw0 (raw0.length - 0)
        { pos := 0, intDigits := 0, sig := 0, sigLen := 0, roundDg := 0, extra := 0, lsdExp := 0 } =
        { pos := 1, intDigits := 1, sig := 0, sigLen := 0, roundDg := 0, extra := 0, lsdExp :=
          0 } := by
      have hLen : raw0.length - 0 = 1 + (tail.length + 1) := by simp [raw0]; omega
      rw [hLen, stepImpScanInt_split 1 (tail.length + 1)]
      have hS1 : stepImpScanIntFuel raw0 1
          { pos := 0, intDigits := 0, sig := 0, sigLen := 0, roundDg := 0, extra := 0, lsdExp :=
            0 } =
          { pos := 1, intDigits := 1, sig := 0, sigLen := 0, roundDg := 0, extra := 0, lsdExp :=
            0 } := by
        unfold stepImpScanIntFuel
        have h0L : 0 < raw0.length := by simp [raw0]
        have hB0 : stepImpByteAt raw0 0 = 48 := rfl
        simp [h0L, hB0, stepImpScanIntFuel]
      rw [hS1]
      apply stepImpScanInt_stop
      intro _; have hB1 : stepImpByteAt raw0 1 = 46 := rfl; rw [hB1]; omega
    have hFrac0 : stepImpScanFracFuel raw0 (raw0.length - 2) 0
        { pos := 2, intDigits := 1, sig := 0, sigLen := 0, roundDg := 0, extra := 0, lsdExp := 0 } =
        { pos := 2, intDigits := 1, sig := 0, sigLen := 0, roundDg := 0, extra := 0, lsdExp :=
          0 } := by
      apply stepImpScanFrac_stop
      intro hlt
      have htNe : tail ≠ [] := by intro h; simp [raw0, h] at hlt
      have hB2 : stepImpByteAt raw0 2 = stepImpByteAt tail 0 := by
        simp only [raw0]; rw [stepImpByteAt_append_right (by decide)]; rfl
      rw [hB2]; exact (hTail htNe).1
    have hNoE0 : 2 < raw0.length → stepImpByteAt raw0 2 ≠ 69 ∧ stepImpByteAt raw0 2 ≠ 101 := by
      intro hlt
      have htNe : tail ≠ [] := by intro h; simp [raw0, h] at hlt
      have hB2 : stepImpByteAt raw0 2 = stepImpByteAt tail 0 := by
        simp only [raw0]; rw [stepImpByteAt_append_right (by decide)]; rfl
      rw [hB2]; exact ⟨(hTail htNe).2.2.1, (hTail htNe).2.2.2⟩
    have hRes := stepImpParseFixedS6Core_noExp (raw := raw0) (neg := false) (pos1 := 0)
      (by simp [raw0]) (by have hB0 : stepImpByteAt raw0 0 = 48 := rfl; simp [hB0])
      hInt0 (by decide) ⟨by simp [raw0], rfl⟩ hFrac0 hNoE0 (Or.inl rfl)
    simpa [raw0] using hRes
  · let mag : Nat := v.natAbs
    have hMagPos : 1 ≤ mag := by omega
    have hMagLe : mag ≤ stepImpMaxS6 := by omega
    let whole : Nat := mag / 1000000
    let frac : Nat := mag % 1000000
    have hWholeLt : whole < 10 ^ 12 := by omega
    have hFracLt : frac < 10 ^ 6 := by omega
    rcases stepV3DecNatLen_bounds hWholeLt with ⟨hDGe1, hDLe12, hWholePow⟩
    let d : Nat := stepV3DecNatLen whole
    let neg : Bool := decide (v < 0)
    let signPre : List UInt8 := if neg then [UInt8.ofNat 45] else []
    have hFmt : stepV3FixedI64Bytes false v =
        signPre ++ stepV3DecFixedBytes d whole ++ [UInt8.ofNat 46] ++
          stepV3DecFixedBytes 6 frac := by
      unfold stepV3FixedI64Bytes stepV3FixedU64Bytes stepV3DecNatBytes
      have hMNe : mag ≠ 0 := by omega
      by_cases hNeg : v < 0
      · have hNT : neg = true := decide_eq_true hNeg
        simp only [hNeg, ↓reduceIte, hMNe, Bool.false_eq_true, signPre, hNT, d, whole, frac, mag]
        have hMin : stepV3AsciiBytes "-" = [UInt8.ofNat 45] := by decide
        have hDot : stepV3AsciiBytes "." = [UInt8.ofNat 46] := by decide
        rw [hMin, hDot]; simp [List.append_assoc]
      · have hNF : neg = false := decide_eq_false hNeg
        simp only [hNeg, ↓reduceIte, hMNe, Bool.false_eq_true, signPre, hNF, d, whole, frac, mag]
        have hDot : stepV3AsciiBytes "." = [UInt8.ofNat 46] := by decide
        rw [hDot]; simp [List.append_assoc]
    have hFmtLen : (stepV3FixedI64Bytes false v).length = signPre.length + d + 1 + 6 := by
      rw [hFmt]; simp [stepV3DecFixedBytes_len]; omega
    let raw := stepV3FixedI64Bytes false v ++ tail
    have hRawEq1 : raw = signPre ++ stepV3DecFixedBytes d whole ++
        ([UInt8.ofNat 46] ++ stepV3DecFixedBytes 6 frac ++ tail) := by
      simp [raw, hFmt, List.append_assoc]
    have hRawEq2 : raw = (signPre ++ stepV3DecFixedBytes d whole ++ [UInt8.ofNat 46]) ++
        stepV3DecFixedBytes 6 frac ++ tail := by
      simp [raw, hFmt, List.append_assoc]
    have h0Lt : 0 < raw.length := by simp [raw, hFmtLen]; omega
    have hSignStep :
        (if stepImpByteAt raw 0 == 45 then (true, 1)
         else if stepImpByteAt raw 0 == 43 then (false, 1) else (false, 0)) =
        (neg, signPre.length) := by
      by_cases hNeg : neg = true
      · have hB0 : stepImpByteAt raw 0 = 45 := by
          rw [hRawEq1]; simp [signPre, hNeg]; rfl
        simp [hB0, hNeg, signPre]
      · have hNF : neg = false := Bool.eq_false_iff.mpr hNeg
        have hDig0 : ∃ c, stepImpByteAt raw 0 = c ∧ 48 ≤ c ∧ c ≤ 57 := by
          have hAllDig : ∀ k m i, i < k →
              48 ≤ stepImpByteAt (stepV3DecFixedBytes k m) i ∧
              stepImpByteAt (stepV3DecFixedBytes k m) i ≤ 57 := by
            intro k
            induction k with
            | zero => intro _ _ hi; omega
            | succ k ihk =>
              intro m i hi
              dsimp only [stepV3DecFixedBytes]
              by_cases hlt : i < k
              · rw [stepImpByteAt_append_left (by rw [stepV3DecFixedBytes_len]; exact hlt)]
                exact ihk (m / 10) i hlt
              · have hiEq : i = k := by omega
                subst hiEq
                rw [stepImpByteAt_append_right
                  (by rw [stepV3DecFixedBytes_len]; exact Nat.le_refl _),
                  stepV3DecFixedBytes_len, Nat.sub_self]
                change 48 ≤ (UInt8.ofNat (48 + m % 10)).toNat ∧
                  (UInt8.ofNat (48 + m % 10)).toNat ≤ 57
                have hMlt : m % 10 < 10 := Nat.mod_lt m (by decide)
                simp [UInt8.ofNat, UInt8.toNat, Nat.mod_eq_of_lt (by omega : 48 + m % 10 < 256)]
                omega
          rw [hRawEq1]; simp only [signPre, hNF, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          rw [stepImpByteAt_append_left (by rw [stepV3DecFixedBytes_len]; omega)]
          exact ⟨_, rfl, hAllDig d whole 0 (by omega)⟩
        rcases hDig0 with ⟨c, hc, h48, h57⟩
        simp [hc, hNF, signPre, beq_eq_false_iff_ne.mpr (by omega : c ≠ 45),
          beq_eq_false_iff_ne.mpr (by omega : c ≠ 43)]
    have hIntRes := stepImpScanInt_decFixed d whole signPre
      ([UInt8.ofNat 46] ++ stepV3DecFixedBytes 6 frac ++ tail)
      (raw.length - signPre.length)
      { pos := signPre.length, intDigits := 0, sig := 0, sigLen := 0,
        roundDg := 0, extra := 0, lsdExp := 0 }
      rfl (by simp [raw, hFmtLen]; omega) (by dsimp only; omega) rfl (by simp)
      (fun h => by dsimp only at h; omega)
      (fun _ => by
        have hB : stepImpByteAt ([UInt8.ofNat 46] ++ stepV3DecFixedBytes 6 frac ++ tail) 0 = 46 :=
          rfl
        rw [hB]; omega)
    dsimp only at hIntRes
    rw [← hRawEq1] at hIntRes
    rcases hIntRes with ⟨hiPos, hiDig, hiSig, hiSL, hiExt, hiRd, hiIff, hiExp⟩
    simp only [Nat.zero_add, Nat.zero_mul] at hiDig hiSig hiSL
    rw [Nat.mod_eq_of_lt hWholePow] at hiSig
    let st1 := stepImpScanIntFuel raw (raw.length - signPre.length)
      { pos := signPre.length, intDigits := 0, sig := 0, sigLen := 0,
        roundDg := 0, extra := 0, lsdExp := 0 }
    have hiPos' : st1.pos = signPre.length + d := hiPos
    have hiDig' : st1.intDigits = d := hiDig
    have hiSig' : st1.sig = whole := hiSig
    have hiSL' : st1.sigLen ≤ d := hiSL
    have hiRd' : st1.roundDg = 0 := hiRd
    have hDotPosLt : st1.pos < raw.length := by rw [hiPos']; simp [raw, hFmtLen]; omega
    have hDotByte : stepImpByteAt raw st1.pos = 46 := by
      rw [hRawEq1, hiPos']
      have hL : (signPre ++ stepV3DecFixedBytes d whole).length = signPre.length + d := by
        simp [stepV3DecFixedBytes_len]
      rw [stepImpByteAt_append_right (by omega), hL, Nat.sub_self]; rfl
    have hFracRes := stepImpScanFrac_decFixed 6 frac
      (signPre ++ stepV3DecFixedBytes d whole ++ [UInt8.ofNat 46]) tail
      (raw.length - (st1.pos + 1)) 0 { st1 with pos := st1.pos + 1 }
      (by simp [stepV3DecFixedBytes_len, hiPos']; omega)
      (by simp [raw, hFmtLen, hiPos']; omega)
      (by dsimp only; omega) hiExt hiIff (by simpa using hiExp) (fun ht => (hTail ht).1)
    dsimp only at hFracRes
    rw [← hRawEq2] at hFracRes
    rcases hFracRes with ⟨hfPos, hfSig, hfSL, hfExt, hfRd, hfIff, hfExp⟩
    let st2 := stepImpScanFracFuel raw (raw.length - (st1.pos + 1)) 0 { st1 with pos := st1.pos +
      1 }
    have hEndPos : st2.pos = (stepV3FixedI64Bytes false v).length := by
      have h1 : st2.pos = (signPre ++ stepV3DecFixedBytes d whole ++ [UInt8.ofNat 46]).length + 6 :=
        hfPos
      simp [stepV3DecFixedBytes_len, hFmtLen] at h1 ⊢; omega
    have hMagFinal : st2.sig = mag := by
      have h1 : st2.sig = st1.sig * 10 ^ 6 + frac % 10 ^ 6 := hfSig
      rw [hiSig', Nat.mod_eq_of_lt hFracLt] at h1
      change st2.sig = (mag / 1000000) * 1000000 + mag % 1000000 at h1
      omega
    have hSLPos : st2.sigLen > 0 := by
      by_cases h0 : st2.sigLen = 0
      · have : st2.sig = 0 := hfIff.mp h0; omega
      · omega
    have hExpFinal : st2.lsdExp = -6 := by simpa using hfExp hSLPos
    have hRd0 : st2.roundDg = 0 := by change st2.roundDg = st1.roundDg at hfRd; omega
    have hNoE : st2.pos < raw.length →
        stepImpByteAt raw st2.pos ≠ 69 ∧ stepImpByteAt raw st2.pos ≠ 101 := by
      intro hlt
      have htNe : tail ≠ [] := by intro h; rw [hEndPos] at hlt; simp [raw, h] at hlt
      have hB : stepImpByteAt raw st2.pos = stepImpByteAt tail 0 := by
        rw [hEndPos]; simp only [raw]
        rw [stepImpByteAt_append_right (Nat.le_refl _), Nat.sub_self]
      rw [hB]; exact ⟨(hTail htNe).2.2.1, (hTail htNe).2.2.2⟩
    have hRes := stepImpParseFixedS6Core_noExp (st1 := st1) (st2 := st2)
      h0Lt hSignStep rfl (by omega) ⟨hDotPosLt, hDotByte⟩ rfl hNoE (Or.inr ⟨hExpFinal, hRd0⟩)
    rw [hRes, hEndPos, hMagFinal]
    have hSLNe0 : ¬ (st2.sigLen = 0) := by omega
    have hMagNe0 : (mag != 0) = true := bne_iff_ne.mpr (by omega)
    simp only [hSLNe0, ↓reduceIte, hMagNe0, Bool.and_true, Option.some.injEq, Prod.mk.injEq,
      and_true]
    by_cases hNeg : v < 0
    · simp only [neg, decide_eq_true hNeg, ↓reduceIte, mag]; omega
    · simp only [neg, decide_eq_false hNeg, Bool.false_eq_true, ↓reduceIte, mag]; omega

#assert_std3 stepImp_parse_fixed_s6_roundtrip_stepV3

end LeanQbe.T.Examples.BRep.Proofs
