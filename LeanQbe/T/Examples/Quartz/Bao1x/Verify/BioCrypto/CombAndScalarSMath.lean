/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Spec

/-!
# Signed `2×w`-Comb Scalar Decomposition & Phase B `scalar_s` Foundations
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

open LeanQbe.T.Examples.Crypto.Ed25519 (edL edC)

@[expose] public section

/-! ## 4. Signed `2×6`-Comb (and `2×4`-Comb) Decomposition & Phase B `scalar_s` -/

/-! ### 4.1 Signed `2×w`-Comb Scalar Decomposition (`ed25519_4core_c2.S` & `ed25519_1core.S`) -/

/-- Constant-time odd adjustment modulo `edL`: `k = r` if `r` is odd, else `r + edL`. -/
def oddAdjustL (r : Nat) : Nat :=
  if r % 2 = 1 then r else r + edL

theorem oddAdjustL_odd (r : Nat) : oddAdjustL r % 2 = 1 := by
  unfold oddAdjustL
  have hL : edL % 2 = 1 := by decide
  split <;> omega

theorem oddAdjustL_mod_L (r : Nat) : oddAdjustL r % edL = r % edL := by
  unfold oddAdjustL
  split
  · rfl
  · exact Nat.add_mod_right r edL

theorem oddAdjustL_lt_256 (r : Nat) (hr : r < 2 ^ 255) : oddAdjustL r < 2 ^ 256 := by
  unfold oddAdjustL
  have hL : edL < 2 ^ 253 := by decide
  split <;> omega

/-- Bit `i` of natural number `b` (`∈ {0, 1}`). -/
def natBit (b i : Nat) : Nat := (b / 2 ^ i) % 2

/-- Signed bit `∈ {-1, +1}` corresponding to bit `i` of `b`. -/
def signedBit (b i : Nat) : Int := 2 * (natBit b i : Int) - 1

/-- Sum of `n` consecutive weighted unsigned bits `∑_{i=0}^{n-1} bit(b, i) * 2^i`. -/
def sumBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, b => sumBits n b + natBit b n * 2 ^ n

/-- Sum of `n` consecutive weighted signed bits `∑_{i=0}^{n-1} (2 * bit(b, i) - 1) * 2^i`. -/
def sumSignedBits : Nat → Nat → Int
  | 0, _ => 0
  | n + 1, b => sumSignedBits n b + signedBit b n * (2 ^ n : Int)

theorem sumBits_eq_mod (n b : Nat) : sumBits n b = b % 2 ^ n := by
  induction n with
  | zero => simp [sumBits, Nat.mod_one]
  | succ n ih =>
    simp only [sumBits, natBit, ih]
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ n)]

theorem sumSignedBits_eq (n b : Nat) :
    sumSignedBits n b = 2 * ((b % 2 ^ n : Nat) : Int) - ((2 ^ n : Int) - 1) := by
  induction n with
  | zero => simp [sumSignedBits]
  | succ n ih =>
    simp only [sumSignedBits, signedBit, ih]
    have hsb := sumBits_eq_mod (n + 1) b
    simp only [sumBits, sumBits_eq_mod] at hsb
    have hpow : (2 ^ (n + 1) : Int) = 2 * (2 ^ n : Int) := by rw [Int.pow_succ]; omega
    have hcast : ((b % 2 ^ (n + 1) : Nat) : Int) =
        ((b % 2 ^ n : Nat) : Int) + (natBit b n : Int) * (2 ^ n : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) hsb
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at this
      exact this.symm
    grind

/-- Signed-bit word encoding for odd `k < 2^N`: `b = (k / 2) + 2^(N - 1)`. -/
def combBits (N k : Nat) : Nat := k / 2 + 2 ^ (N - 1)

/-- Core signed-binary reconstruction theorem: for ANY odd `k < 2^N` (`N ≥ 1`),
`∑_{i=0}^{N-1} (2 * bit(combBits N k, i) - 1) * 2^i = k`! -/
theorem signedBit_reconstruct (N k : Nat) (hN : 1 ≤ N) (hodd : k % 2 = 1) (hk : k < 2 ^ N) :
    sumSignedBits N (combBits N k) = (k : Int) := by
  rw [sumSignedBits_eq]
  unfold combBits
  have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
    cases N with
    | zero => omega
    | succ m => rw [Nat.add_sub_cancel, Nat.pow_succ]; omega
  have hlt : k / 2 + 2 ^ (N - 1) < 2 ^ N := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have hpowI : (2 ^ N : Int) = 2 * ((2 ^ (N - 1) : Nat) : Int) := by
    have := congrArg (fun x : Nat => (x : Int)) hpow
    rw [Int.natCast_mul, Int.natCast_pow] at this
    exact this
  omega

/-- Sentinel bit theorem: bit `N - 1` of `combBits N k` is ALWAYS `1` when `k < 2^N`! -/
theorem combBits_top_bit (N k : Nat) (hN : 1 ≤ N) (hk : k < 2 ^ N) :
    natBit (combBits N k) (N - 1) = 1 := by
  unfold natBit combBits
  have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
    cases N with
    | zero => omega
    | succ m => rw [Nat.add_sub_cancel, Nat.pow_succ]; omega
  have hlt : k / 2 < 2 ^ (N - 1) := by omega
  have hpos : 0 < 2 ^ (N - 1) := Nat.pow_pos (by decide)
  have hdiv : (k / 2 + 2 ^ (N - 1)) / 2 ^ (N - 1) = 1 := by
    rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
  rw [hdiv]

/-- Extract the `w`-bit unsigned comb slice for half `h ∈ {0, 1}`, column `j < d`, from `b`,
exactly matching `c2_get_cmd` (`ed25519_4core_c2.S:100-126`) and `pop_comb_bits`. -/
def combExtractBitsAux (w d b h j : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => combExtractBitsAux w d b h j m + natBit b (w * d * h + d * m + j) * 2 ^ m

def combExtractBits (w d b h j : Nat) : Nat :=
  combExtractBitsAux w d b h j w

/-- Decode `w`-bit unsigned slice into `(neg, idx)` with `idx < 2^(w-1)`
(`ed25519_4core_c2.S:128-138` & `ed25519_1core.S:342-345`):
`neg = (top_bit == 0)`, `idx = if neg then (2^(w-1) - 1) - (bits % 2^(w-1)) else bits % 2^(w-1)`. -/
def combDecodeCmd (w bits : Nat) : Bool × Nat :=
  let top := bits / 2 ^ (w - 1)
  let neg := top == 0
  let lo := bits % 2 ^ (w - 1)
  let idx := if neg then (2 ^ (w - 1) - 1) - lo else lo
  (neg, idx)

/-- Scalar multiple of `B` stored in precomputed table `T_h[idx]` for `idx < 2^(w-1)`:
top tooth `w - 1` has sign `+1`, teeth `m = 0 .. w - 2` have signs `2 * bit(idx, m) - 1`. -/
def combTableValAux (d idx : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => combTableValAux d idx m + signedBit idx m * (2 ^ (d * m) : Int)

def combTableVal (w d h idx : Nat) : Int :=
  (2 ^ (w * d * h) : Int) * ((2 ^ (d * (w - 1)) : Int) + combTableValAux d idx (w - 1))

/-- Signed comb digit `±T_h[idx]` selected by `combDecodeCmd`. -/
def combDigit (w d b h j : Nat) : Int :=
  let (neg, idx) := combDecodeCmd w (combExtractBits w d b h j)
  if neg then -combTableVal w d h idx else combTableVal w d h idx

/-- Direct signed tooth sum for half `h`, column `j`. -/
def combToothSum (w d b h j : Nat) : Nat → Int
  | 0 => 0
  | m + 1 =>
    combToothSum w d b h j m + signedBit b (w * d * h + d * m + j) * (2 ^ (d * m) : Int)

private theorem combExtractBitsAux_lt (w d b h j m : Nat) :
    combExtractBitsAux w d b h j m < 2 ^ m := by
  induction m with
  | zero => simp [combExtractBitsAux]
  | succ m ih =>
    simp only [combExtractBitsAux]
    have hb : natBit b (w * d * h + d * m + j) ≤ 1 := by unfold natBit; omega
    have hbm : natBit b (w * d * h + d * m + j) * 2 ^ m ≤ 2 ^ m := by
      simpa using Nat.mul_le_mul_right (2 ^ m) hb
    have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    omega

private theorem combExtractBitsAux_bit (w d b h j m i : Nat) (hi : i < m) :
    natBit (combExtractBitsAux w d b h j m) i = natBit b (w * d * h + d * i + j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [combExtractBitsAux]
    have hlt := combExtractBitsAux_lt w d b h j m
    by_cases him : i < m
    · have hdvd : 2 ^ (i + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨c, hc⟩
      have hpow : 2 ^ m = 2 ^ i * (2 * c) := by rw [hc, Nat.pow_succ]; grind
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have hdiv : (combExtractBitsAux w d b h j m +
          natBit b (w * d * h + d * m + j) * 2 ^ m) / 2 ^ i =
          combExtractBitsAux w d b h j m / 2 ^ i +
          2 * (natBit b (w * d * h + d * m + j) * c) := by
        have hre : natBit b (w * d * h + d * m + j) * 2 ^ m =
            (2 * (natBit b (w * d * h + d * m + j) * c)) * 2 ^ i := by rw [hpow]; grind
        rw [hre, Nat.add_mul_div_right _ _ hpos]
      unfold natBit at hdiv ⊢
      rw [hdiv, Nat.add_mul_mod_self_left]
      exact ih him
    · have heq : i = m := by omega
      subst heq
      unfold natBit
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hb : (b / 2 ^ (w * d * h + d * i + j)) % 2 < 2 := Nat.mod_lt _ (by decide)
      exact Nat.mod_eq_of_lt hb

private theorem natBit_complement (k x i : Nat) (hx : x < 2 ^ k) (hi : i < k) :
    natBit (2 ^ k - 1 - x) i = 1 - natBit x i := by
  have h1 : x + (2 ^ k - 1 - x) = 2 ^ k - 1 := by omega
  have hdvd : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
  rcases hdvd with ⟨c, hc⟩
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  have hc_pos : 0 < c := by
    cases c with
    | zero => simp at hc
    | succ _ => omega
  have hmod_le : x % 2 ^ i + (2 ^ k - 1 - x) % 2 ^ i = 2 ^ i - 1 := by
    have h2 : (x + (2 ^ k - 1 - x)) % 2 ^ i = 2 ^ i - 1 := by
      rw [h1]
      have hdivi : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      rcases hdivi with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq
        | succ _ => omega
      have hre : 2 ^ k - 1 = (2 ^ i - 1) + 2 ^ i * (q - 1) := by
        rw [hq]; cases q with | zero => omega | succ q' => simp [Nat.mul_succ]; omega
      rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hxm : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
    have hym : (2 ^ k - 1 - x) % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
    have h3 : (x % 2 ^ i + (2 ^ k - 1 - x) % 2 ^ i) % 2 ^ i = 2 ^ i - 1 := by
      rw [← Nat.add_mod, h2]
    by_cases hlt : x % 2 ^ i + (2 ^ k - 1 - x) % 2 ^ i < 2 ^ i
    · rw [Nat.mod_eq_of_lt hlt] at h3; omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)] at h3; omega
  have hdiv_sum : x / 2 ^ i + (2 ^ k - 1 - x) / 2 ^ i = 2 * c - 1 := by
    have hx_d := Nat.div_add_mod x (2 ^ i)
    have hy_d := Nat.div_add_mod (2 ^ k - 1 - x) (2 ^ i)
    have htot : 2 ^ i * (x / 2 ^ i + (2 ^ k - 1 - x) / 2 ^ i) + (2 ^ i - 1) =
        2 ^ i * (2 * c) - 1 := by
      have h2k : 2 ^ k = 2 ^ i * (2 * c) := by rw [hc, hpow]; grind
      rw [Nat.mul_add]; omega
    have hsub : 2 ^ i * (x / 2 ^ i + (2 ^ k - 1 - x) / 2 ^ i) = 2 ^ i * (2 * c - 1) := by
      have : 2 ^ i * (2 * c) = 2 ^ i * (2 * c - 1) + 2 ^ i := by
        cases h2c : 2 * c with | zero => omega | succ m => simp [Nat.mul_succ]
      omega
    exact Nat.eq_of_mul_eq_mul_left hpos hsub
  unfold natBit
  omega

/-- Exact signed-digit theorem: decoding the `w`-bit slice and looking up `±T_h[idx]` equals
the exact signed weighted tooth sum `2^(w*d*h) * ∑_{m=0}^{w-1} (2*b_{pos} - 1) * 2^(d*m)`! -/
theorem combDigit_eq_toothSum (w d b h j : Nat) (hw : 1 ≤ w) :
    combDigit w d b h j = (2 ^ (w * d * h) : Int) * combToothSum w d b h j w := by
  unfold combDigit combDecodeCmd combExtractBits combTableVal
  have hlt_lo : combExtractBitsAux w d b h j (w - 1) < 2 ^ (w - 1) :=
    combExtractBitsAux_lt w d b h j (w - 1)
  have hsplit : combExtractBitsAux w d b h j w =
      combExtractBitsAux w d b h j (w - 1) +
      natBit b (w * d * h + d * (w - 1) + j) * 2 ^ (w - 1) := by
    cases w with | zero => omega | succ m => simp [combExtractBitsAux]
  have hpos : 0 < 2 ^ (w - 1) := Nat.pow_pos (by decide)
  have htop : combExtractBitsAux w d b h j w / 2 ^ (w - 1) =
      natBit b (w * d * h + d * (w - 1) + j) := by
    rw [hsplit, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt_lo, Nat.zero_add]
  have hlo : combExtractBitsAux w d b h j w % 2 ^ (w - 1) =
      combExtractBitsAux w d b h j (w - 1) := by
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_lo]
  have htooth_split : combToothSum w d b h j w =
      combToothSum w d b h j (w - 1) +
      signedBit b (w * d * h + d * (w - 1) + j) * (2 ^ (d * (w - 1)) : Int) := by
    cases w with | zero => omega | succ m => simp [combToothSum]
  rw [htop, hlo, htooth_split]
  let lo := combExtractBitsAux w d b h j (w - 1)
  have hbit_top : natBit b (w * d * h + d * (w - 1) + j) = 0 ∨
      natBit b (w * d * h + d * (w - 1) + j) = 1 := by unfold natBit; omega
  rcases hbit_top with hb0 | hb1
  · simp only [hb0, beq_self_eq_true, ↓reduceIte]
    have haux : ∀ m ≤ w - 1, combTableValAux d (2 ^ (w - 1) - 1 - lo) m =
        -combToothSum w d b h j m := by
      intro m hm
      induction m with
      | zero => simp [combTableValAux, combToothSum]
      | succ m ih =>
        simp only [combTableValAux, combToothSum, ih (by omega)]
        have hcomp := natBit_complement (w - 1) lo m hlt_lo (by omega)
        have hlo_bit := combExtractBitsAux_bit w d b h j (w - 1) m (by omega)
        unfold signedBit
        rw [hcomp, hlo_bit]
        have hb_le : natBit b (w * d * h + d * m + j) ≤ 1 := by unfold natBit; omega
        have : (2 * ((1 - natBit b (w * d * h + d * m + j) : Nat) : Int) - 1) =
            -(2 * (natBit b (w * d * h + d * m + j) : Int) - 1) := by omega
        rw [this]; grind
    rw [haux (w - 1) (Nat.le_refl _)]
    have hs0 : signedBit b (w * d * h + d * (w - 1) + j) = -1 := by
      unfold signedBit; rw [hb0]; decide
    rw [hs0]; grind
  · simp only [hb1, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have haux : ∀ m ≤ w - 1, combTableValAux d lo m = combToothSum w d b h j m := by
      intro m hm
      induction m with
      | zero => simp [combTableValAux, combToothSum]
      | succ m ih =>
        simp only [combTableValAux, combToothSum, ih (by omega)]
        have hlo_bit := combExtractBitsAux_bit w d b h j (w - 1) m (by omega)
        unfold signedBit; rw [hlo_bit]
    rw [haux (w - 1) (Nat.le_refl _)]
    have hs1 : signedBit b (w * d * h + d * (w - 1) + j) = 1 := by
      unfold signedBit; rw [hb1]; decide
    rw [hs1]; grind

/-- Horner comb evaluation loop from column `j = d - 1` down to `0`
(exact scalar analog of `DBL + MADD_hi + MADD_lo` in `ed25519_4core_c2.S` & `ed25519_1core.S`). -/
def combHornerAux (w d b : Nat) : Nat → Int → Int
  | 0, acc => acc
  | j + 1, acc =>
    combHornerAux w d b j (2 * acc + combDigit w d b 1 j + combDigit w d b 0 j)

def combHorner (w d b : Nat) : Int :=
  combHornerAux w d b d 0

/-- Direct column sum `∑_{j=0}^{n-1} 2^j * (combDigit 1 j + combDigit 0 j)`. -/
def combColSum (w d b : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => combColSum w d b n + (2 ^ n : Int) * (combDigit w d b 1 n + combDigit w d b 0 n)

private theorem combHornerAux_eq (w d b n : Nat) (acc : Int) :
    combHornerAux w d b n acc = (2 ^ n : Int) * acc + combColSum w d b n := by
  induction n generalizing acc with
  | zero => simp [combHornerAux, combColSum]
  | succ n ih =>
    simp only [combHornerAux, combColSum, ih]
    have hp : (2 ^ (n + 1) : Int) = 2 * (2 ^ n : Int) := by rw [Int.pow_succ]; omega
    rw [hp]; grind

/-- Block sum of signed bits starting at offset `off` for length `len`. -/
def sumSignedRange (b off : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => sumSignedRange b off len + signedBit b (off + len) * (2 ^ (off + len) : Int)

private theorem sumSignedRange_zero (b len : Nat) :
    sumSignedRange b 0 len = sumSignedBits len b := by
  induction len with
  | zero => simp [sumSignedRange, sumSignedBits]
  | succ len ih => simp [sumSignedRange, sumSignedBits, ih]

private theorem sumSignedRange_add (b off m n : Nat) :
    sumSignedRange b off (m + n) = sumSignedRange b off m + sumSignedRange b (off + m) n := by
  induction n with
  | zero => simp [sumSignedRange]
  | succ n ih =>
    have hadd : m + (n + 1) = (m + n) + 1 := by omega
    rw [hadd]
    simp only [sumSignedRange, ih]
    have h1 : off + (m + n) = off + m + n := by omega
    rw [h1]; grind

private def combHalfColSum (w d b h m : Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
    combHalfColSum w d b h m n +
      (2 ^ n : Int) * ((2 ^ (w * d * h) : Int) * combToothSum w d b h n m)

private theorem combHalfColSum_tooth_succ (w d b h m n : Nat) :
    combHalfColSum w d b h (m + 1) n =
      combHalfColSum w d b h m n + sumSignedRange b (w * d * h + d * m) n := by
  induction n with
  | zero => simp [combHalfColSum, sumSignedRange]
  | succ n ih =>
    simp only [combHalfColSum, combToothSum, sumSignedRange, ih]
    have hpow : (2 ^ (w * d * h + d * m + n) : Int) =
        (2 ^ n : Int) * ((2 ^ (w * d * h) : Int) * (2 ^ (d * m) : Int)) := by
      rw [Int.pow_add, Int.pow_add]; grind
    rw [hpow]; grind

private theorem combHalfColSum_eq_range (w d b h m : Nat) :
    combHalfColSum w d b h m d = sumSignedRange b (w * d * h) (d * m) := by
  induction m with
  | zero =>
    have hzero : ∀ n, combHalfColSum w d b h 0 n = 0 := by
      intro n; induction n with
      | zero => simp [combHalfColSum]
      | succ n ih => simp [combHalfColSum, combToothSum, ih]
    simp [hzero, sumSignedRange]
  | succ m ih =>
    rw [combHalfColSum_tooth_succ, ih, Nat.mul_succ, sumSignedRange_add]

/-- General signed `2×w`-comb Horner reconstruction theorem:
for any `w ≥ 1`, `d ≥ 1`, and odd `k < 2^(2 * w * d)`,
`combHorner w d (combBits (2 * w * d) k) = k`! -/
theorem comb2_reconstruct (w d k : Nat) (hw : 1 ≤ w) (hd : 1 ≤ d)
    (hodd : k % 2 = 1) (hk : k < 2 ^ (2 * w * d)) :
    combHorner w d (combBits (2 * w * d) k) = (k : Int) := by
  unfold combHorner
  rw [combHornerAux_eq, Int.mul_zero, Int.zero_add]
  let b := combBits (2 * w * d) k
  have hcol_split : ∀ n, combColSum w d b n =
      combHalfColSum w d b 1 w n + combHalfColSum w d b 0 w n := by
    intro n
    induction n with
    | zero => simp [combColSum, combHalfColSum]
    | succ n ih =>
      simp only [combColSum, combHalfColSum, ih, combDigit_eq_toothSum w d b 1 n hw,
        combDigit_eq_toothSum w d b 0 n hw]
      grind
  rw [hcol_split d, combHalfColSum_eq_range, combHalfColSum_eq_range]
  have h0 : w * d * 0 = 0 := by omega
  have h1 : w * d * 1 = d * w := by rw [Nat.mul_one, Nat.mul_comm]
  have h2 : d * w + d * w = 2 * w * d := by grind
  have hsum := sumSignedRange_add b 0 (d * w) (d * w)
  rw [Nat.zero_add, h2] at hsum
  rw [h0, h1, Int.add_comm, ← hsum, sumSignedRange_zero]
  have hN : 1 ≤ 2 * w * d := by
    have : 1 ≤ w * d := Nat.mul_pos hw hd
    omega
  exact signedBit_reconstruct (2 * w * d) k hN hodd hk

/-- Top-column sign invariant: for `h = 1, j = d - 1`, the extracted top tooth is bit `2*w*d - 1`,
which is ALWAYS `1`, so `neg = false` (`ed25519_4core_c0.S:124` & `ed25519_1core.S:497`)! -/
theorem comb2_init_nonneg (w d k : Nat) (hw : 1 ≤ w) (hd : 1 ≤ d) (hk : k < 2 ^ (2 * w * d)) :
    (combDecodeCmd w (combExtractBits w d (combBits (2 * w * d) k) 1 (d - 1))).1 = false := by
  unfold combDecodeCmd combExtractBits
  have hlt_lo : combExtractBitsAux w d (combBits (2 * w * d) k) 1 (d - 1) (w - 1) < 2 ^ (w - 1) :=
    combExtractBitsAux_lt w d (combBits (2 * w * d) k) 1 (d - 1) (w - 1)
  have hsplit : combExtractBitsAux w d (combBits (2 * w * d) k) 1 (d - 1) w =
      combExtractBitsAux w d (combBits (2 * w * d) k) 1 (d - 1) (w - 1) +
      natBit (combBits (2 * w * d) k) (w * d * 1 + d * (w - 1) + (d - 1)) * 2 ^ (w - 1) := by
    cases w with | zero => omega | succ m => simp [combExtractBitsAux]
  have hpos : 0 < 2 ^ (w - 1) := Nat.pow_pos (by decide)
  have htop : combExtractBitsAux w d (combBits (2 * w * d) k) 1 (d - 1) w / 2 ^ (w - 1) =
      natBit (combBits (2 * w * d) k) (w * d * 1 + d * (w - 1) + (d - 1)) := by
    rw [hsplit, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt_lo, Nat.zero_add]
  have hidx : w * d * 1 + d * (w - 1) + (d - 1) = 2 * w * d - 1 := by
    cases w with
    | zero => omega
    | succ m =>
      cases d with
      | zero => omega
      | succ d' => simp only [Nat.add_sub_cancel]; grind
  have hN : 1 ≤ 2 * w * d := by
    have : 1 ≤ w * d := Nat.mul_pos hw hd
    omega
  rw [htop, hidx, combBits_top_bit (2 * w * d) k hN hk]
  rfl

/-- Signed `2×6`-comb (`w = 6, d = 22, N = 264`, 4-core Ed25519) exact scalar reconstruction
for any 255-bit scalar `r < 2^255` (and in particular any `r < edL`). -/
theorem comb2x6_reconstruct (r : Nat) (hr : r < 2 ^ 255) :
    let k := oddAdjustL r
    combHorner 6 22 (combBits 264 k) = (k : Int) ∧
    (combHorner 6 22 (combBits 264 k)).toNat % edL = r % edL ∧
    (combDecodeCmd 6 (combExtractBits 6 22 (combBits 264 k) 1 21)).1 = false := by
  have hk_odd := oddAdjustL_odd r
  have hk_lt : oddAdjustL r < 2 ^ 264 := by
    have h256 := oddAdjustL_lt_256 r hr
    have : 2 ^ 256 ≤ 2 ^ 264 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hrec := comb2_reconstruct 6 22 (oddAdjustL r) (by decide) (by decide) hk_odd hk_lt
  have hnn := comb2_init_nonneg 6 22 (oddAdjustL r) (by decide) (by decide) hk_lt
  refine ⟨hrec, ?_, hnn⟩
  rw [hrec, Int.toNat_natCast]
  exact oddAdjustL_mod_L r

/-- Signed `2×4`-comb (`w = 4, d = 32, N = 256`, 1-core Ed25519) exact scalar reconstruction
for any 255-bit scalar `r < 2^255` (and in particular any `r < edL`). -/
theorem comb2x4_reconstruct (r : Nat) (hr : r < 2 ^ 255) :
    let k := oddAdjustL r
    combHorner 4 32 (combBits 256 k) = (k : Int) ∧
    (combHorner 4 32 (combBits 256 k)).toNat % edL = r % edL ∧
    (combDecodeCmd 4 (combExtractBits 4 32 (combBits 256 k) 1 31)).1 = false := by
  have hk_odd := oddAdjustL_odd r
  have hk_lt := oddAdjustL_lt_256 r hr
  have hrec := comb2_reconstruct 4 32 (oddAdjustL r) (by decide) (by decide) hk_odd hk_lt
  have hnn := comb2_init_nonneg 4 32 (oddAdjustL r) (by decide) (by decide) hk_lt
  refine ⟨hrec, ?_, hnn⟩
  rw [hrec, Int.toNat_natCast]
  exact oddAdjustL_mod_L r

/-! ### 4.2 Phase B `scalar_s`: Algebraic Barrett `(r + h * a) mod L`
(`ed25519_4core_scalar_s.S`) -/

/-- Firmware `const_mu_L` low 128-bit constant (`ed25519_4core_tables.inc:415`). -/
def edMuLo : Nat := 0xb2106215d086329a7ed9ce5a30a2c131

/-- Firmware algebraic Barrett reciprocal `mu_L = 2^256 - 2^129 + edMuLo`. -/
def edMuL : Nat := 2 ^ 256 - 2 ^ 129 + edMuLo

/-- Exact equality `edMuL = ⌊2^508 / edL⌋`. -/
theorem edMuL_eq_div : edMuL = 2 ^ 508 / edL := by
  have h508 : 2 ^ 508 = 2 ^ 254 * 2 ^ 254 := by rw [← Nat.pow_add]
  rw [h508]; decide

/-- Constant-time conditional subtraction of `edL` (`csub_L_regs`). -/
def csubL (x : Nat) : Nat := if edL ≤ x then x - edL else x

/-- Exact Phase B `scalar_s` Barrett reduction (`ed25519_4core_scalar_s.S:215-445`):
1. `q1 = T / 2^252`
2. `q  = ((q1 << 256) + edMuLo * q1 - (q1 << 129)) >> 256`
3. `P  = (q * edC + (q % 2^32) * 2^252) mod 2^256` (sparse `(q * L) mod 2^256`)
4. `S0 = (T - P) mod 2^256`
5. `S  = csubL (csubL S0)`. -/
def barrettReduceL (T : Nat) : Nat :=
  let q1 := T / 2 ^ 252
  let q := (q1 * 2 ^ 256 + q1 * edMuLo - q1 * 2 ^ 129) / 2 ^ 256
  let P := (q * edC + (q % 2 ^ 32) * 2 ^ 252) % 2 ^ 256
  let S0 := (T % 2 ^ 256 + 2 ^ 256 - P) % 2 ^ 256
  csubL (csubL S0)

/-- Phase B Ed25519 signature scalar `S = (r + h * a) mod L`. -/
def scalarSBarrett (r h a : Nat) : Nat :=
  barrettReduceL (r + h * a)

/-- Sparse algebraic `(q * edL) mod 2^256` identity (`ed25519_4core_scalar_s.S:355-410`). -/
theorem sparse_qL_mod_256 (q : Nat) :
    (q * edC + (q % 2 ^ 32) * 2 ^ 252) % 2 ^ 256 = (q * edL) % 2 ^ 256 := by
  have hL : edL = 2 ^ 252 + edC := by decide
  rw [hL, Nat.mul_add]
  have hq : q = 2 ^ 32 * (q / 2 ^ 32) + q % 2 ^ 32 := (Nat.div_add_mod q (2 ^ 32)).symm
  have h256 : 2 ^ 32 * 2 ^ 252 = 2 ^ 256 * 2 ^ 28 := by decide
  have hre : q * 2 ^ 252 + q * edC =
      (q * edC + (q % 2 ^ 32) * 2 ^ 252) + 2 ^ 256 * (2 ^ 28 * (q / 2 ^ 32)) := by
    calc
      q * 2 ^ 252 + q * edC
          = (2 ^ 32 * (q / 2 ^ 32) + q % 2 ^ 32) * 2 ^ 252 + q * edC := by rw [← hq]
      _   = (q * edC + (q % 2 ^ 32) * 2 ^ 252) + (2 ^ 32 * 2 ^ 252) * (q / 2 ^ 32) := by grind
      _   = (q * edC + (q % 2 ^ 32) * 2 ^ 252) + 2 ^ 256 * (2 ^ 28 * (q / 2 ^ 32)) := by
              rw [h256]; grind
  rw [hre, Nat.add_mul_mod_self_left]

/-- Exact Barrett quotient and remainder bounds for any `T < 2^508`:
`q * edL ≤ T` and `T - q * edL < 3 * edL < 2^256`. -/
theorem barrettReduceL_bounds (T : Nat) (hT : T < 2 ^ 508) :
    let q1 := T / 2 ^ 252
    let q := (q1 * 2 ^ 256 + q1 * edMuLo - q1 * 2 ^ 129) / 2 ^ 256
    q = (q1 * edMuL) / 2 ^ 256 ∧
    q * edL ≤ T ∧
    T - q * edL < 3 * edL ∧
    3 * edL < 2 ^ 256 := by
  dsimp only
  let q1 := T / 2 ^ 252
  have h508_a : 2 ^ 508 = 2 ^ 252 * 2 ^ 256 := by rw [← Nat.pow_add]
  have h508_b : 2 ^ 256 * 2 ^ 252 = 2 ^ 508 := by rw [← Nat.pow_add]
  have hq1_lt : q1 < 2 ^ 256 := by
    have hpos : 0 < 2 ^ 252 := by decide
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm, ← h508_a]; exact hT)
  have hq_eq : (q1 * 2 ^ 256 + q1 * edMuLo - q1 * 2 ^ 129) / 2 ^ 256 = (q1 * edMuL) / 2 ^ 256 := by
    congr 1
    have hge : 2 ^ 129 ≤ 2 ^ 256 := by decide
    have hmu : q1 * edMuL = q1 * (2 ^ 256 - 2 ^ 129) + q1 * edMuLo := by
      unfold edMuL; rw [Nat.mul_add]
    rw [hmu, Nat.mul_sub]
    have hle : q1 * 2 ^ 129 ≤ q1 * 2 ^ 256 := Nat.mul_le_mul_left q1 hge
    omega
  let q := (q1 * edMuL) / 2 ^ 256
  have h508_div : edMuL * edL + (2 ^ 508 % edL) = 2 ^ 508 := by
    rw [edMuL_eq_div, Nat.mul_comm]; exact Nat.div_add_mod (2 ^ 508) edL
  have hrem_lt : 2 ^ 508 % edL < edL := Nat.mod_lt _ (by decide)
  have hT_div : q1 * 2 ^ 252 + T % 2 ^ 252 = T := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod T (2 ^ 252)
  have hq_div : q * 2 ^ 256 + (q1 * edMuL) % 2 ^ 256 = q1 * edMuL := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (q1 * edMuL) (2 ^ 256)
  have hlo : q * edL ≤ T := by
    have h1 : q * 2 ^ 256 ≤ q1 * edMuL := Nat.le_of_add_right_le (Nat.le_of_eq hq_div)
    have h2 : edMuL * edL ≤ 2 ^ 508 := Nat.le_of_add_right_le (Nat.le_of_eq h508_div)
    have h3 : q1 * 2 ^ 252 ≤ T := Nat.le_of_add_right_le (Nat.le_of_eq hT_div)
    have h4 : (q * edL) * 2 ^ 256 ≤ T * 2 ^ 256 := by
      calc
        (q * edL) * 2 ^ 256 = (q * 2 ^ 256) * edL := by grind
        _ ≤ (q1 * edMuL) * edL := Nat.mul_le_mul_right edL h1
        _ = q1 * (edMuL * edL) := by grind
        _ ≤ q1 * 2 ^ 508 := Nat.mul_le_mul_left q1 h2
        _ = (q1 * 2 ^ 252) * 2 ^ 256 := by rw [h508_a]; grind
        _ ≤ T * 2 ^ 256 := Nat.mul_le_mul_right (2 ^ 256) h3
    exact Nat.le_of_mul_le_mul_right h4 (by decide)
  have hhi : T - q * edL < 3 * edL := by
    let r0 := T % 2 ^ 252
    let r1 := (q1 * edMuL) % 2 ^ 256
    let rem := 2 ^ 508 % edL
    have hr0 : r0 < 2 ^ 252 := Nat.mod_lt _ (by decide)
    have hr1 : r1 < 2 ^ 256 := Nat.mod_lt _ (by decide)
    have h252_lt : 2 ^ 252 < edL := by decide
    have hid : 2 ^ 256 * (T - q * edL) = 2 ^ 256 * r0 + q1 * rem + r1 * edL := by
      have hsub : 2 ^ 256 * (T - q * edL) + 2 ^ 256 * (q * edL) = 2 ^ 256 * T := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hlo]
      have hlhs : 2 ^ 256 * T =
          2 ^ 256 * (q * edL) + (2 ^ 256 * r0 + q1 * rem + r1 * edL) := by
        calc
          2 ^ 256 * T = 2 ^ 256 * (q1 * 2 ^ 252 + r0) := by rw [hT_div]
          _ = q1 * (2 ^ 256 * 2 ^ 252) + 2 ^ 256 * r0 := by grind
          _ = q1 * (edMuL * edL + rem) + 2 ^ 256 * r0 := by rw [h508_b, h508_div]
          _ = (q1 * edMuL) * edL + q1 * rem + 2 ^ 256 * r0 := by grind
          _ = (q * 2 ^ 256 + r1) * edL + q1 * rem + 2 ^ 256 * r0 := by rw [hq_div]
          _ = 2 ^ 256 * (q * edL) + (2 ^ 256 * r0 + q1 * rem + r1 * edL) := by grind
      omega
    have hlt_mul : 2 ^ 256 * (T - q * edL) < 2 ^ 256 * (3 * edL) := by
      rw [hid]
      have h1 : 2 ^ 256 * r0 < 2 ^ 256 * edL := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      have h2 : q1 * rem < 2 ^ 256 * edL := by
        calc
          q1 * rem ≤ q1 * edL := Nat.mul_le_mul_left q1 (Nat.le_of_lt hrem_lt)
          _ < 2 ^ 256 * edL := Nat.mul_lt_mul_of_pos_right hq1_lt (by decide)
      have h3 : r1 * edL < 2 ^ 256 * edL := Nat.mul_lt_mul_of_pos_right hr1 (by decide)
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have h3L : 3 * edL < 2 ^ 256 := by decide
  rw [hq_eq]
  exact ⟨rfl, hlo, hhi, h3L⟩

/-- Exact Barrett modular reduction theorem for `barrettReduceL`:
for all `T < 2^508`, `barrettReduceL T = T % edL`! -/
theorem barrettReduceL_correct (T : Nat) (hT : T < 2 ^ 508) :
    barrettReduceL T = T % edL := by
  have hb := barrettReduceL_bounds T hT
  dsimp only at hb
  rcases hb with ⟨_, hlo, hhi, h3L⟩
  unfold barrettReduceL
  dsimp only
  generalize (T / 2 ^ 252 * 2 ^ 256 + T / 2 ^ 252 * edMuLo - T / 2 ^ 252 * 2 ^ 129) / 2 ^ 256 = q
    at hlo hhi ⊢
  rw [sparse_qL_mod_256]
  have hS0 : (T % 2 ^ 256 + 2 ^ 256 - (q * edL) % 2 ^ 256) % 2 ^ 256 = T - q * edL := by
    have hdiff_lt : T - q * edL < 2 ^ 256 := by omega
    have hT_eq : T = (T - q * edL) + q * edL := (Nat.sub_add_cancel hlo).symm
    have hmod_add : T % 2 ^ 256 = ((T - q * edL) + (q * edL) % 2 ^ 256) % 2 ^ 256 := by
      calc T % 2 ^ 256 = ((T - q * edL) + q * edL) % 2 ^ 256 := congrArg (· % 2 ^ 256) hT_eq
        _ = ((T - q * edL) + (q * edL) % 2 ^ 256) % 2 ^ 256 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hdiff_lt]
    have hp_lt : (q * edL) % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
    rw [hmod_add]
    by_cases hwrap : T - q * edL + (q * edL) % 2 ^ 256 < 2 ^ 256
    · rw [Nat.mod_eq_of_lt hwrap]
      have hre : T - q * edL + (q * edL) % 2 ^ 256 + 2 ^ 256 - (q * edL) % 2 ^ 256 =
          (T - q * edL) + 2 ^ 256 := by omega
      rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt hdiff_lt]
    · have hmod2 : (T - q * edL + (q * edL) % 2 ^ 256) % 2 ^ 256 =
          T - q * edL + (q * edL) % 2 ^ 256 - 2 ^ 256 := by omega
      rw [hmod2]
      have hre : T - q * edL + (q * edL) % 2 ^ 256 - 2 ^ 256 + 2 ^ 256 - (q * edL) % 2 ^ 256 =
          T - q * edL := by omega
      rw [hre, Nat.mod_eq_of_lt hdiff_lt]
  rw [hS0]
  have hmod_base : (T - q * edL) % edL = T % edL := by
    have hT_eq : T = (T - q * edL) + q * edL := (Nat.sub_add_cancel hlo).symm
    calc (T - q * edL) % edL
        = ((T - q * edL) + q * edL) % edL := (Nat.add_mul_mod_self_right ..).symm
      _ = T % edL := congrArg (· % edL) hT_eq.symm
  rw [← hmod_base]
  unfold csubL
  by_cases h1 : edL ≤ T - q * edL
  · simp only [h1, ↓reduceIte]
    by_cases h2 : edL ≤ T - q * edL - edL
    · simp only [h2, ↓reduceIte]
      have hlt : T - q * edL - edL - edL < edL := by omega
      have hre : T - q * edL = (T - q * edL - edL - edL) + 2 * edL := by omega
      rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]; omega
    · simp only [h2, ↓reduceIte]
      have hlt : T - q * edL - edL < edL := by omega
      have hre : T - q * edL = (T - q * edL - edL) + edL := by omega
      rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
  · simp only [h1, ↓reduceIte]
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- End-to-end Phase B `scalar_s` correctness theorem (`ed25519_4core_scalar_s.S`):
for any reduced nonce `r < edL`, reduced hash `h < edL`, and clamped 255-bit key `a < 2^255`
(more generally any `r < 2^255`, `h < edL`, `a < 2^255`),
`scalarSBarrett r h a = (r + h * a) % edL`! -/
theorem scalarSBarrett_correct (r h a : Nat)
    (hr : r < 2 ^ 255) (hh : h < edL) (ha : a < 2 ^ 255) :
    scalarSBarrett r h a = (r + h * a) % edL := by
  apply barrettReduceL_correct
  have hL : edL < 2 ^ 252 + 2 ^ 250 := by decide
  have h1 : h * a < (2 ^ 252 + 2 ^ 250) * 2 ^ 255 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt (Nat.lt_trans hh hL)))
      (Nat.mul_lt_mul_of_pos_left ha (by decide))
  have h508 : (2 ^ 252 + 2 ^ 250) * 2 ^ 255 + 2 ^ 255 ≤ 2 ^ 508 := by
    have ha1 : 2 ^ 252 * 2 ^ 255 = 2 ^ 507 := (Nat.pow_add 2 252 255).symm
    have ha2 : 2 ^ 250 * 2 ^ 255 = 2 ^ 505 := (Nat.pow_add 2 250 255).symm
    have hb1 : 2 ^ 508 = 2 * 2 ^ 507 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hb2 : 2 ^ 507 = 4 * 2 ^ 505 := by
      rw [show (507 : Nat) = 505 + 2 from rfl, Nat.pow_add, Nat.mul_comm]
    have hb3 : 2 ^ 255 ≤ 2 ^ 505 := Nat.pow_le_pow_right (by decide) (by decide)
    rw [Nat.add_mul, ha1, ha2]
    omega
  omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
