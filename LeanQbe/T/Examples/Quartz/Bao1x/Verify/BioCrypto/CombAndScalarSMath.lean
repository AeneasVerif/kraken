/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Spec

/-! # Signed `2×w`-Comb Scalar Decomposition & Phase B `scalar_s` Foundations -/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

open LeanQbe.T.Examples.Crypto.Ed25519 (edL edC)

@[expose] public section

/-! ## Signed `2×w`-Comb Scalar Decomposition -/

/-- Constant-time odd adjustment modulo `edL`: `k = r` if `r` is odd, else `r + edL`. -/
def oddAdjustL (r : Nat) : Nat :=
  if r % 2 = 1 then r else r + edL

theorem oddAdjustL_odd (r : Nat) : oddAdjustL r % 2 = 1 := by
  grind [oddAdjustL, edL]

theorem oddAdjustL_mod_L (r : Nat) : oddAdjustL r % edL = r % edL := by
  unfold oddAdjustL
  split
  · rfl
  · exact Nat.add_mod_right r edL

theorem oddAdjustL_lt_256 (r : Nat) (hr : r < 2 ^ 255) : oddAdjustL r < 2 ^ 256 := by
  grind [oddAdjustL, edL]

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
    have hsb := sumBits_eq_mod (n + 1) b
    simp only [sumBits, sumBits_eq_mod] at hsb
    have := congrArg Int.ofNat hsb
    grind [sumSignedBits, signedBit, Int.pow_succ]

/-- Signed-bit word encoding for odd `k < 2^N`: `b = (k / 2) + 2^(N - 1)`. -/
def combBits (N k : Nat) : Nat := k / 2 + 2 ^ (N - 1)

theorem signedBit_reconstruct (N k : Nat) (hN : 1 ≤ N) (hodd : k % 2 = 1) (hk : k < 2 ^ N) :
    sumSignedBits N (combBits N k) = (k : Int) := by
  cases N with
  | zero => omega
  | succ m =>
    rw [sumSignedBits_eq]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ]
      omega
    have hlt : combBits (m + 1) k < 2 ^ (m + 1) := by
      simp only [combBits, Nat.add_sub_cancel]
      omega
    rw [Nat.mod_eq_of_lt hlt]
    grind [combBits, Int.pow_succ]

theorem combBits_top_bit (N k : Nat) (hN : 1 ≤ N) (hk : k < 2 ^ N) :
    natBit (combBits N k) (N - 1) = 1 := by
  cases N with
  | zero => omega
  | succ m =>
    simp only [natBit, combBits, Nat.add_sub_cancel, Nat.pow_succ] at *
    rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt (by omega)]

/-- Extract the `w`-bit unsigned comb slice for half `h ∈ {0, 1}`, column `j < d`, from `b`. -/
def combExtractBitsAux (w d b h j : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => combExtractBitsAux w d b h j m + natBit b (w * d * h + d * m + j) * 2 ^ m

def combExtractBits (w d b h j : Nat) : Nat :=
  combExtractBitsAux w d b h j w

/-- Decode `w`-bit unsigned slice into `(neg, idx)` with `idx < 2^(w-1)`. -/
def combDecodeCmd (w bits : Nat) : Bool × Nat :=
  let top := bits / 2 ^ (w - 1)
  let neg := top == 0
  let lo := bits % 2 ^ (w - 1)
  let idx := if neg then (2 ^ (w - 1) - 1) - lo else lo
  (neg, idx)

/-- Scalar multiple of `B` stored in precomputed table `T_h[idx]` for `idx < 2^(w-1)`. -/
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
    have := Nat.mul_le_mul_right (2 ^ m)
      (show natBit b (w * d * h + d * m + j) ≤ 1 by grind [natBit])
    simp only [combExtractBitsAux, Nat.pow_succ]
    omega

private theorem combExtractBitsAux_bit (w d b h j m i : Nat) (hi : i < m) :
    natBit (combExtractBitsAux w d b h j m) i = natBit b (w * d * h + d * i + j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [combExtractBitsAux]
    have hlt := combExtractBitsAux_lt w d b h j m
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    by_cases him : i < m
    · rcases Nat.pow_dvd_pow 2 (by omega : i + 1 ≤ m) with ⟨c, hc⟩
      have hre : natBit b (w * d * h + d * m + j) * 2 ^ m =
          (2 * (natBit b (w * d * h + d * m + j) * c)) * 2 ^ i := by
        rw [hc, Nat.pow_succ]
        grind (ematch := 0)
      unfold natBit at *
      rw [hre, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_left]
      exact ih him
    · obtain rfl : i = m := by omega
      unfold natBit
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]

private theorem natBit_complement (k x i : Nat) (hx : x < 2 ^ k) (hi : i < k) :
    natBit (2 ^ k - 1 - x) i = 1 - natBit x i := by
  induction i generalizing k x with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [natBit, Nat.pow_zero, Nat.div_one, Nat.pow_succ] at *
      omega
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hstep : ∀ y, natBit y (i + 1) = natBit (y / 2) i := fun y => by
        simp only [natBit, Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
      rw [hstep, hstep]
      have hdiv : (2 ^ (k + 1) - 1 - x) / 2 = 2 ^ k - 1 - x / 2 := by
        rw [Nat.pow_succ] at hx ⊢
        omega
      rw [hdiv]
      rw [Nat.pow_succ] at hx
      exact ih k (x / 2) (by omega) (by omega)

private theorem combExtractBits_div_mod (w d b h j : Nat) (hw : 1 ≤ w) :
    combExtractBits w d b h j / 2 ^ (w - 1) = natBit b (w * d * h + d * (w - 1) + j) ∧
    combExtractBits w d b h j % 2 ^ (w - 1) = combExtractBitsAux w d b h j (w - 1) := by
  cases w with
  | zero => omega
  | succ m =>
    have hlt := combExtractBitsAux_lt (m + 1) d b h j m
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
    simp only [combExtractBits, combExtractBitsAux, Nat.add_sub_cancel]
    exact ⟨by rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add],
      by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]⟩

theorem combDigit_eq_toothSum (w d b h j : Nat) (hw : 1 ≤ w) :
    combDigit w d b h j = (2 ^ (w * d * h) : Int) * combToothSum w d b h j w := by
  unfold combDigit combDecodeCmd combTableVal
  obtain ⟨htop, hlo⟩ := combExtractBits_div_mod w d b h j hw
  have hlt_lo := combExtractBitsAux_lt w d b h j (w - 1)
  have htooth : combToothSum w d b h j w =
      combToothSum w d b h j (w - 1) +
        signedBit b (w * d * h + d * (w - 1) + j) * (2 ^ (d * (w - 1)) : Int) := by
    cases w with
    | zero => omega
    | succ m => rfl
  rw [htop, hlo, htooth]
  let lo := combExtractBitsAux w d b h j (w - 1)
  have haux (neg : Bool) : ∀ m ≤ w - 1,
      combTableValAux d (if neg then 2 ^ (w - 1) - 1 - lo else lo) m =
        (if neg then -1 else 1) * combToothSum w d b h j m := by
    intro m hm
    induction m with
    | zero => simp [combTableValAux, combToothSum]
    | succ m ih =>
      simp only [combTableValAux, combToothSum, ih (by omega)]
      have hlo_bit : natBit lo m = natBit b (w * d * h + d * m + j) :=
        combExtractBitsAux_bit w d b h j (w - 1) m (by omega)
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, signedBit, hlo_bit]
      · have hcomp := natBit_complement (w - 1) lo m hlt_lo (by omega)
        have hble : natBit b (w * d * h + d * m + j) ≤ 1 := by
          unfold natBit
          omega
        simp only [↓reduceIte, signedBit, hcomp, hlo_bit]
        grind
  have h1 := haux (natBit b (w * d * h + d * (w - 1) + j) == 0) (w - 1) (Nat.le_refl _)
  have hb : natBit b (w * d * h + d * (w - 1) + j) = 0 ∨
      natBit b (w * d * h + d * (w - 1) + j) = 1 := by grind [natBit]
  rcases hb with hb | hb <;> simp only [hb] at h1 ⊢ <;> grind [signedBit]

/-- Horner comb evaluation loop from column `j = d - 1` down to `0`. -/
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
    grind [Int.pow_succ]

/-- Block sum of signed bits starting at offset `off` for length `len`. -/
def sumSignedRange (b off : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => sumSignedRange b off len + signedBit b (off + len) * (2 ^ (off + len) : Int)

private theorem sumSignedRange_zero (b len : Nat) :
    sumSignedRange b 0 len = sumSignedBits len b := by
  induction len with
  | zero => rfl
  | succ len ih => simp [sumSignedRange, sumSignedBits, ih]

private theorem sumSignedRange_add (b off m n : Nat) :
    sumSignedRange b off (m + n) = sumSignedRange b off m + sumSignedRange b (off + m) n := by
  induction n with
  | zero => simp [sumSignedRange]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    simp only [sumSignedRange, ih, show off + (m + n) = off + m + n by omega]
    grind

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
    simp only [combHalfColSum, combToothSum, sumSignedRange, ih, Int.pow_add]
    grind

private theorem combHalfColSum_eq_range (w d b h m : Nat) :
    combHalfColSum w d b h m d = sumSignedRange b (w * d * h) (d * m) := by
  induction m with
  | zero =>
    let rec hzero : ∀ n, combHalfColSum w d b h 0 n = 0
      | 0 => rfl
      | n + 1 => by simp [combHalfColSum, combToothSum, hzero n]
    simp [hzero, sumSignedRange]
  | succ m ih =>
    rw [combHalfColSum_tooth_succ, ih, Nat.mul_succ, sumSignedRange_add]

theorem comb2_reconstruct (w d k : Nat) (hw : 1 ≤ w) (hd : 1 ≤ d)
    (hodd : k % 2 = 1) (hk : k < 2 ^ (2 * w * d)) :
    combHorner w d (combBits (2 * w * d) k) = (k : Int) := by
  unfold combHorner
  rw [combHornerAux_eq, Int.mul_zero, Int.zero_add]
  let b := combBits (2 * w * d) k
  have hcol : ∀ n, combColSum w d b n =
      combHalfColSum w d b 1 w n + combHalfColSum w d b 0 w n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [combColSum, combHalfColSum, ih, combDigit_eq_toothSum w d b 1 n hw,
        combDigit_eq_toothSum w d b 0 n hw]
      grind
  rw [hcol d, combHalfColSum_eq_range, combHalfColSum_eq_range]
  have hsum := sumSignedRange_add b 0 (d * w) (d * w)
  rw [Nat.zero_add, show d * w + d * w = 2 * w * d by grind] at hsum
  rw [show w * d * 0 = 0 by omega, show w * d * 1 = d * w by grind,
    Int.add_comm, ← hsum, sumSignedRange_zero]
  exact signedBit_reconstruct (2 * w * d) k (Nat.mul_pos (by omega) hd) hodd hk

theorem comb2_init_nonneg (w d k : Nat) (hw : 1 ≤ w) (hd : 1 ≤ d) (hk : k < 2 ^ (2 * w * d)) :
    (combDecodeCmd w (combExtractBits w d (combBits (2 * w * d) k) 1 (d - 1))).1 = false := by
  unfold combDecodeCmd
  rw [(combExtractBits_div_mod w d (combBits (2 * w * d) k) 1 (d - 1) hw).1]
  have hidx : w * d * 1 + d * (w - 1) + (d - 1) = 2 * w * d - 1 := by
    cases w <;> cases d <;> grind
  rw [hidx, combBits_top_bit (2 * w * d) k (Nat.mul_pos (by omega) hd) hk]
  rfl

private theorem comb2_oddAdjust_reconstruct (w d r : Nat) (hw : 1 ≤ w) (hd : 1 ≤ d)
    (h256 : 256 ≤ 2 * w * d) (hr : r < 2 ^ 255) :
    let k := oddAdjustL r
    combHorner w d (combBits (2 * w * d) k) = (k : Int) ∧
    (combHorner w d (combBits (2 * w * d) k)).toNat % edL = r % edL ∧
    (combDecodeCmd w (combExtractBits w d (combBits (2 * w * d) k) 1 (d - 1))).1 = false := by
  have hk_lt : oddAdjustL r < 2 ^ (2 * w * d) :=
    Nat.lt_of_lt_of_le (oddAdjustL_lt_256 r hr) (Nat.pow_le_pow_right (by omega) h256)
  have hrec := comb2_reconstruct w d (oddAdjustL r) hw hd (oddAdjustL_odd r) hk_lt
  refine ⟨hrec, ?_, comb2_init_nonneg w d (oddAdjustL r) hw hd hk_lt⟩
  rw [hrec, Int.toNat_natCast]
  exact oddAdjustL_mod_L r

theorem comb2x6_reconstruct (r : Nat) (hr : r < 2 ^ 255) :
    let k := oddAdjustL r
    combHorner 6 22 (combBits 264 k) = (k : Int) ∧
    (combHorner 6 22 (combBits 264 k)).toNat % edL = r % edL ∧
    (combDecodeCmd 6 (combExtractBits 6 22 (combBits 264 k) 1 21)).1 = false :=
  comb2_oddAdjust_reconstruct 6 22 r (by omega) (by omega) (by omega) hr

theorem comb2x4_reconstruct (r : Nat) (hr : r < 2 ^ 255) :
    let k := oddAdjustL r
    combHorner 4 32 (combBits 256 k) = (k : Int) ∧
    (combHorner 4 32 (combBits 256 k)).toNat % edL = r % edL ∧
    (combDecodeCmd 4 (combExtractBits 4 32 (combBits 256 k) 1 31)).1 = false :=
  comb2_oddAdjust_reconstruct 4 32 r (by omega) (by omega) (by omega) hr

/-! ## Phase B `scalar_s`: Algebraic Barrett `(r + h * a) mod L` -/

/-- Firmware `const_mu_L` low 128-bit constant. -/
def edMuLo : Nat := 0xb2106215d086329a7ed9ce5a30a2c131

/-- Firmware algebraic Barrett reciprocal `mu_L = 2^256 - 2^129 + edMuLo`. -/
def edMuL : Nat := 2 ^ 256 - 2 ^ 129 + edMuLo

theorem edMuL_eq_div : edMuL = 2 ^ 508 / edL := by
  rw [show 508 = 254 + 254 from rfl, Nat.pow_add]
  unfold edMuL edMuLo edL
  omega

/-- Constant-time conditional subtraction of `edL` (`csub_L_regs`). -/
def csubL (x : Nat) : Nat := if edL ≤ x then x - edL else x

/-- Exact Phase B `scalar_s` Barrett reduction. -/
def barrettReduceL (T : Nat) : Nat :=
  let q1 := T / 2 ^ 252
  let q := (q1 * 2 ^ 256 + q1 * edMuLo - q1 * 2 ^ 129) / 2 ^ 256
  let P := (q * edC + (q % 2 ^ 32) * 2 ^ 252) % 2 ^ 256
  let S0 := (T % 2 ^ 256 + 2 ^ 256 - P) % 2 ^ 256
  csubL (csubL S0)

/-- Phase B Ed25519 signature scalar `S = (r + h * a) mod L`. -/
def scalarSBarrett (r h a : Nat) : Nat :=
  barrettReduceL (r + h * a)

theorem sparse_qL_mod_256 (q : Nat) :
    (q * edC + (q % 2 ^ 32) * 2 ^ 252) % 2 ^ 256 = (q * edL) % 2 ^ 256 := by
  have hre : q * edL = q * edC + q % 2 ^ 32 * 2 ^ 252 + 2 ^ 256 * (2 ^ 28 * (q / 2 ^ 32)) := by
    have := Nat.div_add_mod q (2 ^ 32)
    unfold edL edC
    grind (ematch := 0)
  rw [hre, Nat.add_mul_mod_self_left]

theorem barrettReduceL_bounds (T : Nat) (hT : T < 2 ^ 508) :
    let q1 := T / 2 ^ 252
    let q := (q1 * 2 ^ 256 + q1 * edMuLo - q1 * 2 ^ 129) / 2 ^ 256
    q = (q1 * edMuL) / 2 ^ 256 ∧
    q * edL ≤ T ∧
    T - q * edL < 3 * edL ∧
    3 * edL < 2 ^ 256 := by
  dsimp only
  let q1 := T / 2 ^ 252
  have h508 : 2 ^ 508 = 2 ^ 252 * 2 ^ 256 := (Nat.pow_add 2 252 256).symm
  have hq1_lt : q1 < 2 ^ 256 := by
    rw [h508] at hT
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hq_eq : (q1 * 2 ^ 256 + q1 * edMuLo - q1 * 2 ^ 129) / 2 ^ 256 = (q1 * edMuL) / 2 ^ 256 := by
    congr 1
    have hle := Nat.mul_le_mul_left q1 (by omega : 2 ^ 129 ≤ 2 ^ 256)
    unfold edMuL
    rw [Nat.mul_add, Nat.mul_sub]
    omega
  let q := (q1 * edMuL) / 2 ^ 256
  have h508_div : edMuL * edL + 2 ^ 508 % edL = 2 ^ 508 := by
    rw [edMuL_eq_div, Nat.mul_comm]
    exact Nat.div_add_mod (2 ^ 508) edL
  have hT_div := Nat.div_add_mod T (2 ^ 252)
  have hq_div := Nat.div_add_mod (q1 * edMuL) (2 ^ 256)
  have hlo : q * edL ≤ T := by
    have h1 := Nat.mul_le_mul_right edL (by omega : q * 2 ^ 256 ≤ q1 * edMuL)
    have h2 := Nat.mul_le_mul_left q1 (by omega : edMuL * edL ≤ 2 ^ 508)
    have h3 := Nat.mul_le_mul_right (2 ^ 256) (by omega : q1 * 2 ^ 252 ≤ T)
    have h4 : q * edL * 2 ^ 256 ≤ T * 2 ^ 256 := by grind (ematch := 0)
    exact Nat.le_of_mul_le_mul_right h4 (by omega)
  have hhi : T - q * edL < 3 * edL := by
    have hid : 2 ^ 256 * (T - q * edL) =
        2 ^ 256 * (T % 2 ^ 252) + q1 * (2 ^ 508 % edL) + (q1 * edMuL) % 2 ^ 256 * edL := by
      have hsub : 2 ^ 256 * (T - q * edL) + 2 ^ 256 * (q * edL) = 2 ^ 256 * T := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hlo]
      grind (ematch := 0)
    have hposL : 0 < edL := by grind [edL]
    have hrem : 2 ^ 508 % edL < edL := Nat.mod_lt _ hposL
    have h1 := Nat.mul_lt_mul_of_pos_left
      (by grind [edL] : T % 2 ^ 252 < edL) (by omega : 0 < 2 ^ 256)
    have h2 : q1 * (2 ^ 508 % edL) < 2 ^ 256 * edL :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q1 (Nat.le_of_lt hrem))
        (Nat.mul_lt_mul_of_pos_right hq1_lt hposL)
    have h3 := Nat.mul_lt_mul_of_pos_right
      (Nat.mod_lt (q1 * edMuL) (by omega : 0 < 2 ^ 256)) hposL
    exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ 256) (by omega)
  rw [hq_eq]
  exact ⟨rfl, hlo, hhi, by grind [edL]⟩

theorem barrettReduceL_correct (T : Nat) (hT : T < 2 ^ 508) :
    barrettReduceL T = T % edL := by
  have ⟨_, hlo, hhi, h3L⟩ := barrettReduceL_bounds T hT
  unfold barrettReduceL
  dsimp only
  generalize (T / 2 ^ 252 * 2 ^ 256 + T / 2 ^ 252 * edMuLo - T / 2 ^ 252 * 2 ^ 129) / 2 ^ 256 = q
    at hlo hhi ⊢
  rw [sparse_qL_mod_256]
  have hS0 : (T % 2 ^ 256 + 2 ^ 256 - (q * edL) % 2 ^ 256) % 2 ^ 256 = T - q * edL := by omega
  have hmod : (T - q * edL) % edL = T % edL := by
    conv =>
      rhs
      rw [← Nat.sub_add_cancel hlo]
    rw [Nat.add_mul_mod_self_right]
  rw [hS0, ← hmod]
  grind [csubL, edL]

theorem scalarSBarrett_correct (r h a : Nat)
    (hr : r < 2 ^ 255) (hh : h < edL) (ha : a < 2 ^ 255) :
    scalarSBarrett r h a = (r + h * a) % edL := by
  apply barrettReduceL_correct
  have hL : edL < 2 ^ 252 + 2 ^ 250 := by grind [edL]
  have := Nat.mul_le_mul (Nat.le_sub_one_of_lt (Nat.lt_trans hh hL)) (Nat.le_sub_one_of_lt ha)
  have : (2 ^ 252 + 2 ^ 250 - 1) * (2 ^ 255 - 1) + 2 ^ 255 ≤ 2 ^ 508 := by
    rw [show 508 = 254 + 254 from rfl, Nat.pow_add]
    omega
  omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
