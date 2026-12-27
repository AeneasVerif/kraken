/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesBitsliced.Spec

/-!
# NIST SP 800-38D `GF(2^128)` & Shoup-22 `(18+5×22)` `(4,6,6,6)` Math (`BioCrypto.Ghash.GhashMath`)

Pure mathematical specification & equivalence proofs (`0` ISA/Kraken imports, strictly
`<= [propext, Classical.choice, Quot.sound]`) connecting BaoWeb Core 3's `ghash_shoup22_dma_c3`
algorithm directly to `LeanQbe.T.Examples.Crypto.AesBitsliced` (NIST SP 800-38D §6.3–6.4):

1. **BIO 4-Word Representation (`BioWords4`)**: exact isomorphism between Core 3's 4-word
   register/DMA layout `(w0, w1, w2, w3)` (`w0 = LSW .. w3 = MSW`), `BitVec 128`, and
   `AesBitsliced.GhashBlock`.
2. **Linearity of `mulX128` & `gf128SliceSum`**: proves `AesBitsliced.gf128Mul` equals
   `gf128SliceSum` (`128` bits), plus window-splitting & Gray-tree combination lemmas.
3. **`REDUCE_22` Exactness (`words4ToBv128_reduce22Words4`)**: proves the 15-instruction
   `REDUCE_22` sequence in `step22_xor` computes exact `mulX^22` in `GF(2^128)`.
4. **6-Window `(18 + 5×22)` Equivalence (`shoup22MulWords4_eq_gf128Mul`)**: proves Core 3's
   exact 6-window bit-packing + `step12_xor` + 5× `step22_xor` over `T0..T3` equals NIST
   SP 800-38D `AesBitsliced.gf128Mul`, lifting to multi-block `ghashBioWordsAcc_eq_spec`.
5. **NIST SP 800-38D Boot KATs (`by decide`)**: TC2, TC3, and TC4 matching `bio_core3_ghash.rs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open LeanQbe.T.Examples.Crypto.AesBitsliced

@[expose] public section

private theorem getLsbD_false_of_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))

/-! ## 1. BIO 4-Word Layout ↔ `BitVec 128` ↔ `AesBitsliced.GhashBlock` -/

/-- Four 32-bit words in BIO Core 3 order `(w0, w1, w2, w3)` where `w0 = LSW` (`bits [31:0]`)
and `w3 = MSW` (`bits [127:96]`, MSB = NIST SP 800-38D polynomial coefficient $x_0$). -/
abbrev BioWords4 := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

/-- Zero 4-word BIO block. -/
def BioWords4.zero : BioWords4 := (0#32, 0#32, 0#32, 0#32)

/-- Componentwise XOR of two `BioWords4` blocks. -/
def BioWords4.xor (a b : BioWords4) : BioWords4 :=
  (a.1 ^^^ b.1, a.2.1 ^^^ b.2.1, a.2.2.1 ^^^ b.2.2.1, a.2.2.2 ^^^ b.2.2.2)

/-- Pack `BioWords4` into a 128-bit `BitVec 128` (`(w3 ++ w2) ++ (w1 ++ w0)`). -/
def words4ToBv128 (w : BioWords4) : BitVec 128 :=
  (w.2.2.2 ++ w.2.2.1) ++ (w.2.1 ++ w.1)

/-- Unpack a `BitVec 128` into `BioWords4` (`(w0, w1, w2, w3)`). -/
def bv128ToWords4 (x : BitVec 128) : BioWords4 :=
  (x.extractLsb' 0 32, x.extractLsb' 32 32, x.extractLsb' 64 32, x.extractLsb' 96 32)

/-- Convert `AesBitsliced.GhashBlock` to `BitVec 128` (`hi ++ lo`). -/
def ghashBlockToBv128 (g : GhashBlock) : BitVec 128 :=
  g.hi ++ g.lo

/-- Convert `BitVec 128` to `AesBitsliced.GhashBlock`. -/
def bv128ToGhashBlock (x : BitVec 128) : GhashBlock :=
  ⟨x.extractLsb' 64 64, x.extractLsb' 0 64⟩

/-- Convert `BioWords4` directly to `AesBitsliced.GhashBlock`. -/
def words4ToGhashBlock (w : BioWords4) : GhashBlock :=
  ⟨w.2.2.2 ++ w.2.2.1, w.2.1 ++ w.1⟩

/-- Convert `AesBitsliced.GhashBlock` directly to `BioWords4`. -/
def ghashBlockToWords4 (g : GhashBlock) : BioWords4 :=
  (g.lo.extractLsb' 0 32, g.lo.extractLsb' 32 32, g.hi.extractLsb' 0 32, g.hi.extractLsb' 32 32)

theorem ghashBlockToBv128_words4ToGhashBlock (w : BioWords4) :
    ghashBlockToBv128 (words4ToGhashBlock w) = words4ToBv128 w := rfl

theorem words4ToBv128_zero : words4ToBv128 BioWords4.zero = 0#128 := by decide

theorem words4ToBv128_getLsbD (w0 w1 w2 w3 : BitVec 32) {i : Nat} (hi : i < 128) :
    (words4ToBv128 (w0, w1, w2, w3)).getLsbD i =
      if i < 32 then w0.getLsbD i
      else if i < 64 then w1.getLsbD (i - 32)
      else if i < 96 then w2.getLsbD (i - 64)
      else w3.getLsbD (i - 96) := by
  simp only [words4ToBv128, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · by_cases h32 : i < 32 <;> simp [h64, h32]
  · by_cases h96 : i < 96
    · simp [h64, show ¬ (i < 32) by omega, h96, show i - 64 < 32 by omega]
    · simp [h64, show ¬ (i < 32) by omega, h96, show ¬ (i - 64 < 32) by omega,
        show i - 64 - 32 = i - 96 by omega]

theorem words4ToBv128_xor (a b : BioWords4) :
    words4ToBv128 (BioWords4.xor a b) = words4ToBv128 a ^^^ words4ToBv128 b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BioWords4.xor, BitVec.getLsbD_xor, words4ToBv128_getLsbD _ _ _ _ hi]
  grind

theorem ghashBlockToBv128_xor (a b : GhashBlock) :
    ghashBlockToBv128 (a.xor b) = ghashBlockToBv128 a ^^^ ghashBlockToBv128 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ghashBlockToBv128, GhashBlock.xor, BitVec.getLsbD_xor, BitVec.getLsbD_append]
  grind

theorem bv128ToWords4_words4ToBv128 (w : BioWords4) :
    bv128ToWords4 (words4ToBv128 w) = w := by
  rcases w with ⟨w0, w1, w2, w3⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [bv128ToWords4, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
     rw [words4ToBv128_getLsbD w0 w1 w2 w3 (by omega)]
     grind)

theorem words4ToBv128_bv128ToWords4 (x : BitVec 128) :
    words4ToBv128 (bv128ToWords4 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bv128ToWords4, words4ToBv128_getLsbD _ _ _ _ hi, BitVec.getLsbD_extractLsb']
  by_cases h32 : i < 32
  · simp [h32]
  · by_cases h64 : i < 64
    · simp [h32, h64, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
    · by_cases h96 : i < 96
      · simp [h32, h64, h96, show i - 64 < 32 by omega, show 64 + (i - 64) = i by omega]
      · simp [h32, h64, h96, show i - 96 < 32 by omega, show 96 + (i - 96) = i by omega]

theorem words4ToBv128_inj {a b : BioWords4} (h : words4ToBv128 a = words4ToBv128 b) : a = b := by
  rw [← bv128ToWords4_words4ToBv128 a, ← bv128ToWords4_words4ToBv128 b, h]

theorem ghashBlockToBv128_inj {a b : GhashBlock}
    (h : ghashBlockToBv128 a = ghashBlockToBv128 b) : a = b := by
  cases a; cases b
  congr 1 <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  · have := congrArg (fun v => v.getLsbD (64 + i)) h
    simp only [ghashBlockToBv128, BitVec.getLsbD_append] at this
    simpa [show ¬ (64 + i < 64) by omega] using this
  · have := congrArg (fun v => v.getLsbD i) h
    simp only [ghashBlockToBv128, BitVec.getLsbD_append] at this
    simpa [hi] using this

theorem words4ToGhashBlock_ghashBlockToWords4 (g : GhashBlock) :
    words4ToGhashBlock (ghashBlockToWords4 g) = g := by
  apply ghashBlockToBv128_inj
  rw [ghashBlockToBv128_words4ToGhashBlock]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ghashBlockToWords4, words4ToBv128_getLsbD _ _ _ _ hi, ghashBlockToBv128,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h32 : i < 32
  · simp [h32, show i < 64 by omega]
  · by_cases h64 : i < 64
    · simp [h32, h64, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
    · by_cases h96 : i < 96
      · simp [h32, h64, h96, show i - 64 < 32 by omega]
      · simp [h32, h64, h96, show i - 96 < 32 by omega, show 32 + (i - 96) = i - 64 by omega]

/-! ## 2. `mulX128`, Linearity, and `gf128SliceSum` ↔ `AesBitsliced.gf128Mul` -/

/-- NIST SP 800-38D reduction constant $R = \text{0xe1} \| 0^{120}$ in `BitVec 128`. -/
def ghashPoly128 : BitVec 128 :=
  0xe1000000000000000000000000000000#128

private theorem ghashPoly128_getLsbD {i : Nat} (hi : i < 128) :
    ghashPoly128.getLsbD i = (i == 127 || i == 126 || i == 125 || i == 120) :=
  (by decide : ∀ j : Fin 128,
    ghashPoly128.getLsbD j.val = (j.val == 127 || j.val == 126 || j.val == 125 || j.val == 120))
    ⟨i, hi⟩

private theorem ghashPoly32_getLsbD {i : Nat} (hi : i < 32) :
    (0xE1000000#32).getLsbD i = (i == 31 || i == 30 || i == 29 || i == 24) :=
  (by decide : ∀ j : Fin 32,
    (0xE1000000#32).getLsbD j.val = (j.val == 31 || j.val == 30 || j.val == 29 || j.val == 24))
    ⟨i, hi⟩

private theorem ghashPolyHi_getLsbD {i : Nat} (hi : i < 64) :
    ghashPolyHi.getLsbD i = (i == 63 || i == 62 || i == 61 || i == 56) :=
  (by decide : ∀ j : Fin 64,
    ghashPolyHi.getLsbD j.val = (j.val == 63 || j.val == 62 || j.val == 61 || j.val == 56))
    ⟨i, hi⟩

/-- Multiplication by $\alpha$ (`x`) in $\text{GF}(2^{128}) = \mathbb{F}_2[\alpha]/(\alpha^{128} +
\alpha^7 + \alpha^2 + \alpha + 1)$ (NIST SP 800-38D §6.3 right-shift + conditional XOR $R$). -/
def mulX128 (v : BitVec 128) : BitVec 128 :=
  if v.getLsbD 0 then (v >>> 1) ^^^ ghashPoly128 else v >>> 1

/-- Iterate `mulX128` `n` times ($\alpha^n \cdot v$ in $\text{GF}(2^{128})$). -/
def mulXIter : Nat → BitVec 128 → BitVec 128
  | 0, v => v
  | n + 1, v => mulX128 (mulXIter n v)

theorem mulX128_zero : mulX128 0#128 = 0#128 := by decide

theorem mulX128_xor (a b : BitVec 128) :
    mulX128 (a ^^^ b) = mulX128 a ^^^ mulX128 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [mulX128, BitVec.getLsbD_xor]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> (
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
    try (cases a.getLsbD (1 + i) <;> cases b.getLsbD (1 + i) <;>
      cases ghashPoly128.getLsbD i <;> rfl))

theorem mulXIter_zero (n : Nat) : mulXIter n 0#128 = 0#128 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [mulXIter, ih, mulX128_zero]

theorem mulXIter_xor (n : Nat) (a b : BitVec 128) :
    mulXIter n (a ^^^ b) = mulXIter n a ^^^ mulXIter n b := by
  induction n with
  | zero => rfl
  | succ k ih => simp [mulXIter, ih, mulX128_xor]

theorem mulXIter_add (m n : Nat) (v : BitVec 128) :
    mulXIter (m + n) v = mulXIter m (mulXIter n v) := by
  induction m with
  | zero => simp [mulXIter]
  | succ k ih => rw [Nat.succ_add, mulXIter, ih, mulXIter]

theorem mulXIter_succ_right (n : Nat) (v : BitVec 128) :
    mulXIter (n + 1) v = mulXIter n (mulX128 v) := by
  simpa [mulXIter] using mulXIter_add n 1 v

/-- Exact word-level `mul_x` computation performed by `build_table` (`.Lbt_pow2`). -/
def mulXWords4 (w : BioWords4) : BioWords4 :=
  let (w0, w1, w2, w3) := w
  let mask := (0#32 - (w0 &&& 1#32)) &&& 0xE1000000#32
  ((w0 >>> 1) ||| (w1 <<< 31),
   (w1 >>> 1) ||| (w2 <<< 31),
   (w2 >>> 1) ||| (w3 <<< 31),
   (w3 >>> 1) ^^^ mask)

theorem words4ToBv128_mulXWords4 (w : BioWords4) :
    words4ToBv128 (mulXWords4 w) = mulX128 (words4ToBv128 w) := by
  rcases w with ⟨w0, w1, w2, w3⟩
  have hmask : ((0#32 - (w0 &&& 1#32)) &&& 0xE1000000#32) =
      if w0.getLsbD 0 then 0xE1000000#32 else 0#32 := by
    have hbit : w0 &&& 1#32 = if w0.getLsbD 0 then 1#32 else 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases i with
      | zero =>
        simp only [BitVec.getLsbD_and]
        cases w0.getLsbD 0 <;> simp
      | succ j => cases w0.getLsbD 0 <;> simp
    rw [hbit]; cases w0.getLsbD 0 <;> decide
  have hlsb : (words4ToBv128 (w0, w1, w2, w3)).getLsbD 0 = w0.getLsbD 0 := by
    rw [words4ToBv128_getLsbD w0 w1 w2 w3 (by decide)]; rfl
  dsimp only [mulXWords4, mulX128]
  rw [hmask, hlsb]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases w0.getLsbD 0 <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, words4ToBv128_getLsbD _ _ _ _ hi,
      BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, ghashPoly128_getLsbD hi]
    by_cases h127 : i < 127
    · rw [words4ToBv128_getLsbD _ _ _ _ (by omega : 1 + i < 128)]
      by_cases h96 : i < 96
      · simp [h96]; grind
      · try rw [ghashPoly32_getLsbD (by omega : i - 96 < 32)]
        simp [h96, show ¬ (i < 32) by omega, show ¬ (i < 64) by omega,
          show ¬ (1 + i < 32) by omega, show ¬ (1 + i < 64) by omega,
          show ¬ (1 + i < 96) by omega, show 1 + (i - 96) = 1 + i - 96 by omega,
          show (i - 96 == 31) = (i == 127) by grind, show (i - 96 == 30) = (i == 126) by grind,
          show (i - 96 == 29) = (i == 125) by grind, show (i - 96 == 24) = (i == 120) by grind]
    · have hi127 : i = 127 := by omega
      subst hi127
      try rw [ghashPoly32_getLsbD (by decide : 31 < 32)]
      simp)

/-- Linear combination of `w` MSB-first bits of `idx` with successive `mulX128` powers of `v`:
`⨁_{b=0}^{w-1} (if idx.testBit b then mulXIter (w - 1 - b) v else 0)`. -/
def gf128SliceSum (idx : Nat) (v : BitVec 128) : Nat → BitVec 128
  | 0 => 0#128
  | w + 1 => (if idx.testBit w then v else 0#128) ^^^ gf128SliceSum idx (mulX128 v) w

theorem gf128SliceSum_zero_idx (v : BitVec 128) (w : Nat) :
    gf128SliceSum 0 v w = 0#128 := by
  induction w generalizing v with
  | zero => rfl
  | succ k ih => simp [gf128SliceSum, ih]

theorem gf128SliceSum_mod (idx : Nat) (v : BitVec 128) (w : Nat) :
    gf128SliceSum (idx % 2 ^ w) v w = gf128SliceSum idx v w := by
  induction w generalizing idx v with
  | zero => rfl
  | succ k ih =>
    simp only [gf128SliceSum, Nat.testBit_mod_two_pow, show k < k + 1 by omega, decide_true,
      Bool.true_and]
    congr 1
    have hmod : (idx % 2 ^ (k + 1)) % 2 ^ k = idx % 2 ^ k := by
      rw [Nat.pow_succ, Nat.mod_mul_right_mod]
    rw [← ih (idx % 2 ^ (k + 1)) (mulX128 v), hmod, ih idx (mulX128 v)]

theorem mulX128_gf128SliceSum (idx : Nat) (v : BitVec 128) (w : Nat) :
    mulX128 (gf128SliceSum idx v w) = gf128SliceSum idx (mulX128 v) w := by
  induction w generalizing v with
  | zero => exact mulX128_zero
  | succ k ih =>
    simp only [gf128SliceSum, mulX128_xor, ih]
    cases idx.testBit k <;> simp [mulX128_zero]

theorem mulXIter_gf128SliceSum (n idx : Nat) (v : BitVec 128) (w : Nat) :
    mulXIter n (gf128SliceSum idx v w) = gf128SliceSum idx (mulXIter n v) w := by
  induction n generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [mulXIter, ih, mulX128_gf128SliceSum, mulXIter]

/-- Window-splitting theorem: splitting an `(a + b)`-bit window into its top `a` bits (`idx >>> b`)
and bottom `b` bits (`idx % 2^b`). -/
theorem gf128SliceSum_add (idx : Nat) (v : BitVec 128) (a b : Nat) :
    gf128SliceSum idx v (a + b) =
      gf128SliceSum (idx >>> b) v a ^^^ gf128SliceSum idx (mulXIter a v) b := by
  induction a generalizing v with
  | zero => simp [gf128SliceSum, mulXIter]
  | succ k ih =>
    rw [Nat.succ_add, gf128SliceSum, gf128SliceSum, Nat.testBit_shiftRight,
      Nat.add_comm b k, ih (mulX128 v), mulXIter_succ_right, BitVec.xor_assoc]

/-- High-to-low Horner window update: `mulXIter a (low b bits) ^^^ (high a bits) = (a + b) bits`. -/
theorem gf128SliceSum_horner (idx : Nat) (v : BitVec 128) (a b : Nat) :
    mulXIter a (gf128SliceSum idx v b) ^^^ gf128SliceSum (idx >>> b) v a =
      gf128SliceSum idx v (a + b) := by
  rw [gf128SliceSum_add, mulXIter_gf128SliceSum, BitVec.xor_comm]

/-- Power-of-2 entry: `gf128SliceSum (2^k) v w = mulXIter (w - 1 - k) v` for `k < w`. -/
theorem gf128SliceSum_two_pow (k w : Nat) (v : BitVec 128) (hk : k < w) :
    gf128SliceSum (2 ^ k) v w = mulXIter (w - 1 - k) v := by
  induction w generalizing v with
  | zero => omega
  | succ m ih =>
    simp only [gf128SliceSum, Nat.testBit_two_pow]
    by_cases h : k = m
    · subst h
      have hzero : gf128SliceSum (2 ^ k) (mulX128 v) k = 0#128 := by
        rw [← gf128SliceSum_mod, Nat.mod_self, gf128SliceSum_zero_idx]
      simp [hzero, mulXIter]
    · have hlt : k < m := by omega
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.zero_xor]
      rw [ih (mulX128 v) hlt, ← mulXIter_succ_right, show m - 1 - k + 1 = m + 1 - 1 - k by omega]

private theorem testBit_two_pow_add {k j m : Nat} (hj : j < 2 ^ k) :
    (2 ^ k + j).testBit m = ((2 ^ k).testBit m ^^ j.testBit m) := by
  rw [Nat.testBit_two_pow]
  by_cases hmk : m < k
  · have hpow : 2 ^ k = 2 ^ m * (2 * 2 ^ (k - m - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add, show m + (k - m - 1 + 1) = k by omega]
    have hdiv : (2 ^ k + j) / 2 ^ m = 2 * 2 ^ (k - m - 1) + j / 2 ^ m := by
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos m)]
    simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv, show k ≠ m by omega,
      decide_false, Bool.false_xor]
    rw [Nat.mul_add_mod]
  · by_cases heq : m = k
    · subst heq
      have hdiv : (2 ^ m + j) / 2 ^ m = 1 := by
        have hpos := Nat.two_pow_pos m
        have : 2 ^ m + j = 2 ^ m * 1 + j := by omega
        rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj]
      simp [Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.div_eq_of_lt hj]
    · have hlt : 2 ^ k + j < 2 ^ m := by
        have h1 : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ] at h1; omega
      have hjlt : j < 2 ^ m := by omega
      simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hjlt,
        show k ≠ m by omega]

/-- Gray-tree combination: for `j < 2^k`,
`gf128SliceSum (2^k + j) v w = gf128SliceSum (2^k) v w ^^^ gf128SliceSum j v w`. -/
theorem gf128SliceSum_gray (k j w : Nat) (v : BitVec 128) (hj : j < 2 ^ k) :
    gf128SliceSum (2 ^ k + j) v w = gf128SliceSum (2 ^ k) v w ^^^ gf128SliceSum j v w := by
  induction w generalizing v with
  | zero => simp [gf128SliceSum]
  | succ m ih =>
    simp only [gf128SliceSum, ih (mulX128 v), testBit_two_pow_add hj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases (2 ^ k).testBit m <;> cases j.testBit m <;> (
      simp only [Bool.xor_false, Bool.xor_true, Bool.false_xor,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        BitVec.getLsbD_xor, BitVec.getLsbD_zero]
      try (cases v.getLsbD i <;>
        cases (gf128SliceSum (2 ^ k) (mulX128 v) m).getLsbD i <;>
        cases (gf128SliceSum j (mulX128 v) m).getLsbD i <;> rfl))

private theorem gf128Step_bv128 (x v z : GhashBlock) :
    let (x', v', z') := gf128Step x v z
    ghashBlockToBv128 x' = ghashBlockToBv128 x <<< 1 ∧
    ghashBlockToBv128 v' = mulX128 (ghashBlockToBv128 v) ∧
    ghashBlockToBv128 z' =
      (if (ghashBlockToBv128 x).getLsbD 127 then ghashBlockToBv128 z ^^^ ghashBlockToBv128 v
       else ghashBlockToBv128 z) := by
  dsimp only [gf128Step]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ghashBlockToBv128, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    by_cases h64 : i < 64
    · by_cases h0 : i = 0
      · subst h0; simp
      · simp [h64, show i - 1 < 64 by omega, hi]
    · by_cases h64eq : i = 64
      · subst h64eq; simp
      · simp [h64, show ¬ (i - 1 < 64) by omega,
          show i - 64 < 64 by omega, show i - 64 ≠ 0 by omega, show i ≠ 0 by omega,
          show i - 64 - 1 = i - 1 - 64 by omega, hi,
          getLsbD_false_of_ge x.lo (show 64 ≤ 63 + (i - 64) by omega)]
  · have hlsb : (ghashBlockToBv128 v).getLsbD 0 = v.lo.getLsbD 0 := by
      simp only [ghashBlockToBv128, BitVec.getLsbD_append]; rfl
    unfold mulX128
    rw [hlsb]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases hv : v.lo.getLsbD 0 <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, ghashBlockToBv128, BitVec.getLsbD_append,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_xor,
        BitVec.getLsbD_shiftLeft, ghashPoly128_getLsbD hi]
      by_cases h64 : i < 64
      · by_cases h63 : i < 63
        · simp [h64, h63, show 1 + i < 64 by omega,
            beq_false_of_ne (show i ≠ 127 by omega), beq_false_of_ne (show i ≠ 126 by omega),
            beq_false_of_ne (show i ≠ 125 by omega), beq_false_of_ne (show i ≠ 120 by omega)]
        · have hi63 : i = 63 := by omega
          subst hi63
          simp
      · try rw [ghashPolyHi_getLsbD (by omega : i - 64 < 64)]
        simp [h64, show ¬ (1 + i < 64) by omega, show 1 + (i - 64) = 1 + i - 64 by omega,
          show (i - 64 == 63) = (i == 127) by grind, show (i - 64 == 62) = (i == 126) by grind,
          show (i - 64 == 61) = (i == 125) by grind, show (i - 64 == 56) = (i == 120) by grind])
  · have hmsb : (ghashBlockToBv128 x).getLsbD 127 = x.hi.getLsbD 63 := by
      simp only [ghashBlockToBv128, BitVec.getLsbD_append]; rfl
    rw [hmsb]
    cases x.hi.getLsbD 63 <;> simp [ghashBlockToBv128_xor]

private theorem gf128Steps_bv128 (n : Nat) (hn : n ≤ 128) (x v z : GhashBlock) :
    ghashBlockToBv128 (gf128Steps n x v z).2.2 =
      ghashBlockToBv128 z ^^^
        gf128SliceSum ((ghashBlockToBv128 x).toNat >>> (128 - n)) (ghashBlockToBv128 v) n := by
  induction n generalizing x v z with
  | zero => simp [gf128Steps, gf128SliceSum]
  | succ k ih =>
    dsimp only [gf128Steps]
    have ⟨hx', hv', hz'⟩ := gf128Step_bv128 x v z
    rcases hst : gf128Step x v z with ⟨x', v', z'⟩
    have hxEq : x' = (gf128Step x v z).1 := by rw [hst]
    have hvEq : v' = (gf128Step x v z).2.1 := by rw [hst]
    have hzEq : z' = (gf128Step x v z).2.2 := by rw [hst]
    rw [ih (by omega) x' v' z', hxEq, hvEq, hzEq]
    dsimp only [gf128Step] at hx' hv' hz' ⊢
    rw [hx', hv', hz']
    have htop : (((ghashBlockToBv128 x).toNat >>> (128 - (k + 1))).testBit k) =
        (ghashBlockToBv128 x).getLsbD 127 := by
      rw [Nat.testBit_shiftRight, show 128 - (k + 1) + k = 127 by omega, BitVec.getLsbD]
    have hrest :
        gf128SliceSum ((ghashBlockToBv128 x <<< 1).toNat >>> (128 - k))
          (mulX128 (ghashBlockToBv128 v)) k =
        gf128SliceSum ((ghashBlockToBv128 x).toNat >>> (128 - (k + 1)))
          (mulX128 (ghashBlockToBv128 v)) k := by
      have heq : ∀ (m : Nat) (a b : Nat) (u : BitVec 128),
          (∀ j, j < m → a.testBit j = b.testBit j) →
          gf128SliceSum a u m = gf128SliceSum b u m := by
        intro m; induction m with
        | zero => intros; rfl
        | succ m' ihm =>
          intro a b u htb
          simp only [gf128SliceSum, htb m' (by omega)]
          rw [ihm a b (mulX128 u) (fun j hj => htb j (by omega))]
      apply heq
      intro j hj
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      change (ghashBlockToBv128 x <<< 1).getLsbD (128 - k + j) =
        (ghashBlockToBv128 x).getLsbD (128 - (k + 1) + j)
      rw [BitVec.getLsbD_shiftLeft]
      simp [show 128 - k + j < 128 by omega, show ¬ (128 - k + j < 1) by omega,
        show 128 - k + j - 1 = 128 - (k + 1) + j by omega]
    rw [gf128SliceSum, htop, hrest]
    cases (ghashBlockToBv128 x).getLsbD 127 <;> simp [BitVec.xor_assoc]

/-- **Exact NIST SP 800-38D §6.3 Equivalence**: `AesBitsliced.gf128Mul x y` equals
`gf128SliceSum (ghashBlockToBv128 x).toNat (ghashBlockToBv128 y) 128`. -/
theorem gf128Mul_eq_sliceSum (x y : GhashBlock) :
    ghashBlockToBv128 (gf128Mul x y) =
      gf128SliceSum (ghashBlockToBv128 x).toNat (ghashBlockToBv128 y) 128 := by
  have h := gf128Steps_bv128 128 (Nat.le_refl _) x y GhashBlock.zero
  simpa [gf128Mul, GhashBlock.zero, ghashBlockToBv128] using h

/-! ## 3. `REDUCE_22` Exactness (`reduce22Words4 = mulX^22`) -/

/-- Exact 15-instruction `REDUCE_22` sequence in `step22_xor` over `BioWords4`. -/
def reduce22Words4 (w : BioWords4) : BioWords4 :=
  let (s0, s1, a0, a1) := w
  let a5_0 := s0 <<< 10
  let s0' := (s0 >>> 22) ||| (s1 <<< 10)
  let s1' := (s1 >>> 22) ||| (a0 <<< 10)
  let a0' := (a0 >>> 22) ||| (a1 <<< 10)
  let a1_1 := (a1 >>> 22) ^^^ a5_0
  let a5_1 := a5_0 >>> 1
  let a1_2 := a1_1 ^^^ a5_1
  let a5_2 := a5_1 >>> 1
  let a1_3 := a1_2 ^^^ a5_2
  let a5_3 := a5_2 >>> 5
  let a1' := a1_3 ^^^ a5_3
  (s0', s1', a0', a1')

/-- Closed-form `k`-bit reduction formula matching `mulXIter k z` for all `k ≤ 25`. -/
private def reduceK128 (k : Nat) (z : BitVec 128) : BitVec 128 :=
  let rem := z &&& (BitVec.allOnes 128 >>> (128 - k))
  (z >>> k) ^^^
    (rem <<< (128 - k)) ^^^ (rem <<< (127 - k)) ^^^ (rem <<< (126 - k)) ^^^ (rem <<< (121 - k))

private theorem rem_shift_getLsbD (z : BitVec 128) {k s i : Nat}
    (hk : k ≤ 25) (hi : i < 128) :
    ((z &&& (BitVec.allOnes 128 >>> (128 - k))) <<< s).getLsbD i =
      if s ≤ i ∧ i - s < k then z.getLsbD (i - s) else false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h1 : s ≤ i
  · by_cases h2 : i - s < k
    · simp [h1, h2, show ¬ (i < s) by omega, show 128 - k + (i - s) < 128 by omega]
    · simp [h1, h2, show ¬ (i < s) by omega, show ¬ (128 - k + (i - s) < 128) by omega]
  · simp [h1, show i < s by omega]

private theorem mulXIter_eq_reduceK128 (k : Nat) (hk : k ≤ 25) (z : BitVec 128) :
    mulXIter k z = reduceK128 k z := by
  induction k with
  | zero =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mulXIter, reduceK128, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rem_shift_getLsbD z (by decide : 0 ≤ 25) hi]
    simp
  | succ m ih =>
    rw [mulXIter, ih (by omega)]
    have hbit0 : (reduceK128 m z).getLsbD 0 = z.getLsbD m := by
      simp only [reduceK128, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rem_shift_getLsbD z (by omega : m ≤ 25) (by decide : 0 < 128)]
      simp [show ¬ (128 - m ≤ 0) by omega, show ¬ (127 - m ≤ 0) by omega,
        show ¬ (126 - m ≤ 0) by omega, show ¬ (121 - m ≤ 0) by omega]
    unfold mulX128
    rw [hbit0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hrem (s : Nat) (hs1 : 121 - (m + 1) ≤ s) (hs2 : s ≤ 127 - m) :
        ((z &&& (BitVec.allOnes 128 >>> (128 - (m + 1)))) <<< s).getLsbD i =
        ((((z &&& (BitVec.allOnes 128 >>> (128 - m))) <<< (s + 1)) >>> 1).getLsbD i ^^
          (if z.getLsbD m then i == s + m else false)) := by
      rw [rem_shift_getLsbD z (by omega) hi, BitVec.getLsbD_ushiftRight]
      by_cases h127 : 1 + i < 128
      · rw [rem_shift_getLsbD z (by omega) h127]
        by_cases hlt : i < s
        · simp [show ¬ (s ≤ i) by omega, show ¬ (s + 1 ≤ 1 + i) by omega,
            beq_false_of_ne (show i ≠ s + m by omega)]
        · by_cases hlt2 : i < s + m
          · simp [show s ≤ i by omega, show i - s < m + 1 by omega, show s + 1 ≤ 1 + i by omega,
              show 1 + i - (s + 1) = i - s by omega, show i - s < m by omega,
              beq_false_of_ne (show i ≠ s + m by omega)]
          · by_cases heq : i = s + m
            · subst heq
              cases hm : z.getLsbD m <;>
                simp [show s ≤ s + m by omega, show s + m - s = m by omega,
                  show ¬ (1 + (s + m) - (s + 1) < m) by omega, hm]
            · simp [show ¬ (i - s < m + 1) by omega, show ¬ (1 + i - (s + 1) < m) by omega,
                beq_false_of_ne heq]
      · have hi127 : i = 127 := by omega
        subst hi127
        rw [getLsbD_false_of_ge _ (by decide : 128 ≤ 128)]
        by_cases heq : 127 = s + m
        · cases hm : z.getLsbD m <;> simp [heq, hm]
        · simp [show ¬ (127 - s < m + 1) by omega, beq_false_of_ne heq]
    simp only [reduceK128]
    have h0 := hrem (128 - (m + 1)) (by omega) (by omega)
    have h1 := hrem (127 - (m + 1)) (by omega) (by omega)
    have h2 := hrem (126 - (m + 1)) (by omega) (by omega)
    have h3 := hrem (121 - (m + 1)) (by omega) (by omega)
    rw [show 128 - (m + 1) + 1 = 128 - m by omega, show 128 - (m + 1) + m = 127 by omega] at h0
    rw [show 127 - (m + 1) + 1 = 127 - m by omega, show 127 - (m + 1) + m = 126 by omega] at h1
    rw [show 126 - (m + 1) + 1 = 126 - m by omega, show 126 - (m + 1) + m = 125 by omega] at h2
    rw [show 121 - (m + 1) + 1 = 121 - m by omega, show 121 - (m + 1) + m = 120 by omega] at h3
    have hshZ : ((z >>> m) >>> 1).getLsbD i = (z >>> (m + 1)).getLsbD i := by
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
        show m + (1 + i) = m + 1 + i by omega]
    have hshXor : ∀ (a b : BitVec 128), ((a ^^^ b) >>> 1).getLsbD i =
        ((a >>> 1).getLsbD i ^^ (b >>> 1).getLsbD i) := fun a b => by
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_ushiftRight]
    have hxor4 : ∀ a b c d e p q r s : Bool,
        (a ^^ b ^^ c ^^ d ^^ e ^^ (p ^^ q ^^ r ^^ s)) =
          (a ^^ (b ^^ p) ^^ (c ^^ q) ^^ (d ^^ r) ^^ (e ^^ s)) := by
      intro a b c d e p q r s
      cases p <;> cases q <;> cases r <;> cases s <;>
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
    have hpolyXor : (i == 127 || i == 126 || i == 125 || i == 120) =
        ((i == 127) ^^ (i == 126) ^^ (i == 125) ^^ (i == 120)) := by
      by_cases h1 : i = 127
      · subst h1; decide
      · by_cases h2 : i = 126
        · subst h2; decide
        · by_cases h3 : i = 125
          · subst h3; decide
          · by_cases h4 : i = 120
            · subst h4; decide
            · simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
                beq_false_of_ne h4]
    cases hzm : z.getLsbD m
    · simp only [hzm, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor, hshXor, hshZ,
        h0, h1, h2, h3, Bool.xor_false]
    · simp only [hzm, ↓reduceIte, BitVec.getLsbD_xor, hshXor, hshZ,
        h0, h1, h2, h3, ghashPoly128_getLsbD hi, hpolyXor]
      exact hxor4 ..

/-- **Exact `REDUCE_22` Theorem**: Core 3's 15-instruction `REDUCE_22` computes exact
`mulXIter 22` in `GF(2^128)`. -/
theorem words4ToBv128_reduce22Words4 (w : BioWords4) :
    words4ToBv128 (reduce22Words4 w) = mulXIter 22 (words4ToBv128 w) := by
  rw [mulXIter_eq_reduceK128 22 (by decide)]
  rcases w with ⟨s0, s1, a0, a1⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [reduce22Words4, reduceK128, words4ToBv128_getLsbD _ _ _ _ hi,
    BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    rem_shift_getLsbD (words4ToBv128 (s0, s1, a0, a1)) (by decide : 22 ≤ 25) hi]
  have hz : ∀ j, j < 128 →
      (words4ToBv128 (s0, s1, a0, a1)).getLsbD j =
        if j < 32 then s0.getLsbD j
        else if j < 64 then s1.getLsbD (j - 32)
        else if j < 96 then a0.getLsbD (j - 64)
        else a1.getLsbD (j - 96) := fun j hj => words4ToBv128_getLsbD s0 s1 a0 a1 hj
  by_cases h96 : i < 96
  · have hlt22 : 22 + i < 128 := by omega
    rw [hz (22 + i) hlt22]
    simp only [h96, show ¬ (106 ≤ i) by omega, show ¬ (105 ≤ i) by omega,
      show ¬ (104 ≤ i) by omega, show ¬ (99 ≤ i) by omega, false_and, ↓reduceIte, Bool.xor_false]
    by_cases h32 : i < 32
    · by_cases h10 : i < 10
      · simp [h32, h10, show 22 + i < 32 by omega]
      · simp [h32, h10, show ¬ (22 + i < 32) by omega, show 22 + i < 64 by omega,
          show i - 10 = 22 + i - 32 by omega, getLsbD_false_of_ge s0 (show 32 ≤ 22 + i by omega)]
    · by_cases h64 : i < 64
      · by_cases h42 : i < 42
        · simp [h32, h64, show i - 32 < 10 by omega, show 22 + i < 64 by omega,
            show ¬ (22 + i < 32) by omega, show 22 + (i - 32) = 22 + i - 32 by omega]
        · simp [h32, h64, show ¬ (i - 32 < 10) by omega, show ¬ (22 + i < 64) by omega,
            show ¬ (22 + i < 32) by omega, show 22 + i < 96 by omega,
            show i - 32 < 32 by omega, show i - 32 - 10 = 22 + i - 64 by omega,
            getLsbD_false_of_ge s1 (show 32 ≤ 22 + (i - 32) by omega)]
      · by_cases h74 : i < 74
        · simp [h32, h64, show i - 64 < 10 by omega, show ¬ (22 + i < 32) by omega,
            show ¬ (22 + i < 64) by omega, show 22 + i < 96 by omega,
            show 22 + (i - 64) = 22 + i - 64 by omega]
        · simp [h32, h64, show ¬ (i - 64 < 10) by omega, show ¬ (22 + i < 32) by omega,
            show ¬ (22 + i < 64) by omega, show ¬ (22 + i < 96) by omega,
            show i - 64 < 32 by omega, show i - 64 - 10 = 22 + i - 96 by omega,
            getLsbD_false_of_ge a0 (show 32 ≤ 22 + (i - 64) by omega)]
  · have hrem : (words4ToBv128 (s0, s1, a0, a1)).getLsbD (22 + i) = a1.getLsbD (22 + (i - 96)) := by
      by_cases h : 22 + i < 128
      · rw [hz (22 + i) h]
        simp [show ¬ (22 + i < 32) by omega, show ¬ (22 + i < 64) by omega,
          show ¬ (22 + i < 96) by omega, show 22 + i - 96 = 22 + (i - 96) by omega]
      · rw [getLsbD_false_of_ge _ (by omega), getLsbD_false_of_ge _ (by omega)]
    have hchk (c : Nat) :
        (if c ≤ i ∧ i - c < 22 then (words4ToBv128 (s0, s1, a0, a1)).getLsbD (i - c) else false) =
        if c ≤ i ∧ i - c < 22 then s0.getLsbD (i - c) else false := by
      by_cases h : c ≤ i ∧ i - c < 22
      · rw [ite_eq_left h, ite_eq_left h, hz (i - c) (by omega), ite_eq_left (by omega)]
      · simp [h]
    have ht0 : (decide (i - 96 < 32) && !decide (i - 96 < 10) && s0.getLsbD (i - 96 - 10)) =
        if 106 ≤ i ∧ i - 106 < 22 then s0.getLsbD (i - 106) else false := by
      by_cases h1 : 106 ≤ i
      · simp [h1, show i - 106 < 22 by omega, show i - 96 < 32 by omega,
          show ¬ (i - 96 < 10) by omega, show i - 96 - 10 = i - 106 by omega]
      · simp [h1, show i - 96 < 10 by omega]
    have ht1 : (decide (1 + (i - 96) < 32) && !decide (1 + (i - 96) < 10) &&
          s0.getLsbD (1 + (i - 96) - 10)) =
        if 105 ≤ i ∧ i - 105 < 22 then s0.getLsbD (i - 105) else false := by
      by_cases h1 : 105 ≤ i
      · by_cases h2 : i - 105 < 22
        · simp [h1, h2, show 1 + (i - 96) < 32 by omega, show ¬ (1 + (i - 96) < 10) by omega,
            show 1 + (i - 96) - 10 = i - 105 by omega]
        · simp [h1, h2, show ¬ (1 + (i - 96) < 32) by omega]
      · simp [h1, show 1 + (i - 96) < 10 by omega]
    have ht2 : (decide (1 + (1 + (i - 96)) < 32) && !decide (1 + (1 + (i - 96)) < 10) &&
          s0.getLsbD (1 + (1 + (i - 96)) - 10)) =
        if 104 ≤ i ∧ i - 104 < 22 then s0.getLsbD (i - 104) else false := by
      by_cases h1 : 104 ≤ i
      · by_cases h2 : i - 104 < 22
        · simp [h1, h2, show 1 + (1 + (i - 96)) < 32 by omega,
            show ¬ (1 + (1 + (i - 96)) < 10) by omega,
            show 1 + (1 + (i - 96)) - 10 = i - 104 by omega]
        · simp [h1, h2, show ¬ (1 + (1 + (i - 96)) < 32) by omega]
      · simp [h1, show 1 + (1 + (i - 96)) < 10 by omega]
    have ht7 : (decide (1 + (1 + (5 + (i - 96))) < 32) &&
          !decide (1 + (1 + (5 + (i - 96))) < 10) &&
          s0.getLsbD (1 + (1 + (5 + (i - 96))) - 10)) =
        if 99 ≤ i ∧ i - 99 < 22 then s0.getLsbD (i - 99) else false := by
      by_cases h1 : 99 ≤ i
      · by_cases h2 : i - 99 < 22
        · simp [h1, h2, show 1 + (1 + (5 + (i - 96))) < 32 by omega,
            show ¬ (1 + (1 + (5 + (i - 96))) < 10) by omega,
            show 1 + (1 + (5 + (i - 96))) - 10 = i - 99 by omega]
        · simp [h1, h2, show ¬ (1 + (1 + (5 + (i - 96))) < 32) by omega]
      · simp [h1, show 1 + (1 + (5 + (i - 96))) < 10 by omega]
    simp only [h96, show ¬ (i < 32) by omega, show ¬ (i < 64) by omega, ↓reduceIte,
      hrem, hchk 106, hchk 105, hchk 104, hchk 99, ht0, ht1, ht2, ht7]

/-! ## 4. Shoup-22 Tables (`T3, T2, T1, T0`) & 6-Window `(18 + 5×22)` Equivalence -/

/-- Exact entry `j` of a `w`-bit Shoup table starting from field element `v`. -/
def shoupTableEntry (v : BitVec 128) (w idx : Nat) : BioWords4 :=
  bv128ToWords4 (gf128SliceSum idx v w)

/-- The four Shoup-22 tables built for subkey `H : BitVec 128`:
- `T3[0..63]` (`w = 6`, `v = H`, Core 3 SRAM `0x0400..0x07FF`)
- `T2[0..63]` (`w = 6`, `v = mulX^6 H`, Core 3 SRAM `0x0800..0x0BFF`)
- `T1[0..63]` (`w = 6`, `v = mulX^12 H`, Core 3 SRAM `0x0C00..0x0FFF`)
- `T0[0..15]` (`w = 4`, `v = mulX^18 H`, Core 3 SRAM `0x0300..0x03FF`). -/
def shoupT3 (h : BitVec 128) (idx : Nat) : BioWords4 := shoupTableEntry h 6 idx
def shoupT2 (h : BitVec 128) (idx : Nat) : BioWords4 := shoupTableEntry (mulXIter 6 h) 6 idx
def shoupT1 (h : BitVec 128) (idx : Nat) : BioWords4 := shoupTableEntry (mulXIter 12 h) 6 idx
def shoupT0 (h : BitVec 128) (idx : Nat) : BioWords4 := shoupTableEntry (mulXIter 18 h) 4 idx

/-- Functional model of `step12_xor`: XORs `T2[a4[9:4]]` and `T3[a4[15:10]]` into `z`. -/
def step12Words4 (h : BitVec 128) (z : BioWords4) (a4 : BitVec 32) : BioWords4 :=
  let z1 := BioWords4.xor z (shoupT2 h ((a4 >>> 4).toNat % 64))
  BioWords4.xor z1 (shoupT3 h ((a4 >>> 10).toNat % 64))

/-- Functional model of `step22_xor`: `REDUCE_22`, then XOR `T0`, `T1`, `T2`, `T3`. -/
def step22Words4 (h : BitVec 128) (z : BioWords4) (a4 : BitVec 32) : BioWords4 :=
  let z0 := reduce22Words4 z
  let z1 := BioWords4.xor z0 (shoupT0 h ((a4 >>> 4).toNat % 16))
  let z2 := BioWords4.xor z1 (shoupT1 h ((a4 >>> 8).toNat % 64))
  step12Words4 h z2 (a4 >>> 10)

/-- Functional model of one 128-bit block in `block_loop_hot` (`W = X ^^^ Y` -> `W • H`). -/
def shoup22MulWords4 (h : BitVec 128) (w : BioWords4) : BioWords4 :=
  let (w0, w1, w2, w3) := w
  let win1 := (w0 >>> 14) ||| (w1 <<< 18)
  let win2 := w1 >>> 4
  let win3 := (w2 <<< 6) ||| (w1 >>> 26)
  let win4 := (w2 >>> 16) ||| (w3 <<< 16)
  let win5 := w3 >>> 6
  let z0 := step12Words4 h (shoupT1 h (w0.toNat % 64)) (w0 >>> 2)
  let z1 := step22Words4 h z0 win1
  let z2 := step22Words4 h z1 win2
  let z3 := step22Words4 h z2 win3
  let z4 := step22Words4 h z3 win4
  step22Words4 h z4 win5

private theorem step12Words4_bv128 (h : BitVec 128) (z : BioWords4) (a4 : BitVec 32) :
    words4ToBv128 (step12Words4 h z a4) =
      words4ToBv128 z ^^^ gf128SliceSum (a4.toNat >>> 4) h 12 := by
  simp only [step12Words4, words4ToBv128_xor, shoupT2, shoupT3, shoupTableEntry,
    words4ToBv128_bv128ToWords4]
  have h1 : ((a4 >>> 4).toNat % 64) = (a4.toNat >>> 4) % 2 ^ 6 := by
    simp [BitVec.toNat_ushiftRight]
  have h2 : ((a4 >>> 10).toNat % 64) = ((a4.toNat >>> 4) >>> 6) % 2 ^ 6 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [h1, h2, gf128SliceSum_mod, gf128SliceSum_mod]
  have hsp := gf128SliceSum_add (a4.toNat >>> 4) h 6 6
  have h12 : gf128SliceSum (a4.toNat >>> 4) h 12 =
      gf128SliceSum (a4.toNat >>> 4) (mulXIter 6 h) 6 ^^^
        gf128SliceSum ((a4.toNat >>> 4) >>> 6) h 6 := by
    rw [show 12 = 6 + 6 by rfl, hsp, BitVec.xor_comm]
  rw [h12, BitVec.xor_assoc]

private theorem step22Words4_bv128 (h : BitVec 128) (z : BioWords4) (a4 : BitVec 32) :
    words4ToBv128 (step22Words4 h z a4) =
      mulXIter 22 (words4ToBv128 z) ^^^ gf128SliceSum (a4.toNat >>> 4) h 22 := by
  simp only [step22Words4, step12Words4_bv128, words4ToBv128_xor, words4ToBv128_reduce22Words4,
    shoupT0, shoupT1, shoupTableEntry, words4ToBv128_bv128ToWords4]
  have h0 : ((a4 >>> 4).toNat % 16) = (a4.toNat >>> 4) % 2 ^ 4 := by
    simp [BitVec.toNat_ushiftRight]
  have h1 : ((a4 >>> 8).toNat % 64) = ((a4.toNat >>> 4) >>> 4) % 2 ^ 6 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have h2 : (a4 >>> 10).toNat >>> 4 = (a4.toNat >>> 4) >>> 10 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ 4)]
  rw [h0, h1, h2, gf128SliceSum_mod, gf128SliceSum_mod]
  have hsp1 := gf128SliceSum_add (a4.toNat >>> 4) h 12 10
  have hsp2 := gf128SliceSum_add (a4.toNat >>> 4) (mulXIter 12 h) 6 4
  rw [← mulXIter_add, show 6 + 12 = 18 by rfl] at hsp2
  rw [show 22 = 12 + 10 by rfl, hsp1, show 10 = 6 + 4 by rfl, hsp2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, Bool.xor_assoc, Bool.xor_comm]

private theorem gf128SliceSum_congr {a b : Nat} {v : BitVec 128} {w : Nat}
    (h : ∀ j, j < w → a.testBit j = b.testBit j) :
    gf128SliceSum a v w = gf128SliceSum b v w := by
  induction w generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [gf128SliceSum, h k (by omega)]
    rw [ih (fun j hj => h j (by omega))]

private theorem win_slice_congr (w0 w1 w2 w3 : BitVec 32) :
    let W := (words4ToBv128 (w0, w1, w2, w3)).toNat
    (∀ j, j < 18 → w0.toNat.testBit j = W.testBit j) ∧
    (∀ j, j < 22 → (((w0 >>> 14) ||| (w1 <<< 18)).toNat >>> 4).testBit j = (W >>> 18).testBit j) ∧
    (∀ j, j < 22 → ((w1 >>> 4).toNat >>> 4).testBit j = (W >>> 40).testBit j) ∧
    (∀ j, j < 22 → (((w2 <<< 6) ||| (w1 >>> 26)).toNat >>> 4).testBit j = (W >>> 62).testBit j) ∧
    (∀ j, j < 22 → (((w2 >>> 16) ||| (w3 <<< 16)).toNat >>> 4).testBit j = (W >>> 84).testBit j) ∧
    (∀ j, j < 22 → ((w3 >>> 6).toNat >>> 4).testBit j = (W >>> 106).testBit j) := by
  intro W
  have hW : ∀ k, k < 128 → W.testBit k =
      if k < 32 then w0.getLsbD k
      else if k < 64 then w1.getLsbD (k - 32)
      else if k < 96 then w2.getLsbD (k - 64)
      else w3.getLsbD (k - 96) := fun k hk => words4ToBv128_getLsbD w0 w1 w2 w3 hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [hW j (by omega)]; simp [show j < 32 by omega, BitVec.getLsbD]
  · intro j hj
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, hW (18 + j) (by omega)]
    change ((w0 >>> 14) ||| (w1 <<< 18)).getLsbD (4 + j) = _
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    grind
  · intro j hj
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, hW (40 + j) (by omega)]
    change (w1 >>> 4).getLsbD (4 + j) = _
    simp only [BitVec.getLsbD_ushiftRight]; grind
  · intro j hj
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, hW (62 + j) (by omega)]
    change ((w2 <<< 6) ||| (w1 >>> 26)).getLsbD (4 + j) = _
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    grind
  · intro j hj
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, hW (84 + j) (by omega)]
    change ((w2 >>> 16) ||| (w3 <<< 16)).getLsbD (4 + j) = _
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    grind
  · intro j hj
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, hW (106 + j) (by omega)]
    change (w3 >>> 6).getLsbD (4 + j) = _
    simp only [BitVec.getLsbD_ushiftRight]; grind

/-- **Main Shoup-22 Equivalence Theorem (`shoup22MulWords4_eq_gf128Mul`)**:
Core 3's 6-window `(18 + 5×22)` Shoup multiplication `shoup22MulWords4` computes exact NIST
SP 800-38D §6.3 `AesBitsliced.gf128Mul`. -/
theorem shoup22MulWords4_eq_gf128Mul (h w : BioWords4) :
    words4ToGhashBlock (shoup22MulWords4 (words4ToBv128 h) w) =
      gf128Mul (words4ToGhashBlock w) (words4ToGhashBlock h) := by
  apply ghashBlockToBv128_inj
  rw [ghashBlockToBv128_words4ToGhashBlock, gf128Mul_eq_sliceSum,
    ghashBlockToBv128_words4ToGhashBlock, ghashBlockToBv128_words4ToGhashBlock]
  rcases w with ⟨w0, w1, w2, w3⟩
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := win_slice_congr w0 w1 w2 w3
  have hz0 : words4ToBv128 (step12Words4 (words4ToBv128 h)
      (shoupT1 (words4ToBv128 h) (w0.toNat % 64)) (w0 >>> 2)) =
      gf128SliceSum (words4ToBv128 (w0, w1, w2, w3)).toNat (words4ToBv128 h) 18 := by
    rw [step12Words4_bv128]
    simp only [shoupT1, shoupTableEntry, words4ToBv128_bv128ToWords4]
    have hmod : w0.toNat % 64 = w0.toNat % 2 ^ 6 := rfl
    have hsh : (w0 >>> 2).toNat >>> 4 = w0.toNat >>> 6 := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [hmod, gf128SliceSum_mod, hsh, BitVec.xor_comm,
      ← gf128SliceSum_add w0.toNat (words4ToBv128 h) 12 6]
    exact gf128SliceSum_congr hw0
  simp only [shoup22MulWords4, step22Words4_bv128]
  rw [hz0, gf128SliceSum_congr hw1, gf128SliceSum_horner _ _ 22 18,
    gf128SliceSum_congr hw2, gf128SliceSum_horner _ _ 22 40,
    gf128SliceSum_congr hw3, gf128SliceSum_horner _ _ 22 62,
    gf128SliceSum_congr hw4, gf128SliceSum_horner _ _ 22 84,
    gf128SliceSum_congr hw5, gf128SliceSum_horner _ _ 22 106]

/-- Multi-block BIO-word GHASH accumulator fold (`Y_{i+1} = (Y_i ⊕ X_i) • H`). -/
def ghashBioWordsAcc (h acc : BioWords4) : List BioWords4 → BioWords4
  | [] => acc
  | x :: rest => ghashBioWordsAcc h (shoup22MulWords4 (words4ToBv128 h) (BioWords4.xor acc x)) rest

/-- **Multi-Block NIST SP 800-38D §6.4 Equivalence (`ghashBioWordsAcc_eq_spec`)**:
Multi-block Shoup-22 GHASH over `BioWords4` blocks equals `AesBitsliced.ghashBlocksAcc`. -/
theorem ghashBioWordsAcc_eq_spec (h acc : BioWords4) (xs : List BioWords4) :
    words4ToGhashBlock (ghashBioWordsAcc h acc xs) =
      ghashBlocksAcc (words4ToGhashBlock h) (words4ToGhashBlock acc)
        (xs.map words4ToGhashBlock) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [ghashBioWordsAcc, List.map_cons, ghashBlocksAcc]
    rw [ih, shoup22MulWords4_eq_gf128Mul]
    have hxor : words4ToGhashBlock (BioWords4.xor acc x) =
        (words4ToGhashBlock acc).xor (words4ToGhashBlock x) := by
      apply ghashBlockToBv128_inj
      rw [ghashBlockToBv128_words4ToGhashBlock, ghashBlockToBv128_xor,
        ghashBlockToBv128_words4ToGhashBlock, ghashBlockToBv128_words4ToGhashBlock,
        words4ToBv128_xor]
    rw [hxor]

/-! ## 5. NIST SP 800-38D Boot KATs (TC2, TC3, TC4 from `bio_core3_ghash.rs`, `by decide`) -/

def katTc2H : BioWords4 :=
  (0xca342b2e#32, 0x884cfa59#32, 0xef8a2c3b#32, 0x66e94bd4#32)

def katTc2Blocks : List BioWords4 :=
  [ (0x71b2fe78#32, 0xf328c2b9#32, 0x60b6a392#32, 0x0388dace#32)
  , (0x00000080#32, 0x00000000#32, 0x00000000#32, 0x00000000#32) ]

def katTc34H : BioWords4 :=
  (0x80d53b78#32, 0x0aa6e529#32, 0x08bf535d#32, 0xb83b5337#32)

def katTc3Blocks : List BioWords4 :=
  [ (0x84d0d49c#32, 0x4b7221b7#32, 0x21777424#32, 0x42831ec2#32)
  , (0x29aca12e#32, 0x35c17e23#32, 0x2c02a4e0#32, 0xe3aa212f#32)
  , (0xac84aa05#32, 0x7d8f6a5a#32, 0x5466931c#32, 0x21d514b2#32)
  , (0x473f5985#32, 0x3d58e091#32, 0x6a0aac97#32, 0x1ba30b39#32)
  , (0x00000200#32, 0x00000000#32, 0x00000000#32, 0x00000000#32) ]

def katTc4Blocks : List BioWords4 :=
  [ (0xdeadbeef#32, 0xfeedface#32, 0xdeadbeef#32, 0xfeedface#32)
  , (0x00000000#32, 0x00000000#32, 0x00000000#32, 0xabaddad2#32)
  , (0x84d0d49c#32, 0x4b7221b7#32, 0x21777424#32, 0x42831ec2#32)
  , (0x29aca12e#32, 0x35c17e23#32, 0x2c02a4e0#32, 0xe3aa212f#32)
  , (0xac84aa05#32, 0x7d8f6a5a#32, 0x5466931c#32, 0x21d514b2#32)
  , (0x00000000#32, 0x3d58e091#32, 0x6a0aac97#32, 0x1ba30b39#32)
  , (0x000001e0#32, 0x00000000#32, 0x000000a0#32, 0x00000000#32) ]

theorem ghash_shoup22_kat_tc2 :
    ghashBioWordsAcc katTc2H BioWords4.zero katTc2Blocks =
      (0xb6b0f885#32, 0xc3457ae5#32, 0xd69223dc#32, 0xf38cbb1a#32) := by
  apply words4ToBv128_inj
  rw [← ghashBlockToBv128_words4ToGhashBlock, ghashBioWordsAcc_eq_spec]
  decide +kernel

theorem ghash_shoup22_kat_tc3 :
    ghashBioWordsAcc katTc34H BioWords4.zero katTc3Blocks =
      (0xac1d4eac#32, 0x614f8895#32, 0x1b820d02#32, 0x7f1b32b8#32) := by
  apply words4ToBv128_inj
  rw [← ghashBlockToBv128_words4ToGhashBlock, ghashBioWordsAcc_eq_spec]
  decide +kernel

theorem ghash_shoup22_kat_tc4 :
    ghashBioWordsAcc katTc34H BioWords4.zero katTc4Blocks =
      (0x60a9ae5f#32, 0xd9463b72#32, 0x0e6ecc7f#32, 0x698e57f7#32) := by
  apply words4ToBv128_inj
  rw [← ghashBlockToBv128_words4ToGhashBlock, ghashBioWordsAcc_eq_spec]
  decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
