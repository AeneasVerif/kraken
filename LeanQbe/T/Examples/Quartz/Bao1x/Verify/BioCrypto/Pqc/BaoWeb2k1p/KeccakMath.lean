/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ImageData

/-!
# Bit-Interleaved Lane-Complemented Keccak-f[1600] & Sponge Math (`Pqc.BaoWeb2k1p.KeccakMath`)

Pure mathematical equivalence (zero Kraken TCB types) connecting the exact 32-bit bit-interleaved,
6-lane-complemented (`M = {1, 2, 8, 12, 17, 20}`, mask `0x00121106`) `Keccak-f[1600]` state
representation used by `baoweb_2k1p_768_c{0,1}` to `BoringSsl.Ref.MlKem768`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. Bit-Interleaving Codec (`toBi`, `fromBi`), `rotl32`, & Delta-Swap Helpers -/

/-- Construct an `n`-bit vector whose `i`-th LSB is `f i` for `i < n`. -/
def bvOfBits : (n : Nat) → (Nat → Bool) → BitVec n
  | 0, _ => 0#0
  | n + 1, f => BitVec.cons (f n) (bvOfBits n f)

theorem bvOfBits_getLsbD : ∀ (n : Nat) (f : Nat → Bool) (i : Nat),
    (bvOfBits n f).getLsbD i = (decide (i < n) && f i)
  | 0, _, _ => by simp [bvOfBits]
  | n + 1, f, i => by
    simp only [bvOfBits, BitVec.getLsbD_cons]
    by_cases heq : i = n
    · subst heq; simp
    · rw [ite_eq_right heq, bvOfBits_getLsbD n f i]
      have hiff : (i < n) ↔ (i < n + 1) := by omega
      simp [hiff]

/-- Even-indexed bits (`0, 2, ..., 62`) of a 64-bit lane packed into a 32-bit word. -/
def toBiEven (w : UInt64) : BitVec 32 :=
  bvOfBits 32 fun i => w.toBitVec.getLsbD (2 * i)

/-- Odd-indexed bits (`1, 3, ..., 63`) of a 64-bit lane packed into a 32-bit word. -/
def toBiOdd (w : UInt64) : BitVec 32 :=
  bvOfBits 32 fun i => w.toBitVec.getLsbD (2 * i + 1)

/-- Bit-interleaved split `w ↦ (even32, odd32)`. -/
def toBi (w : UInt64) : BitVec 32 × BitVec 32 :=
  (toBiEven w, toBiOdd w)

/-- Inverse bit-interleaving `(even32, odd32) ↦ w`. -/
def fromBi (e o : BitVec 32) : UInt64 :=
  UInt64.ofBitVec <| bvOfBits 64 fun i =>
    if i % 2 == 0 then e.getLsbD (i / 2) else o.getLsbD (i / 2)

/-- 32-bit left rotation by `r % 32`. -/
def rotl32 (x : BitVec 32) (r : Nat) : BitVec 32 :=
  let s := r % 32
  if s == 0 then x else (x <<< s) ||| (x >>> (32 - s))

/-- Assemble a `UInt64` lane from little-endian low/high 32-bit words `(lo, hi)`. -/
def u64OfWords (lo hi : BitVec 32) : UInt64 :=
  UInt64.ofBitVec (hi ++ lo)

/-- Extract little-endian low 32-bit word of a `UInt64` lane. -/
def u64Lo (w : UInt64) : BitVec 32 := w.toBitVec.extractLsb' 0 32

/-- Extract little-endian high 32-bit word of a `UInt64` lane. -/
def u64Hi (w : UInt64) : BitVec 32 := w.toBitVec.extractLsb' 32 32

theorem toBiEven_getLsbD (w : UInt64) {i : Nat} (hi : i < 32) :
    (toBiEven w).getLsbD i = w.toBitVec.getLsbD (2 * i) := by
  simp only [toBiEven, bvOfBits_getLsbD, hi, decide_true, Bool.true_and]

theorem toBiOdd_getLsbD (w : UInt64) {i : Nat} (hi : i < 32) :
    (toBiOdd w).getLsbD i = w.toBitVec.getLsbD (2 * i + 1) := by
  simp only [toBiOdd, bvOfBits_getLsbD, hi, decide_true, Bool.true_and]

theorem fromBi_getLsbD (e o : BitVec 32) {i : Nat} (hi : i < 64) :
    (fromBi e o).toBitVec.getLsbD i =
      if i % 2 = 0 then e.getLsbD (i / 2) else o.getLsbD (i / 2) := by
  simp only [fromBi, UInt64.toBitVec_ofBitVec, bvOfBits_getLsbD, hi, decide_true, Bool.true_and,
    beq_iff_eq]

theorem fromBi_toBi (w : UInt64) : fromBi (toBiEven w) (toBiOdd w) = w := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [fromBi_getLsbD _ _ hi]
  split
  · rw [toBiEven_getLsbD _ (by omega)]; congr 1; omega
  · rw [toBiOdd_getLsbD _ (by omega)]; congr 1; omega

theorem toBiEven_fromBi (e o : BitVec 32) : toBiEven (fromBi e o) = e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiEven_getLsbD _ hi, fromBi_getLsbD _ _ (by omega)]
  have h0 : 2 * i % 2 = 0 := by omega
  have h1 : 2 * i / 2 = i := by omega
  simp only [h0, ↓reduceIte, h1]

theorem toBiOdd_fromBi (e o : BitVec 32) : toBiOdd (fromBi e o) = o := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiOdd_getLsbD _ hi, fromBi_getLsbD _ _ (by omega)]
  have h0 : ¬ ((2 * i + 1) % 2 = 0) := by omega
  have h1 : (2 * i + 1) / 2 = i := by omega
  simp only [h0, ↓reduceIte, h1]

theorem toBiEven_xor (a b : UInt64) : toBiEven (a ^^^ b) = toBiEven a ^^^ toBiEven b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiEven_getLsbD _ hi, BitVec.getLsbD_xor, toBiEven_getLsbD _ hi, toBiEven_getLsbD _ hi,
    UInt64.toBitVec_xor, BitVec.getLsbD_xor]

theorem toBiOdd_xor (a b : UInt64) : toBiOdd (a ^^^ b) = toBiOdd a ^^^ toBiOdd b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiOdd_getLsbD _ hi, BitVec.getLsbD_xor, toBiOdd_getLsbD _ hi, toBiOdd_getLsbD _ hi,
    UInt64.toBitVec_xor, BitVec.getLsbD_xor]

theorem toBiEven_and (a b : UInt64) : toBiEven (a &&& b) = toBiEven a &&& toBiEven b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiEven_getLsbD _ hi, BitVec.getLsbD_and, toBiEven_getLsbD _ hi, toBiEven_getLsbD _ hi,
    UInt64.toBitVec_and, BitVec.getLsbD_and]

theorem toBiOdd_and (a b : UInt64) : toBiOdd (a &&& b) = toBiOdd a &&& toBiOdd b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiOdd_getLsbD _ hi, BitVec.getLsbD_and, toBiOdd_getLsbD _ hi, toBiOdd_getLsbD _ hi,
    UInt64.toBitVec_and, BitVec.getLsbD_and]

theorem toBiEven_not (a : UInt64) : toBiEven (~~~a) = ~~~toBiEven a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiEven_getLsbD _ hi, BitVec.getLsbD_not, toBiEven_getLsbD _ hi, UInt64.toBitVec_not,
    BitVec.getLsbD_not]
  simp only [hi, decide_true, show 2 * i < 64 by omega]

theorem toBiOdd_not (a : UInt64) : toBiOdd (~~~a) = ~~~toBiOdd a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiOdd_getLsbD _ hi, BitVec.getLsbD_not, toBiOdd_getLsbD _ hi, UInt64.toBitVec_not,
    BitVec.getLsbD_not]
  simp only [hi, decide_true, show 2 * i + 1 < 64 by omega]

theorem toBiEven_zero : toBiEven 0 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiEven_getLsbD _ hi, show (0 : UInt64).toBitVec = 0#64 from rfl,
    BitVec.getLsbD_zero, BitVec.getLsbD_zero]

theorem toBiOdd_zero : toBiOdd 0 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiOdd_getLsbD _ hi, show (0 : UInt64).toBitVec = 0#64 from rfl,
    BitVec.getLsbD_zero, BitVec.getLsbD_zero]

theorem rotl32_getLsbD (x : BitVec 32) (r : Nat) {i : Nat} (hi : i < 32) :
    (rotl32 x r).getLsbD i = x.getLsbD ((i + 32 - r % 32) % 32) := by
  unfold rotl32
  dsimp only
  by_cases h0 : r % 32 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · simp only [beq_iff_eq, h0, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases hlt : i < r % 32
    · have h1 : decide (i < r % 32) = true := decide_eq_true hlt
      have h2 : 32 - r % 32 + i = (i + 32 - r % 32) % 32 := by omega
      simp only [h1, Bool.not_true, Bool.false_and, Bool.false_or, h2]
    · have h1 : decide (i < r % 32) = false := decide_eq_false hlt
      have h3 : i - r % 32 = (i + 32 - r % 32) % 32 := by omega
      have h4 : x.getLsbD (32 - r % 32 + i) = false := BitVec.getLsbD_of_ge x _ (by omega)
      simp only [h1, Bool.not_false, Bool.true_and, h3, h4, Bool.or_false]

private theorem u64_mod64_toNat {n : Nat} (hn : n < 64) :
    ((UInt64.ofNat n).toBitVec % 64).toNat = n := by
  have h1 : (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
  rw [h1, show (64 : BitVec 64) = 64#64 from rfl, BitVec.toNat_umod, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64), Nat.mod_eq_of_lt hn]

private theorem rotl64_getLsbD (w : UInt64) (r : Nat) {i : Nat} (hi : i < 64) :
    (rotl64 w r).toBitVec.getLsbD i = w.toBitVec.getLsbD ((i + 64 - r % 64) % 64) := by
  unfold rotl64
  dsimp only
  by_cases h0 : r % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · have hmodL : ((UInt64.ofNat (r % 64)).toBitVec % 64).toNat = r % 64 :=
      u64_mod64_toNat (Nat.mod_lt r (by decide))
    have hmodR : ((UInt64.ofNat (64 - r % 64)).toBitVec % 64).toNat = 64 - r % 64 :=
      u64_mod64_toNat (by have := Nat.mod_lt r (by decide : 0 < 64); omega)
    simp only [beq_iff_eq, h0, ↓reduceIte, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
      UInt64.toBitVec_shiftRight, BitVec.getLsbD_or]
    rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', hmodL, hmodR,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    simp only [hi, decide_true, Bool.true_and]
    by_cases hlt : i < r % 64
    · have h1 : decide (i < r % 64) = true := decide_eq_true hlt
      have h2 : 64 - r % 64 + i = (i + 64 - r % 64) % 64 := by omega
      simp only [h1, Bool.not_true, Bool.false_and, Bool.false_or, h2]
    · have h1 : decide (i < r % 64) = false := decide_eq_false hlt
      have h3 : i - r % 64 = (i + 64 - r % 64) % 64 := by omega
      have h4 : w.toBitVec.getLsbD (64 - r % 64 + i) = false :=
        BitVec.getLsbD_of_ge w.toBitVec _ (by omega)
      simp only [h1, Bool.not_false, Bool.true_and, h3, h4, Bool.or_false]

theorem toBiEven_rotl64_even (w : UInt64) (k : Nat) :
    toBiEven (rotl64 w (2 * k)) = rotl32 (toBiEven w) k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiEven_getLsbD _ hi, rotl64_getLsbD _ _ (by omega), rotl32_getLsbD _ _ hi,
      toBiEven_getLsbD _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

theorem toBiOdd_rotl64_even (w : UInt64) (k : Nat) :
    toBiOdd (rotl64 w (2 * k)) = rotl32 (toBiOdd w) k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiOdd_getLsbD _ hi, rotl64_getLsbD _ _ (by omega), rotl32_getLsbD _ _ hi,
      toBiOdd_getLsbD _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

theorem toBiEven_rotl64_odd (w : UInt64) (k : Nat) :
    toBiEven (rotl64 w (2 * k + 1)) = rotl32 (toBiOdd w) (k + 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiEven_getLsbD _ hi, rotl64_getLsbD _ _ (by omega), rotl32_getLsbD _ _ hi,
      toBiOdd_getLsbD _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

theorem toBiOdd_rotl64_odd (w : UInt64) (k : Nat) :
    toBiOdd (rotl64 w (2 * k + 1)) = rotl32 (toBiEven w) k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [toBiOdd_getLsbD _ hi, rotl64_getLsbD _ _ (by omega), rotl32_getLsbD _ _ hi,
      toBiEven_getLsbD _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

/-- RV32I `add` of disjoint left/right shifts equals `rotl32`. -/
theorem shl_add_shr_eq_rotl32 (x : BitVec 32) {s : Nat} (hs0 : 0 < s) (hs32 : s < 32) :
    (x <<< s) + (x >>> (32 - s)) = rotl32 x s := by
  have hmod : s % 32 = s := Nat.mod_eq_of_lt hs32
  have hne : s ≠ 0 := by omega
  unfold rotl32
  simp only [hmod, beq_iff_eq, hne, ↓reduceIte]
  have hdisj : (x <<< s) &&& (x >>> (32 - s)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    by_cases h : i < s
    · simp only [h, decide_true, Bool.not_true, Bool.false_and]
    · rw [BitVec.getLsbD_of_ge x (32 - s + i) (by omega), Bool.and_false]
  exact BitVec.add_eq_or_of_and_eq_zero _ _ hdisj

/-- Exact delta-swap step used in `.Lbi_shuf_a0` / `.Lbi_unshuf_a0`. -/
def deltaSwap (x mask : BitVec 32) (sh : Nat) : BitVec 32 :=
  let t := ((x >>> sh) ^^^ x) &&& mask
  (x ^^^ t) ^^^ (t <<< sh)

/-- Exact `.Lbi_swap16` transform on `(a0, a1)`. -/
def biSwap16 (a0 a1 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t := (a0 <<< 16) >>> 16
  let a0' := a0 >>> 16
  ((a1 <<< 16) + t, ((a1 >>> 16) <<< 16) ||| a0')

/-- Exact `.Lbi_shuf_a0` transform on `a0`. -/
def biShuf32 (x : BitVec 32) : BitVec 32 :=
  let x1 := deltaSwap x 0x0000ff00#32 8
  let x2 := deltaSwap x1 0x00f000f0#32 4
  let x3 := deltaSwap x2 0x0c0c0c0c#32 2
  deltaSwap x3 0x22222222#32 1

/-- Exact `.Lbi_unshuf_a0` transform on `a0`. -/
def biUnshuf32 (x : BitVec 32) : BitVec 32 :=
  let x1 := deltaSwap x 0x22222222#32 1
  let x2 := deltaSwap x1 0x0c0c0c0c#32 2
  let x3 := deltaSwap x2 0x00f000f0#32 4
  deltaSwap x3 0x0000ff00#32 8

private theorem deltaSwap_getLsbD (x mask : BitVec 32) (sh : Nat)
    (hdisj : mask &&& (mask <<< sh) = 0#32) {i : Nat} (hi : i < 32) :
    (deltaSwap x mask sh).getLsbD i =
      if mask.getLsbD i then x.getLsbD (sh + i)
      else if sh ≤ i ∧ mask.getLsbD (i - sh) then x.getLsbD (i - sh)
      else x.getLsbD i := by
  have hnd : ¬ (mask.getLsbD i = true ∧ sh ≤ i ∧ mask.getLsbD (i - sh) = true) := by
    intro ⟨hm1, hle, hm2⟩
    have h0 := congrArg (fun b : BitVec 32 => b.getLsbD i) hdisj
    have hnl : ¬ (i < sh) := by omega
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and, hnl, decide_false, Bool.not_false, hm1, hm2] at h0
    cases h0
  unfold deltaSwap
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases hm1 : mask.getLsbD i = true
  · rw [ite_eq_left hm1, hm1]
    by_cases hlt : i < sh
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.xor_false, Bool.and_true]
      cases x.getLsbD i <;> cases x.getLsbD (sh + i) <;> rfl
    · have hf : mask.getLsbD (i - sh) = false := by
        cases h : mask.getLsbD (i - sh)
        · rfl
        · exact absurd ⟨hm1, by omega, h⟩ hnd
      simp only [hlt, decide_false, Bool.not_false, hf, Bool.and_false,
        Bool.xor_false, Bool.and_true]
      cases x.getLsbD i <;> cases x.getLsbD (sh + i) <;> rfl
  · rw [ite_eq_right hm1]
    have hm1f : mask.getLsbD i = false := Bool.eq_false_iff.mpr hm1
    by_cases hcond : sh ≤ i ∧ mask.getLsbD (i - sh) = true
    · rw [ite_eq_left hcond]
      have hnl : decide (i < sh) = false := decide_eq_false (by omega)
      have hadd : sh + (i - sh) = i := by omega
      simp only [hm1f, Bool.and_false, Bool.xor_false, hnl, Bool.not_false, Bool.true_and,
        hcond.2, Bool.and_true, hadd]
      cases x.getLsbD i <;> cases x.getLsbD (i - sh) <;> rfl
    · rw [ite_eq_right hcond]
      simp only [hm1f, Bool.and_false, Bool.xor_false]
      by_cases hlt : i < sh
      · simp [hlt]
      · have hm2f : mask.getLsbD (i - sh) = false :=
          Bool.eq_false_iff.mpr fun h => hcond ⟨by omega, h⟩
        simp [hlt, hm2f]

private theorem ds1 (x : BitVec 32) {i : Nat} (hi : i < 32) :
    (deltaSwap x 0x22222222#32 1).getLsbD i =
      if (0x22222222#32).getLsbD i then x.getLsbD (1 + i)
      else if 1 ≤ i ∧ (0x22222222#32).getLsbD (i - 1) then x.getLsbD (i - 1)
      else x.getLsbD i := deltaSwap_getLsbD x _ 1 (by decide) hi

private theorem ds2 (x : BitVec 32) {i : Nat} (hi : i < 32) :
    (deltaSwap x 0x0c0c0c0c#32 2).getLsbD i =
      if (0x0c0c0c0c#32).getLsbD i then x.getLsbD (2 + i)
      else if 2 ≤ i ∧ (0x0c0c0c0c#32).getLsbD (i - 2) then x.getLsbD (i - 2)
      else x.getLsbD i := deltaSwap_getLsbD x _ 2 (by decide) hi

private theorem ds4 (x : BitVec 32) {i : Nat} (hi : i < 32) :
    (deltaSwap x 0x00f000f0#32 4).getLsbD i =
      if (0x00f000f0#32).getLsbD i then x.getLsbD (4 + i)
      else if 4 ≤ i ∧ (0x00f000f0#32).getLsbD (i - 4) then x.getLsbD (i - 4)
      else x.getLsbD i := deltaSwap_getLsbD x _ 4 (by decide) hi

private theorem ds8 (x : BitVec 32) {i : Nat} (hi : i < 32) :
    (deltaSwap x 0x0000ff00#32 8).getLsbD i =
      if (0x0000ff00#32).getLsbD i then x.getLsbD (8 + i)
      else if 8 ≤ i ∧ (0x0000ff00#32).getLsbD (i - 8) then x.getLsbD (i - 8)
      else x.getLsbD i := deltaSwap_getLsbD x _ 8 (by decide) hi

private theorem biUnshuf32_getLsbD (x : BitVec 32) {i : Nat} (hi : i < 32) :
    (biUnshuf32 x).getLsbD i =
      if i < 16 then x.getLsbD (2 * i) else x.getLsbD (2 * (i - 16) + 1) := by
  unfold biUnshuf32
  have h32 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases h32 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [ds8 _ (by decide)]; simp +decide only [↓reduceIte];
     rw [ds4 _ (by decide)]; simp +decide only [↓reduceIte];
     rw [ds2 _ (by decide)]; simp +decide only [↓reduceIte];
     rw [ds1 _ (by decide)]; simp +decide only [↓reduceIte])

private theorem biShuf32_getLsbD (x : BitVec 32) {i : Nat} (hi : i < 32) :
    (biShuf32 x).getLsbD i =
      if i % 2 = 0 then x.getLsbD (i / 2) else x.getLsbD (16 + i / 2) := by
  unfold biShuf32
  have h32 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases h32 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [ds1 _ (by decide)]; simp +decide only [↓reduceIte];
     rw [ds2 _ (by decide)]; simp +decide only [↓reduceIte];
     rw [ds4 _ (by decide)]; simp +decide only [↓reduceIte];
     rw [ds8 _ (by decide)]; simp +decide only [↓reduceIte])

private theorem biSwap16_getLsbD (a0 a1 : BitVec 32) {i : Nat} (hi : i < 32) :
    (biSwap16 a0 a1).1.getLsbD i = (if i < 16 then a0.getLsbD i else a1.getLsbD (i - 16)) ∧
    (biSwap16 a0 a1).2.getLsbD i = (if i < 16 then a0.getLsbD (16 + i) else a1.getLsbD i) := by
  have hadd : (a1 <<< 16) + ((a0 <<< 16) >>> 16) = (a1 <<< 16) ||| ((a0 <<< 16) >>> 16) := by
    apply BitVec.add_eq_or_of_and_eq_zero
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_zero, hk, decide_true, Bool.true_and]
    by_cases h : k < 16
    · simp [h]
    · simp [h, show ¬ (16 + k < 32) by omega]
  unfold biSwap16
  dsimp only
  rw [hadd]
  constructor
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and]
    by_cases h : i < 16
    · have hlt : 16 + i < 32 := by omega
      have hnl : ¬ (16 + i < 16) := by omega
      have hsub : 16 + i - 16 = i := by omega
      simp [h, hlt, hnl, hsub]
    · have hge : ¬ (16 + i < 32) := by omega
      simp [h, hge]
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and]
    by_cases h : i < 16
    · simp [h]
    · have hsub : 16 + (i - 16) = i := by omega
      have hge : a0.getLsbD (16 + i) = false := BitVec.getLsbD_of_ge a0 _ (by omega)
      simp [h, hsub, hge]

/-- Exact `to_bi_xor_tp` input codec `(lo, hi) ↦ (even32, odd32)`. -/
theorem biUnshuf_swap16_eq_toBi (lo hi : BitVec 32) :
    biSwap16 (biUnshuf32 lo) (biUnshuf32 hi) = toBi (u64OfWords lo hi) := by
  unfold toBi
  refine Prod.ext ?_ ?_ <;> (apply BitVec.eq_of_getLsbD_eq; intro i h32)
  · rw [(biSwap16_getLsbD _ _ h32).1, toBiEven_getLsbD _ h32]
    unfold u64OfWords
    rw [UInt64.toBitVec_ofBitVec, BitVec.getLsbD_append]
    by_cases h : i < 16
    · rw [ite_eq_left h, biUnshuf32_getLsbD lo h32, ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, biUnshuf32_getLsbD hi (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
      congr 1; omega
  · rw [(biSwap16_getLsbD _ _ h32).2, toBiOdd_getLsbD _ h32]
    unfold u64OfWords
    rw [UInt64.toBitVec_ofBitVec, BitVec.getLsbD_append]
    by_cases h : i < 16
    · rw [ite_eq_left h, biUnshuf32_getLsbD lo (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right h, biUnshuf32_getLsbD hi h32, ite_eq_right h, ite_eq_right (by omega)]
      congr 1; omega

/-- Exact `from_bi_fast` codec `(even32, odd32) ↦ (lo, hi)`. -/
theorem biSwap16_shuf_eq_fromBi (e o : BitVec 32) :
    (biShuf32 (biSwap16 e o).1, biShuf32 (biSwap16 e o).2) =
      (u64Lo (fromBi e o), u64Hi (fromBi e o)) := by
  refine Prod.ext ?_ ?_ <;> (apply BitVec.eq_of_getLsbD_eq; intro i h32)
  · rw [biShuf32_getLsbD _ h32, u64Lo, BitVec.getLsbD_extractLsb',
      decide_eq_true h32, Bool.true_and, Nat.zero_add, fromBi_getLsbD _ _ (by omega)]
    split
    · rw [(biSwap16_getLsbD e o (by omega)).1, ite_eq_left (by omega)]
    · rw [(biSwap16_getLsbD e o (by omega)).1, ite_eq_right (by omega)]
      congr 1; omega
  · rw [biShuf32_getLsbD _ h32, u64Hi, BitVec.getLsbD_extractLsb',
      decide_eq_true h32, Bool.true_and, fromBi_getLsbD _ _ (by omega)]
    have hpar : (32 + i) % 2 = i % 2 := by omega
    rw [hpar]
    split
    · rw [(biSwap16_getLsbD e o (by omega)).2, ite_eq_left (by omega)]
      congr 1; omega
    · rw [(biSwap16_getLsbD e o (by omega)).2, ite_eq_right (by omega)]
      congr 1; omega

/-! ## 2. 6-Lane-Complemented Bit-Interleaved `Keccak-f[1600]` Equivalence -/

/-- 50-word bit-interleaved state (`s.1 i` = even bits of lane `i`, `s.2 i` = odd bits). -/
abbrev BiState := (Fin 25 → BitVec 32) × (Fin 25 → BitVec 32)

/-- Keccak Team 6-lane complement mask (`M = {1, 2, 8, 12, 17, 20}`, hex `0x00121106`). -/
def compBit (i : Nat) : Bool :=
  i == 1 || i == 2 || i == 8 || i == 12 || i == 17 || i == 20

/-- Complement a 64-bit lane iff `compBit i = true`. -/
def compLane (i : Nat) (w : UInt64) : UInt64 :=
  if compBit i then ~~~w else w

/-- Complement a 32-bit word iff `b = true`. -/
def xorMask32 (b : Bool) (x : BitVec 32) : BitVec 32 :=
  if b then ~~~x else x

/-- Encode a row-major `KeccakState` into its complemented bit-interleaved `BiState`. -/
def encodeCompState (st : KeccakState) : BiState :=
  (fun i => toBiEven (compLane i.val (st.getD i.val 0)),
   fun i => toBiOdd  (compLane i.val (st.getD i.val 0)))

theorem compBit_eq_mask_getLsbD (i : Nat) (hi : i < 25) :
    (0x00121106#32).getLsbD i = compBit i := by
  have h25 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 := by omega
  rcases h25 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

theorem rotl32_not (x : BitVec 32) (r : Nat) : rotl32 (~~~x) r = ~~~rotl32 x r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [rotl32_getLsbD _ _ hi, BitVec.getLsbD_not, BitVec.getLsbD_not, rotl32_getLsbD _ _ hi]
  simp only [hi, decide_true, Nat.mod_lt _ (by decide : 0 < 32)]

theorem xorMask32_xor (b1 b2 : Bool) (x y : BitVec 32) :
    xorMask32 b1 x ^^^ xorMask32 b2 y = xorMask32 (b1 ^^ b2) (x ^^^ y) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  cases b1 <;> cases b2 <;>
    (simp +decide only [xorMask32, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_not,
      hj, decide_true, Bool.true_and];
     try (cases x.getLsbD j <;> cases y.getLsbD j <;> rfl))

theorem xorMask32_rotl32 (b : Bool) (x : BitVec 32) (r : Nat) :
    rotl32 (xorMask32 b x) r = xorMask32 b (rotl32 x r) := by
  cases b <;> simp only [xorMask32, ↓reduceIte, Bool.false_eq_true, rotl32_not]

/-- Complemented `χ` on one 5-lane half-row (`y ∈ 0..4`), matching `.Lk_round` instruction-for-
instruction (including the exact single `xori -1` per row). -/
def biCompChiRow (y : Nat) (b0 b1 b2 b3 b4 : BitVec 32) (rc : BitVec 32) :
    Fin 5 → BitVec 32 :=
  match y with
  | 0 => fun x => match x.val with
    | 0 => (b1 ||| b2) ^^^ b0 ^^^ rc
    | 1 => ((b2 ^^^ 0xffffffff#32) ||| b3) ^^^ b1
    | 2 => (b3 &&& b4) ^^^ b2
    | 3 => (b4 ||| b0) ^^^ b3
    | _ => (b0 &&& b1) ^^^ b4
  | 1 => fun x => match x.val with
    | 0 => (b1 ||| b2) ^^^ b0
    | 1 => (b2 &&& b3) ^^^ b1
    | 2 => (b3 ||| (b4 ^^^ 0xffffffff#32)) ^^^ b2
    | 3 => (b4 ||| b0) ^^^ b3
    | _ => (b0 &&& b1) ^^^ b4
  | 2 => fun x => match x.val with
    | 0 => (b1 ||| b2) ^^^ b0
    | 1 => (b2 &&& b3) ^^^ b1
    | 2 => ((b3 ^^^ 0xffffffff#32) &&& b4) ^^^ b2
    | 3 => (b4 ||| b0) ^^^ (b3 ^^^ 0xffffffff#32)
    | _ => (b0 &&& b1) ^^^ b4
  | 3 => fun x => match x.val with
    | 0 => (b1 &&& b2) ^^^ b0
    | 1 => (b2 ||| b3) ^^^ b1
    | 2 => ((b3 ^^^ 0xffffffff#32) ||| b4) ^^^ b2
    | 3 => (b4 &&& b0) ^^^ (b3 ^^^ 0xffffffff#32)
    | _ => (b0 ||| b1) ^^^ b4
  | _ => fun x => match x.val with
    | 0 => ((b1 ^^^ 0xffffffff#32) &&& b2) ^^^ b0
    | 1 => (b2 ||| b3) ^^^ (b1 ^^^ 0xffffffff#32)
    | 2 => (b3 &&& b4) ^^^ b2
    | 3 => (b4 ||| b0) ^^^ b3
    | _ => (b0 &&& b1) ^^^ b4

/-- Exact complemented bit-interleaved `Keccak-f[1600]` round (`.Lk_round`). -/
def biCompRound (rcE rcO : BitVec 32) (s : BiState) : BiState :=
  let ce : Nat → BitVec 32 := fun x =>
    let x' := x % 5
    s.1 ⟨x', by omega⟩ ^^^ s.1 ⟨5 + x', by omega⟩ ^^^ s.1 ⟨10 + x', by omega⟩ ^^^
      s.1 ⟨15 + x', by omega⟩ ^^^ s.1 ⟨20 + x', by omega⟩
  let co : Nat → BitVec 32 := fun x =>
    let x' := x % 5
    s.2 ⟨x', by omega⟩ ^^^ s.2 ⟨5 + x', by omega⟩ ^^^ s.2 ⟨10 + x', by omega⟩ ^^^
      s.2 ⟨15 + x', by omega⟩ ^^^ s.2 ⟨20 + x', by omega⟩
  let dE : Nat → BitVec 32 := fun x => rotl32 (co ((x + 1) % 5)) 1 ^^^ ce ((x + 4) % 5)
  let dO : Nat → BitVec 32 := fun x => co ((x + 4) % 5) ^^^ ce ((x + 1) % 5)
  let bE : Nat → BitVec 32 := fun dst =>
    let x' := dst % 5; let y' := dst / 5
    let sx := (x' + 3 * y') % 5; let si := 5 * x' + sx
    let r := keccakRhoOffsets.getD si 0
    if r % 2 == 0 then rotl32 (s.1 ⟨si, by omega⟩ ^^^ dE sx) (r / 2)
    else rotl32 (s.2 ⟨si, by omega⟩ ^^^ dO sx) (r / 2 + 1)
  let bO : Nat → BitVec 32 := fun dst =>
    let x' := dst % 5; let y' := dst / 5
    let sx := (x' + 3 * y') % 5; let si := 5 * x' + sx
    let r := keccakRhoOffsets.getD si 0
    if r % 2 == 0 then rotl32 (s.2 ⟨si, by omega⟩ ^^^ dO sx) (r / 2)
    else rotl32 (s.1 ⟨si, by omega⟩ ^^^ dE sx) (r / 2)
  (fun i =>
    let y := i.val / 5; let x : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
    biCompChiRow y (bE (5 * y)) (bE (5 * y + 1)) (bE (5 * y + 2))
      (bE (5 * y + 3)) (bE (5 * y + 4)) rcE x,
   fun i =>
    let y := i.val / 5; let x : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
    biCompChiRow y (bO (5 * y)) (bO (5 * y + 1)) (bO (5 * y + 2))
      (bO (5 * y + 3)) (bO (5 * y + 4)) rcO x)

private def rhopiComp (dst : Nat) : Bool :=
  let x' := dst % 5; let y' := dst / 5
  let sx := (x' + 3 * y') % 5; let si := 5 * x' + sx
  compBit si ^^ (sx == 0 || sx == 3)

private theorem biCompChiRow_spec (y : Nat) (hy : y < 5) (a0 a1 a2 a3 a4 rc : BitVec 32)
    (x : Fin 5) :
    biCompChiRow y
      (xorMask32 (rhopiComp (5 * y)) a0) (xorMask32 (rhopiComp (5 * y + 1)) a1)
      (xorMask32 (rhopiComp (5 * y + 2)) a2) (xorMask32 (rhopiComp (5 * y + 3)) a3)
      (xorMask32 (rhopiComp (5 * y + 4)) a4) rc x =
    xorMask32 (compBit (5 * y + x.val))
      ((match x.val with
        | 0 => a0 ^^^ ((~~~a1) &&& a2)
        | 1 => a1 ^^^ ((~~~a2) &&& a3)
        | 2 => a2 ^^^ ((~~~a3) &&& a4)
        | 3 => a3 ^^^ ((~~~a4) &&& a0)
        | _ => a4 ^^^ ((~~~a0) &&& a1)) ^^^ (if y = 0 ∧ x.val = 0 then rc else 0#32)) := by
  have hy5 : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases x with ⟨xv, hxv⟩
  have hx5 : xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 ∨ xv = 4 := by omega
  have hff : ∀ j, j < 32 → (0xffffffff#32).getLsbD j = true := fun j hj => by
    have : (0xffffffff#32) = ~~~0#32 := by decide
    rw [this, BitVec.getLsbD_not, BitVec.getLsbD_zero, decide_eq_true hj]; rfl
  rcases hy5 with rfl | rfl | rfl | rfl | rfl <;>
    rcases hx5 with rfl | rfl | rfl | rfl | rfl <;>
    (apply BitVec.eq_of_getLsbD_eq; intro j hj;
     simp +decide only [biCompChiRow, compBit, xorMask32, ↓reduceIte,
       BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
       BitVec.getLsbD_zero, hj, decide_true, Bool.true_and, hff j hj];
     first
       | (cases a0.getLsbD j <;> cases a1.getLsbD j <;> cases a2.getLsbD j <;>
          cases rc.getLsbD j <;> rfl)
       | (cases a1.getLsbD j <;> cases a2.getLsbD j <;> cases a3.getLsbD j <;> rfl)
       | (cases a2.getLsbD j <;> cases a3.getLsbD j <;> cases a4.getLsbD j <;> rfl)
       | (cases a3.getLsbD j <;> cases a4.getLsbD j <;> cases a0.getLsbD j <;> rfl)
       | (cases a4.getLsbD j <;> cases a0.getLsbD j <;> cases a1.getLsbD j <;> rfl))

/-- Round constants in `sharedRodataWords[0..47]` match `toBi (keccakRC[r])` for all `r < 24`. -/
theorem rcTable_matches_keccakRC (r : Nat) (hr : r < 24) :
    sharedRodataWords.getD (2 * r) 0#32 = toBiEven (keccakRC.getD r 0) ∧
    sharedRodataWords.getD (2 * r + 1) 0#32 = toBiOdd (keccakRC.getD r 0) := by
  have h24 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨
      r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 := by omega
  rcases h24 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> decide

private theorem list_getD_map_range {α : Type} (n i : Nat) (f : Nat → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem keccakIota_getD (r i : Nat) (st : KeccakState) (hlen : st.length = 25) (hi :
  i < 25) :
    (keccakIota r st).getD i 0 =
      st.getD i 0 ^^^ (if i = 0 then keccakRC.getD r 0 else 0) := by
  cases st with
  | nil => cases hlen
  | cons s0 rest =>
    cases i with
    | zero => simp [keccakIota]
    | succ k => simp [keccakIota]

/-- **Core Round Equivalence (`biCompRound_eq_keccakRound`):**
one complemented bit-interleaved round equals `BoringSsl.Ref.MlKem768.keccakRound r`. -/
theorem biCompRound_eq_keccakRound (r : Nat) (st : KeccakState) :
    biCompRound (toBiEven (keccakRC.getD r 0)) (toBiOdd (keccakRC.getD r 0))
      (encodeCompState st) =
    encodeCompState (keccakRound r st) := by
  let c : Nat → UInt64 := fun x =>
    laneAt st x 0 ^^^ laneAt st x 1 ^^^ laneAt st x 2 ^^^ laneAt st x 3 ^^^ laneAt st x 4
  let d : Nat → UInt64 := fun x => c ((x + 4) % 5) ^^^ rotl64 (c ((x + 1) % 5)) 1
  let th : Nat → UInt64 := fun idx => st.getD idx 0 ^^^ d (idx % 5)
  let rp : Nat → UInt64 := fun dst =>
    let x' := dst % 5; let y' := dst / 5
    let sx := (x' + 3 * y') % 5; let si := 5 * x' + sx
    rotl64 (th si) (keccakRhoOffsets.getD si 0)
  have hEncE : ∀ k (hk : k < 25),
      (encodeCompState st).1 ⟨k, hk⟩ = xorMask32 (compBit k) (toBiEven (st.getD k 0)) := by
    intro k hk; unfold encodeCompState compLane xorMask32
    cases h : compBit k <;> simp [h, toBiEven_not]
  have hEncO : ∀ k (hk : k < 25),
      (encodeCompState st).2 ⟨k, hk⟩ = xorMask32 (compBit k) (toBiOdd (st.getD k 0)) := by
    intro k hk; unfold encodeCompState compLane xorMask32
    cases h : compBit k <;> simp [h, toBiOdd_not]
  have hColC : ∀ x, x < 5 →
      ((((compBit x ^^ compBit (5 + x)) ^^ compBit (10 + x)) ^^ compBit (15 + x)) ^^
        compBit (20 + x)) = (x != 4) := by
    intro x hx; have h5 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases h5 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hCe : ∀ x (hx : x < 5),
      ((encodeCompState st).1 ⟨x, by omega⟩ ^^^ (encodeCompState st).1 ⟨5 + x, by omega⟩ ^^^
        (encodeCompState st).1 ⟨10 + x, by omega⟩ ^^^ (encodeCompState st).1 ⟨15 + x, by omega⟩ ^^^
        (encodeCompState st).1 ⟨20 + x, by omega⟩) =
      xorMask32 (x != 4) (toBiEven (c x)) := by
    intro x hx
    simp only [hEncE, xorMask32_xor, hColC x hx, ← toBiEven_xor]
    congr 2; simp only [c, laneAt, Nat.mod_eq_of_lt hx, Nat.reduceMod, Nat.mul_zero, Nat.zero_add]
  have hCo : ∀ x (hx : x < 5),
      ((encodeCompState st).2 ⟨x, by omega⟩ ^^^ (encodeCompState st).2 ⟨5 + x, by omega⟩ ^^^
        (encodeCompState st).2 ⟨10 + x, by omega⟩ ^^^ (encodeCompState st).2 ⟨15 + x, by omega⟩ ^^^
        (encodeCompState st).2 ⟨20 + x, by omega⟩) =
      xorMask32 (x != 4) (toBiOdd (c x)) := by
    intro x hx
    simp only [hEncO, xorMask32_xor, hColC x hx, ← toBiOdd_xor]
    congr 2; simp only [c, laneAt, Nat.mod_eq_of_lt hx, Nat.reduceMod, Nat.mul_zero, Nat.zero_add]
  have hDC : ∀ x, x < 5 → (((x + 1) % 5 != 4) ^^ ((x + 4) % 5 != 4)) = (x == 0 || x == 3) := by
    intro x hx; have h5 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases h5 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hDe : ∀ x (hx : x < 5),
      rotl32 (xorMask32 ((x + 1) % 5 != 4) (toBiOdd (c ((x + 1) % 5)))) 1 ^^^
        xorMask32 ((x + 4) % 5 != 4) (toBiEven (c ((x + 4) % 5))) =
      xorMask32 (x == 0 || x == 3) (toBiEven (d x)) := by
    intro x hx
    rw [xorMask32_rotl32, xorMask32_xor, hDC x hx, BitVec.xor_comm]
    have hr1 : rotl32 (toBiOdd (c ((x + 1) % 5))) 1 =
        toBiEven (rotl64 (c ((x + 1) % 5)) 1) := (toBiEven_rotl64_odd _ 0).symm
    rw [hr1, ← toBiEven_xor]
  have hDo : ∀ x (hx : x < 5),
      xorMask32 ((x + 4) % 5 != 4) (toBiOdd (c ((x + 4) % 5))) ^^^
        xorMask32 ((x + 1) % 5 != 4) (toBiEven (c ((x + 1) % 5))) =
      xorMask32 (x == 0 || x == 3) (toBiOdd (d x)) := by
    intro x hx
    rw [xorMask32_xor, Bool.xor_comm, hDC x hx]
    have hr1 : toBiEven (c ((x + 1) % 5)) =
        toBiOdd (rotl64 (c ((x + 1) % 5)) 1) := by
      rw [show (1 : Nat) = 2 * 0 + 1 from rfl, toBiOdd_rotl64_odd]; rfl
    rw [hr1, ← toBiOdd_xor]
  have hRpE : ∀ dst (hd : dst < 25),
      let x' := dst % 5; let y' := dst / 5
      let sx := (x' + 3 * y') % 5; let si := 5 * x' + sx
      let rot := keccakRhoOffsets.getD si 0
      (if rot % 2 == 0 then
        rotl32 (xorMask32 (compBit si) (toBiEven (st.getD si 0)) ^^^
          xorMask32 (sx == 0 || sx == 3) (toBiEven (d sx))) (rot / 2)
      else
        rotl32 (xorMask32 (compBit si) (toBiOdd (st.getD si 0)) ^^^
          xorMask32 (sx == 0 || sx == 3) (toBiOdd (d sx))) (rot / 2 + 1)) =
      xorMask32 (rhopiComp dst) (toBiEven (rp dst)) := by
    intro dst hd
    dsimp only [rhopiComp, rp, th]
    have hsx : (5 * (dst % 5) + (dst % 5 + 3 * (dst / 5)) % 5) % 5 =
        (dst % 5 + 3 * (dst / 5)) % 5 := by omega
    rw [hsx]
    generalize keccakRhoOffsets.getD (5 * (dst % 5) + (dst % 5 + 3 * (dst / 5)) % 5) 0 = rot
    by_cases hev : rot % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte, xorMask32_xor, xorMask32_rotl32, ← toBiEven_xor]
      rw [show rot = 2 * (rot / 2) by omega, toBiEven_rotl64_even]; congr 2; omega
    · simp only [beq_iff_eq, hev, ↓reduceIte, xorMask32_xor, xorMask32_rotl32, ← toBiOdd_xor]
      rw [show rot = 2 * (rot / 2) + 1 by omega, toBiEven_rotl64_odd]; congr 2; omega
  have hRpO : ∀ dst (hd : dst < 25),
      let x' := dst % 5; let y' := dst / 5
      let sx := (x' + 3 * y') % 5; let si := 5 * x' + sx
      let rot := keccakRhoOffsets.getD si 0
      (if rot % 2 == 0 then
        rotl32 (xorMask32 (compBit si) (toBiOdd (st.getD si 0)) ^^^
          xorMask32 (sx == 0 || sx == 3) (toBiOdd (d sx))) (rot / 2)
      else
        rotl32 (xorMask32 (compBit si) (toBiEven (st.getD si 0)) ^^^
          xorMask32 (sx == 0 || sx == 3) (toBiEven (d sx))) (rot / 2)) =
      xorMask32 (rhopiComp dst) (toBiOdd (rp dst)) := by
    intro dst hd
    dsimp only [rhopiComp, rp, th]
    have hsx : (5 * (dst % 5) + (dst % 5 + 3 * (dst / 5)) % 5) % 5 =
        (dst % 5 + 3 * (dst / 5)) % 5 := by omega
    rw [hsx]
    generalize keccakRhoOffsets.getD (5 * (dst % 5) + (dst % 5 + 3 * (dst / 5)) % 5) 0 = rot
    by_cases hev : rot % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte, xorMask32_xor, xorMask32_rotl32, ← toBiOdd_xor]
      rw [show rot = 2 * (rot / 2) by omega, toBiOdd_rotl64_even]; congr 2; omega
    · simp only [beq_iff_eq, hev, ↓reduceIte, xorMask32_xor, xorMask32_rotl32, ← toBiEven_xor]
      rw [show rot = 2 * (rot / 2) + 1 by omega, toBiOdd_rotl64_odd]; congr 2; omega
  have hRpRef : ∀ dst (hd : dst < 25),
      (keccakRhoPi (keccakTheta st)).getD dst 0 = rp dst := by
    intro dst hd
    unfold keccakRhoPi keccakTheta
    rw [list_getD_map_range 25 dst _ 0 hd]
    dsimp only [rp, th]
    have hsi : 5 * (dst % 5) + (dst % 5 + 3 * (dst / 5)) % 5 < 25 := by omega
    rw [list_getD_map_range 25 _ _ 0 hsi]
  have hRoundAt : ∀ i (hi : i < 25),
      (keccakRound r st).getD i 0 =
        let y := i / 5; let x := i % 5
        (rp (5 * y + x) ^^^ ((~~~rp (5 * y + (x + 1) % 5)) &&& rp (5 * y + (x + 2) % 5))) ^^^
          (if i = 0 then keccakRC.getD r 0 else 0) := by
    intro i hi
    unfold keccakRound
    rw [keccakIota_getD r i _ (by simp [keccakChi]) hi]
    unfold keccakChi
    rw [list_getD_map_range 25 i _ 0 hi]
    dsimp only [laneAt]
    have hy : i / 5 < 5 := by omega
    have hx : i % 5 < 5 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hx,
      hRpRef _ (by omega), hRpRef _ (by omega), hRpRef _ (by omega),
      Nat.mod_mod, Nat.mod_mod]
  have hbEval : ∀ dst (hd : dst < 25),
      let x' := dst % 5; let y' := dst / 5
      let sx := (x' + 3 * y') % 5; let si := 5 * x' + sx
      let rot := keccakRhoOffsets.getD si 0
      (if rot % 2 == 0 then
        rotl32 ((encodeCompState st).1 ⟨si, by omega⟩ ^^^
          (rotl32 ((encodeCompState st).2 ⟨(sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨5 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨10 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨15 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨20 + (sx + 1) % 5 % 5, by omega⟩) 1 ^^^
           ((encodeCompState st).1 ⟨(sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨5 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨10 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨15 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨20 + (sx + 4) % 5 % 5, by omega⟩))) (rot / 2)
      else
        rotl32 ((encodeCompState st).2 ⟨si, by omega⟩ ^^^
          (((encodeCompState st).2 ⟨(sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨5 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨10 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨15 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨20 + (sx + 4) % 5 % 5, by omega⟩) ^^^
           ((encodeCompState st).1 ⟨(sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨5 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨10 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨15 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨20 + (sx + 1) % 5 % 5, by omega⟩))) (rot / 2 + 1)) =
      xorMask32 (rhopiComp dst) (toBiEven (rp dst)) := by
    intro dst hd
    dsimp only
    simp only [Nat.mod_mod]
    rw [hCo _ (Nat.mod_lt _ (by decide)), hCe _ (Nat.mod_lt _ (by decide)),
      hCo _ (Nat.mod_lt _ (by decide)), hCe _ (Nat.mod_lt _ (by decide)),
      hDe _ (Nat.mod_lt _ (by decide)), hDo _ (Nat.mod_lt _ (by decide)),
      hEncE, hEncO]
    exact hRpE dst hd
  have hbOval : ∀ dst (hd : dst < 25),
      let x' := dst % 5; let y' := dst / 5
      let sx := (x' + 3 * y') % 5; let si := 5 * x' + sx
      let rot := keccakRhoOffsets.getD si 0
      (if rot % 2 == 0 then
        rotl32 ((encodeCompState st).2 ⟨si, by omega⟩ ^^^
          (((encodeCompState st).2 ⟨(sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨5 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨10 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨15 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨20 + (sx + 4) % 5 % 5, by omega⟩) ^^^
           ((encodeCompState st).1 ⟨(sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨5 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨10 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨15 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨20 + (sx + 1) % 5 % 5, by omega⟩))) (rot / 2)
      else
        rotl32 ((encodeCompState st).1 ⟨si, by omega⟩ ^^^
          (rotl32 ((encodeCompState st).2 ⟨(sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨5 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨10 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨15 + (sx + 1) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).2 ⟨20 + (sx + 1) % 5 % 5, by omega⟩) 1 ^^^
           ((encodeCompState st).1 ⟨(sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨5 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨10 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨15 + (sx + 4) % 5 % 5, by omega⟩ ^^^
            (encodeCompState st).1 ⟨20 + (sx + 4) % 5 % 5, by omega⟩))) (rot / 2)) =
      xorMask32 (rhopiComp dst) (toBiOdd (rp dst)) := by
    intro dst hd
    dsimp only
    simp only [Nat.mod_mod]
    rw [hCo _ (Nat.mod_lt _ (by decide)), hCe _ (Nat.mod_lt _ (by decide)),
      hCo _ (Nat.mod_lt _ (by decide)), hCe _ (Nat.mod_lt _ (by decide)),
      hDo _ (Nat.mod_lt _ (by decide)), hDe _ (Nat.mod_lt _ (by decide)),
      hEncO, hEncE]
    exact hRpO dst hd
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · unfold biCompRound
    dsimp only
    rw [hbEval (5 * (i.val / 5)) (by omega), hbEval (5 * (i.val / 5) + 1) (by omega),
      hbEval (5 * (i.val / 5) + 2) (by omega), hbEval (5 * (i.val / 5) + 3) (by omega),
      hbEval (5 * (i.val / 5) + 4) (by omega), biCompChiRow_spec (i.val / 5) (by omega)]
    have hidx : 5 * (i.val / 5) + i.val % 5 = i.val := by omega
    have hi0 : (i.val / 5 = 0 ∧ i.val % 5 = 0) ↔ i.val = 0 := by omega
    rw [hidx, encodeCompState]
    dsimp only
    rw [hRoundAt i.val i.isLt]
    have hcomp : ∀ w : UInt64, toBiEven (compLane i.val w) =
        xorMask32 (compBit i.val) (toBiEven w) := by
      intro w; unfold compLane xorMask32; cases compBit i.val <;> simp [toBiEven_not]
    rw [hcomp]
    congr 1
    simp only [hi0, toBiEven_xor, toBiEven_and, toBiEven_not]
    have hx5 : i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 2 ∨ i.val % 5 = 3 ∨ i.val % 5 = 4 := by
      omega
    rcases hx5 with hx | hx | hx | hx | hx <;>
      (simp only [hx, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod];
       by_cases h0 : i.val = 0 <;> simp [h0, toBiEven_zero])
  · unfold biCompRound
    dsimp only
    rw [hbOval (5 * (i.val / 5)) (by omega), hbOval (5 * (i.val / 5) + 1) (by omega),
      hbOval (5 * (i.val / 5) + 2) (by omega), hbOval (5 * (i.val / 5) + 3) (by omega),
      hbOval (5 * (i.val / 5) + 4) (by omega), biCompChiRow_spec (i.val / 5) (by omega)]
    have hidx : 5 * (i.val / 5) + i.val % 5 = i.val := by omega
    have hi0 : (i.val / 5 = 0 ∧ i.val % 5 = 0) ↔ i.val = 0 := by omega
    rw [hidx, encodeCompState]
    dsimp only
    rw [hRoundAt i.val i.isLt]
    have hcomp : ∀ w : UInt64, toBiOdd (compLane i.val w) =
        xorMask32 (compBit i.val) (toBiOdd w) := by
      intro w; unfold compLane xorMask32; cases compBit i.val <;> simp [toBiOdd_not]
    rw [hcomp]
    congr 1
    simp only [hi0, toBiOdd_xor, toBiOdd_and, toBiOdd_not]
    have hx5 : i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 2 ∨ i.val % 5 = 3 ∨ i.val % 5 = 4 := by
      omega
    rcases hx5 with hx | hx | hx | hx | hx <;>
      (simp only [hx, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod];
       by_cases h0 : i.val = 0 <;> simp [h0, toBiOdd_zero])

/-- Full 24-round complemented bit-interleaved `Keccak-f[1600]` using `sharedRodataWords`. -/
def biCompF1600 (s : BiState) : BiState :=
  (List.range 24).foldl
    (fun acc r => biCompRound (sharedRodataWords.getD (2 * r) 0#32)
      (sharedRodataWords.getD (2 * r + 1) 0#32) acc) s

/-- **Full 24-Round Equivalence (`biCompF1600_eq_keccakF1600`):**
`biCompF1600` using `.Lrc_table` (`sharedRodataWords[0..47]`) matches
`BoringSsl.Ref.MlKem768.keccakF1600` on all 25 lanes! -/
theorem biCompF1600_eq_keccakF1600 (st : KeccakState) :
    biCompF1600 (encodeCompState st) = encodeCompState (keccakF1600 st) := by
  unfold biCompF1600 keccakF1600
  have hgo : ∀ (rs : List Nat) (s : KeccakState), (∀ r ∈ rs, r < 24) →
      rs.foldl (fun acc r => biCompRound (sharedRodataWords.getD (2 * r) 0#32)
        (sharedRodataWords.getD (2 * r + 1) 0#32) acc) (encodeCompState s) =
      encodeCompState (rs.foldl (fun acc r => keccakRound r acc) s) := by
    intro rs
    induction rs with
    | nil => intro _ _; rfl
    | cons r rest ih =>
      intro s hrs
      have hr : r < 24 := hrs r (List.mem_cons_self ..)
      have hrc := rcTable_matches_keccakRC r hr
      simp only [List.foldl_cons, hrc.1, hrc.2, biCompRound_eq_keccakRound]
      exact ih _ fun x hx => hrs x (List.mem_cons_of_mem _ hx)
  exact hgo (List.range 24) st fun r hr => List.mem_range.mp hr

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
