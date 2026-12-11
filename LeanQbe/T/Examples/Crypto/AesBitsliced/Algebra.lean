/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesBitsliced.Program
import LeanQbe.T.FlatLemmas

/-!
# Bitsliced AES & GHASH Word-Level Algebraic Equivalence Proofs (`AesBitsliced.Algebra`, `<= std3`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Crypto.AesBitsliced

open LeanQbe.T

/-! ## 1. Single-Word (`BitVec 64`) $\mathbb{F}_2$-Basis Checkers & Bitwise Helpers -/

/-- Select one of 4 `AesBlock`s by `Nat` index (`0..3`). -/
@[expose] def blockAtNat (b0 b1 b2 b3 : AesBlock) : Nat → AesBlock
  | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3

/-- Proof-free `Nat` bit-plane accessor on `BsWords`. -/
@[expose] def bsPlaneAt (q : BsWords) : Nat → BitVec 64
  | 0 => q.q0 | 1 => q.q1 | 2 => q.q2 | 3 => q.q3
  | 4 => q.q4 | 5 => q.q5 | 6 => q.q6 | _ => q.q7

/-- Pack 8 `u64` LE words (stored as `BsWords`) via `pack4Words`. -/
@[expose] def pack4Bs (w : BsWords) : BsWords :=
  pack4Words w.q0 w.q1 w.q2 w.q3 w.q4 w.q5 w.q6 w.q7

/-- Unpack bitsliced `BsWords` into 8 `u64` LE words (stored as `BsWords`). -/
@[expose] def unpack4Bs (q : BsWords) : BsWords :=
  let w := ortho8Words q
  let (lo0, hi0) := interleaveOutWords w.q0 w.q4
  let (lo1, hi1) := interleaveOutWords w.q1 w.q5
  let (lo2, hi2) := interleaveOutWords w.q2 w.q6
  let (lo3, hi3) := interleaveOutWords w.q3 w.q7
  ⟨lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3⟩

/-- Serialize 4 `AesBlock`s into 8 `u64` LE words (`BsWords`). -/
@[expose] def blocks4ToBs (b0 b1 b2 b3 : AesBlock) : BsWords :=
  let (l0, h0) := b0.toWords64LE
  let (l1, h1) := b1.toWords64LE
  let (l2, h2) := b2.toWords64LE
  let (l3, h3) := b3.toWords64LE
  ⟨l0, h0, l1, h1, l2, h2, l3, h3⟩

/-- Canonical bitsliced encoding of 4 parallel 16-byte AES blocks into 8 64-bit bit-planes. -/
@[expose] def encode4Blocks (b0 b1 b2 b3 : AesBlock) : BsWords :=
  pack4Bs (blocks4ToBs b0 b1 b2 b3)

/-- Single-bit basis vector in `BitVec 64`. -/
@[expose] def bvBasis64 (i : Nat) : BitVec 64 := 1#64 <<< i

/-- Prefix XOR reconstruction of `x : BitVec 64` over bits `0 .. n - 1`. -/
@[expose] def xorPrefix64 (x : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 => xorPrefix64 x n ^^^ (if x.getLsbD n then bvBasis64 n else 0#64)

@[expose] def checkNatRange (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => p i && checkNatRange p i

private theorem checkNatRange_sound {p : Nat → Bool} :
    ∀ {n : Nat}, checkNatRange p n = true → ∀ i < n, p i = true
  | 0, _, _, hi => absurd hi (by omega)
  | n + 1, h, i, hi => by
    simp only [checkNatRange, Bool.and_eq_true] at h
    by_cases heq : i = n
    · subst heq; exact h.1
    · exact checkNatRange_sound h.2 i (by omega)

private theorem bv8_all_eq {f g : BitVec 8 → BitVec 8}
    (hc : checkNatRange (fun n => f (BitVec.ofNat 8 n) == g (BitVec.ofNat 8 n)) 256 = true)
    (x : BitVec 8) : f x = g x := by
  have hx := eq_of_beq (checkNatRange_sound hc x.toNat x.isLt)
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hx

private theorem bv64_const_getLsbD (c : BitVec 64) (p : Nat → Bool)
    (hc : checkNatRange (fun i => c.getLsbD i == p i) 64 = true) (j : Nat) (hj : j < 64) :
    c.getLsbD j = p j :=
  eq_of_beq (checkNatRange_sound hc j hj)

theorem mask32_getLsbD (j : Nat) :
    (0x00000000ffffffff#64 : BitVec 64).getLsbD j = decide (j < 32) := by
  by_cases hj : j < 64
  · exact bv64_const_getLsbD 0x00000000ffffffff#64 (fun i => decide (i < 32)) (by t_kernel_rfl) j hj
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]

theorem mask32_ofNat_getLsbD (j : Nat) :
    (0x00000000ffffffff : BitVec 64).getLsbD j = decide (j < 32) :=
  mask32_getLsbD j

private theorem mask16_getLsbD (j : Nat) :
    (0x0000ffff0000ffff#64 : BitVec 64).getLsbD j = decide (j < 64 ∧ (j / 16) % 2 = 0) := by
  by_cases hj : j < 64
  · exact bv64_const_getLsbD 0x0000ffff0000ffff#64 (fun i => decide (i < 64 ∧ (i / 16) % 2 = 0))
      (by t_kernel_rfl) j hj
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]

private theorem mask8_getLsbD (j : Nat) :
    (0x00ff00ff00ff00ff#64 : BitVec 64).getLsbD j = decide (j < 64 ∧ (j / 8) % 2 = 0) := by
  by_cases hj : j < 64
  · exact bv64_const_getLsbD 0x00ff00ff00ff00ff#64 (fun i => decide (i < 64 ∧ (i / 8) % 2 = 0))
      (by t_kernel_rfl) j hj
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]

theorem byteOfU64LE_getLsbD (w : BitVec 64) (s i : Nat) (hi : i < 8) :
    (byteOfU64LE w s).getLsbD i = w.getLsbD (8 * s + i) := by
  simp only [byteOfU64LE, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    decide_eq_true hi, Bool.true_and]

theorem byteOfU32LE_getLsbD (w : BitVec 32) (s i : Nat) (hi : i < 8) :
    (byteOfU32LE w s).getLsbD i = w.getLsbD (8 * s + i) := by
  simp only [byteOfU32LE, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    decide_eq_true hi, Bool.true_and]

private theorem getLsbD_shl_u8_byte {n : Nat} (x : BitVec 8) (s j : Nat) (hj : j < n) :
    ((x.setWidth n) <<< (8 * s)).getLsbD j =
      if j / 8 = s then x.getLsbD (j % 8) else false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]
  by_cases hs : j / 8 = s
  · have hge : ¬(j < 8 * s) := by omega
    have hlt : j % 8 < n := by omega
    have hsub : j - 8 * s = j % 8 := by omega
    simp only [hs, ↓reduceIte, hge, decide_false, Bool.not_false, Bool.true_and, hsub, hlt,
      decide_true]
  · simp only [hs, ↓reduceIte]
    by_cases hlt : j < 8 * s
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.not_false,
        BitVec.getLsbD_of_ge x (j - 8 * s) (by omega), Bool.and_false]

private theorem getLsbD_setWidth_u8_byte {n : Nat} (x : BitVec 8) (j : Nat) (hj : j < n) :
    (x.setWidth n).getLsbD j = if j / 8 = 0 then x.getLsbD (j % 8) else false := by
  simpa using getLsbD_shl_u8_byte (n := n) x 0 j hj

private theorem ite_true_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_false_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

theorem packU32LE_getLsbD (b0 b1 b2 b3 : BitVec 8) (j : Nat) (hj : j < 32) :
    (packU32LE b0 b1 b2 b3).getLsbD j =
      match j / 8 with
      | 0 => b0.getLsbD (j % 8) | 1 => b1.getLsbD (j % 8)
      | 2 => b2.getLsbD (j % 8) | _ => b3.getLsbD (j % 8) := by
  dsimp only [packU32LE]
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    getLsbD_setWidth_u8_byte b0 j hj,
    getLsbD_shl_u8_byte b1 1 j hj, getLsbD_shl_u8_byte b2 2 j hj, getLsbD_shl_u8_byte b3 3 j hj]
  have hd : j / 8 < 4 := by omega
  generalize j / 8 = d at hd ⊢
  rcases d with _ | _ | _ | _ | _ <;> try omega
  all_goals simp

theorem packU64LE_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (j : Nat) (hj : j < 64) :
    (packU64LE b0 b1 b2 b3 b4 b5 b6 b7).getLsbD j =
      match j / 8 with
      | 0 => b0.getLsbD (j % 8) | 1 => b1.getLsbD (j % 8)
      | 2 => b2.getLsbD (j % 8) | 3 => b3.getLsbD (j % 8)
      | 4 => b4.getLsbD (j % 8) | 5 => b5.getLsbD (j % 8)
      | 6 => b6.getLsbD (j % 8) | _ => b7.getLsbD (j % 8) := by
  dsimp only [packU64LE]
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    getLsbD_setWidth_u8_byte b0 j hj,
    getLsbD_shl_u8_byte b1 1 j hj, getLsbD_shl_u8_byte b2 2 j hj, getLsbD_shl_u8_byte b3 3 j hj,
    getLsbD_shl_u8_byte b4 4 j hj, getLsbD_shl_u8_byte b5 5 j hj, getLsbD_shl_u8_byte b6 6 j hj,
    getLsbD_shl_u8_byte b7 7 j hj]
  have hd : j / 8 < 8 := by omega
  generalize j / 8 = d at hd ⊢
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals simp

theorem pack2U32Word_getLsbD (w0 w1 : BitVec 64) (j : Nat) (hj : j < 64) :
    (pack2U32Word w0 w1).getLsbD j =
      if j < 32 then w0.getLsbD j else w1.getLsbD (j - 32) := by
  dsimp only [pack2U32Word]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    mask32_getLsbD, decide_eq_true hj, Bool.true_and]
  by_cases h : j < 32
  · simp [h]
  · simp [h, show j - 32 < 32 by omega]

private theorem spread32Word_getLsbD (x : BitVec 64) (j : Nat) (hj : j < 64) :
    (spread32Word x).getLsbD j =
      if (j / 8) % 2 = 0 then x.getLsbD (8 * (j / 16) + j % 8) else false := by
  dsimp only [spread32Word]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    mask8_getLsbD, mask16_getLsbD, mask32_getLsbD, decide_eq_true hj, Bool.true_and]
  by_cases h8 : (j / 8) % 2 = 0
  · simp only [h8, ↓reduceIte, hj, and_self, decide_true, Bool.and_true]
    have hcase : j < 8 ∨ (16 ≤ j ∧ j < 24) ∨ (32 ≤ j ∧ j < 40) ∨ (48 ≤ j ∧ j < 56) := by omega
    rcases hcase with h | h | h | h
    · simp only [show j < 32 by omega, show j < 16 by omega, show j < 8 by omega,
        show (j / 16) % 2 = 0 by omega, and_self, decide_true,
        Bool.not_true, Bool.false_and, Bool.or_false, Bool.and_true]
      congr 1; omega
    · simp only [show ¬(j < 16) by omega, show ¬(j < 8) by omega,
        show ¬((j / 16) % 2 = 0) by omega, show j - 8 < 64 by omega,
        show ((j - 8) / 16) % 2 = 0 by omega, show j - 8 < 32 by omega, show j - 8 < 16 by omega,
        and_self, and_false, decide_true, decide_false, Bool.not_false, Bool.not_true,
        Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or]
      congr 1; omega
    · simp only [show ¬(j < 32) by omega, show ¬(j < 16) by omega, show ¬(j < 8) by omega,
        show (j / 16) % 2 = 0 by omega, show j - 16 < 32 by omega,
        show j - 8 < 64 by omega, show ¬(((j - 8) / 16) % 2 = 0) by omega,
        and_self, and_false, decide_true, decide_false, Bool.not_false,
        Bool.true_and, Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or]
      congr 1; omega
    · simp only [show ¬(j < 8) by omega, show ¬((j / 16) % 2 = 0) by omega,
        show j - 8 < 64 by omega, show ((j - 8) / 16) % 2 = 0 by omega,
        show ¬(j - 8 < 32) by omega, show ¬(j - 8 < 16) by omega, show j - 8 - 16 < 32 by omega,
        and_self, and_false, decide_true, decide_false, Bool.not_false,
        Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_or]
      congr 1; omega
  · simp [h8]

private theorem compact32Word_getLsbD (x : BitVec 64) (j : Nat) (hj : j < 64) :
    (compact32Word x).getLsbD j =
      if j < 32 then x.getLsbD (16 * (j / 8) + j % 8) else false := by
  dsimp only [compact32Word]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    mask32_getLsbD, mask16_getLsbD, mask8_getLsbD]
  by_cases h32 : j < 32
  · simp only [h32, ↓reduceIte, decide_true, Bool.and_true]
    have hcase : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) := by omega
    rcases hcase with h | h | h | h
    · simp only [hj, show (j / 16) % 2 = 0 by omega, show (j / 8) % 2 = 0 by omega,
        show ¬(((8 + j) / 8) % 2 = 0) by omega, show ¬(((16 + j) / 16) % 2 = 0) by omega,
        and_self, and_false, decide_true, decide_false,
        Bool.and_true, Bool.and_false, Bool.or_false]
      congr 1; omega
    · simp only [hj, show (j / 16) % 2 = 0 by omega, show ¬((j / 8) % 2 = 0) by omega,
        show 8 + j < 64 by omega, show ((8 + j) / 8) % 2 = 0 by omega,
        show ¬(((16 + j) / 16) % 2 = 0) by omega,
        and_self, and_false, decide_true, decide_false,
        Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]
      congr 1; omega
    · simp only [show ¬((j / 16) % 2 = 0) by omega, show 16 + j < 64 by omega,
        show ((16 + j) / 16) % 2 = 0 by omega, show ((16 + j) / 8) % 2 = 0 by omega,
        show ¬(((8 + (16 + j)) / 8) % 2 = 0) by omega,
        and_self, and_false, decide_true, decide_false,
        Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]
      congr 1; omega
    · simp only [show ¬((j / 16) % 2 = 0) by omega, show 16 + j < 64 by omega,
        show ((16 + j) / 16) % 2 = 0 by omega, show ¬(((16 + j) / 8) % 2 = 0) by omega,
        show 8 + (16 + j) < 64 by omega, show ((8 + (16 + j)) / 8) % 2 = 0 by omega,
        and_self, and_false, decide_true, decide_false,
        Bool.and_true, Bool.and_false, Bool.false_or]
      congr 1; omega
  · simp [h32]

/-! ## 2. Pure Algebraic `ortho8Words` Bit-Transpose, Involution, & `pack4Bs`/`unpack4Bs` -/

private theorem orthoPair_getLsbD_fst (d : Nat) (m a b : BitVec 64) (i : Nat) (hi : i < 64) :
    (orthoPair d m a b).1.getLsbD i =
      if d ≤ i ∧ m.getLsbD (i - d) = true then b.getLsbD (i - d) else a.getLsbD i := by
  dsimp only [orthoPair]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, decide_eq_true hi, Bool.true_and]
  by_cases hd : d ≤ i
  · have hadd : d + (i - d) = i := by omega
    simp only [hd, show ¬(i < d) by omega, decide_false, Bool.not_false, Bool.true_and,
      true_and, hadd]
    cases m.getLsbD (i - d) <;> cases a.getLsbD i <;> cases b.getLsbD (i - d) <;> rfl
  · simp [hd, show i < d by omega]

private theorem orthoPair_getLsbD_snd (d : Nat) (m a b : BitVec 64) (i : Nat) :
    (orthoPair d m a b).2.getLsbD i =
      if m.getLsbD i = true then a.getLsbD (d + i) else b.getLsbD i := by
  dsimp only [orthoPair]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  cases m.getLsbD i <;> cases a.getLsbD (d + i) <;> cases b.getLsbD i <;> rfl

private theorem mask55_getLsbD (b pos : Nat) (hb : b < 8) (hp : pos < 8) :
    (0x5555555555555555#64 : BitVec 64).getLsbD (8 * b + pos) = decide (pos % 2 = 0) := by
  have hc : checkNatRange (fun i =>
      (0x5555555555555555#64 : BitVec 64).getLsbD i == decide ((i % 8) % 2 = 0)) 64 = true := by
    t_kernel_rfl
  simpa [show (8 * b + pos) % 8 = pos by omega] using
    eq_of_beq (checkNatRange_sound hc (8 * b + pos) (by omega))

private theorem mask33_getLsbD (b pos : Nat) (hb : b < 8) (hp : pos < 8) :
    (0x3333333333333333#64 : BitVec 64).getLsbD (8 * b + pos) = decide ((pos / 2) % 2 = 0) := by
  have hc : checkNatRange (fun i =>
      (0x3333333333333333#64 : BitVec 64).getLsbD i ==
        decide (((i % 8) / 2) % 2 = 0)) 64 = true := by t_kernel_rfl
  simpa [show (8 * b + pos) % 8 = pos by omega] using
    eq_of_beq (checkNatRange_sound hc (8 * b + pos) (by omega))

private theorem mask0f_getLsbD (b pos : Nat) (hb : b < 8) (hp : pos < 8) :
    (0x0f0f0f0f0f0f0f0f#64 : BitVec 64).getLsbD (8 * b + pos) = decide (pos < 4) := by
  have hc : checkNatRange (fun i =>
      (0x0f0f0f0f0f0f0f0f#64 : BitVec 64).getLsbD i == decide ((i % 8) < 4)) 64 = true := by
    t_kernel_rfl
  simpa [show (8 * b + pos) % 8 = pos by omega] using
    eq_of_beq (checkNatRange_sound hc (8 * b + pos) (by omega))

private theorem orthoPair1_getLsbD (x y : BitVec 64) (b p : Nat) (hb : b < 8) (hp : p < 8) :
    (orthoPair 1 0x5555555555555555#64 x y).1.getLsbD (8 * b + p) =
      (if p % 2 = 1 then y.getLsbD (8 * b + (p - 1)) else x.getLsbD (8 * b + p)) ∧
    (orthoPair 1 0x5555555555555555#64 x y).2.getLsbD (8 * b + p) =
      (if p % 2 = 0 then x.getLsbD (8 * b + (p + 1)) else y.getLsbD (8 * b + p)) := by
  constructor
  · rw [orthoPair_getLsbD_fst 1 _ x y (8 * b + p) (by omega)]
    by_cases hp1 : 1 ≤ p
    · rw [show 8 * b + p - 1 = 8 * b + (p - 1) by omega, mask55_getLsbD b (p - 1) hb (by omega)]
      by_cases hodd : p % 2 = 1 <;> simp [hodd, show (p - 1) % 2 = 0 ↔ p % 2 = 1 by omega,
        show 1 ≤ 8 * b + p by omega]
    · rcases Nat.eq_zero_or_pos b with rfl | hb0
      · simp [show p = 0 by omega]
      · rw [show p = 0 by omega, show 8 * b + 0 - 1 = 8 * (b - 1) + 7 by omega,
          mask55_getLsbD (b - 1) 7 (by omega) (by omega)]; simp
  · rw [orthoPair_getLsbD_snd, mask55_getLsbD b p hb hp,
      show 1 + (8 * b + p) = 8 * b + (p + 1) by omega]; simp

private theorem orthoPair2_getLsbD (x y : BitVec 64) (b p : Nat) (hb : b < 8) (hp : p < 8) :
    (orthoPair 2 0x3333333333333333#64 x y).1.getLsbD (8 * b + p) =
      (if (p / 2) % 2 = 1 then y.getLsbD (8 * b + (p - 2)) else x.getLsbD (8 * b + p)) ∧
    (orthoPair 2 0x3333333333333333#64 x y).2.getLsbD (8 * b + p) =
      (if (p / 2) % 2 = 0 then x.getLsbD (8 * b + (p + 2)) else y.getLsbD (8 * b + p)) := by
  constructor
  · rw [orthoPair_getLsbD_fst 2 _ x y (8 * b + p) (by omega)]
    by_cases hp2 : 2 ≤ p
    · rw [show 8 * b + p - 2 = 8 * b + (p - 2) by omega, mask33_getLsbD b (p - 2) hb (by omega)]
      by_cases hodd : (p / 2) % 2 = 1 <;>
        simp [hodd, show ((p - 2) / 2) % 2 = 0 ↔ (p / 2) % 2 = 1 by omega,
          show 2 ≤ 8 * b + p by omega]
    · have hnot : ¬((p / 2) % 2 = 1) := by omega
      rcases Nat.eq_zero_or_pos b with rfl | hb0
      · simp [hnot, hp2]
      · rw [show 8 * b + p - 2 = 8 * (b - 1) + (6 + p) by omega,
          mask33_getLsbD (b - 1) (6 + p) (by omega) (by omega)]
        simp [hnot, show ¬(((6 + p) / 2) % 2 = 0) by omega]
  · rw [orthoPair_getLsbD_snd, mask33_getLsbD b p hb hp,
      show 2 + (8 * b + p) = 8 * b + (p + 2) by omega]; simp

private theorem orthoPair4_getLsbD (x y : BitVec 64) (b p : Nat) (hb : b < 8) (hp : p < 8) :
    (orthoPair 4 0x0f0f0f0f0f0f0f0f#64 x y).1.getLsbD (8 * b + p) =
      (if 4 ≤ p then y.getLsbD (8 * b + (p - 4)) else x.getLsbD (8 * b + p)) ∧
    (orthoPair 4 0x0f0f0f0f0f0f0f0f#64 x y).2.getLsbD (8 * b + p) =
      (if p < 4 then x.getLsbD (8 * b + (p + 4)) else y.getLsbD (8 * b + p)) := by
  constructor
  · rw [orthoPair_getLsbD_fst 4 _ x y (8 * b + p) (by omega)]
    by_cases hp4 : 4 ≤ p
    · rw [show 8 * b + p - 4 = 8 * b + (p - 4) by omega, mask0f_getLsbD b (p - 4) hb (by omega)]
      simp [hp4, show p - 4 < 4 by omega, show 4 ≤ 8 * b + p by omega]
    · rcases Nat.eq_zero_or_pos b with rfl | hb0
      · simp [hp4]
      · rw [show 8 * b + p - 4 = 8 * (b - 1) + (4 + p) by omega,
          mask0f_getLsbD (b - 1) (4 + p) (by omega) (by omega)]
        simp [hp4, show ¬(4 + p < 4) by omega]
  · rw [orthoPair_getLsbD_snd, mask0f_getLsbD b p hb hp,
      show 4 + (8 * b + p) = 8 * b + (p + 4) by omega]; simp

/-- Exact $8 \times 8$ bit-matrix transpose law for `ortho8Words` within every byte lane `b < 8`. -/
theorem ortho8Words_getLsbD (w : BsWords) (b u k : Nat) (hb : b < 8) (hu : u < 8) (hk : k < 8) :
    (bsPlaneAt (ortho8Words w) k).getLsbD (8 * b + u) =
      (bsPlaneAt w u).getLsbD (8 * b + k) := by
  dsimp only [ortho8Words]
  have s4 := fun x y p (hp : p < 8) => orthoPair4_getLsbD x y b p hb hp
  have s2 := fun x y p (hp : p < 8) => orthoPair2_getLsbD x y b p hb hp
  have s1 := fun x y p (hp : p < 8) => orthoPair1_getLsbD x y b p hb hp
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals
    rcases u with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals
      simp only [bsPlaneAt]
      first | rw [(s4 _ _ _ (by omega)).1] | rw [(s4 _ _ _ (by omega)).2]
      simp (config := { decide := true }) only [↓reduceIte]
      first | rw [(s2 _ _ _ (by omega)).1] | rw [(s2 _ _ _ (by omega)).2]
      simp (config := { decide := true }) only [↓reduceIte]
      first | rw [(s1 _ _ _ (by omega)).1] | rw [(s1 _ _ _ (by omega)).2]
      simp (config := { decide := true }) only [↓reduceIte]

/-- `ortho8Words` is an exact involution (`ortho8Words (ortho8Words q) = q`) for all `BsWords`. -/
theorem ortho8Words_invol (q : BsWords) : ortho8Words (ortho8Words q) = q := by
  have hpl : ∀ k < 8, bsPlaneAt (ortho8Words (ortho8Words q)) k = bsPlaneAt q k := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hjEq : j = 8 * (j / 8) + (j % 8) := by omega
    rw [hjEq, ortho8Words_getLsbD _ (j / 8) (j % 8) k (by omega) (by omega) hk,
        ortho8Words_getLsbD _ (j / 8) k (j % 8) (by omega) hk (by omega)]
  rcases hqq : ortho8Words (ortho8Words q) with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  rcases q with ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
  have e0 := hpl 0 (by omega); have e1 := hpl 1 (by omega)
  have e2 := hpl 2 (by omega); have e3 := hpl 3 (by omega)
  have e4 := hpl 4 (by omega); have e5 := hpl 5 (by omega)
  have e6 := hpl 6 (by omega); have e7 := hpl 7 (by omega)
  rw [hqq] at e0 e1 e2 e3 e4 e5 e6 e7
  dsimp only [bsPlaneAt] at e0 e1 e2 e3 e4 e5 e6 e7
  subst e0 e1 e2 e3 e4 e5 e6 e7; rfl

theorem interleaveOut_interleaveIn (lo hi : BitVec 64) :
    interleaveOutWords (interleaveInWords lo hi).1 (interleaveInWords lo hi).2 = (lo, hi) := by
  dsimp only [interleaveOutWords, interleaveInWords]
  have hL : ∀ a b : BitVec 64, compact32Word (spread32Word a ||| spread32Word b <<< 8) =
      a &&& 0x00000000ffffffff#64 := fun a b => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [compact32Word_getLsbD _ j hj, BitVec.getLsbD_and, mask32_getLsbD]
    by_cases h32 : j < 32
    · have h16 : 16 * (j / 8) + j % 8 < 64 := by omega
      simp only [h32, ↓reduceIte, decide_true, Bool.and_true, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, spread32Word_getLsbD _ _ h16, decide_eq_true h16, Bool.true_and]
      have hev : (16 * (j / 8) + j % 8) / 8 % 2 = 0 := by omega
      have hidx : 8 * ((16 * (j / 8) + j % 8) / 16) + (16 * (j / 8) + j % 8) % 8 = j := by omega
      by_cases hlt8 : 16 * (j / 8) + j % 8 < 8
      · simp only [hev, hidx, hlt8, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and,
          Bool.or_false]
      · have hsub : 16 * (j / 8) + j % 8 - 8 < 64 := by omega
        rw [spread32Word_getLsbD _ _ hsub]
        have hne : ¬((16 * (j / 8) + j % 8 - 8) / 8 % 2 = 0) := by omega
        simp only [hev, hidx, hlt8, hne, ↓reduceIte, decide_false, Bool.not_false,
          Bool.and_false, Bool.or_false]
    · simp [h32]
  have hR : ∀ a b : BitVec 64, compact32Word ((spread32Word a ||| spread32Word b <<< 8) >>> 8) =
      b &&& 0x00000000ffffffff#64 := fun a b => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [compact32Word_getLsbD _ j hj, BitVec.getLsbD_and, mask32_getLsbD]
    by_cases h32 : j < 32
    · have h16 : 8 + (16 * (j / 8) + j % 8) < 64 := by omega
      simp only [h32, ↓reduceIte, decide_true, Bool.and_true, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, spread32Word_getLsbD _ _ h16,
        decide_eq_true h16, Bool.true_and]
      have hne : ¬((8 + (16 * (j / 8) + j % 8)) / 8 % 2 = 0) := by omega
      have hge8 : ¬(8 + (16 * (j / 8) + j % 8) < 8) := by omega
      have hsub : 8 + (16 * (j / 8) + j % 8) - 8 = 16 * (j / 8) + j % 8 := by omega
      rw [hsub, spread32Word_getLsbD _ _ (by omega)]
      have hev : (16 * (j / 8) + j % 8) / 8 % 2 = 0 := by omega
      have hidx : 8 * ((16 * (j / 8) + j % 8) / 16) + (16 * (j / 8) + j % 8) % 8 = j := by omega
      simp only [hne, hge8, hev, hidx, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and,
        Bool.false_or]
    · simp [h32]
  have hjoin : ∀ w : BitVec 64,
      (w &&& 0x00000000ffffffff#64) ||| ((w >>> 32 &&& 0x00000000ffffffff#64) <<< 32) = w :=
    fun w => by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, mask32_getLsbD, decide_eq_true hj, Bool.true_and]
      by_cases h32 : j < 32
      · simp [h32]
      · simp [h32, show j - 32 < 32 by omega, show 32 + (j - 32) = j by omega]
  rw [hL, hL, hR, hR, hjoin lo, hjoin hi]

/-- `unpack4Bs` is the exact left-inverse of `pack4Bs`. -/
theorem unpack4Bs_pack4Bs (w : BsWords) : unpack4Bs (pack4Bs w) = w := by
  rcases w with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
  dsimp only [pack4Bs, pack4Words, unpack4Bs]
  rw [ortho8Words_invol]
  dsimp only
  simp only [interleaveOut_interleaveIn]

theorem unpack4Bs_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
    unpack4Bs (encode4Blocks b0 b1 b2 b3) = blocks4ToBs b0 b1 b2 b3 :=
  unpack4Bs_pack4Bs (blocks4ToBs b0 b1 b2 b3)

/-! ### Exact Bit-Index Formula for `encode4Blocks` (`16*r + 4*c + B`) -/

private theorem byteOfU64LE_packU64LE (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 0 = x0 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 1 = x1 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 2 = x2 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 3 = x3 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 4 = x4 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 5 = x5 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 6 = x6 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 7 = x7 := by
  have h : ∀ s < 8, byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) s =
      match s with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
      | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7 := by
    intro s hs
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [byteOfU64LE_getLsbD _ s i hi, packU64LE_getLsbD _ _ _ _ _ _ _ _ _ (by omega),
      show (8 * s + i) / 8 = s by omega, show (8 * s + i) % 8 = i by omega]
    rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
  exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)⟩

theorem AesBlock.ofWords64LE_toWords64LE (s : AesBlock) :
    AesBlock.ofWords64LE (s.toWords64LE).1 (s.toWords64LE).2 = s := by
  rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := byteOfU64LE_packU64LE b0 b1 b2 b3 b4 b5 b6 b7
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := byteOfU64LE_packU64LE b8 b9 b10 b11 b12 b13 b14 b15
  dsimp only [AesBlock.toWords64LE, AesBlock.ofWords64LE]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, g0, g1, g2, g3, g4, g5, g6, g7]

private theorem interleaveIn_getLsbD (s : AesBlock) (r c k : Nat)
    (hr : r < 4) (hc : c < 4) (hk : k < 8) :
    let (lo, hi) := s.toWords64LE
    let (ev, od) := interleaveInWords lo hi
    (if c % 2 = 0 then ev else od).getLsbD (8 * (2 * r + c / 2) + k) =
      (s.atRCNat r c).getLsbD k := by
  dsimp only [interleaveInWords]
  have h1 : ∀ a b : BitVec 64,
      (spread32Word a ||| spread32Word b <<< 8).getLsbD (8 * (2 * r + c / 2) + k) =
        if c / 2 = 0 then a.getLsbD (8 * r + k) else b.getLsbD (8 * r + k) := by
    intro a b
    have hj : 8 * (2 * r + c / 2) + k < 64 := by omega
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, spread32Word_getLsbD _ _ hj,
      decide_eq_true hj, Bool.true_and]
    rcases hc2 : c / 2 with _ | _ | _ <;> try omega
    · have hev : (8 * (2 * r + 0) + k) / 8 % 2 = 0 := by omega
      have hidx : 8 * ((8 * (2 * r + 0) + k) / 16) + (8 * (2 * r + 0) + k) % 8 = 8 * r + k := by
        omega
      by_cases hlt8 : 8 * (2 * r + 0) + k < 8
      · simp only [hev, hidx, hlt8, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and,
          Bool.or_false]
      · rw [spread32Word_getLsbD _ _ (by omega)]
        have hne : ¬((8 * (2 * r + 0) + k - 8) / 8 % 2 = 0) := by omega
        simp only [hev, hidx, hlt8, hne, ↓reduceIte, decide_false, Bool.not_false,
          Bool.and_false, Bool.or_false]
    · have hne : ¬((8 * (2 * r + 1) + k) / 8 % 2 = 0) := by omega
      have hge8 : ¬(8 * (2 * r + 1) + k < 8) := by omega
      rw [spread32Word_getLsbD _ _ (by omega)]
      have hev : ((8 * (2 * r + 1) + k - 8) / 8) % 2 = 0 := by omega
      have hidx : 8 * ((8 * (2 * r + 1) + k - 8) / 16) + (8 * (2 * r + 1) + k - 8) % 8 =
          8 * r + k := by omega
      simp only [hne, hge8, hev, hidx, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and,
        Bool.false_or]
      rfl
  have hbyte : ∀ j < 16,
      (if j < 8 then s.toWords64LE.1.getLsbD (8 * j + k)
       else s.toWords64LE.2.getLsbD (8 * (j - 8) + k)) = (s.getByteNat j).getLsbD k := by
    intro j hj
    dsimp only [AesBlock.toWords64LE]
    by_cases h8 : j < 8
    · rw [ite_true_eq h8, packU64LE_getLsbD _ _ _ _ _ _ _ _ _ (by omega),
        show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
    · rw [ite_false_eq h8, packU64LE_getLsbD _ _ _ _ _ _ _ _ _ (by omega),
        show (8 * (j - 8) + k) / 8 = j - 8 by omega, show (8 * (j - 8) + k) % 8 = k by omega]
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | rfl | omega
  have hlo : s.toWords64LE.1.getLsbD (8 * r + k) = (s.getByteNat r).getLsbD k := by
    simpa [show r < 8 by omega] using hbyte r (by omega)
  have hlo4 : (s.toWords64LE.1 >>> 32).getLsbD (8 * r + k) = (s.getByteNat (r + 4)).getLsbD k := by
    rw [BitVec.getLsbD_ushiftRight, show 32 + (8 * r + k) = 8 * (r + 4) + k by omega]
    simpa [show r + 4 < 8 by omega] using hbyte (r + 4) (by omega)
  have hhi : s.toWords64LE.2.getLsbD (8 * r + k) = (s.getByteNat (r + 8)).getLsbD k := by
    simpa [show ¬(r + 8 < 8) by omega, show r + 8 - 8 = r by omega] using hbyte (r + 8) (by omega)
  have hhi4 : (s.toWords64LE.2 >>> 32).getLsbD (8 * r + k) =
      (s.getByteNat (r + 12)).getLsbD k := by
    rw [BitVec.getLsbD_ushiftRight, show 32 + (8 * r + k) = 8 * (r + 4) + k by omega]
    simpa [show ¬(r + 12 < 8) by omega, show r + 12 - 8 = r + 4 by omega] using
      hbyte (r + 12) (by omega)
  dsimp only [AesBlock.atRCNat]
  by_cases hmod : c % 2 = 0
  · rw [ite_true_eq hmod, h1]
    by_cases hdiv : c / 2 = 0
    · rw [ite_true_eq hdiv, hlo, show r + 4 * c = r by omega]
    · rw [ite_false_eq hdiv, hhi, show r + 4 * c = r + 8 by omega]
  · rw [ite_false_eq hmod, h1]
    by_cases hdiv : c / 2 = 0
    · rw [ite_true_eq hdiv, hlo4, show r + 4 * c = r + 4 by omega]
    · rw [ite_false_eq hdiv, hhi4, show r + 4 * c = r + 12 by omega]

/-- **Master Bitslice Coordinate Theorem (`<= std3`)**:
bit `16 * r + 4 * c + B` of plane `k` of `encode4Blocks b0 b1 b2 b3` equals bit `k` of cell
$S_B[r, c]$! -/
theorem encode4Blocks_getLsbD (b0 b1 b2 b3 : AesBlock) (B r c k : Nat)
    (hB : B < 4) (hr : r < 4) (hc : c < 4) (hk : k < 8) :
    (bsPlaneAt (encode4Blocks b0 b1 b2 b3) k).getLsbD (16 * r + 4 * c + B) =
      ((blockAtNat b0 b1 b2 b3 B).atRCNat r c).getLsbD k := by
  dsimp only [encode4Blocks, pack4Bs, pack4Words, blocks4ToBs]
  let bSlot := 2 * r + c / 2
  let uSlot := 4 * (c % 2) + B
  have hidx : 16 * r + 4 * c + B = 8 * bSlot + uSlot := by omega
  rw [hidx, ortho8Words_getLsbD _ bSlot uSlot k (by omega) (by omega) hk]
  dsimp only [uSlot, bSlot]
  have hB' := interleaveIn_getLsbD (blockAtNat b0 b1 b2 b3 B) r c k hr hc hk
  rcases B with _ | _ | _ | _ | _ <;> try omega
  all_goals
    dsimp only [blockAtNat] at hB' ⊢
    rcases hc2 : c % 2 with _ | _ | _ <;> try omega
    · rw [hc2] at hB'; simpa [bsPlaneAt] using hB'
    · rw [hc2] at hB'; simpa [bsPlaneAt] using hB'

private theorem bsWords_ext_coords {p q : BsWords}
    (h : ∀ B r c k, B < 4 → r < 4 → c < 4 → k < 8 →
      (bsPlaneAt p k).getLsbD (16 * r + 4 * c + B) =
        (bsPlaneAt q k).getLsbD (16 * r + 4 * c + B)) :
    p = q := by
  have hpl : ∀ k < 8, bsPlaneAt p k = bsPlaneAt q k := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hjEq : j = 16 * (j / 16) + 4 * ((j / 4) % 4) + (j % 4) := by omega
    rw [hjEq]
    exact h (j % 4) (j / 16) ((j / 4) % 4) k (by omega) (by omega) (by omega) hk
  rcases p with ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩
  rcases q with ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
  have e0 := hpl 0 (by omega); have e1 := hpl 1 (by omega)
  have e2 := hpl 2 (by omega); have e3 := hpl 3 (by omega)
  have e4 := hpl 4 (by omega); have e5 := hpl 5 (by omega)
  have e6 := hpl 6 (by omega); have e7 := hpl 7 (by omega)
  dsimp only [bsPlaneAt] at e0 e1 e2 e3 e4 e5 e6 e7
  subst e0 e1 e2 e3 e4 e5 e6 e7; rfl

/-! ## 3. Round Equivalence Theorems (`AddRoundKey`, `SubBytes`, `ShiftRows`, `MixColumns`) -/

private theorem addRoundKey_getByteNat (a b : AesBlock) (j : Nat) (hj : j < 16) :
    (addRoundKey a b).getByteNat j = a.getByteNat j ^^^ b.getByteNat j := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | rfl | omega

theorem encode4Blocks_xor (a0 a1 a2 a3 b0 b1 b2 b3 : AesBlock) :
    encode4Blocks (addRoundKey a0 b0) (addRoundKey a1 b1)
      (addRoundKey a2 b2) (addRoundKey a3 b3) =
      (encode4Blocks a0 a1 a2 a3).xor (encode4Blocks b0 b1 b2 b3) := by
  apply bsWords_ext_coords
  intro B r c k hB hr hc hk
  have hplXor : ∀ (x y : BsWords),
      bsPlaneAt (x.xor y) k = bsPlaneAt x k ^^^ bsPlaneAt y k := by
    intro x y; rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
  have hblk : blockAtNat (addRoundKey a0 b0) (addRoundKey a1 b1)
      (addRoundKey a2 b2) (addRoundKey a3 b3) B =
      addRoundKey (blockAtNat a0 a1 a2 a3 B) (blockAtNat b0 b1 b2 b3 B) := by
    rcases B with _ | _ | _ | _ | _ <;> first | rfl | omega
  rw [hplXor, BitVec.getLsbD_xor,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk,
      hblk, AesBlock.atRCNat, addRoundKey_getByteNat _ _ (r + 4 * c) (by omega),
      BitVec.getLsbD_xor]
  rfl

/-- Construct an 8-bit byte from 8 `Bool`s `(b0..b7)`. -/
@[expose] def packBits8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 8 :=
  (if b0 then 0x01#8 else 0#8) |||
  (if b1 then 0x02#8 else 0#8) |||
  (if b2 then 0x04#8 else 0#8) |||
  (if b3 then 0x08#8 else 0#8) |||
  (if b4 then 0x10#8 else 0#8) |||
  (if b5 then 0x20#8 else 0#8) |||
  (if b6 then 0x40#8 else 0#8) |||
  (if b7 then 0x80#8 else 0#8)

private theorem getLsbD_ite_mask (b : Bool) (m : BitVec 8) (k : Nat) :
    (if b then m else 0#8).getLsbD k = (b && m.getLsbD k) := by
  cases b <;> simp

private theorem packBits8_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : Nat) (hk : k < 8) :
    (packBits8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD k =
      match k with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  dsimp only [packBits8]
  simp only [BitVec.getLsbD_or, getLsbD_ite_mask]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals simp (config := { decide := true })

@[expose] def bpSboxByte (x : BitVec 8) : BitVec 8 :=
  let m (k : Nat) : BitVec 64 := if x.getLsbD k then 0xffffffffffffffff#64 else 0#64
  let s := bpSboxWords ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7⟩
  packBits8 (s.q0.getLsbD 0) (s.q1.getLsbD 0) (s.q2.getLsbD 0) (s.q3.getLsbD 0)
    (s.q4.getLsbD 0) (s.q5.getLsbD 0) (s.q6.getLsbD 0) (s.q7.getLsbD 0)

/-- Exhaustive kernel verification (`256/256` bytes, `<= std3`) that the 115-gate Boyar-Peralta
circuit equals the algebraic NIST FIPS-197 S-box `aesAffine (gf256Inv x)`. -/
theorem bpSboxByte_eq_sbox (x : BitVec 8) : bpSboxByte x = sbox x :=
  bv8_all_eq (by t_kernel_rfl) x

private theorem RegTree.get_map {α β : Type} (f : α → β) :
    ∀ (t : RegTree α) (i : Nat), (t.map f).get i = f (t.get i)
  | .leaf _, _ => rfl
  | .node l r, i => by
      simp only [RegTree.map, RegTree.get]
      split
      · exact RegTree.get_map f l _
      · exact RegTree.get_map f r _

private theorem RegTree.set_map {α β : Type} (f : α → β) :
    ∀ (t : RegTree α) (i : Nat) (v : α), (t.set i v).map f = (t.map f).set i (f v)
  | .leaf _, _, _ => rfl
  | .node l r, i, v => by
      simp only [RegTree.set, RegTree.map]
      split <;> simp only [RegTree.map, RegTree.set_map]

private theorem RegTree.const_map {α β : Type} (f : α → β) :
    ∀ (d : Nat) (v : α), (RegTree.const d v).map f = RegTree.const d (f v)
  | 0, _ => rfl
  | d + 1, v => by simp only [RegTree.const, RegTree.map, RegTree.const_map]

private theorem bpInitReg_map {α β : Type} (f : α → β) (q0 q1 q2 q3 q4 q5 q6 q7 : α) :
    (bpInitReg q0 q1 q2 q3 q4 q5 q6 q7).map f =
      bpInitReg (f q0) (f q1) (f q2) (f q3) (f q4) (f q5) (f q6) (f q7) := by
  simp only [bpInitReg, RegTree.set_map, RegTree.const_map]

private theorem evalBpGates_map {α β : Type} (f : α → β)
    {fx1 fa1 : α → α → α} {fn1 : α → α} {fx2 fa2 : β → β → β} {fn2 : β → β}
    (hx : ∀ x y, f (fx1 x y) = fx2 (f x) (f y))
    (ha : ∀ x y, f (fa1 x y) = fa2 (f x) (f y))
    (hn : ∀ x, f (fn1 x) = fn2 (f x)) :
    ∀ (reg : RegTree α) (gs : List BpGate),
      (evalBpGates fx1 fa1 fn1 reg gs).map f = evalBpGates fx2 fa2 fn2 (reg.map f) gs
  | _, [] => rfl
  | reg, .xor dst a b :: gs => by
      simp only [evalBpGates]
      rw [evalBpGates_map f hx ha hn, RegTree.set_map, hx, RegTree.get_map, RegTree.get_map]
  | reg, .and dst a b :: gs => by
      simp only [evalBpGates]
      rw [evalBpGates_map f hx ha hn, RegTree.set_map, ha, RegTree.get_map, RegTree.get_map]
  | reg, .not dst a :: gs => by
      simp only [evalBpGates]
      rw [evalBpGates_map f hx ha hn, RegTree.set_map, hn, RegTree.get_map]

private theorem bpSboxWordsOf_lane_eq (gs : List BpGate) (q : BsWords) (j : Nat) (hj : j < 64)
    (k : Nat) (hk : k < 8) :
    let m (i : Nat) : BitVec 64 :=
      if (bsPlaneAt q i).getLsbD j then 0xffffffffffffffff#64 else 0#64
    (bsPlaneAt (bpSboxWordsOf gs q) k).getLsbD j =
      (bsPlaneAt (bpSboxWordsOf gs ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7⟩) k).getLsbD 0 := by
  intro m
  have hm : ∀ w : BitVec 64,
      (if w.getLsbD j then (0xffffffffffffffff#64 : BitVec 64) else 0#64).getLsbD 0 =
        w.getLsbD j := fun w => by cases w.getLsbD j <;> rfl
  have hmap : ∀ (reg : RegTree (BitVec 64)) (idx : Nat) (hidx : idx < 64),
      (evalBpGates (· ^^^ ·) (· &&& ·) (~~~ ·) reg gs).map (fun x => x.getLsbD idx) =
      evalBpGates xor and not (reg.map (fun x => x.getLsbD idx)) gs := fun reg idx hidx =>
    evalBpGates_map (fun x : BitVec 64 => x.getLsbD idx)
      (fun x y => BitVec.getLsbD_xor) (fun x y => BitVec.getLsbD_and)
      (fun x => by simp only [BitVec.getLsbD_not, decide_eq_true hidx, Bool.true_and]) reg gs
  have hreg :
      (bpInitReg q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7).map (fun x => x.getLsbD j) =
      (bpInitReg (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7)).map (fun x => x.getLsbD 0) := by
    simp only [bpInitReg_map, m, bsPlaneAt, hm]
  have heq :
      (evalBpGates (· ^^^ ·) (· &&& ·) (~~~ ·)
        (bpInitReg q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7) gs).map (fun x => x.getLsbD j) =
      (evalBpGates (· ^^^ ·) (· &&& ·) (~~~ ·)
        (bpInitReg (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7)) gs).map
          (fun x => x.getLsbD 0) := by
    rw [hmap _ j hj, hmap _ 0 (by omega), hreg]
  have hslot : ∀ s : Nat,
      ((evalBpGates (· ^^^ ·) (· &&& ·) (~~~ ·)
        (bpInitReg q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7) gs).get s).getLsbD j =
      ((evalBpGates (· ^^^ ·) (· &&& ·) (~~~ ·)
        (bpInitReg (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7)) gs).get s).getLsbD 0 :=
    fun s => by
      have := congrArg (fun t => t.get s) heq
      simpa only [RegTree.get_map] using this
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  · exact hslot 118
  · exact hslot 116
  · exact hslot 122
  · exact hslot 121
  · exact hslot 120
  · exact hslot 126
  · exact hslot 124
  · exact hslot 114

private theorem bpSboxWords_lane_eq (q : BsWords) (j : Nat) (hj : j < 64) (k : Nat) (hk : k < 8) :
    let m (i : Nat) : BitVec 64 :=
      if (bsPlaneAt q i).getLsbD j then 0xffffffffffffffff#64 else 0#64
    (bsPlaneAt (bpSboxWords q) k).getLsbD j =
      (bsPlaneAt (bpSboxWords ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7⟩) k).getLsbD 0 :=
  bpSboxWordsOf_lane_eq bpSboxGates q j hj k hk

private theorem subBytes_getByteNat (s : AesBlock) (j : Nat) (hj : j < 16) :
    (subBytes s).getByteNat j = sbox (s.getByteNat j) := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | rfl | omega

/-- Bitsliced 115-gate `bpSboxWords` refines 4 parallel NIST FIPS-197 `subBytes` calls
(`<= std3`). -/
theorem bpSboxWords_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
    bpSboxWords (encode4Blocks b0 b1 b2 b3) =
      encode4Blocks (subBytes b0) (subBytes b1) (subBytes b2) (subBytes b3) := by
  apply bsWords_ext_coords
  intro B r c k hB hr hc hk
  rw [bpSboxWords_lane_eq (encode4Blocks b0 b1 b2 b3) (16 * r + 4 * c + B) (by omega) k hk,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk]
  have hblk : blockAtNat (subBytes b0) (subBytes b1) (subBytes b2) (subBytes b3) B =
      subBytes (blockAtNat b0 b1 b2 b3 B) := by
    rcases B with _ | _ | _ | _ | _ <;> first | rfl | omega
  have hsubAt : (blockAtNat (subBytes b0) (subBytes b1) (subBytes b2) (subBytes b3) B).atRCNat r c =
      sbox ((blockAtNat b0 b1 b2 b3 B).atRCNat r c) := by
    rw [hblk, AesBlock.atRCNat, subBytes_getByteNat _ (r + 4 * c) (by omega)]; rfl
  rw [hsubAt, ← bpSboxByte_eq_sbox, bpSboxByte, packBits8_getLsbD _ _ _ _ _ _ _ _ k hk]
  dsimp only
  simp only [
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 0 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 1 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 2 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 3 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 4 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 5 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 6 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 7 hB hr hc (by omega)]
  have hbsEq : ∀ (s : BsWords),
      (bsPlaneAt s k).getLsbD 0 =
        match k with
        | 0 => s.q0.getLsbD 0 | 1 => s.q1.getLsbD 0
        | 2 => s.q2.getLsbD 0 | 3 => s.q3.getLsbD 0
        | 4 => s.q4.getLsbD 0 | 5 => s.q5.getLsbD 0
        | 6 => s.q6.getLsbD 0 | _ => s.q7.getLsbD 0 := fun s => by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
  exact hbsEq (bpSboxWords _)

private theorem bv64_rangeMask_getLsbD (c : BitVec 64) (lo hi : Nat) (hhi : hi ≤ 64)
    (hc : checkNatRange (fun i => c.getLsbD i == decide (lo ≤ i ∧ i < hi)) 64 = true)
    (j : Nat) : c.getLsbD j = decide (lo ≤ j ∧ j < hi) := by
  by_cases hj : j < 64
  · exact bv64_const_getLsbD c (fun i => decide (lo ≤ i ∧ i < hi)) hc j hj
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]

private theorem shiftRowsWord_getLsbD (x : BitVec 64) (B r c : Nat)
    (hB : B < 4) (hr : r < 4) (hc : c < 4) :
    (shiftRowsWord x).getLsbD (16 * r + 4 * c + B) =
      x.getLsbD (16 * r + 4 * ((c + r) % 4) + B) := by
  have hrow : ∀ j, j < 64 →
      (shiftRowsWord x).getLsbD j =
      (if j < 16 then x.getLsbD j
       else if j < 28 then x.getLsbD (4 + j)
       else if j < 32 then x.getLsbD (j - 12)
       else if j < 40 then x.getLsbD (8 + j)
       else if j < 48 then x.getLsbD (j - 8)
       else if j < 52 then x.getLsbD (12 + j)
       else x.getLsbD (j - 4)) := by
    intro j hj
    have hm0 := bv64_rangeMask_getLsbD 0x000000000000ffff#64 0 16 (by omega) (by t_kernel_rfl)
    have hm1a := bv64_rangeMask_getLsbD 0x00000000fff00000#64 20 32 (by omega) (by t_kernel_rfl)
    have hm1b := bv64_rangeMask_getLsbD 0x00000000000f0000#64 16 20 (by omega) (by t_kernel_rfl)
    have hm2a := bv64_rangeMask_getLsbD 0x0000ff0000000000#64 40 48 (by omega) (by t_kernel_rfl)
    have hm2b := bv64_rangeMask_getLsbD 0x000000ff00000000#64 32 40 (by omega) (by t_kernel_rfl)
    have hm3a := bv64_rangeMask_getLsbD 0xf000000000000000#64 60 64 (by omega) (by t_kernel_rfl)
    have hm3b := bv64_rangeMask_getLsbD 0x0fff000000000000#64 48 60 (by omega) (by t_kernel_rfl)
    dsimp only [shiftRowsWord]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hm0, hm1a, hm1b, hm2a, hm2b, hm3a, hm3b,
      decide_eq_true hj, Bool.true_and]
    have h7 : j < 16 ∨ (16 ≤ j ∧ j < 28) ∨ (28 ≤ j ∧ j < 32) ∨ (32 ≤ j ∧ j < 40) ∨
        (40 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 52) ∨ (52 ≤ j ∧ j < 64) := by omega
    rcases h7 with h | h | h | h | h | h | h
    · simp only [show j < 16 by omega, ↓reduceIte, Nat.zero_le, and_self, decide_true,
        decide_eq_false (show ¬(20 ≤ 4 + j ∧ 4 + j < 32) by omega),
        decide_eq_false (show ¬(16 ≤ j - 12 ∧ j - 12 < 20) by omega),
        decide_eq_false (show ¬(40 ≤ 8 + j ∧ 8 + j < 48) by omega),
        decide_eq_false (show ¬(32 ≤ j - 8 ∧ j - 8 < 40) by omega),
        decide_eq_false (show ¬(60 ≤ 12 + j ∧ 12 + j < 64) by omega),
        decide_eq_false (show ¬(48 ≤ j - 4 ∧ j - 4 < 60) by omega),
        Bool.and_true, Bool.and_false, Bool.or_false]
    · simp only [show ¬(j < 16) by omega, show j < 28 by omega, ↓reduceIte, and_false, decide_false,
        decide_eq_true (show 20 ≤ 4 + j ∧ 4 + j < 32 by omega),
        decide_eq_false (show ¬(16 ≤ j - 12 ∧ j - 12 < 20) by omega),
        decide_eq_false (show ¬(40 ≤ 8 + j ∧ 8 + j < 48) by omega),
        decide_eq_false (show ¬(32 ≤ j - 8 ∧ j - 8 < 40) by omega),
        decide_eq_false (show ¬(60 ≤ 12 + j ∧ 12 + j < 64) by omega),
        decide_eq_false (show ¬(48 ≤ j - 4 ∧ j - 4 < 60) by omega),
        Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]
    · simp only [show ¬(j < 16) by omega, show ¬(j < 28) by omega, show j < 32 by omega, ↓reduceIte,
        and_false, decide_false,
        decide_eq_false (show ¬(20 ≤ 4 + j ∧ 4 + j < 32) by omega),
        decide_eq_false (show ¬(j < 12) by omega),
        decide_eq_true (show 16 ≤ j - 12 ∧ j - 12 < 20 by omega),
        decide_eq_false (show ¬(40 ≤ 8 + j ∧ 8 + j < 48) by omega),
        decide_eq_false (show ¬(32 ≤ j - 8 ∧ j - 8 < 40) by omega),
        decide_eq_false (show ¬(60 ≤ 12 + j ∧ 12 + j < 64) by omega),
        decide_eq_false (show ¬(48 ≤ j - 4 ∧ j - 4 < 60) by omega),
        Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]
    · simp only [show ¬(j < 16) by omega, show ¬(j < 28) by omega, show ¬(j < 32) by omega,
        show j < 40 by omega, ↓reduceIte, and_false, decide_false,
        decide_eq_false (show ¬(20 ≤ 4 + j ∧ 4 + j < 32) by omega),
        decide_eq_false (show ¬(16 ≤ j - 12 ∧ j - 12 < 20) by omega),
        decide_eq_true (show 40 ≤ 8 + j ∧ 8 + j < 48 by omega),
        decide_eq_false (show ¬(32 ≤ j - 8 ∧ j - 8 < 40) by omega),
        decide_eq_false (show ¬(60 ≤ 12 + j ∧ 12 + j < 64) by omega),
        decide_eq_false (show ¬(48 ≤ j - 4 ∧ j - 4 < 60) by omega),
        Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]
    · simp only [show ¬(j < 16) by omega, show ¬(j < 28) by omega, show ¬(j < 32) by omega,
        show ¬(j < 40) by omega, show j < 48 by omega, ↓reduceIte, and_false, decide_false,
        decide_eq_false (show ¬(20 ≤ 4 + j ∧ 4 + j < 32) by omega),
        decide_eq_false (show ¬(16 ≤ j - 12 ∧ j - 12 < 20) by omega),
        decide_eq_false (show ¬(40 ≤ 8 + j ∧ 8 + j < 48) by omega),
        decide_eq_false (show ¬(j < 8) by omega),
        decide_eq_true (show 32 ≤ j - 8 ∧ j - 8 < 40 by omega),
        decide_eq_false (show ¬(60 ≤ 12 + j ∧ 12 + j < 64) by omega),
        decide_eq_false (show ¬(48 ≤ j - 4 ∧ j - 4 < 60) by omega),
        Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]
    · simp only [show ¬(j < 16) by omega, show ¬(j < 28) by omega, show ¬(j < 32) by omega,
        show ¬(j < 40) by omega, show ¬(j < 48) by omega, show j < 52 by omega, ↓reduceIte,
        and_false, decide_false,
        decide_eq_false (show ¬(20 ≤ 4 + j ∧ 4 + j < 32) by omega),
        decide_eq_false (show ¬(16 ≤ j - 12 ∧ j - 12 < 20) by omega),
        decide_eq_false (show ¬(40 ≤ 8 + j ∧ 8 + j < 48) by omega),
        decide_eq_false (show ¬(32 ≤ j - 8 ∧ j - 8 < 40) by omega),
        decide_eq_true (show 60 ≤ 12 + j ∧ 12 + j < 64 by omega),
        decide_eq_false (show ¬(48 ≤ j - 4 ∧ j - 4 < 60) by omega),
        Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]
    · simp only [show ¬(j < 16) by omega, show ¬(j < 28) by omega, show ¬(j < 32) by omega,
        show ¬(j < 40) by omega, show ¬(j < 48) by omega, show ¬(j < 52) by omega, ↓reduceIte,
        and_false, decide_false,
        decide_eq_false (show ¬(20 ≤ 4 + j ∧ 4 + j < 32) by omega),
        decide_eq_false (show ¬(16 ≤ j - 12 ∧ j - 12 < 20) by omega),
        decide_eq_false (show ¬(40 ≤ 8 + j ∧ 8 + j < 48) by omega),
        decide_eq_false (show ¬(32 ≤ j - 8 ∧ j - 8 < 40) by omega),
        decide_eq_false (show ¬(60 ≤ 12 + j ∧ 12 + j < 64) by omega),
        decide_eq_false (show ¬(j < 4) by omega),
        decide_eq_true (show 48 ≤ j - 4 ∧ j - 4 < 60 by omega),
        Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]
  rw [hrow (16 * r + 4 * c + B) (by omega)]
  rcases r with _ | _ | _ | _ | _ <;> try omega
  · simp only [show 16 * 0 + 4 * c + B < 16 by omega, ↓reduceIte]; congr 1; omega
  · by_cases hc3 : c < 3
    · simp only [show ¬(16 * (0 + 1) + 4 * c + B < 16) by omega,
        show 16 * (0 + 1) + 4 * c + B < 28 by omega, ↓reduceIte]; congr 1; omega
    · simp only [show ¬(16 * (0 + 1) + 4 * c + B < 16) by omega,
        show ¬(16 * (0 + 1) + 4 * c + B < 28) by omega,
        show 16 * (0 + 1) + 4 * c + B < 32 by omega, ↓reduceIte]; congr 1; omega
  · by_cases hc2 : c < 2
    · simp only [show ¬(16 * (0 + 1 + 1) + 4 * c + B < 16) by omega,
        show ¬(16 * (0 + 1 + 1) + 4 * c + B < 28) by omega,
        show ¬(16 * (0 + 1 + 1) + 4 * c + B < 32) by omega,
        show 16 * (0 + 1 + 1) + 4 * c + B < 40 by omega, ↓reduceIte]; congr 1; omega
    · simp only [show ¬(16 * (0 + 1 + 1) + 4 * c + B < 16) by omega,
        show ¬(16 * (0 + 1 + 1) + 4 * c + B < 28) by omega,
        show ¬(16 * (0 + 1 + 1) + 4 * c + B < 32) by omega,
        show ¬(16 * (0 + 1 + 1) + 4 * c + B < 40) by omega,
        show 16 * (0 + 1 + 1) + 4 * c + B < 48 by omega, ↓reduceIte]; congr 1; omega
  · by_cases hc1 : c < 1
    · simp only [show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 16) by omega,
        show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 28) by omega,
        show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 32) by omega,
        show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 40) by omega,
        show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 48) by omega,
        show 16 * (0 + 1 + 1 + 1) + 4 * c + B < 52 by omega, ↓reduceIte]; congr 1; omega
    · simp only [show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 16) by omega,
        show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 28) by omega,
        show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 32) by omega,
        show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 40) by omega,
        show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 48) by omega,
        show ¬(16 * (0 + 1 + 1 + 1) + 4 * c + B < 52) by omega, ↓reduceIte]; congr 1; omega

/-- Bitsliced `shiftRowsWords` refines 4 parallel NIST FIPS-197 `shiftRows` calls (`<= std3`). -/
theorem shiftRowsWords_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
    shiftRowsWords (encode4Blocks b0 b1 b2 b3) =
      encode4Blocks (shiftRows b0) (shiftRows b1) (shiftRows b2) (shiftRows b3) := by
  apply bsWords_ext_coords
  intro B r c k hB hr hc hk
  have hpl : bsPlaneAt (shiftRowsWords (encode4Blocks b0 b1 b2 b3)) k =
      shiftRowsWord (bsPlaneAt (encode4Blocks b0 b1 b2 b3) k) := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
  rw [hpl, shiftRowsWord_getLsbD _ B r c hB hr hc,
      encode4Blocks_getLsbD _ _ _ _ B r ((c + r) % 4) k hB hr (by omega) hk,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk]
  have hblk : blockAtNat (shiftRows b0) (shiftRows b1) (shiftRows b2) (shiftRows b3) B =
      shiftRows (blockAtNat b0 b1 b2 b3 B) := by
    rcases B with _ | _ | _ | _ | _ <;> first | rfl | omega
  rw [hblk]
  rcases r with _ | _ | _ | _ | _ <;> try omega
  all_goals
    rcases c with _ | _ | _ | _ | _ <;> first | rfl | omega

private theorem rotr16_getLsbD (x : BitVec 64) (d B r c : Nat)
    (hd : d < 4) (hB : B < 4) (hr : r < 4) (hc : c < 4) :
    (x.rotateRight (16 * d)).getLsbD (16 * r + 4 * c + B) =
      x.getLsbD (16 * ((r + d) % 4) + 4 * c + B) := by
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt (show 16 * d < 64 by omega)]
  by_cases h : r + d < 4
  · rw [ite_true_eq (by omega)]; congr 1; omega
  · rw [ite_false_eq (by omega), decide_eq_true (show 16 * r + 4 * c + B < 64 by omega),
      Bool.true_and]
    congr 1; omega

private theorem mixColByte_bits_eq (a0 a1 a2 a3 : BitVec 8) :
    let d := a0 ^^^ a1
    packBits8
      (d.getLsbD 7 ^^ a1.getLsbD 0 ^^ a2.getLsbD 0 ^^ a3.getLsbD 0)
      ((d.getLsbD 0 ^^ d.getLsbD 7) ^^ a1.getLsbD 1 ^^ a2.getLsbD 1 ^^ a3.getLsbD 1)
      (d.getLsbD 1 ^^ a1.getLsbD 2 ^^ a2.getLsbD 2 ^^ a3.getLsbD 2)
      ((d.getLsbD 2 ^^ d.getLsbD 7) ^^ a1.getLsbD 3 ^^ a2.getLsbD 3 ^^ a3.getLsbD 3)
      ((d.getLsbD 3 ^^ d.getLsbD 7) ^^ a1.getLsbD 4 ^^ a2.getLsbD 4 ^^ a3.getLsbD 4)
      (d.getLsbD 4 ^^ a1.getLsbD 5 ^^ a2.getLsbD 5 ^^ a3.getLsbD 5)
      (d.getLsbD 5 ^^ a1.getLsbD 6 ^^ a2.getLsbD 6 ^^ a3.getLsbD 6)
      (d.getLsbD 6 ^^ a1.getLsbD 7 ^^ a2.getLsbD 7 ^^ a3.getLsbD 7) =
    gf256Mul 0x02#8 a0 ^^^ gf256Mul 0x03#8 a1 ^^^ a2 ^^^ a3 := by
  dsimp only
  have h02 : ∀ x : BitVec 8, gf256Mul 0x02#8 x = xtime x := bv8_all_eq (by t_kernel_rfl)
  have h03 : ∀ x : BitVec 8, gf256Mul 0x03#8 x = xtime x ^^^ x := bv8_all_eq (by t_kernel_rfl)
  have hxt : ∀ d : BitVec 8,
      packBits8 (d.getLsbD 7) (d.getLsbD 0 ^^ d.getLsbD 7) (d.getLsbD 1)
        (d.getLsbD 2 ^^ d.getLsbD 7) (d.getLsbD 3 ^^ d.getLsbD 7)
        (d.getLsbD 4) (d.getLsbD 5) (d.getLsbD 6) = xtime d := bv8_all_eq (by t_kernel_rfl)
  have hshl : (a0 ^^^ a1) <<< 1 = (a0 <<< 1) ^^^ (a1 <<< 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
    cases i with
    | zero => rfl
    | succ i' => simp
  have hxtx : xtime (a0 ^^^ a1) = xtime a0 ^^^ xtime a1 := by
    dsimp only [xtime]; rw [BitVec.getLsbD_xor, hshl]
    cases a0.getLsbD 7 <;> cases a1.getLsbD 7 <;> simp only [Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
    · ac_rfl
    · ac_rfl
    · rw [show ((a0 <<< 1) ^^^ 0x1b#8) ^^^ ((a1 <<< 1) ^^^ 0x1b#8) =
        ((a0 <<< 1) ^^^ (a1 <<< 1)) ^^^ (0x1b#8 ^^^ 0x1b#8) by ac_rfl, BitVec.xor_self,
        BitVec.xor_zero]
  rw [h02, h03, show xtime a0 ^^^ (xtime a1 ^^^ a1) ^^^ a2 ^^^ a3 =
      xtime (a0 ^^^ a1) ^^^ a1 ^^^ a2 ^^^ a3 by rw [hxtx]; ac_rfl, ← hxt (a0 ^^^ a1)]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_xor, packBits8_getLsbD _ _ _ _ _ _ _ _ k hk]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals simp only [Bool.xor_assoc]

private theorem mixColumns_atRCNat (s : AesBlock) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    (mixColumns s).atRCNat r c =
      gf256Mul 0x02#8 (s.atRCNat r c) ^^^
      gf256Mul 0x03#8 (s.atRCNat ((r + 1) % 4) c) ^^^
      s.atRCNat ((r + 2) % 4) c ^^^
      s.atRCNat ((r + 3) % 4) c := by
  rcases c with _ | _ | _ | _ | _ <;> try omega
  all_goals
    rcases r with _ | _ | _ | _ | _ <;> try omega
    all_goals
      simp only [mixColumns, mixColumn, AesBlock.atRCNat, AesBlock.getByteNat]
      try ac_rfl

/-- Bitsliced `mixColumnsWords` refines 4 parallel NIST FIPS-197 `mixColumns` calls (`<= std3`). -/
theorem mixColumnsWords_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
    mixColumnsWords (encode4Blocks b0 b1 b2 b3) =
      encode4Blocks (mixColumns b0) (mixColumns b1) (mixColumns b2) (mixColumns b3) := by
  apply bsWords_ext_coords
  intro B r c k hB hr hc hk
  let s := blockAtNat b0 b1 b2 b3 B
  let a0 := s.atRCNat r c
  let a1 := s.atRCNat ((r + 1) % 4) c
  let a2 := s.atRCNat ((r + 2) % 4) c
  let a3 := s.atRCNat ((r + 3) % 4) c
  have hmcAt :
      (blockAtNat (mixColumns b0) (mixColumns b1) (mixColumns b2) (mixColumns b3) B).atRCNat
        r c = gf256Mul 0x02#8 a0 ^^^ gf256Mul 0x03#8 a1 ^^^ a2 ^^^ a3 := by
    have hblk : blockAtNat (mixColumns b0) (mixColumns b1) (mixColumns b2) (mixColumns b3) B =
        mixColumns s := by
      rcases B with _ | _ | _ | _ | _ <;> first | rfl | omega
    rw [hblk]; exact mixColumns_atRCNat s r c hr hc
  rw [encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk, hmcAt,
      ← mixColByte_bits_eq a0 a1 a2 a3, packBits8_getLsbD _ _ _ _ _ _ _ _ k hk]
  have hrot : ∀ (d i : Nat), d < 4 → i < 8 →
      ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) i).rotateRight (16 * d)).getLsbD
          (16 * r + 4 * c + B) =
        (s.atRCNat ((r + d) % 4) c).getLsbD i := by
    intro d i hd hi
    rw [rotr16_getLsbD _ d B r c hd hB hr hc,
        encode4Blocks_getLsbD b0 b1 b2 b3 B ((r + d) % 4) c i hB (by omega) hc hi]
  let q := encode4Blocks b0 b1 b2 b3
  change (bsPlaneAt (mixColumnsWords q) k).getLsbD (16 * r + 4 * c + B) = _
  have p0 : ∀ i < 8, (bsPlaneAt q i).getLsbD (16 * r + 4 * c + B) = a0.getLsbD i :=
    fun i hi => encode4Blocks_getLsbD b0 b1 b2 b3 B r c i hB hr hc hi
  have p1 : ∀ i < 8, ((bsPlaneAt q i).rotateRight 16).getLsbD (16 * r + 4 * c + B) = a1.getLsbD i :=
    fun i hi => hrot 1 i (by omega) hi
  have p2 : ∀ i < 8, ((bsPlaneAt q i).rotateRight 32).getLsbD (16 * r + 4 * c + B) = a2.getLsbD i :=
    fun i hi => hrot 2 i (by omega) hi
  have p3 : ∀ i < 8, ((bsPlaneAt q i).rotateRight 48).getLsbD (16 * r + 4 * c + B) = a3.getLsbD i :=
    fun i hi => hrot 3 i (by omega) hi
  have e0 := (⟨p0 0 (by omega), p1 0 (by omega), p2 0 (by omega), p3 0 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  have e1 := (⟨p0 1 (by omega), p1 1 (by omega), p2 1 (by omega), p3 1 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  have e2 := (⟨p0 2 (by omega), p1 2 (by omega), p2 2 (by omega), p3 2 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  have e3 := (⟨p0 3 (by omega), p1 3 (by omega), p2 3 (by omega), p3 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  have e4 := (⟨p0 4 (by omega), p1 4 (by omega), p2 4 (by omega), p3 4 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  have e5 := (⟨p0 5 (by omega), p1 5 (by omega), p2 5 (by omega), p3 5 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  have e6 := (⟨p0 6 (by omega), p1 6 (by omega), p2 6 (by omega), p3 6 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  have e7 := (⟨p0 7 (by omega), p1 7 (by omega), p2 7 (by omega), p3 7 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  simp only [bsPlaneAt] at e0 e1 e2 e3 e4 e5 e6 e7
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  · simp only [mixColumnsWords, bsPlaneAt, BitVec.getLsbD_xor, e7, e0, Bool.xor_assoc]
  · simp only [mixColumnsWords, bsPlaneAt, BitVec.getLsbD_xor, e0, e7, e1, Bool.xor_assoc]
  · simp only [mixColumnsWords, bsPlaneAt, BitVec.getLsbD_xor, e1, e2, Bool.xor_assoc]
  · simp only [mixColumnsWords, bsPlaneAt, BitVec.getLsbD_xor, e2, e7, e3, Bool.xor_assoc]
  · simp only [mixColumnsWords, bsPlaneAt, BitVec.getLsbD_xor, e3, e7, e4, Bool.xor_assoc]
  · simp only [mixColumnsWords, bsPlaneAt, BitVec.getLsbD_xor, e4, e5, Bool.xor_assoc]
  · simp only [mixColumnsWords, bsPlaneAt, BitVec.getLsbD_xor, e5, e6, Bool.xor_assoc]
  · simp only [mixColumnsWords, bsPlaneAt, BitVec.getLsbD_xor, e6, e7, Bool.xor_assoc]

theorem aesBsFullRoundWords_encode4Blocks (b0 b1 b2 b3 rk : AesBlock) :
    aesBsFullRoundWords (encode4Blocks b0 b1 b2 b3) (encode4Blocks rk rk rk rk) =
      encode4Blocks (aesFullRound b0 rk) (aesFullRound b1 rk)
        (aesFullRound b2 rk) (aesFullRound b3 rk) := by
  dsimp only [aesBsFullRoundWords, aesFullRound]
  rw [bpSboxWords_encode4Blocks, shiftRowsWords_encode4Blocks,
      mixColumnsWords_encode4Blocks, encode4Blocks_xor]

theorem aesBsFinalRoundWords_encode4Blocks (b0 b1 b2 b3 rk : AesBlock) :
    aesBsFinalRoundWords (encode4Blocks b0 b1 b2 b3) (encode4Blocks rk rk rk rk) =
      encode4Blocks (aesFinalRound b0 rk) (aesFinalRound b1 rk)
        (aesFinalRound b2 rk) (aesFinalRound b3 rk) := by
  dsimp only [aesBsFinalRoundWords, aesFinalRound]
  rw [bpSboxWords_encode4Blocks, shiftRowsWords_encode4Blocks, encode4Blocks_xor]

theorem AesBlock.toWords64LE_ofWords64LE (lo hi : BitVec 64) :
    (AesBlock.ofWords64LE lo hi).toWords64LE = (lo, hi) := by
  have h1 : ∀ w : BitVec 64,
      packU64LE (byteOfU64LE w 0) (byteOfU64LE w 1) (byteOfU64LE w 2) (byteOfU64LE w 3)
        (byteOfU64LE w 4) (byteOfU64LE w 5) (byteOfU64LE w 6) (byteOfU64LE w 7) = w := by
    intro w
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj]
    generalize hd : j / 8 = d
    rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals
      simp only
      rw [byteOfU64LE_getLsbD _ _ _ (Nat.mod_lt j (by omega)),
        show 8 * _ + j % 8 = j by omega]
  dsimp only [AesBlock.ofWords64LE, AesBlock.toWords64LE]
  exact Prod.ext (h1 lo) (h1 hi)

theorem packRkWords_eq_encode4Blocks (w01 w23 : BitVec 64) :
    let rk := AesBlock.ofWords64LE w01 w23
    packRkWords w01 w23 = encode4Blocks rk rk rk rk := by
  dsimp only [packRkWords, encode4Blocks, pack4Bs, pack4Words, blocks4ToBs]
  rw [AesBlock.toWords64LE_ofWords64LE]

private theorem packU64LE_low32_eq_packU32LE (a b c d e0 e1 e2 e3 : BitVec 8) :
    (packU64LE a b c d e0 e1 e2 e3) &&& 0x00000000ffffffff#64 =
      (packU32LE a b c d).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, mask32_getLsbD, BitVec.getLsbD_setWidth,
    packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj]
  by_cases h32 : j < 32
  · rw [packU32LE_getLsbD _ _ _ _ j h32, decide_eq_true h32, decide_eq_true hj,
      Bool.and_true, Bool.true_and]
    rcases hd : j / 8 with _ | _ | _ | _ | _ <;> first | rfl | omega
  · simp [h32, BitVec.getLsbD_of_ge _ _ (show 32 ≤ j by omega)]

private theorem byteOfU64LE_low32 (w : BitVec 64) (s : Nat) (hs : s < 4) :
    byteOfU64LE (w &&& 0x00000000ffffffff#64) s = byteOfU32LE (w.setWidth 32) s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [byteOfU64LE_getLsbD _ s i hi, byteOfU32LE_getLsbD _ s i hi,
    BitVec.getLsbD_and, mask32_getLsbD, BitVec.getLsbD_setWidth]
  simp [show 8 * s + i < 32 by omega]

/-- Table-free constant-time `subWordCtWord` refines NIST FIPS-197 `subWord` (`<= std3`). -/
theorem subWordCtWord_eq_subWord (w : BitVec 64) :
    subWordCtWord w = (subWord (w.setWidth 32)).setWidth 64 := by
  dsimp only [subWordCtWord]
  let w0 := w &&& 0x00000000ffffffff#64
  have hpack : ortho8Words ⟨(interleaveInWords w0 0#64).1, 0#64, 0#64, 0#64,
      (interleaveInWords w0 0#64).2, 0#64, 0#64, 0#64⟩ =
      encode4Blocks (AesBlock.ofWords64LE w0 0#64) AesBlock.zero AesBlock.zero AesBlock.zero := by
    have hz : interleaveInWords 0#64 0#64 = (0#64, 0#64) := by t_kernel_rfl
    have hzb : AesBlock.zero.toWords64LE = (0#64, 0#64) := by t_kernel_rfl
    dsimp only [encode4Blocks, pack4Bs, pack4Words, blocks4ToBs]
    rw [AesBlock.toWords64LE_ofWords64LE, hzb, hz]
  rw [hpack, bpSboxWords_encode4Blocks]
  change (unpack4Bs (encode4Blocks (subBytes (AesBlock.ofWords64LE w0 0#64)) _ _ _)).q0 &&&
    0x00000000ffffffff#64 = _
  rw [unpack4Bs_encode4Blocks]
  dsimp only [blocks4ToBs, AesBlock.ofWords64LE, subBytes, AesBlock.toWords64LE, subWord]
  rw [packU64LE_low32_eq_packU32LE,
      byteOfU64LE_low32 w 0 (by omega), byteOfU64LE_low32 w 1 (by omega),
      byteOfU64LE_low32 w 2 (by omega), byteOfU64LE_low32 w 3 (by omega)]

private theorem bswapBits_go_getLsbD {w : Nat} (x : BitVec w) :
    ∀ (n j : Nat), j < 8 * n →
      (bswapBits.go x n).getLsbD j = x.getLsbD (8 * (n - 1 - j / 8) + j % 8)
  | 0, _, hj => absurd hj (by omega)
  | n + 1, j, hj => by
      simp only [bswapBits.go, BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases h8 : j < 8
      · simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
        congr 1; omega
      · simp only [h8, ↓reduceIte, bswapBits_go_getLsbD x n (j - 8) (by omega)]
        congr 1; omega

theorem bswapBits64_eq_bswap64 (x : BitVec 64) : bswapBits x = bswap64 x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [bswapBits, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and,
    bswapBits_go_getLsbD x 8 j hj, bswap64, packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj]
  have hm : j % 8 < 8 := Nat.mod_lt j (by omega)
  have hd : j / 8 < 8 := by omega
  generalize j / 8 = d at hd ⊢
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals
    simp only
    rw [byteOfU64LE_getLsbD _ _ _ hm]

private theorem neg_ushiftRight63 (x : BitVec 64) :
    -(x >>> 63) = if x.getLsbD 63 then 0xffffffffffffffff#64 else 0#64 := by
  have h : (x >>> 63).toNat = if x.getLsbD 63 then 1 else 0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD,
      Nat.testBit_eq_decide_div_mod_eq]
    have hx := x.isLt
    by_cases h1 : x.toNat / 2 ^ 63 % 2 = 1 <;> simp [h1] <;> omega
  cases hb : x.getLsbD 63 <;> rw [hb] at h
  · have hx0 : x >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    rw [hx0]; rfl
  · have hx1 : x >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    rw [hx1]; rfl

private theorem neg_and_one64 (x : BitVec 64) :
    -(x &&& 1#64) = if x.getLsbD 0 then 0xffffffffffffffff#64 else 0#64 := by
  have h : (x &&& 1#64).toNat = if x.getLsbD 0 then 1 else 0 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.getLsbD,
      Nat.testBit_zero]
    by_cases h1 : x.toNat % 2 = 1 <;> simp [h1] <;> omega
  cases hb : x.getLsbD 0 <;> rw [hb] at h
  · have hx0 : x &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    rw [hx0]; rfl
  · have hx1 : x &&& 1#64 = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    rw [hx1]; rfl

/-- Branchless `gf128StepWords` refines NIST SP 800-38D §6.3 Algorithm 1 `gf128Step` (`<= std3`). -/
theorem gf128StepWords_eq_spec (x v z : GhashBlock) :
    gf128StepWords x.hi x.lo v.hi v.lo z.hi z.lo =
      let (x', v', z') := gf128Step x v z
      (x'.hi, x'.lo, v'.hi, v'.lo, z'.hi, z'.lo) := by
  dsimp only [gf128StepWords, gf128Step, GhashBlock.xor, ghashPolyHi]
  rw [neg_ushiftRight63, neg_and_one64]
  have hones : ∀ u : BitVec 64, u &&& 0xffffffffffffffff#64 = u := fun u =>
    BitVec.and_allOnes (x := u)
  cases x.hi.getLsbD 63 <;> cases v.lo.getLsbD 0 <;> simp [hones]

/-- `gf256Inv 0 = 0` (`<= std3`). -/
theorem gf256Inv_zero : gf256Inv 0#8 = 0#8 := by t_kernel_rfl

/-- `gf256Inv` is the multiplicative inverse over $\text{GF}(2^8)$ (`<= std3`). -/
theorem gf256Inv_mul_self (a : BitVec 8) (ha : a ≠ 0#8) :
    gf256Mul a (gf256Inv a) = 1#8 := by
  have hc : checkNatRange (fun n =>
      let b := BitVec.ofNat 8 n
      (b == 0#8) || (gf256Mul b (gf256Inv b) == 1#8)) 256 = true := by t_kernel_rfl
  have hx := checkNatRange_sound hc a.toNat a.isLt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.or_eq_true, beq_iff_eq] at hx
  exact hx.resolve_left ha

/-- `gf256Inv` is the two-sided multiplicative inverse over $\text{GF}(2^8)$ (`<= std3`). -/
theorem gf256Inv_mul_left (a : BitVec 8) (ha : a ≠ 0#8) :
    gf256Mul (gf256Inv a) a = 1#8 := by
  have hc : checkNatRange (fun n =>
      let b := BitVec.ofNat 8 n
      (b == 0#8) || (gf256Mul (gf256Inv b) b == 1#8)) 256 = true := by t_kernel_rfl
  have hx := checkNatRange_sound hc a.toNat a.isLt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.or_eq_true, beq_iff_eq] at hx
  exact hx.resolve_left ha

end LeanQbe.T.Examples.Crypto.AesBitsliced

end
