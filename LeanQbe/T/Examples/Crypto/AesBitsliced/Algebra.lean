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

namespace LeanQbe.T.Examples.Crypto.AesBitsliced

open LeanQbe.T


/-! ## 1. Single-Word (`BitVec 64`) $\mathbb{F}_2$-Basis Checkers & Bitwise Helpers -/

/-- Select one of 4 `AesBlock`s by `Nat` index (`0..3`). -/
@[expose] public def blockAtNat (b0 b1 b2 b3 : AesBlock) : Nat → AesBlock
  | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3

/-- Proof-free `Nat` bit-plane accessor on `BsWords`. -/
@[expose] public def bsPlaneAt (q : BsWords) : Nat → BitVec 64
  | 0 => q.q0 | 1 => q.q1 | 2 => q.q2 | 3 => q.q3
  | 4 => q.q4 | 5 => q.q5 | 6 => q.q6 | _ => q.q7

/-- Pack 8 `u64` LE words (stored as `BsWords`) via `pack4Words`. -/
@[expose] public def pack4Bs (w : BsWords) : BsWords :=
  pack4Words w.q0 w.q1 w.q2 w.q3 w.q4 w.q5 w.q6 w.q7

/-- Unpack bitsliced `BsWords` into 8 `u64` LE words (stored as `BsWords`). -/
@[expose] public def unpack4Bs (q : BsWords) : BsWords :=
  let w := ortho8Words q
  let (lo0, hi0) := interleaveOutWords w.q0 w.q4
  let (lo1, hi1) := interleaveOutWords w.q1 w.q5
  let (lo2, hi2) := interleaveOutWords w.q2 w.q6
  let (lo3, hi3) := interleaveOutWords w.q3 w.q7
  ⟨lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3⟩

/-- Serialize 4 `AesBlock`s into 8 `u64` LE words (`BsWords`). -/
@[expose] public def blocks4ToBs (b0 b1 b2 b3 : AesBlock) : BsWords :=
  let (l0, h0) := b0.toWords64LE
  let (l1, h1) := b1.toWords64LE
  let (l2, h2) := b2.toWords64LE
  let (l3, h3) := b3.toWords64LE
  ⟨l0, h0, l1, h1, l2, h2, l3, h3⟩

/-- Canonical bitsliced encoding of 4 parallel 16-byte AES blocks into 8 64-bit bit-planes. -/
@[expose] public def encode4Blocks (b0 b1 b2 b3 : AesBlock) : BsWords :=
  pack4Bs (blocks4ToBs b0 b1 b2 b3)

/-- Single-bit basis vector in `BitVec 64`. -/
@[expose] public def bvBasis64 (i : Nat) : BitVec 64 := 1#64 <<< i

/-- Prefix XOR reconstruction of `x : BitVec 64` over bits `0 .. n - 1`. -/
@[expose] public def xorPrefix64 (x : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 => xorPrefix64 x n ^^^ (if x.getLsbD n then bvBasis64 n else 0#64)

@[expose] public def checkNatRange (p : Nat → Bool) : Nat → Bool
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


/-- Prefix OR reconstruction of `x : BitVec 64` over bits `0 .. n - 1`. -/
private def orPrefix64 (x : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 => orPrefix64 x n ||| (if x.getLsbD n then bvBasis64 n else 0#64)

private theorem bvBasis64_getLsbD (i j : Nat) (hj : j < 64) :
    (bvBasis64 i).getLsbD j = decide (j = i) := by
  simp only [bvBasis64, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
    decide_eq_true hj, Bool.true_and]
  by_cases hlt : j < i
  · simp [hlt, show j ≠ i by omega]
  · by_cases heq : j = i
    · subst heq; simp
    · simp [hlt, heq, show j - i ≠ 0 by omega]

private theorem orPrefix64_getLsbD (x : BitVec 64) :
    ∀ n j, j < 64 → (orPrefix64 x n).getLsbD j = (decide (j < n) && x.getLsbD j)
  | 0, j, _ => by simp [orPrefix64]
  | n + 1, j, hj => by
    simp only [orPrefix64, BitVec.getLsbD_or, orPrefix64_getLsbD x n j hj]
    by_cases hjn : j < n
    · have hne : j ≠ n := by omega
      have hlt : j < n + 1 := by omega
      cases x.getLsbD n <;> simp [hjn, hlt, bvBasis64_getLsbD n j hj, hne]
    · by_cases heq : j = n
      · subst heq
        cases hx : x.getLsbD j <;> simp [bvBasis64_getLsbD j j hj]
      · have hge : ¬(j < n + 1) := by omega
        cases x.getLsbD n <;> simp [hjn, hge, bvBasis64_getLsbD n j hj, heq]

private theorem orPrefix64_64 (x : BitVec 64) : orPrefix64 x 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [orPrefix64_getLsbD x 64 j hj, decide_eq_true hj, Bool.true_and]

/-- Any `|||`-linear `BitVec 64` bit-map (`f 0 = 0`, `f (a ||| b) = f a ||| f b`) is uniquely
determined on every bit `j < 64` by its action on the 64 single-bit basis vectors `bvBasis64 i`. -/
private theorem or_linear_getLsbD (f : BitVec 64 → BitVec 64) (src : Nat → Option Nat)
    (hf0 : f 0#64 = 0#64)
    (hfor : ∀ a b, f (a ||| b) = f a ||| f b)
    (hbasis : checkNatRange (fun i =>
      checkNatRange (fun j => (f (bvBasis64 i)).getLsbD j == (src j == some i)) 64) 64 = true)
    (x : BitVec 64) (j : Nat) (hj : j < 64) :
    (f x).getLsbD j = match src j with | some i => x.getLsbD i | none => false := by
  have hB : ∀ i < 64, (f (bvBasis64 i)).getLsbD j = (src j == some i) := fun i hi =>
    eq_of_beq (checkNatRange_sound (checkNatRange_sound hbasis i hi) j hj)
  have hind : ∀ n ≤ 64, (f (orPrefix64 x n)).getLsbD j =
      match src j with | some i => decide (i < n) && x.getLsbD i | none => false := by
    intro n hn
    induction n with
    | zero =>
      simp only [orPrefix64, hf0, BitVec.getLsbD_zero]
      cases src j <;> simp
    | succ n ih =>
      simp only [orPrefix64, hfor, BitVec.getLsbD_or, ih (by omega)]
      have hterm : (f (if x.getLsbD n then bvBasis64 n else 0#64)).getLsbD j =
          ((src j == some n) && x.getLsbD n) := by
        cases x.getLsbD n
        · simp [hf0]
        · simp [hB n (by omega)]
      rw [hterm]
      cases hs : src j with
      | none => simp
      | some i =>
        by_cases hin : i < n
        · have hne : ¬(i = n) := by omega
          have hlt : i < n + 1 := by omega
          simp [hin, hlt, hne]
        · by_cases heq : i = n
          · subst heq; simp
          · have hge : ¬(i < n + 1) := by omega
            simp [hin, hge, heq]
  have h64 := hind 64 (Nat.le_refl 64)
  rw [orPrefix64_64] at h64
  rw [h64]
  cases hs : src j with
  | none => rfl
  | some i =>
    dsimp only
    by_cases hi : i < 64
    · rw [decide_eq_true hi, Bool.true_and]
    · rw [decide_eq_false hi, Bool.false_and, BitVec.getLsbD_of_ge x i (by omega)]

private theorem xorPrefix64_getLsbD (x : BitVec 64) :
    ∀ n j, j < 64 → (xorPrefix64 x n).getLsbD j = (decide (j < n) && x.getLsbD j)
  | 0, j, _ => by simp [xorPrefix64]
  | n + 1, j, hj => by
    simp only [xorPrefix64, BitVec.getLsbD_xor, xorPrefix64_getLsbD x n j hj]
    by_cases hjn : j < n
    · have hne : j ≠ n := by omega
      have hlt : j < n + 1 := by omega
      cases x.getLsbD n <;> simp [hjn, hlt, bvBasis64_getLsbD n j hj, hne]
    · by_cases heq : j = n
      · subst heq
        cases hx : x.getLsbD j <;> simp [bvBasis64_getLsbD j j hj]
      · have hge : ¬(j < n + 1) := by omega
        cases x.getLsbD n <;> simp [hjn, hge, bvBasis64_getLsbD n j hj, heq]

private theorem xorPrefix64_64 (x : BitVec 64) : xorPrefix64 x 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [xorPrefix64_getLsbD x 64 j hj, decide_eq_true hj, Bool.true_and]


public theorem mask32_getLsbD (j : Nat) :
    (0x00000000ffffffff#64 : BitVec 64).getLsbD j = decide (j < 32) := by
  by_cases hj : j < 64
  · exact bv64_const_getLsbD 0x00000000ffffffff#64 (fun i => decide (i < 32)) (by t_kernel_rfl) j hj
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]

public theorem mask32_ofNat_getLsbD (j : Nat) :
    (0x00000000ffffffff : BitVec 64).getLsbD j = decide (j < 32) :=
  mask32_getLsbD j

public theorem byteOfU64LE_getLsbD (w : BitVec 64) (s i : Nat) (hi : i < 8) :
    (byteOfU64LE w s).getLsbD i = w.getLsbD (8 * s + i) := by
  simp only [byteOfU64LE, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    decide_eq_true hi, Bool.true_and]

public theorem byteOfU32LE_getLsbD (w : BitVec 32) (s i : Nat) (hi : i < 8) :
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

public theorem packU32LE_getLsbD (b0 b1 b2 b3 : BitVec 8) (j : Nat) (hj : j < 32) :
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

public theorem packU64LE_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (j : Nat) (hj : j < 64) :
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

public theorem pack2U32Word_getLsbD (w0 w1 : BitVec 64) (j : Nat) (hj : j < 64) :
    (pack2U32Word w0 w1).getLsbD j =
      if j < 32 then w0.getLsbD j else w1.getLsbD (j - 32) := by
  dsimp only [pack2U32Word]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    mask32_getLsbD, decide_eq_true hj, Bool.true_and]
  by_cases h : j < 32
  · simp [h]
  · simp [h, show j - 32 < 32 by omega]

private theorem spread32Word_or (a b : BitVec 64) :
    spread32Word (a ||| b) = spread32Word a ||| spread32Word b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  dsimp only [spread32Word]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    decide_eq_true hj, Bool.true_and, Bool.and_or_distrib_left, Bool.and_or_distrib_right]
  ac_rfl

private theorem spread32Word_getLsbD (x : BitVec 64) (j : Nat) (hj : j < 64) :
    (spread32Word x).getLsbD j =
      if (j / 8) % 2 = 0 then x.getLsbD (8 * (j / 16) + j % 8) else false := by
  have h := or_linear_getLsbD spread32Word
    (fun k => if (k / 8) % 2 = 0 then some (8 * (k / 16) + k % 8) else none)
    (by t_kernel_rfl) spread32Word_or (by t_kernel_rfl) x j hj
  by_cases h8 : (j / 8) % 2 = 0 <;> simp [h, h8]

private theorem compact32Word_or (a b : BitVec 64) :
    compact32Word (a ||| b) = compact32Word a ||| compact32Word b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  dsimp only [compact32Word]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    Bool.and_or_distrib_right]
  ac_rfl

private theorem compact32Word_getLsbD (x : BitVec 64) (j : Nat) (hj : j < 64) :
    (compact32Word x).getLsbD j =
      if j < 32 then x.getLsbD (16 * (j / 8) + j % 8) else false := by
  have h := or_linear_getLsbD compact32Word
    (fun k => if k < 32 then some (16 * (k / 8) + k % 8) else none)
    (by t_kernel_rfl) compact32Word_or (by t_kernel_rfl) x j hj
  by_cases h32 : j < 32 <;> simp [h, h32]

/-! ## 2. Pure Algebraic `ortho8Words` Bit-Transpose, Involution, & `pack4Bs`/`unpack4Bs` -/


private def bsZero : BsWords := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩

private def bsBasis (plane bit : Nat) : BsWords :=
  let v := bvBasis64 bit
  match plane with
  | 0 => ⟨v, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  | 1 => ⟨0#64, v, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  | 2 => ⟨0#64, 0#64, v, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  | 3 => ⟨0#64, 0#64, 0#64, v, 0#64, 0#64, 0#64, 0#64⟩
  | 4 => ⟨0#64, 0#64, 0#64, 0#64, v, 0#64, 0#64, 0#64⟩
  | 5 => ⟨0#64, 0#64, 0#64, 0#64, 0#64, v, 0#64, 0#64⟩
  | 6 => ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, v, 0#64⟩
  | _ => ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, v⟩

private theorem bsPlaneAt_xor (a b : BsWords) (k : Nat) :
    bsPlaneAt (BsWords.xor a b) k = bsPlaneAt a k ^^^ bsPlaneAt b k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private theorem orthoPair_xor (d : Nat) (m a1 a2 b1 b2 : BitVec 64) :
    orthoPair d m (a1 ^^^ a2) (b1 ^^^ b2) =
      ((orthoPair d m a1 b1).1 ^^^ (orthoPair d m a2 b2).1,
       (orthoPair d m a1 b1).2 ^^^ (orthoPair d m a2 b2).2) := by
  dsimp only [orthoPair]
  refine Prod.ext ?_ ?_ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_ushiftRight, decide_eq_true hj, Bool.true_and,
      Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
    simp only [Bool.xor_assoc]
    try (rw [Bool.xor_left_comm (a2.getLsbD j), Bool.xor_left_comm (a2.getLsbD j)])
    try (rw [Bool.xor_left_comm (b2.getLsbD j), Bool.xor_left_comm (b2.getLsbD j)])
    simp only [Bool.xor_left_comm])

private theorem ortho8Words_xor (a b : BsWords) :
    ortho8Words (BsWords.xor a b) = BsWords.xor (ortho8Words a) (ortho8Words b) := by
  dsimp only [ortho8Words, BsWords.xor]
  simp only [orthoPair_xor]

private theorem ortho8Words_zero : ortho8Words bsZero = bsZero := by t_kernel_rfl

private def bsPlaneXorPrefix (plane : Nat) (x : BitVec 64) : Nat → BsWords
  | 0 => bsZero
  | n + 1 => BsWords.xor (bsPlaneXorPrefix plane x n)
      (if x.getLsbD n then bsBasis plane n else bsZero)

private theorem bsPlaneXorPrefix_eq (plane : Nat) (x : BitVec 64) (hp : plane < 8) :
    ∀ n k, k < 8 → bsPlaneAt (bsPlaneXorPrefix plane x n) k =
      if k = plane then xorPrefix64 x n else 0#64
  | 0, k, _ => by
    simp only [bsPlaneXorPrefix, xorPrefix64]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | (split <;> rfl) | omega
  | n + 1, k, hk => by
    rw [bsPlaneXorPrefix, bsPlaneAt_xor, bsPlaneXorPrefix_eq plane x hp n k hk, xorPrefix64]
    have hbas : bsPlaneAt (bsBasis plane n) k = if k = plane then bvBasis64 n else 0#64 := by
      rcases plane with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
      all_goals rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
    have hzer : bsPlaneAt bsZero k = 0#64 := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
    by_cases hkp : k = plane
    · subst hkp; cases x.getLsbD n <;> simp [hbas, hzer]
    · cases x.getLsbD n <;> simp [hkp, hbas, hzer]

private theorem ortho8Words_basis_eq (u0 b0 k0 : Nat) (hu0 : u0 < 8) (hb0 : b0 < 8) (hk0 : k0 < 8) :
    ortho8Words (bsBasis u0 (8 * b0 + k0)) = bsBasis k0 (8 * b0 + u0) := by
  have hc : checkNatRange (fun u =>
      checkNatRange (fun b =>
        checkNatRange (fun k =>
          ortho8Words (bsBasis u (8 * b + k)) == bsBasis k (8 * b + u)) 8) 8) 8 = true := by
    t_kernel_rfl
  exact eq_of_beq (checkNatRange_sound (checkNatRange_sound (checkNatRange_sound hc u0 hu0) b0 hb0)
    k0 hk0)

private theorem ortho8Words_plane_getLsbD (plane : Nat) (hp : plane < 8) (x : BitVec 64)
    (b u k : Nat) (hb : b < 8) (hu : u < 8) (hk : k < 8) :
    (bsPlaneAt (ortho8Words (bsPlaneXorPrefix plane x 64)) k).getLsbD (8 * b + u) =
      if u = plane then x.getLsbD (8 * b + k) else false := by
  have hind : ∀ n ≤ 64,
      (bsPlaneAt (ortho8Words (bsPlaneXorPrefix plane x n)) k).getLsbD (8 * b + u) =
        if u = plane then decide (8 * b + k < n) && x.getLsbD (8 * b + k) else false := by
    intro n hn
    induction n with
    | zero =>
      simp only [bsPlaneXorPrefix, ortho8Words_zero]
      have hz : bsPlaneAt bsZero k = 0#64 := by
        rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
      rw [hz, BitVec.getLsbD_zero]; split <;> simp
    | succ n ih =>
      rw [bsPlaneXorPrefix, ortho8Words_xor, bsPlaneAt_xor, BitVec.getLsbD_xor, ih (by omega)]
      have hterm :
          (bsPlaneAt (ortho8Words (if x.getLsbD n then bsBasis plane n else bsZero)) k).getLsbD
            (8 * b + u) =
          if u = plane ∧ 8 * b + k = n then x.getLsbD n else false := by
        cases hx : x.getLsbD n
        · simp only [Bool.false_eq_true, ↓reduceIte, ortho8Words_zero]
          have hz : bsPlaneAt bsZero k = 0#64 := by
            rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
          rw [hz, BitVec.getLsbD_zero]; split <;> rfl
        · simp only [↓reduceIte]
          have hnEq : n = 8 * (n / 8) + n % 8 := by omega
          conv => lhs; rw [hnEq]
          rw [ortho8Words_basis_eq plane (n / 8) (n % 8) hp (by omega) (by omega)]
          have hpl : bsPlaneAt (bsBasis (n % 8) (8 * (n / 8) + plane)) k =
              if k = n % 8 then bvBasis64 (8 * (n / 8) + plane) else 0#64 := by
            have hm : n % 8 < 8 := by omega
            rcases hmod : n % 8 with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
            all_goals rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
          rw [hpl]
          by_cases hkEq : k = n % 8
          · rw [ite_true_eq hkEq, bvBasis64_getLsbD _ _ (by omega)]
            by_cases hall : u = plane ∧ 8 * b + k = n
            · rw [ite_true_eq hall, decide_eq_true (by omega)]
            · rw [ite_false_eq hall, decide_eq_false (by omega)]
          · rw [ite_false_eq hkEq, BitVec.getLsbD_zero, ite_false_eq (by omega)]
      rw [hterm]
      by_cases huEq : u = plane
      · subst huEq
        by_cases hlt : 8 * b + k < n
        · have hne : ¬(8 * b + k = n) := by omega
          have hlt' : 8 * b + k < n + 1 := by omega
          simp [hlt, hlt', hne]
        · by_cases heq : 8 * b + k = n
          · rw [heq]; simp
          · have hge : ¬(8 * b + k < n + 1) := by omega
            simp [hlt, hge, heq]
      · simp [huEq]
  have h64 := hind 64 (Nat.le_refl 64)
  rw [h64]
  split <;> simp [show 8 * b + k < 64 by omega]

private theorem bsWords_decomp (w : BsWords) :
    w = BsWords.xor (bsPlaneXorPrefix 0 w.q0 64)
      (BsWords.xor (bsPlaneXorPrefix 1 w.q1 64)
        (BsWords.xor (bsPlaneXorPrefix 2 w.q2 64)
          (BsWords.xor (bsPlaneXorPrefix 3 w.q3 64)
            (BsWords.xor (bsPlaneXorPrefix 4 w.q4 64)
              (BsWords.xor (bsPlaneXorPrefix 5 w.q5 64)
                (BsWords.xor (bsPlaneXorPrefix 6 w.q6 64)
                  (bsPlaneXorPrefix 7 w.q7 64))))))) := by
  have hpl : ∀ k < 8, bsPlaneAt w k =
      bsPlaneAt (BsWords.xor (bsPlaneXorPrefix 0 w.q0 64)
        (BsWords.xor (bsPlaneXorPrefix 1 w.q1 64)
          (BsWords.xor (bsPlaneXorPrefix 2 w.q2 64)
            (BsWords.xor (bsPlaneXorPrefix 3 w.q3 64)
              (BsWords.xor (bsPlaneXorPrefix 4 w.q4 64)
                (BsWords.xor (bsPlaneXorPrefix 5 w.q5 64)
                  (BsWords.xor (bsPlaneXorPrefix 6 w.q6 64)
                    (bsPlaneXorPrefix 7 w.q7 64)))))))) k := by
    intro k hk
    simp only [bsPlaneAt_xor,
      bsPlaneXorPrefix_eq 0 w.q0 (by omega) 64 k hk,
      bsPlaneXorPrefix_eq 1 w.q1 (by omega) 64 k hk,
      bsPlaneXorPrefix_eq 2 w.q2 (by omega) 64 k hk,
      bsPlaneXorPrefix_eq 3 w.q3 (by omega) 64 k hk,
      bsPlaneXorPrefix_eq 4 w.q4 (by omega) 64 k hk,
      bsPlaneXorPrefix_eq 5 w.q5 (by omega) 64 k hk,
      bsPlaneXorPrefix_eq 6 w.q6 (by omega) 64 k hk,
      bsPlaneXorPrefix_eq 7 w.q7 (by omega) 64 k hk,
      xorPrefix64_64]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals simp [bsPlaneAt]
  rcases w with ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
  have e0 := hpl 0 (by omega); have e1 := hpl 1 (by omega)
  have e2 := hpl 2 (by omega); have e3 := hpl 3 (by omega)
  have e4 := hpl 4 (by omega); have e5 := hpl 5 (by omega)
  have e6 := hpl 6 (by omega); have e7 := hpl 7 (by omega)
  cases hR : BsWords.xor (bsPlaneXorPrefix 0 q0 64)
    (BsWords.xor (bsPlaneXorPrefix 1 q1 64)
      (BsWords.xor (bsPlaneXorPrefix 2 q2 64)
        (BsWords.xor (bsPlaneXorPrefix 3 q3 64)
          (BsWords.xor (bsPlaneXorPrefix 4 q4 64)
            (BsWords.xor (bsPlaneXorPrefix 5 q5 64)
              (BsWords.xor (bsPlaneXorPrefix 6 q6 64)
                (bsPlaneXorPrefix 7 q7 64))))))) with
  | mk r0 r1 r2 r3 r4 r5 r6 r7 =>
    rw [hR] at e0 e1 e2 e3 e4 e5 e6 e7
    dsimp only [bsPlaneAt] at e0 e1 e2 e3 e4 e5 e6 e7
    subst e0 e1 e2 e3 e4 e5 e6 e7; rfl


/-- Exact $8 \times 8$ bit-matrix transpose law for `ortho8Words` within every byte lane `b < 8`. -/
public theorem ortho8Words_getLsbD (w : BsWords) (b u k : Nat)
    (hb : b < 8) (hu : u < 8) (hk : k < 8) :
    (bsPlaneAt (ortho8Words w) k).getLsbD (8 * b + u) =
      (bsPlaneAt w u).getLsbD (8 * b + k) := by
  conv => lhs; rw [bsWords_decomp w]
  simp only [ortho8Words_xor, bsPlaneAt_xor, BitVec.getLsbD_xor,
    ortho8Words_plane_getLsbD 0 (by omega) w.q0 b u k hb hu hk,
    ortho8Words_plane_getLsbD 1 (by omega) w.q1 b u k hb hu hk,
    ortho8Words_plane_getLsbD 2 (by omega) w.q2 b u k hb hu hk,
    ortho8Words_plane_getLsbD 3 (by omega) w.q3 b u k hb hu hk,
    ortho8Words_plane_getLsbD 4 (by omega) w.q4 b u k hb hu hk,
    ortho8Words_plane_getLsbD 5 (by omega) w.q5 b u k hb hu hk,
    ortho8Words_plane_getLsbD 6 (by omega) w.q6 b u k hb hu hk,
    ortho8Words_plane_getLsbD 7 (by omega) w.q7 b u k hb hu hk]
  rcases u with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals simp [bsPlaneAt]

/-- `ortho8Words` is an exact involution (`ortho8Words (ortho8Words q) = q`) for all `BsWords`. -/
public theorem ortho8Words_invol (q : BsWords) : ortho8Words (ortho8Words q) = q := by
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

public theorem interleaveOut_interleaveIn (lo hi : BitVec 64) :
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
public theorem unpack4Bs_pack4Bs (w : BsWords) : unpack4Bs (pack4Bs w) = w := by
  rcases w with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
  dsimp only [pack4Bs, pack4Words, unpack4Bs]
  rw [ortho8Words_invol]
  dsimp only
  simp only [interleaveOut_interleaveIn]

public theorem unpack4Bs_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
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

public theorem AesBlock.ofWords64LE_toWords64LE (s : AesBlock) :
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
public theorem encode4Blocks_getLsbD (b0 b1 b2 b3 : AesBlock) (B r c k : Nat)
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

public theorem encode4Blocks_xor (a0 a1 a2 a3 b0 b1 b2 b3 : AesBlock) :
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
@[expose] public def packBits8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 8 :=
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

@[expose] public def bpSboxByte (x : BitVec 8) : BitVec 8 :=
  let m (k : Nat) : BitVec 64 := if x.getLsbD k then 0xffffffffffffffff#64 else 0#64
  let s := bpSboxWords ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7⟩
  packBits8 (s.q0.getLsbD 0) (s.q1.getLsbD 0) (s.q2.getLsbD 0) (s.q3.getLsbD 0)
    (s.q4.getLsbD 0) (s.q5.getLsbD 0) (s.q6.getLsbD 0) (s.q7.getLsbD 0)

/-- Exhaustive kernel verification (`256/256` bytes, `<= std3`) that the 115-gate Boyar-Peralta
circuit equals the algebraic NIST FIPS-197 S-box `aesAffine (gf256Inv x)`. -/
public theorem bpSboxByte_eq_sbox (x : BitVec 8) : bpSboxByte x = sbox x :=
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
public theorem bpSboxWords_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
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

private theorem shiftRowsWord_or (a b : BitVec 64) :
    shiftRowsWord (a ||| b) = shiftRowsWord a ||| shiftRowsWord b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  dsimp only [shiftRowsWord]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, decide_eq_true hj, Bool.true_and]
  simp only [Bool.and_or_distrib_right, Bool.and_or_distrib_left]
  ac_rfl

private theorem shiftRowsWord_getLsbD (x : BitVec 64) (B r c : Nat)
    (hB : B < 4) (hr : r < 4) (hc : c < 4) :
    (shiftRowsWord x).getLsbD (16 * r + 4 * c + B) =
      x.getLsbD (16 * r + 4 * ((c + r) % 4) + B) := by
  have h := or_linear_getLsbD shiftRowsWord
    (fun j => some (16 * (j / 16) + 4 * (((j / 4) % 4 + j / 16) % 4) + j % 4))
    (by t_kernel_rfl) shiftRowsWord_or (by t_kernel_rfl) x (16 * r + 4 * c + B) (by omega)
  rw [h]; dsimp only; congr 1
  have hcheck : checkNatRange (fun B' => checkNatRange (fun r' => checkNatRange (fun c' =>
      let j := 16 * r' + 4 * c' + B'
      (16 * (j / 16) + 4 * (((j / 4) % 4 + j / 16) % 4) + j % 4) ==
        (16 * r' + 4 * ((c' + r') % 4) + B')) 4) 4) 4 = true := by t_kernel_rfl
  exact eq_of_beq (checkNatRange_sound (checkNatRange_sound (checkNatRange_sound hcheck B hB) r hr)
    c hc)

/-- Bitsliced `shiftRowsWords` refines 4 parallel NIST FIPS-197 `shiftRows` calls (`<= std3`). -/
public theorem shiftRowsWords_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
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
  have hgb : ∀ b : AesBlock,
      b.getByteNat 0 = b.b0 ∧ b.getByteNat 1 = b.b1 ∧ b.getByteNat 2 = b.b2 ∧
      b.getByteNat 3 = b.b3 ∧ b.getByteNat 4 = b.b4 ∧ b.getByteNat 5 = b.b5 ∧
      b.getByteNat 6 = b.b6 ∧ b.getByteNat 7 = b.b7 ∧ b.getByteNat 8 = b.b8 ∧
      b.getByteNat 9 = b.b9 ∧ b.getByteNat 10 = b.b10 ∧ b.getByteNat 11 = b.b11 ∧
      b.getByteNat 12 = b.b12 ∧ b.getByteNat 13 = b.b13 ∧ b.getByteNat 14 = b.b14 ∧
      b.getByteNat 15 = b.b15 := fun _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases c with _ | _ | _ | _ | _ <;> try omega
  all_goals
    rcases r with _ | _ | _ | _ | _ <;> try omega
    all_goals
      dsimp [mixColumns, mixColumn, AesBlock.atRCNat]
      simp only [hgb]
      try ac_rfl

/-- Bitsliced `mixColumnsWords` refines 4 parallel NIST FIPS-197 `mixColumns` calls (`<= std3`). -/
public theorem mixColumnsWords_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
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

public theorem aesBsFullRoundWords_encode4Blocks (b0 b1 b2 b3 rk : AesBlock) :
    aesBsFullRoundWords (encode4Blocks b0 b1 b2 b3) (encode4Blocks rk rk rk rk) =
      encode4Blocks (aesFullRound b0 rk) (aesFullRound b1 rk)
        (aesFullRound b2 rk) (aesFullRound b3 rk) := by
  dsimp only [aesBsFullRoundWords, aesFullRound]
  rw [bpSboxWords_encode4Blocks, shiftRowsWords_encode4Blocks,
      mixColumnsWords_encode4Blocks, encode4Blocks_xor]

public theorem aesBsFinalRoundWords_encode4Blocks (b0 b1 b2 b3 rk : AesBlock) :
    aesBsFinalRoundWords (encode4Blocks b0 b1 b2 b3) (encode4Blocks rk rk rk rk) =
      encode4Blocks (aesFinalRound b0 rk) (aesFinalRound b1 rk)
        (aesFinalRound b2 rk) (aesFinalRound b3 rk) := by
  dsimp only [aesBsFinalRoundWords, aesFinalRound]
  rw [bpSboxWords_encode4Blocks, shiftRowsWords_encode4Blocks, encode4Blocks_xor]

public theorem AesBlock.toWords64LE_ofWords64LE (lo hi : BitVec 64) :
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

public theorem packRkWords_eq_encode4Blocks (w01 w23 : BitVec 64) :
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
public theorem subWordCtWord_eq_subWord (w : BitVec 64) :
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

public theorem bswapBits64_eq_bswap64 (x : BitVec 64) : bswapBits x = bswap64 x := by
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
public theorem gf128StepWords_eq_spec (x v z : GhashBlock) :
    gf128StepWords x.hi x.lo v.hi v.lo z.hi z.lo =
      let (x', v', z') := gf128Step x v z
      (x'.hi, x'.lo, v'.hi, v'.lo, z'.hi, z'.lo) := by
  dsimp only [gf128StepWords, gf128Step, GhashBlock.xor, ghashPolyHi]
  rw [neg_ushiftRight63, neg_and_one64]
  have hones : ∀ u : BitVec 64, u &&& 0xffffffffffffffff#64 = u := fun u =>
    BitVec.and_allOnes (x := u)
  cases x.hi.getLsbD 63 <;> cases v.lo.getLsbD 0 <;> simp [hones]

/-- `gf256Inv 0 = 0` (`<= std3`). -/
public theorem gf256Inv_zero : gf256Inv 0#8 = 0#8 := by t_kernel_rfl

/-- `gf256Inv` is the multiplicative inverse over $\text{GF}(2^8)$ (`<= std3`). -/
public theorem gf256Inv_mul_self (a : BitVec 8) (ha : a ≠ 0#8) :
    gf256Mul a (gf256Inv a) = 1#8 := by
  have hc : checkNatRange (fun n =>
      let b := BitVec.ofNat 8 n
      (b == 0#8) || (gf256Mul b (gf256Inv b) == 1#8)) 256 = true := by t_kernel_rfl
  have hx := checkNatRange_sound hc a.toNat a.isLt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.or_eq_true, beq_iff_eq] at hx
  exact hx.resolve_left ha

/-- `gf256Inv` is the two-sided multiplicative inverse over $\text{GF}(2^8)$ (`<= std3`). -/
public theorem gf256Inv_mul_left (a : BitVec 8) (ha : a ≠ 0#8) :
    gf256Mul (gf256Inv a) a = 1#8 := by
  have hc : checkNatRange (fun n =>
      let b := BitVec.ofNat 8 n
      (b == 0#8) || (gf256Mul (gf256Inv b) b == 1#8)) 256 = true := by t_kernel_rfl
  have hx := checkNatRange_sound hc a.toNat a.isLt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.or_eq_true, beq_iff_eq] at hx
  exact hx.resolve_left ha


end LeanQbe.T.Examples.Crypto.AesBitsliced
