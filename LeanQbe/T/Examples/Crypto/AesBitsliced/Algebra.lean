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

private theorem getLsbD_bvBasis64 (n j : Nat) (hj : j < 64) :
    (bvBasis64 n).getLsbD j = decide (j = n) := by
  rw [bvBasis64, BitVec.getLsbD_shiftLeft]
  by_cases hnj : n ≤ j
  · have hnot : (!decide (j < n)) = true := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    simp only [hj, decide_true, Bool.true_and, hnot, BitVec.getLsbD_one]
    by_cases heq : j = n
    · subst heq; simp
    · have hne0 : j - n ≠ 0 := by omega
      simp [hne0, heq]
  · have hlt : decide (j < n) = true := decide_eq_true (by omega)
    have hne : decide (j = n) = false := decide_eq_false (by omega)
    simp [hlt, hne]

private theorem getLsbD_xorPrefix64 (x : BitVec 64) :
    ∀ (n j : Nat), j < 64 →
      (xorPrefix64 x n).getLsbD j = (if j < n then x.getLsbD j else false)
  | 0, j, _ => by simp [xorPrefix64]
  | n + 1, j, hj => by
    rw [xorPrefix64, BitVec.getLsbD_xor, getLsbD_xorPrefix64 x n j hj]
    by_cases hjn : j < n
    · have hne : decide (j = n) = false := decide_eq_false (by omega)
      have hjn1 : j < n + 1 := by omega
      cases x.getLsbD n <;> simp [hjn, hjn1, getLsbD_bvBasis64 n j hj, hne]
    · by_cases heq : j = n
      · subst heq
        have hlt1 : j < j + 1 := Nat.lt_succ_self j
        cases x.getLsbD j <;> simp [hjn, hlt1, getLsbD_bvBasis64 j j hj]
      · have hgt : ¬(j < n + 1) := by omega
        have hne : decide (j = n) = false := decide_eq_false heq
        cases x.getLsbD n <;> simp [hjn, hgt, getLsbD_bvBasis64 n j hj, hne]

private theorem xorPrefix64_full (x : BitVec 64) : xorPrefix64 x 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_xorPrefix64 x 64 j hj]
  simp [hj]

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

private theorem eq_of_linear64 {α : Type} (z : α) (op : α → α → α)
    (f g : BitVec 64 → α)
    (hf0 : f 0#64 = z) (hg0 : g 0#64 = z)
    (hfx : ∀ a b, f (a ^^^ b) = op (f a) (f b))
    (hgx : ∀ a b, g (a ^^^ b) = op (g a) (g b))
    (hbas : ∀ i < 64, f (bvBasis64 i) = g (bvBasis64 i)) :
    ∀ x : BitVec 64, f x = g x := by
  have hpre : ∀ (n : Nat), n ≤ 64 → ∀ (x : BitVec 64),
      f (xorPrefix64 x n) = g (xorPrefix64 x n) := by
    intro n
    induction n with
    | zero => intro _ _; simp [xorPrefix64, hf0, hg0]
    | succ n ih =>
      intro hn x
      dsimp only [xorPrefix64]
      rw [hfx, hgx, ih (by omega) x]
      cases x.getLsbD n
      · change op (g (xorPrefix64 x n)) (f 0#64) = op (g (xorPrefix64 x n)) (g 0#64)
        rw [hf0, hg0]
      · change op (g (xorPrefix64 x n)) (f (bvBasis64 n)) =
            op (g (xorPrefix64 x n)) (g (bvBasis64 n))
        exact congrArg (op _) (hbas n hn)
  intro x
  rw [← xorPrefix64_full x]
  exact hpre 64 (Nat.le_refl 64) x

/-! ### Fast Pure-`Bool` Truth Tables & Bitwise Linearity -/

private theorem bool_or_mask_xor (a1 a2 b1 b2 m1 m2 m : Bool)
    (hm : ((m1 && m2) && m) = false) :
    ((((a1 && m1) ^^ (a2 && m1)) || ((b1 && m2) ^^ (b2 && m2))) && m) =
      ((((a1 && m1) || (b1 && m2)) && m) ^^ (((a2 && m1) || (b2 && m2)) && m)) := by
  cases m1 <;> cases m2 <;> cases m
  all_goals try cases hm
  all_goals cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private theorem bool_or_disj_xor (a1 a2 b1 b2 m1 m2 : Bool)
    (hm : (m1 && m2) = false) :
    (((a1 && m1) ^^ (a2 && m1)) || ((b1 && m2) ^^ (b2 && m2))) =
      (((a1 && m1) || (b1 && m2)) ^^ ((a2 && m1) || (b2 && m2))) := by
  cases m1 <;> cases m2
  all_goals try cases hm
  all_goals cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private theorem bool_xor4_swap (a1 b1 a2 b2 a3 b3 a4 b4 : Bool) :
    ((((a1 ^^ b1) ^^ (a2 ^^ b2)) ^^ (a3 ^^ b3)) ^^ (a4 ^^ b4)) =
      ((((a1 ^^ a2) ^^ a3) ^^ a4) ^^ (((b1 ^^ b2) ^^ b3) ^^ b4)) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    cases a3 <;> cases b3 <;> cases a4 <;> cases b4 <;> rfl

private theorem bv_and_xor {w : Nat} (a b m : BitVec w) :
    (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_and, Bool.and_xor_distrib_right]

private theorem bv_shl_xor {w : Nat} (a b : BitVec w) (k : Nat) :
    (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, Bool.and_xor_distrib_left]

private theorem bv_lshr_xor {w : Nat} (a b : BitVec w) (k : Nat) :
    (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem bv_rotr_xor {w : Nat} (a b : BitVec w) (k : Nat) :
    (a ^^^ b).rotateRight k = (a.rotateRight k) ^^^ (b.rotateRight k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_xor]
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, Bool.and_xor_distrib_left]
  split <;> rfl

private theorem bv_setWidth_xor {v w : Nat} (a b : BitVec v) :
    (a ^^^ b).setWidth w = a.setWidth w ^^^ b.setWidth w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, Bool.and_xor_distrib_left]

private theorem bv_or_mask_xor {w : Nat} {a1 a2 b1 b2 m1 m2 m : BitVec w}
    (ha1 : a1 = a1 &&& m1) (ha2 : a2 = a2 &&& m1)
    (hb1 : b1 = b1 &&& m2) (hb2 : b2 = b2 &&& m2)
    (hm : (m1 &&& m2) &&& m = 0#w) :
    ((a1 ^^^ a2) ||| (b1 ^^^ b2)) &&& m = ((a1 ||| b1) &&& m) ^^^ ((a2 ||| b2) &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have hmi : ((m1 &&& m2) &&& m).getLsbD i = false := by rw [hm]; simp
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and] at hmi
  rw [ha1, ha2, hb1, hb2]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
  exact bool_or_mask_xor _ _ _ _ _ _ _ hmi

private theorem bv_or_disjoint_xor {w : Nat} {a1 a2 b1 b2 m1 m2 : BitVec w}
    (ha1 : a1 = a1 &&& m1) (ha2 : a2 = a2 &&& m1)
    (hb1 : b1 = b1 &&& m2) (hb2 : b2 = b2 &&& m2)
    (hm : m1 &&& m2 = 0#w) :
    (a1 ^^^ a2) ||| (b1 ^^^ b2) = (a1 ||| b1) ^^^ (a2 ||| b2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have hmi : (m1 &&& m2).getLsbD i = false := by rw [hm]; simp
  rw [BitVec.getLsbD_and] at hmi
  rw [ha1, ha2, hb1, hb2]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
  exact bool_or_disj_xor _ _ _ _ _ _ hmi

private theorem bv_shl_idem_mask {w : Nat} (x m : BitVec w) (k : Nat) (hx : x = x &&& m) :
    x <<< k = (x <<< k) &&& (m <<< k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  conv => lhs; rw [hx]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  cases decide (i < w) <;> cases decide (i < k) <;>
    cases x.getLsbD (i - k) <;> cases m.getLsbD (i - k) <;> rfl

private theorem bv_lshr_idem_mask {w : Nat} (x m : BitVec w) (k : Nat) (hx : x = x &&& m) :
    x >>> k = (x >>> k) &&& (m >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  conv => lhs; rw [hx]
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]

private theorem bv_and_idem {w : Nat} (x m : BitVec w) :
    (x &&& m) = (x &&& m) &&& m := by
  rw [BitVec.and_assoc, BitVec.and_self]

private theorem bool_or_submask (a b m1 m2 m : Bool)
    (hm : ((m1 || m2) && m) = (m1 || m2)) :
    ((a && m1) || (b && m2)) = (((a && m1) || (b && m2)) && m) := by
  cases m
  · cases m1 <;> cases m2 <;> try cases hm
    cases a <;> cases b <;> rfl
  · cases a <;> cases b <;> cases m1 <;> cases m2 <;> rfl

private theorem bv_or_submask {w : Nat} {a b m1 m2 m : BitVec w}
    (ha : a = a &&& m1) (hb : b = b &&& m2) (hm : (m1 ||| m2) &&& m = m1 ||| m2) :
    a ||| b = (a ||| b) &&& m := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have hmi := congrArg (·.getLsbD i) hm
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or] at hmi
  rw [ha, hb]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  exact bool_or_submask _ _ _ _ _ hmi

private theorem spread32Word_mask (x : BitVec 64) :
    spread32Word x = spread32Word x &&& 0x00ff00ff00ff00ff#64 := bv_and_idem _ _

private theorem compact32Word_mask (x : BitVec 64) :
    compact32Word x = compact32Word x &&& 0x00000000ffffffff#64 := bv_and_idem _ _

private theorem spread32Word_xor (a b : BitVec 64) :
    spread32Word (a ^^^ b) = spread32Word a ^^^ spread32Word b := by
  dsimp only [spread32Word]
  rw [bv_and_xor, bv_shl_xor]
  rw [bv_or_mask_xor (bv_and_idem a _) (bv_and_idem b _)
    (bv_shl_idem_mask _ _ 16 (bv_and_idem a _))
    (bv_shl_idem_mask _ _ 16 (bv_and_idem b _)) (by t_kernel_rfl)]
  rw [bv_shl_xor]
  exact bv_or_mask_xor (bv_and_idem _ _) (bv_and_idem _ _)
    (bv_shl_idem_mask _ _ 8 (bv_and_idem _ _))
    (bv_shl_idem_mask _ _ 8 (bv_and_idem _ _)) (by t_kernel_rfl)

private theorem compact32Word_xor (a b : BitVec 64) :
    compact32Word (a ^^^ b) = compact32Word a ^^^ compact32Word b := by
  dsimp only [compact32Word]
  rw [bv_and_xor, bv_lshr_xor]
  rw [bv_or_mask_xor (bv_and_idem a _) (bv_and_idem b _)
    (bv_lshr_idem_mask _ _ 8 (bv_and_idem a _))
    (bv_lshr_idem_mask _ _ 8 (bv_and_idem b _)) (by t_kernel_rfl)]
  rw [bv_lshr_xor]
  exact bv_or_mask_xor (bv_and_idem _ _) (bv_and_idem _ _)
    (bv_lshr_idem_mask _ _ 16 (bv_and_idem _ _))
    (bv_lshr_idem_mask _ _ 16 (bv_and_idem _ _)) (by t_kernel_rfl)

private theorem interleaveInWords_xor (lo1 lo2 hi1 hi2 : BitVec 64) :
    interleaveInWords (lo1 ^^^ lo2) (hi1 ^^^ hi2) =
      ((interleaveInWords lo1 hi1).1 ^^^ (interleaveInWords lo2 hi2).1,
       (interleaveInWords lo1 hi1).2 ^^^ (interleaveInWords lo2 hi2).2) := by
  dsimp only [interleaveInWords]
  rw [bv_lshr_xor, bv_lshr_xor, spread32Word_xor, spread32Word_xor,
    spread32Word_xor, spread32Word_xor, bv_shl_xor, bv_shl_xor]
  refine Prod.ext ?_ ?_ <;>
    exact bv_or_disjoint_xor (spread32Word_mask _) (spread32Word_mask _)
      (bv_shl_idem_mask _ _ 8 (spread32Word_mask _))
      (bv_shl_idem_mask _ _ 8 (spread32Word_mask _)) (by t_kernel_rfl)

private theorem interleaveOutWords_xor (ev1 ev2 od1 od2 : BitVec 64) :
    interleaveOutWords (ev1 ^^^ ev2) (od1 ^^^ od2) =
      ((interleaveOutWords ev1 od1).1 ^^^ (interleaveOutWords ev2 od2).1,
       (interleaveOutWords ev1 od1).2 ^^^ (interleaveOutWords ev2 od2).2) := by
  dsimp only [interleaveOutWords]
  rw [bv_lshr_xor, bv_lshr_xor, compact32Word_xor, compact32Word_xor,
    compact32Word_xor, compact32Word_xor, bv_shl_xor, bv_shl_xor]
  refine Prod.ext ?_ ?_ <;>
    exact bv_or_disjoint_xor (compact32Word_mask _) (compact32Word_mask _)
      (bv_shl_idem_mask _ _ 32 (compact32Word_mask _))
      (bv_shl_idem_mask _ _ 32 (compact32Word_mask _)) (by t_kernel_rfl)

/-! ## 2. Pure Algebraic `ortho8Words` Bit-Transpose, Involution, & `pack4Bs`/`unpack4Bs` -/

private theorem orthoPair_getLsbD_fst (d : Nat) (m a b : BitVec 64) (i : Nat) (hi : i < 64) :
    (orthoPair d m a b).1.getLsbD i =
      if d ≤ i ∧ m.getLsbD (i - d) = true then b.getLsbD (i - d) else a.getLsbD i := by
  dsimp only [orthoPair]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hdi : decide (i < 64) = true := decide_eq_true hi
  rw [hdi, Bool.true_and]
  by_cases hd : d ≤ i
  · have hnot : (!decide (i < d)) = true := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    have hadd : d + (i - d) = i := by omega
    rw [hnot, Bool.true_and, hadd]
    cases hm : m.getLsbD (i - d)
    · simp [hd]
    · simp only [hd, true_and, ↓reduceIte, Bool.and_true]
      cases a.getLsbD i <;> cases b.getLsbD (i - d) <;> rfl
  · have hlt : decide (i < d) = true := decide_eq_true (by omega)
    simp [hd, hlt]

private theorem orthoPair_getLsbD_snd (d : Nat) (m a b : BitVec 64) (i : Nat) :
    (orthoPair d m a b).2.getLsbD i =
      if m.getLsbD i = true then a.getLsbD (d + i) else b.getLsbD i := by
  dsimp only [orthoPair]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  cases hm : m.getLsbD i
  · simp
  · simp only [↓reduceIte, Bool.and_true]
    cases a.getLsbD (d + i) <;> cases b.getLsbD i <;> rfl

private theorem mask55_getLsbD (b pos : Nat) (hb : b < 8) (hp : pos < 8) :
    (0x5555555555555555#64 : BitVec 64).getLsbD (8 * b + pos) = decide (pos % 2 = 0) := by
  have hc : checkNatRange (fun i =>
      (0x5555555555555555#64 : BitVec 64).getLsbD i == decide ((i % 8) % 2 = 0)) 64 = true := by
    t_kernel_rfl
  have h1 := eq_of_beq (checkNatRange_sound hc (8 * b + pos) (by omega))
  have hm : (8 * b + pos) % 8 = pos := by omega
  rwa [hm] at h1

private theorem mask33_getLsbD (b pos : Nat) (hb : b < 8) (hp : pos < 8) :
    (0x3333333333333333#64 : BitVec 64).getLsbD (8 * b + pos) = decide ((pos / 2) % 2 = 0) := by
  have hc : checkNatRange (fun i =>
      (0x3333333333333333#64 : BitVec 64).getLsbD i ==
        decide (((i % 8) / 2) % 2 = 0)) 64 = true := by t_kernel_rfl
  have h1 := eq_of_beq (checkNatRange_sound hc (8 * b + pos) (by omega))
  have hm : (8 * b + pos) % 8 = pos := by omega
  rwa [hm] at h1

private theorem mask0f_getLsbD (b pos : Nat) (hb : b < 8) (hp : pos < 8) :
    (0x0f0f0f0f0f0f0f0f#64 : BitVec 64).getLsbD (8 * b + pos) = decide (pos < 4) := by
  have hc : checkNatRange (fun i =>
      (0x0f0f0f0f0f0f0f0f#64 : BitVec 64).getLsbD i == decide ((i % 8) < 4)) 64 = true := by
    t_kernel_rfl
  have h1 := eq_of_beq (checkNatRange_sound hc (8 * b + pos) (by omega))
  have hm : (8 * b + pos) % 8 = pos := by omega
  rwa [hm] at h1

private theorem orthoPair1_getLsbD (x y : BitVec 64) (b p : Nat) (hb : b < 8) (hp : p < 8) :
    (orthoPair 1 0x5555555555555555#64 x y).1.getLsbD (8 * b + p) =
      (if p % 2 = 1 then y.getLsbD (8 * b + (p - 1)) else x.getLsbD (8 * b + p)) ∧
    (orthoPair 1 0x5555555555555555#64 x y).2.getLsbD (8 * b + p) =
      (if p % 2 = 0 then x.getLsbD (8 * b + (p + 1)) else y.getLsbD (8 * b + p)) := by
  constructor
  · rw [orthoPair_getLsbD_fst 1 _ x y (8 * b + p) (by omega)]
    by_cases hp1 : 1 ≤ p
    · rw [show 8 * b + p - 1 = 8 * b + (p - 1) by omega,
          mask55_getLsbD b (p - 1) hb (by omega)]
      by_cases hodd : p % 2 = 1
      · have hev : (p - 1) % 2 = 0 := by omega
        simp [hodd, hev, show 1 ≤ 8 * b + p by omega]
      · have hev : ¬((p - 1) % 2 = 0) := by omega
        simp [hodd, hev]
    · have hp0 : p = 0 := by omega
      subst hp0
      by_cases hb0 : b = 0
      · subst hb0; simp
      · rw [show 8 * b + 0 - 1 = 8 * (b - 1) + 7 by omega,
            mask55_getLsbD (b - 1) 7 (by omega) (by omega)]
        simp
  · rw [orthoPair_getLsbD_snd, mask55_getLsbD b p hb hp,
        show 1 + (8 * b + p) = 8 * b + (p + 1) by omega]
    simp

private theorem orthoPair2_getLsbD (x y : BitVec 64) (b p : Nat) (hb : b < 8) (hp : p < 8) :
    (orthoPair 2 0x3333333333333333#64 x y).1.getLsbD (8 * b + p) =
      (if (p / 2) % 2 = 1 then y.getLsbD (8 * b + (p - 2)) else x.getLsbD (8 * b + p)) ∧
    (orthoPair 2 0x3333333333333333#64 x y).2.getLsbD (8 * b + p) =
      (if (p / 2) % 2 = 0 then x.getLsbD (8 * b + (p + 2)) else y.getLsbD (8 * b + p)) := by
  constructor
  · rw [orthoPair_getLsbD_fst 2 _ x y (8 * b + p) (by omega)]
    by_cases hp2 : 2 ≤ p
    · rw [show 8 * b + p - 2 = 8 * b + (p - 2) by omega,
          mask33_getLsbD b (p - 2) hb (by omega)]
      by_cases hodd : (p / 2) % 2 = 1
      · have hev : ((p - 2) / 2) % 2 = 0 := by omega
        simp [hodd, hev, show 2 ≤ 8 * b + p by omega]
      · have hev : ¬(((p - 2) / 2) % 2 = 0) := by omega
        simp [hodd, hev]
    · have hnot : ¬((p / 2) % 2 = 1) := by omega
      by_cases hb0 : b = 0
      · subst hb0; simp [hnot, hp2]
      · rw [show 8 * b + p - 2 = 8 * (b - 1) + (6 + p) by omega,
            mask33_getLsbD (b - 1) (6 + p) (by omega) (by omega)]
        have hf : ¬(((6 + p) / 2) % 2 = 0) := by omega
        simp [hnot, hf]
  · rw [orthoPair_getLsbD_snd, mask33_getLsbD b p hb hp,
        show 2 + (8 * b + p) = 8 * b + (p + 2) by omega]
    simp

private theorem orthoPair4_getLsbD (x y : BitVec 64) (b p : Nat) (hb : b < 8) (hp : p < 8) :
    (orthoPair 4 0x0f0f0f0f0f0f0f0f#64 x y).1.getLsbD (8 * b + p) =
      (if 4 ≤ p then y.getLsbD (8 * b + (p - 4)) else x.getLsbD (8 * b + p)) ∧
    (orthoPair 4 0x0f0f0f0f0f0f0f0f#64 x y).2.getLsbD (8 * b + p) =
      (if p < 4 then x.getLsbD (8 * b + (p + 4)) else y.getLsbD (8 * b + p)) := by
  constructor
  · rw [orthoPair_getLsbD_fst 4 _ x y (8 * b + p) (by omega)]
    by_cases hp4 : 4 ≤ p
    · rw [show 8 * b + p - 4 = 8 * b + (p - 4) by omega,
          mask0f_getLsbD b (p - 4) hb (by omega)]
      simp [hp4, show p - 4 < 4 by omega, show 4 ≤ 8 * b + p by omega]
    · by_cases hb0 : b = 0
      · subst hb0; simp [hp4]
      · rw [show 8 * b + p - 4 = 8 * (b - 1) + (4 + p) by omega,
            mask0f_getLsbD (b - 1) (4 + p) (by omega) (by omega)]
        simp [hp4, show ¬(4 + p < 4) by omega]
  · rw [orthoPair_getLsbD_snd, mask0f_getLsbD b p hb hp,
        show 4 + (8 * b + p) = 8 * b + (p + 4) by omega]
    simp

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
  let f (x y : BitVec 64) : BitVec 64 × BitVec 64 :=
    interleaveOutWords (interleaveInWords x y).1 (interleaveInWords x y).2
  have hf_xor : ∀ x1 x2 y1 y2,
      f (x1 ^^^ x2) (y1 ^^^ y2) = ((f x1 y1).1 ^^^ (f x2 y2).1, (f x1 y1).2 ^^^ (f x2 y2).2) := by
    intro x1 x2 y1 y2; dsimp only [f]
    rw [interleaveInWords_xor]
    exact interleaveOutWords_xor _ _ _ _
  have hlo : ∀ x, f x 0#64 = (x, 0#64) := by
    have hb1 : checkNatRange (fun i => (f (bvBasis64 i) 0#64).1 == bvBasis64 i) 64 = true := by
      t_kernel_rfl
    have hb2 : checkNatRange (fun i => (f (bvBasis64 i) 0#64).2 == 0#64) 64 = true := by
      t_kernel_rfl
    intro x
    refine Prod.ext ?_ ?_
    · exact eq_of_linear64 0#64 (· ^^^ ·) (fun v => (f v 0#64).1) id
        (by t_kernel_rfl) rfl
        (fun a b => by
          have h := hf_xor a b 0#64 0#64; rw [BitVec.xor_zero] at h; exact congrArg Prod.fst h)
        (fun _ _ => rfl)
        (fun i hi' => eq_of_beq (checkNatRange_sound hb1 i hi')) x
    · exact eq_of_linear64 0#64 (· ^^^ ·) (fun v => (f v 0#64).2) (fun _ => 0#64)
        (by t_kernel_rfl) rfl
        (fun a b => by
          have h := hf_xor a b 0#64 0#64; rw [BitVec.xor_zero] at h; exact congrArg Prod.snd h)
        (fun _ _ => by simp)
        (fun i hi' => eq_of_beq (checkNatRange_sound hb2 i hi')) x
  have hhi : ∀ y, f 0#64 y = (0#64, y) := by
    have hb1 : checkNatRange (fun i => (f 0#64 (bvBasis64 i)).1 == 0#64) 64 = true := by
      t_kernel_rfl
    have hb2 : checkNatRange (fun i => (f 0#64 (bvBasis64 i)).2 == bvBasis64 i) 64 = true := by
      t_kernel_rfl
    intro y
    refine Prod.ext ?_ ?_
    · exact eq_of_linear64 0#64 (· ^^^ ·) (fun v => (f 0#64 v).1) (fun _ => 0#64)
        (by t_kernel_rfl) rfl
        (fun a b => by
          have h := hf_xor 0#64 0#64 a b; rw [BitVec.xor_zero] at h; exact congrArg Prod.fst h)
        (fun _ _ => by simp)
        (fun i hi' => eq_of_beq (checkNatRange_sound hb1 i hi')) y
    · exact eq_of_linear64 0#64 (· ^^^ ·) (fun v => (f 0#64 v).2) id
        (by t_kernel_rfl) rfl
        (fun a b => by
          have h := hf_xor 0#64 0#64 a b; rw [BitVec.xor_zero] at h; exact congrArg Prod.snd h)
        (fun _ _ => rfl)
        (fun i hi' => eq_of_beq (checkNatRange_sound hb2 i hi')) y
  change f lo hi = (lo, hi)
  have hsplit : f lo hi = ((f lo 0#64).1 ^^^ (f 0#64 hi).1, (f lo 0#64).2 ^^^ (f 0#64 hi).2) := by
    have h := hf_xor lo 0#64 0#64 hi
    rwa [BitVec.xor_zero, BitVec.zero_xor] at h
  rw [hsplit, hlo lo, hhi hi]
  simp

/-- `unpack4Bs` is the exact left-inverse of `pack4Bs` (`0` 512-basis loops!). -/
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

private theorem spread32Word_getLsbD_even (x : BitVec 64) (r k : Nat) (hr : r < 4) (hk : k < 8) :
    (spread32Word x).getLsbD (16 * r + k) = x.getLsbD (8 * r + k) := by
  have hc : checkNatRange (fun i =>
      checkNatRange (fun r' =>
        checkNatRange (fun k' =>
          (spread32Word (bvBasis64 i)).getLsbD (16 * r' + k') ==
            (bvBasis64 i).getLsbD (8 * r' + k')) 8) 4) 64 = true := by t_kernel_rfl
  exact eq_of_linear64 false Bool.xor
    (fun v => (spread32Word v).getLsbD (16 * r + k))
    (fun v => v.getLsbD (8 * r + k))
    (by simp [show spread32Word 0#64 = 0#64 by t_kernel_rfl]) (by simp)
    (fun a b => by rw [spread32Word_xor, BitVec.getLsbD_xor])
    (fun a b => by rw [BitVec.getLsbD_xor])
    (fun i hi => by
      have h1 := checkNatRange_sound hc i hi
      have h2 := checkNatRange_sound h1 r hr
      exact eq_of_beq (checkNatRange_sound h2 k hk)) x

private theorem spread32Word_getLsbD_odd (x : BitVec 64) (r k : Nat) (hr : r < 4) (hk : k < 8) :
    (spread32Word x).getLsbD (16 * r + 8 + k) = false := by
  have hc : checkNatRange (fun j =>
      (0x00ff00ff00ff00ff#64 : BitVec 64).getLsbD j == decide ((j % 16) < 8)) 64 = true := by
    t_kernel_rfl
  have hm := eq_of_beq (checkNatRange_sound hc (16 * r + 8 + k) (by omega))
  have hmod : ¬((16 * r + 8 + k) % 16 < 8) := by omega
  have hmf : (0x00ff00ff00ff00ff#64 : BitVec 64).getLsbD (16 * r + 8 + k) = false := by
    simpa [hmod] using hm
  rw [spread32Word_mask x, BitVec.getLsbD_and, hmf, Bool.and_false]

private theorem byteOfU64LE_packU64LE (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 0 = x0 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 1 = x1 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 2 = x2 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 3 = x3 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 4 = x4 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 5 = x5 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 6 = x6 ∧
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) 7 = x7 := by
  have hshl : ∀ (b : BitVec 8) (m s k : Nat), m < 8 → s < 8 → k < 8 →
      ((b.setWidth 64) <<< (8 * m)).getLsbD (8 * s + k) =
        (decide (m = s) && b.getLsbD k) := by
    intro b m s k hm hs hk
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have hlt64 : decide (8 * s + k < 64) = true := decide_eq_true (by omega)
    rw [hlt64, Bool.true_and]
    by_cases hms : m = s
    · subst hms
      have hnot : (!decide (8 * m + k < 8 * m)) = true := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
      have hsub : 8 * m + k - 8 * m = k := by omega
      have hk64 : decide (k < 64) = true := decide_eq_true (by omega)
      simp [hnot, hsub, hk64]
    · by_cases hlt : s < m
      · have hd : decide (8 * s + k < 8 * m) = true := decide_eq_true (by omega)
        simp [hms, hd]
      · have hgt : m < s := by omega
        rw [BitVec.getLsbD_of_ge b (8 * s + k - 8 * m) (by omega)]
        simp [hms]
  have h0 : ∀ (b : BitVec 8) (s k : Nat), s < 8 → k < 8 →
      (b.setWidth 64).getLsbD (8 * s + k) = (decide (0 = s) && b.getLsbD k) := by
    intro b s k hs hk
    simpa using hshl b 0 s k (by omega) hs hk
  have hslot : ∀ (s : Nat), s < 8 →
      byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) s =
        match s with
        | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
        | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7 := by
    intro s hs
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    dsimp only [byteOfU64LE, packU64LE]
    rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and, BitVec.getLsbD_ushiftRight]
    simp only [BitVec.getLsbD_or,
      h0 x0 s k hs hk,
      show ((x1.setWidth 64 : BitVec 64) <<< 8).getLsbD (8 * s + k) = _ from
        hshl x1 1 s k (by omega) hs hk,
      show ((x2.setWidth 64 : BitVec 64) <<< 16).getLsbD (8 * s + k) = _ from
        hshl x2 2 s k (by omega) hs hk,
      show ((x3.setWidth 64 : BitVec 64) <<< 24).getLsbD (8 * s + k) = _ from
        hshl x3 3 s k (by omega) hs hk,
      show ((x4.setWidth 64 : BitVec 64) <<< 32).getLsbD (8 * s + k) = _ from
        hshl x4 4 s k (by omega) hs hk,
      show ((x5.setWidth 64 : BitVec 64) <<< 40).getLsbD (8 * s + k) = _ from
        hshl x5 5 s k (by omega) hs hk,
      show ((x6.setWidth 64 : BitVec 64) <<< 48).getLsbD (8 * s + k) = _ from
        hshl x6 6 s k (by omega) hs hk,
      show ((x7.setWidth 64 : BitVec 64) <<< 56).getLsbD (8 * s + k) = _ from
        hshl x7 7 s k (by omega) hs hk]
    rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals simp
  exact ⟨hslot 0 (by omega), hslot 1 (by omega), hslot 2 (by omega), hslot 3 (by omega),
    hslot 4 (by omega), hslot 5 (by omega), hslot 6 (by omega), hslot 7 (by omega)⟩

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
  have hs := AesBlock.ofWords64LE_toWords64LE s
  conv => rhs; rw [← hs]
  have hk8 : decide (k < 8) = true := decide_eq_true hk
  rcases c with _ | _ | _ | _ | _ <;> try omega
  · simp only [show 0 % 2 = 0 from rfl, show 0 / 2 = 0 from rfl, ↓reduceIte,
      Nat.add_zero, show 8 * (2 * r) = 16 * r by omega]
    rw [BitVec.getLsbD_or, spread32Word_getLsbD_even s.toWords64LE.1 r k hr hk,
        BitVec.getLsbD_shiftLeft]
    by_cases h0 : r = 0
    · subst h0; simp [hk8]
      dsimp only [AesBlock.ofWords64LE, AesBlock.atRCNat, AesBlock.getByteNat, byteOfU64LE]
      simp [BitVec.getLsbD_setWidth, hk8]
    · have hge8 : ¬(16 * r + k < 8) := by omega
      have hsub : 16 * r + k - 8 = 16 * (r - 1) + 8 + k := by omega
      rw [show (!decide (16 * r + k < 8)) = true by
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hge8,
          show decide (16 * r + k < 64) = true from decide_eq_true (by omega),
          Bool.true_and, Bool.true_and, hsub,
          spread32Word_getLsbD_odd s.toWords64LE.2 (r - 1) k (by omega) hk, Bool.or_false]
      rcases r with _ | _ | _ | _ | _ <;> try omega
      all_goals
        dsimp only [AesBlock.ofWords64LE, AesBlock.atRCNat, AesBlock.getByteNat, byteOfU64LE]
        simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk8]
  · simp only [show ¬(1 % 2 = 0) by omega, show 1 / 2 = 0 from rfl, ↓reduceIte,
      Nat.add_zero, show 8 * (2 * r) = 16 * r by omega]
    rw [BitVec.getLsbD_or, spread32Word_getLsbD_even (s.toWords64LE.1 >>> 32) r k hr hk,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases h0 : r = 0
    · subst h0; simp [hk8]
      dsimp only [AesBlock.ofWords64LE, AesBlock.atRCNat, AesBlock.getByteNat, byteOfU64LE]
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk8]
    · have hge8 : ¬(16 * r + k < 8) := by omega
      have hsub : 16 * r + k - 8 = 16 * (r - 1) + 8 + k := by omega
      rw [show (!decide (16 * r + k < 8)) = true by
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hge8,
          show decide (16 * r + k < 64) = true from decide_eq_true (by omega),
          Bool.true_and, Bool.true_and, hsub,
          spread32Word_getLsbD_odd (s.toWords64LE.2 >>> 32) (r - 1) k (by omega) hk, Bool.or_false]
      rcases r with _ | _ | _ | _ | _ <;> try omega
      all_goals
        dsimp only [AesBlock.ofWords64LE, AesBlock.atRCNat, AesBlock.getByteNat, byteOfU64LE]
        simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk8,
          show ∀ a b : Nat, 32 + (a + b) = (32 + a) + b by intros; omega]
  · simp only [show 2 % 2 = 0 from rfl, show 2 / 2 = 1 from rfl, ↓reduceIte,
      show 8 * (2 * r + 1) + k = 16 * r + 8 + k by omega]
    rw [BitVec.getLsbD_or, spread32Word_getLsbD_odd s.toWords64LE.1 r k hr hk, Bool.false_or,
        BitVec.getLsbD_shiftLeft,
        show decide (16 * r + 8 + k < 64) = true from decide_eq_true (by omega),
        show (!decide (16 * r + 8 + k < 8)) = true by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega,
        Bool.true_and, Bool.true_and,
        show 16 * r + 8 + k - 8 = 16 * r + k by omega,
        spread32Word_getLsbD_even s.toWords64LE.2 r k hr hk]
    rcases r with _ | _ | _ | _ | _ <;> try omega
    all_goals
      dsimp only [AesBlock.ofWords64LE, AesBlock.atRCNat, AesBlock.getByteNat, byteOfU64LE]
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk8]
  · simp only [show ¬(3 % 2 = 0) by omega, show 3 / 2 = 1 from rfl, ↓reduceIte,
      show 8 * (2 * r + 1) + k = 16 * r + 8 + k by omega]
    rw [BitVec.getLsbD_or, spread32Word_getLsbD_odd (s.toWords64LE.1 >>> 32) r k hr hk,
        Bool.false_or, BitVec.getLsbD_shiftLeft,
        show decide (16 * r + 8 + k < 64) = true from decide_eq_true (by omega),
        show (!decide (16 * r + 8 + k < 8)) = true by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega,
        Bool.true_and, Bool.true_and,
        show 16 * r + 8 + k - 8 = 16 * r + k by omega,
        spread32Word_getLsbD_even (s.toWords64LE.2 >>> 32) r k hr hk, BitVec.getLsbD_ushiftRight]
    rcases r with _ | _ | _ | _ | _ <;> try omega
    all_goals
      dsimp only [AesBlock.ofWords64LE, AesBlock.atRCNat, AesBlock.getByteNat, byteOfU64LE]
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk8,
        show ∀ a b : Nat, 32 + (a + b) = (32 + a) + b by intros; omega]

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
  rcases B with _ | _ | _ | _ | _ <;> try omega
  · have h := interleaveIn_getLsbD b0 r c k hr hc hk
    dsimp only at h
    rcases hc2 : c % 2 with _ | _ | _ <;> try omega
    · rw [hc2] at h; simpa [bsPlaneAt, blockAtNat] using h
    · rw [hc2] at h; simpa [bsPlaneAt, blockAtNat] using h
  · have h := interleaveIn_getLsbD b1 r c k hr hc hk
    dsimp only at h
    rcases hc2 : c % 2 with _ | _ | _ <;> try omega
    · rw [hc2] at h; simpa [bsPlaneAt, blockAtNat] using h
    · rw [hc2] at h; simpa [bsPlaneAt, blockAtNat] using h
  · have h := interleaveIn_getLsbD b2 r c k hr hc hk
    dsimp only at h
    rcases hc2 : c % 2 with _ | _ | _ <;> try omega
    · rw [hc2] at h; simpa [bsPlaneAt, blockAtNat] using h
    · rw [hc2] at h; simpa [bsPlaneAt, blockAtNat] using h
  · have h := interleaveIn_getLsbD b3 r c k hr hc hk
    dsimp only at h
    rcases hc2 : c % 2 with _ | _ | _ <;> try omega
    · rw [hc2] at h; simpa [bsPlaneAt, blockAtNat] using h
    · rw [hc2] at h; simpa [bsPlaneAt, blockAtNat] using h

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

theorem encode4Blocks_xor (a0 a1 a2 a3 b0 b1 b2 b3 : AesBlock) :
    encode4Blocks (addRoundKey a0 b0) (addRoundKey a1 b1)
      (addRoundKey a2 b2) (addRoundKey a3 b3) =
      (encode4Blocks a0 a1 a2 a3).xor (encode4Blocks b0 b1 b2 b3) := by
  apply bsWords_ext_coords
  intro B r c k hB hr hc hk
  have hplXor : ∀ (x y : BsWords),
      bsPlaneAt (x.xor y) k = bsPlaneAt x k ^^^ bsPlaneAt y k := by
    intro x y; rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
  rw [hplXor, BitVec.getLsbD_xor,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk]
  rcases B with _ | _ | _ | _ | _ <;> try omega
  all_goals
    rcases r with _ | _ | _ | _ | _ <;> try omega
    all_goals
      rcases c with _ | _ | _ | _ | _ <;> try omega
      all_goals simp [blockAtNat, addRoundKey, AesBlock.atRCNat, AesBlock.getByteNat]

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

private theorem packBits8_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : Nat) (hk : k < 8) :
    (packBits8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD k =
      match k with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl

@[expose] def bpSboxByte (x : BitVec 8) : BitVec 8 :=
  let m (k : Nat) : BitVec 64 := if x.getLsbD k then 0xffffffffffffffff#64 else 0#64
  let s := bpSboxWords ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7⟩
  packBits8 (s.q0.getLsbD 0) (s.q1.getLsbD 0) (s.q2.getLsbD 0) (s.q3.getLsbD 0)
    (s.q4.getLsbD 0) (s.q5.getLsbD 0) (s.q6.getLsbD 0) (s.q7.getLsbD 0)

/-- Exhaustive kernel verification (`256/256` bytes, `<= std3`) that the 115-gate Boyar-Peralta
circuit equals the algebraic NIST FIPS-197 S-box `aesAffine (gf256Inv x)`. -/
theorem bpSboxByte_eq_sbox (x : BitVec 8) : bpSboxByte x = sbox x := by
  have h256 : checkNatRange (fun n =>
      bpSboxByte (BitVec.ofNat 8 n) == sbox (BitVec.ofNat 8 n)) 256 = true := by t_kernel_rfl
  have hx := eq_of_beq (checkNatRange_sound h256 x.toNat x.isLt)
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hx

private theorem bpSboxWords_lane_eq (q : BsWords) (j : Nat) (hj : j < 64) (k : Nat) (hk : k < 8) :
    let m (i : Nat) : BitVec 64 :=
      if (bsPlaneAt q i).getLsbD j then 0xffffffffffffffff#64 else 0#64
    (bsPlaneAt (bpSboxWords q) k).getLsbD j =
      (bsPlaneAt (bpSboxWords ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7⟩) k).getLsbD 0 := by
  dsimp only
  have hm0 : (if q.q0.getLsbD j then (0xffffffffffffffff#64 : BitVec 64) else 0#64).getLsbD 0 =
      q.q0.getLsbD j := by cases q.q0.getLsbD j <;> rfl
  have hm1 : (if q.q1.getLsbD j then (0xffffffffffffffff#64 : BitVec 64) else 0#64).getLsbD 0 =
      q.q1.getLsbD j := by cases q.q1.getLsbD j <;> rfl
  have hm2 : (if q.q2.getLsbD j then (0xffffffffffffffff#64 : BitVec 64) else 0#64).getLsbD 0 =
      q.q2.getLsbD j := by cases q.q2.getLsbD j <;> rfl
  have hm3 : (if q.q3.getLsbD j then (0xffffffffffffffff#64 : BitVec 64) else 0#64).getLsbD 0 =
      q.q3.getLsbD j := by cases q.q3.getLsbD j <;> rfl
  have hm4 : (if q.q4.getLsbD j then (0xffffffffffffffff#64 : BitVec 64) else 0#64).getLsbD 0 =
      q.q4.getLsbD j := by cases q.q4.getLsbD j <;> rfl
  have hm5 : (if q.q5.getLsbD j then (0xffffffffffffffff#64 : BitVec 64) else 0#64).getLsbD 0 =
      q.q5.getLsbD j := by cases q.q5.getLsbD j <;> rfl
  have hm6 : (if q.q6.getLsbD j then (0xffffffffffffffff#64 : BitVec 64) else 0#64).getLsbD 0 =
      q.q6.getLsbD j := by cases q.q6.getLsbD j <;> rfl
  have hm7 : (if q.q7.getLsbD j then (0xffffffffffffffff#64 : BitVec 64) else 0#64).getLsbD 0 =
      q.q7.getLsbD j := by cases q.q7.getLsbD j <;> rfl
  have hdj : decide (j < 64) = true := decide_eq_true hj
  have hd0 : decide (0 < 64) = true := rfl
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals
    simp only [bsPlaneAt, bpSboxWords, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      BitVec.getLsbD_not, hdj, hd0, Bool.true_and]
    simp only [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]

/-- Bitsliced 115-gate `bpSboxWords` refines 4 parallel NIST FIPS-197 `subBytes` calls
(`<= std3`). -/
theorem bpSboxWords_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
    bpSboxWords (encode4Blocks b0 b1 b2 b3) =
      encode4Blocks (subBytes b0) (subBytes b1) (subBytes b2) (subBytes b3) := by
  apply bsWords_ext_coords
  intro B r c k hB hr hc hk
  rw [bpSboxWords_lane_eq (encode4Blocks b0 b1 b2 b3) (16 * r + 4 * c + B) (by omega) k hk,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk]
  have hsubAt : (blockAtNat (subBytes b0) (subBytes b1) (subBytes b2) (subBytes b3) B).atRCNat r c =
      sbox ((blockAtNat b0 b1 b2 b3 B).atRCNat r c) := by
    rcases B with _ | _ | _ | _ | _ <;> try omega
    all_goals
      rcases r with _ | _ | _ | _ | _ <;> try omega
      all_goals
        rcases c with _ | _ | _ | _ | _ <;> try omega
        all_goals rfl
  rw [hsubAt, ← bpSboxByte_eq_sbox, bpSboxByte, packBits8_getLsbD _ _ _ _ _ _ _ _ k hk]
  simp only [
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 0 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 1 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 2 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 3 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 4 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 5 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 6 hB hr hc (by omega),
    encode4Blocks_getLsbD b0 b1 b2 b3 B r c 7 hB hr hc (by omega)]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega

private theorem shiftRowsLane_mask (x mA mB mOut : BitVec 64) (shr shl : Nat)
    (hm : ((mA >>> shr) ||| (mB <<< shl)) &&& mOut = (mA >>> shr) ||| (mB <<< shl)) :
    ((x &&& mA) >>> shr) ||| ((x &&& mB) <<< shl) =
      (((x &&& mA) >>> shr) ||| ((x &&& mB) <<< shl)) &&& mOut :=
  bv_or_submask (bv_lshr_idem_mask _ _ shr (bv_and_idem x mA))
    (bv_shl_idem_mask _ _ shl (bv_and_idem x mB)) hm

private theorem shiftRowsWord_xor (a b : BitVec 64) :
    shiftRowsWord (a ^^^ b) = shiftRowsWord a ^^^ shiftRowsWord b := by
  let r1 (x : BitVec 64) :=
    ((x &&& 0x00000000fff00000#64) >>> 4) ||| ((x &&& 0x00000000000f0000#64) <<< 12)
  let r2 (x : BitVec 64) :=
    ((x &&& 0x0000ff0000000000#64) >>> 8) ||| ((x &&& 0x000000ff00000000#64) <<< 8)
  let r3 (x : BitVec 64) :=
    ((x &&& 0xf000000000000000#64) >>> 12) ||| ((x &&& 0x0fff000000000000#64) <<< 4)
  have m1 : ∀ x, r1 x = r1 x &&& 0x00000000ffff0000#64 :=
    fun x => shiftRowsLane_mask x _ _ _ 4 12 (by t_kernel_rfl)
  have m2 : ∀ x, r2 x = r2 x &&& 0x0000ffff00000000#64 :=
    fun x => shiftRowsLane_mask x _ _ _ 8 8 (by t_kernel_rfl)
  have m3 : ∀ x, r3 x = r3 x &&& 0xffff000000000000#64 :=
    fun x => shiftRowsLane_mask x _ _ _ 12 4 (by t_kernel_rfl)
  have m01 : ∀ x, ((x &&& 0x000000000000ffff#64) ||| r1 x) =
      ((x &&& 0x000000000000ffff#64) ||| r1 x) &&& 0x00000000ffffffff#64 :=
    fun x => bv_or_submask (bv_and_idem x 0x000000000000ffff#64) (m1 x) (by t_kernel_rfl)
  have m02 : ∀ x, (((x &&& 0x000000000000ffff#64) ||| r1 x) ||| r2 x) =
      (((x &&& 0x000000000000ffff#64) ||| r1 x) ||| r2 x) &&& 0x0000ffffffffffff#64 :=
    fun x => bv_or_submask (m01 x) (m2 x) (by t_kernel_rfl)
  have hr1 : r1 (a ^^^ b) = r1 a ^^^ r1 b := by
    dsimp only [r1]; simp only [bv_and_xor, bv_lshr_xor, bv_shl_xor]
    exact bv_or_disjoint_xor
      (bv_lshr_idem_mask _ _ 4 (bv_and_idem a _)) (bv_lshr_idem_mask _ _ 4 (bv_and_idem b _))
      (bv_shl_idem_mask _ _ 12 (bv_and_idem a _)) (bv_shl_idem_mask _ _ 12 (bv_and_idem b _))
      (by t_kernel_rfl)
  have hr2 : r2 (a ^^^ b) = r2 a ^^^ r2 b := by
    dsimp only [r2]; simp only [bv_and_xor, bv_lshr_xor, bv_shl_xor]
    exact bv_or_disjoint_xor
      (bv_lshr_idem_mask _ _ 8 (bv_and_idem a _)) (bv_lshr_idem_mask _ _ 8 (bv_and_idem b _))
      (bv_shl_idem_mask _ _ 8 (bv_and_idem a _)) (bv_shl_idem_mask _ _ 8 (bv_and_idem b _))
      (by t_kernel_rfl)
  have hr3 : r3 (a ^^^ b) = r3 a ^^^ r3 b := by
    dsimp only [r3]; simp only [bv_and_xor, bv_lshr_xor, bv_shl_xor]
    exact bv_or_disjoint_xor
      (bv_lshr_idem_mask _ _ 12 (bv_and_idem a _)) (bv_lshr_idem_mask _ _ 12 (bv_and_idem b _))
      (bv_shl_idem_mask _ _ 4 (bv_and_idem a _)) (bv_shl_idem_mask _ _ 4 (bv_and_idem b _))
      (by t_kernel_rfl)
  change (((a ^^^ b) &&& 0x000000000000ffff#64 ||| r1 (a ^^^ b)) ||| r2 (a ^^^ b)) |||
      r3 (a ^^^ b) =
    ((((a &&& 0x000000000000ffff#64) ||| r1 a) ||| r2 a) ||| r3 a) ^^^
    ((((b &&& 0x000000000000ffff#64) ||| r1 b) ||| r2 b) ||| r3 b)
  rw [bv_and_xor, hr1, hr2, hr3,
      bv_or_disjoint_xor (bv_and_idem a _) (bv_and_idem b _) (m1 a) (m1 b) (by t_kernel_rfl),
      bv_or_disjoint_xor (m01 a) (m01 b) (m2 a) (m2 b) (by t_kernel_rfl)]
  exact bv_or_disjoint_xor (m02 a) (m02 b) (m3 a) (m3 b) (by t_kernel_rfl)

private theorem shiftRowsWord_getLsbD (x : BitVec 64) (B r c : Nat)
    (hB : B < 4) (hr : r < 4) (hc : c < 4) :
    (shiftRowsWord x).getLsbD (16 * r + 4 * c + B) =
      x.getLsbD (16 * r + 4 * ((c + r) % 4) + B) := by
  have hchk : checkNatRange (fun i =>
      checkNatRange (fun B' =>
        checkNatRange (fun r' =>
          checkNatRange (fun c' =>
            (shiftRowsWord (bvBasis64 i)).getLsbD (16 * r' + 4 * c' + B') ==
              (bvBasis64 i).getLsbD (16 * r' + 4 * ((c' + r') % 4) + B')) 4) 4) 4) 64 =
      true := by t_kernel_rfl
  exact eq_of_linear64 false Bool.xor
    (fun v => (shiftRowsWord v).getLsbD (16 * r + 4 * c + B))
    (fun v => v.getLsbD (16 * r + 4 * ((c + r) % 4) + B))
    (by simp [show shiftRowsWord 0#64 = 0#64 by t_kernel_rfl]) (by simp)
    (fun a b => by rw [shiftRowsWord_xor, BitVec.getLsbD_xor])
    (fun a b => by rw [BitVec.getLsbD_xor])
    (fun i hi => by
      have h1 := checkNatRange_sound hchk i hi
      have h2 := checkNatRange_sound h1 B hB
      have h3 := checkNatRange_sound h2 r hr
      exact eq_of_beq (checkNatRange_sound h3 c hc)) x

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
  rcases B with _ | _ | _ | _ | _ <;> try omega
  all_goals
    rcases r with _ | _ | _ | _ | _ <;> try omega
    all_goals
      rcases c with _ | _ | _ | _ | _ <;> try omega
      all_goals rfl

private theorem rotr16_getLsbD (x : BitVec 64) (d B r c : Nat)
    (hd : d < 4) (hB : B < 4) (hr : r < 4) (hc : c < 4) :
    (x.rotateRight (16 * d)).getLsbD (16 * r + 4 * c + B) =
      x.getLsbD (16 * ((r + d) % 4) + 4 * c + B) := by
  rw [BitVec.getLsbD_rotateRight]
  rcases d with _ | _ | _ | _ | _ <;> try omega
  all_goals
    rcases r with _ | _ | _ | _ | _ <;> try omega
    all_goals
      change (if 16 * _ + 4 * c + B < 64 - (16 * _) % 64 then _ else _) = _
      split
      · congr 1; omega
      · rw [show decide (16 * _ + 4 * c + B < 64) = true from decide_eq_true (by omega),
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
  have h02 : ∀ x : BitVec 8, gf256Mul 0x02#8 x = xtime x := by
    intro x
    have hc : checkNatRange (fun n =>
        gf256Mul 0x02#8 (BitVec.ofNat 8 n) == xtime (BitVec.ofNat 8 n)) 256 = true := by
      t_kernel_rfl
    have hx := eq_of_beq (checkNatRange_sound hc x.toNat x.isLt)
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hx
  have h03 : ∀ x : BitVec 8, gf256Mul 0x03#8 x = xtime x ^^^ x := by
    intro x
    have hc : checkNatRange (fun n =>
        gf256Mul 0x03#8 (BitVec.ofNat 8 n) ==
          (xtime (BitVec.ofNat 8 n) ^^^ BitVec.ofNat 8 n)) 256 = true := by t_kernel_rfl
    have hx := eq_of_beq (checkNatRange_sound hc x.toNat x.isLt)
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hx
  have hxt : ∀ d : BitVec 8,
      packBits8 (d.getLsbD 7) (d.getLsbD 0 ^^ d.getLsbD 7) (d.getLsbD 1)
        (d.getLsbD 2 ^^ d.getLsbD 7) (d.getLsbD 3 ^^ d.getLsbD 7)
        (d.getLsbD 4) (d.getLsbD 5) (d.getLsbD 6) = xtime d := by
    intro d
    have hc : checkNatRange (fun n =>
        let b := BitVec.ofNat 8 n
        packBits8 (b.getLsbD 7) (b.getLsbD 0 ^^ b.getLsbD 7) (b.getLsbD 1)
          (b.getLsbD 2 ^^ b.getLsbD 7) (b.getLsbD 3 ^^ b.getLsbD 7)
          (b.getLsbD 4) (b.getLsbD 5) (b.getLsbD 6) == xtime b) 256 = true := by t_kernel_rfl
    have hx := eq_of_beq (checkNatRange_sound hc d.toNat d.isLt)
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hx
  have hxtx : xtime (a0 ^^^ a1) = xtime a0 ^^^ xtime a1 := by
    dsimp only [xtime]; rw [BitVec.getLsbD_xor, bv_shl_xor]
    cases a0.getLsbD 7 <;> cases a1.getLsbD 7
    · simp
    · simp [BitVec.xor_assoc]
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      change ((a0 <<< 1 ^^^ a1 <<< 1) ^^^ 0x1b#8).getLsbD i =
        (((a0 <<< 1 ^^^ 0x1b#8) ^^^ (a1 <<< 1)).getLsbD i)
      simp only [BitVec.getLsbD_xor]
      cases (a0 <<< 1).getLsbD i <;> cases (a1 <<< 1).getLsbD i <;>
        cases (0x1b#8 : BitVec 8).getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      change (a0 <<< 1 ^^^ a1 <<< 1).getLsbD i =
        (((a0 <<< 1 ^^^ 0x1b#8) ^^^ (a1 <<< 1 ^^^ 0x1b#8)).getLsbD i)
      simp only [BitVec.getLsbD_xor]
      cases (a0 <<< 1).getLsbD i <;> cases (a1 <<< 1).getLsbD i <;>
        cases (0x1b#8 : BitVec 8).getLsbD i <;> rfl
  rw [h02, h03]
  have hcomb : xtime a0 ^^^ (xtime a1 ^^^ a1) ^^^ a2 ^^^ a3 =
      xtime (a0 ^^^ a1) ^^^ a1 ^^^ a2 ^^^ a3 := by
    rw [hxtx, BitVec.xor_assoc (xtime a0) (xtime a1) a1]
  rw [hcomb, ← hxt (a0 ^^^ a1)]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_xor, packBits8_getLsbD _ _ _ _ _ _ _ _ k hk]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals simp only [Bool.xor_assoc]

private theorem bv8_xor_rot1 (a b c d : BitVec 8) :
    a ^^^ b ^^^ c ^^^ d = b ^^^ c ^^^ d ^^^ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem bv8_xor_rot2 (a b c d : BitVec 8) :
    a ^^^ b ^^^ c ^^^ d = c ^^^ d ^^^ a ^^^ b := by
  rw [bv8_xor_rot1, bv8_xor_rot1]

private theorem bv8_xor_rot3 (a b c d : BitVec 8) :
    a ^^^ b ^^^ c ^^^ d = d ^^^ a ^^^ b ^^^ c := by
  rw [bv8_xor_rot2, bv8_xor_rot1]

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
      dsimp only [mixColumns, mixColumn, AesBlock.atRCNat, AesBlock.getByteNat]
      first | rfl | exact bv8_xor_rot1 _ _ _ _ | exact bv8_xor_rot2 _ _ _ _ |
        exact bv8_xor_rot3 _ _ _ _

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
    have hbas : checkNatRange (fun i =>
        packU64LE (byteOfU64LE (bvBasis64 i) 0) (byteOfU64LE (bvBasis64 i) 1)
          (byteOfU64LE (bvBasis64 i) 2) (byteOfU64LE (bvBasis64 i) 3)
          (byteOfU64LE (bvBasis64 i) 4) (byteOfU64LE (bvBasis64 i) 5)
          (byteOfU64LE (bvBasis64 i) 6) (byteOfU64LE (bvBasis64 i) 7) ==
        bvBasis64 i) 64 = true := by t_kernel_rfl
    have hlin : ∀ a b : BitVec 64,
        (packU64LE (byteOfU64LE (a ^^^ b) 0) (byteOfU64LE (a ^^^ b) 1)
          (byteOfU64LE (a ^^^ b) 2) (byteOfU64LE (a ^^^ b) 3)
          (byteOfU64LE (a ^^^ b) 4) (byteOfU64LE (a ^^^ b) 5)
          (byteOfU64LE (a ^^^ b) 6) (byteOfU64LE (a ^^^ b) 7)).getLsbD j =
        ((packU64LE (byteOfU64LE a 0) (byteOfU64LE a 1) (byteOfU64LE a 2) (byteOfU64LE a 3)
          (byteOfU64LE a 4) (byteOfU64LE a 5) (byteOfU64LE a 6) (byteOfU64LE a 7)).getLsbD j ^^
         (packU64LE (byteOfU64LE b 0) (byteOfU64LE b 1) (byteOfU64LE b 2) (byteOfU64LE b 3)
          (byteOfU64LE b 4) (byteOfU64LE b 5) (byteOfU64LE b 6) (byteOfU64LE b 7)).getLsbD j) := by
      intro a b
      have hslot : ∀ u : BitVec 64,
          (packU64LE (byteOfU64LE u 0) (byteOfU64LE u 1) (byteOfU64LE u 2) (byteOfU64LE u 3)
            (byteOfU64LE u 4) (byteOfU64LE u 5) (byteOfU64LE u 6) (byteOfU64LE u 7)).getLsbD j =
          (byteOfU64LE u (j / 8)).getLsbD (j % 8) := by
        intro u
        have hdiv : j / 8 < 8 := by omega
        have hmod : j % 8 < 8 := by omega
        have h8 := byteOfU64LE_packU64LE (byteOfU64LE u 0) (byteOfU64LE u 1)
          (byteOfU64LE u 2) (byteOfU64LE u 3) (byteOfU64LE u 4) (byteOfU64LE u 5)
          (byteOfU64LE u 6) (byteOfU64LE u 7)
        have hjEq : j = 8 * (j / 8) + (j % 8) := by omega
        have hread : ∀ p : BitVec 64,
            (byteOfU64LE p (j / 8)).getLsbD (j % 8) = p.getLsbD j := by
          intro p; dsimp only [byteOfU64LE]
          rw [BitVec.getLsbD_setWidth, decide_eq_true hmod, Bool.true_and,
              BitVec.getLsbD_ushiftRight, ← hjEq]
        rw [← hread]
        rcases hq : j / 8 with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
        · rw [h8.1]
        · rw [h8.2.1]
        · rw [h8.2.2.1]
        · rw [h8.2.2.2.1]
        · rw [h8.2.2.2.2.1]
        · rw [h8.2.2.2.2.2.1]
        · rw [h8.2.2.2.2.2.2.1]
        · rw [h8.2.2.2.2.2.2.2]
      rw [hslot (a ^^^ b), hslot a, hslot b]
      dsimp only [byteOfU64LE]
      rw [bv_lshr_xor, bv_setWidth_xor, BitVec.getLsbD_xor]
    exact eq_of_linear64 false Bool.xor
      (fun u => (packU64LE (byteOfU64LE u 0) (byteOfU64LE u 1) (byteOfU64LE u 2) (byteOfU64LE u 3)
        (byteOfU64LE u 4) (byteOfU64LE u 5) (byteOfU64LE u 6) (byteOfU64LE u 7)).getLsbD j)
      (fun u => u.getLsbD j)
      (by simp [show packU64LE 0#8 0#8 0#8 0#8 0#8 0#8 0#8 0#8 = 0#64 by t_kernel_rfl,
        show ∀ k, byteOfU64LE 0#64 k = 0#8 by intro k; simp [byteOfU64LE]])
      (by simp)
      hlin
      (fun a b => by rw [BitVec.getLsbD_xor])
      (fun i hi => congrArg (·.getLsbD j) (eq_of_beq (checkNatRange_sound hbas i hi))) w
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
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : decide (i < 64) = true := decide_eq_true hi
  have hshl32 : ∀ (u : BitVec 8) (m : Nat), m < 4 → i < 32 →
      ((u.setWidth 64) <<< (8 * m)).getLsbD i = ((u.setWidth 32) <<< (8 * m)).getLsbD i := by
    intro u m _ h32
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    have hd64 : decide (i < 64) = true := decide_eq_true hi
    have hd32 : decide (i < 32) = true := decide_eq_true h32
    have hsub64 : decide (i - 8 * m < 64) = true := decide_eq_true (by omega)
    have hsub32 : decide (i - 8 * m < 32) = true := decide_eq_true (by omega)
    simp [hd64, hd32, hsub64, hsub32]
  have hhigh : ∀ (u : BitVec 8) (m : Nat), 4 ≤ m → i < 32 →
      ((u.setWidth 64) <<< (8 * m)).getLsbD i = false := by
    intro u m hm h32
    rw [BitVec.getLsbD_shiftLeft]
    have hd : decide (i < 8 * m) = true := decide_eq_true (by omega)
    simp [hd]
  by_cases h32 : i < 32
  · have hm : (0x00000000ffffffff#64 : BitVec 64).getLsbD i = true := by
      have hchk : checkNatRange (fun j =>
          decide (32 ≤ j) || (0x00000000ffffffff#64 : BitVec 64).getLsbD j) 64 = true := by
        t_kernel_rfl
      have h1 := checkNatRange_sound hchk i hi
      have hf : decide (32 ≤ i) = false := decide_eq_false (by omega)
      simpa [hf] using h1
    rw [BitVec.getLsbD_and, hm, Bool.and_true, BitVec.getLsbD_setWidth, hi64, Bool.true_and]
    dsimp only [packU64LE, packU32LE]
    simp only [BitVec.getLsbD_or,
      show (a.setWidth 64 : BitVec 64).getLsbD i = (a.setWidth 32).getLsbD i by
        simpa using hshl32 a 0 (by omega) h32,
      show ((b.setWidth 64 : BitVec 64) <<< 8).getLsbD i = _ from hshl32 b 1 (by omega) h32,
      show ((c.setWidth 64 : BitVec 64) <<< 16).getLsbD i = _ from hshl32 c 2 (by omega) h32,
      show ((d.setWidth 64 : BitVec 64) <<< 24).getLsbD i = _ from hshl32 d 3 (by omega) h32,
      show ((e0.setWidth 64 : BitVec 64) <<< 32).getLsbD i = false from hhigh e0 4 (by omega) h32,
      show ((e1.setWidth 64 : BitVec 64) <<< 40).getLsbD i = false from hhigh e1 5 (by omega) h32,
      show ((e2.setWidth 64 : BitVec 64) <<< 48).getLsbD i = false from hhigh e2 6 (by omega) h32,
      show ((e3.setWidth 64 : BitVec 64) <<< 56).getLsbD i = false from hhigh e3 7 (by omega) h32,
      Bool.or_false]
  · have hm : (0x00000000ffffffff#64 : BitVec 64).getLsbD i = false := by
      have hchk : checkNatRange (fun j =>
          decide (j < 32) || !(0x00000000ffffffff#64 : BitVec 64).getLsbD j) 64 = true := by
        t_kernel_rfl
      have h1 := checkNatRange_sound hchk i hi
      have hf : decide (i < 32) = false := decide_eq_false h32
      simpa [hf] using h1
    rw [BitVec.getLsbD_and, hm, Bool.and_false, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_of_ge (packU32LE a b c d) i (by omega), Bool.and_false]

private theorem byteOfU64LE_low32 (w : BitVec 64) (s : Nat) (hs : s < 4) :
    byteOfU64LE (w &&& 0x00000000ffffffff#64) s = byteOfU32LE (w.setWidth 32) s := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk8 : decide (k < 8) = true := decide_eq_true hk
  have hsk : 8 * s + k < 32 := by omega
  have hd32 : decide (8 * s + k < 32) = true := decide_eq_true hsk
  have hm : (0x00000000ffffffff#64 : BitVec 64).getLsbD (8 * s + k) = true := by
    have hchk : checkNatRange (fun j =>
        decide (32 ≤ j) || (0x00000000ffffffff#64 : BitVec 64).getLsbD j) 64 = true := by
      t_kernel_rfl
    have h1 := checkNatRange_sound hchk (8 * s + k) (by omega)
    have hf : decide (32 ≤ 8 * s + k) = false := decide_eq_false (by omega)
    simpa [hf] using h1
  simp [byteOfU64LE, byteOfU32LE, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and, hk8, hd32, hm]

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

theorem bswapBits64_eq_bswap64 (x : BitVec 64) : bswapBits x = bswap64 x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hbas : checkNatRange (fun i =>
      bswapBits (bvBasis64 i) == bswap64 (bvBasis64 i)) 64 = true := by t_kernel_rfl
  have hb1 : ∀ a b : BitVec 64,
      (bswapBits (a ^^^ b)).getLsbD j = ((bswapBits a).getLsbD j ^^ (bswapBits b).getLsbD j) := by
    intro a b
    simp only [bswapBits, bswapBits.go, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and,
      BitVec.getLsbD_cast, BitVec.getLsbD_append]
    repeat (split <;> try (simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor,
      Bool.and_xor_distrib_left]; done))
    omega
  have hb2 : ∀ a b : BitVec 64,
      (bswap64 (a ^^^ b)).getLsbD j = ((bswap64 a).getLsbD j ^^ (bswap64 b).getLsbD j) := by
    intro a b
    have hslot : ∀ u : BitVec 64,
        (bswap64 u).getLsbD j = (byteOfU64LE u (7 - j / 8)).getLsbD (j % 8) := by
      intro u; dsimp only [bswap64]
      have h8 := byteOfU64LE_packU64LE (byteOfU64LE u 7) (byteOfU64LE u 6)
        (byteOfU64LE u 5) (byteOfU64LE u 4) (byteOfU64LE u 3) (byteOfU64LE u 2)
        (byteOfU64LE u 1) (byteOfU64LE u 0)
      have hmod : j % 8 < 8 := by omega
      have hjEq : j = 8 * (j / 8) + (j % 8) := by omega
      have hread : ∀ p : BitVec 64,
          (byteOfU64LE p (j / 8)).getLsbD (j % 8) = p.getLsbD j := by
        intro p; dsimp only [byteOfU64LE]
        rw [BitVec.getLsbD_setWidth, decide_eq_true hmod, Bool.true_and,
            BitVec.getLsbD_ushiftRight, ← hjEq]
      rw [← hread]
      rcases hq : j / 8 with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
      · rw [h8.1]
      · rw [h8.2.1]
      · rw [h8.2.2.1]
      · rw [h8.2.2.2.1]
      · rw [h8.2.2.2.2.1]
      · rw [h8.2.2.2.2.2.1]
      · rw [h8.2.2.2.2.2.2.1]
      · rw [h8.2.2.2.2.2.2.2]
    rw [hslot (a ^^^ b), hslot a, hslot b]
    dsimp only [byteOfU64LE]
    rw [bv_lshr_xor, bv_setWidth_xor, BitVec.getLsbD_xor]
  exact eq_of_linear64 false Bool.xor
    (fun u => (bswapBits u).getLsbD j) (fun u => (bswap64 u).getLsbD j)
    (by simp [show bswapBits 0#64 = 0#64 by t_kernel_rfl])
    (by simp [show bswap64 0#64 = 0#64 by t_kernel_rfl])
    hb1 hb2 (fun i hi => congrArg (·.getLsbD j) (eq_of_beq (checkNatRange_sound hbas i hi))) x

private theorem neg_ushiftRight63 (x : BitVec 64) :
    -(x >>> 63) = if x.getLsbD 63 then 0xffffffffffffffff#64 else 0#64 := by
  have hlt : (x >>> 63).toNat < 2 := by
    rw [BitVec.toNat_ushiftRight]; have := x.isLt; omega
  have h0 : x.getLsbD 63 = (x >>> 63).getLsbD 0 := by
    rw [BitVec.getLsbD_ushiftRight]
  rw [h0]
  by_cases h1 : (x >>> 63).toNat = 1
  · have hx1 : x >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
    rw [hx1]; rfl
  · have hz : (x >>> 63).toNat = 0 := by omega
    have hx0 : x >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hz)
    rw [hx0]; rfl

private theorem neg_and_one64 (x : BitVec 64) :
    -(x &&& 1#64) = if x.getLsbD 0 then 0xffffffffffffffff#64 else 0#64 := by
  have hlt : (x &&& 1#64).toNat < 2 := by
    have : (x &&& 1#64).toNat = x.toNat % 2 := by
      change (x.toNat &&& 1) = x.toNat % 2; rw [Nat.and_one_is_mod]
    omega
  have h0 : x.getLsbD 0 = (x &&& 1#64).getLsbD 0 := by
    rw [BitVec.getLsbD_and]; simp
  rw [h0]
  by_cases h1 : (x &&& 1#64).toNat = 1
  · have hx1 : x &&& 1#64 = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
    rw [hx1]; rfl
  · have hz : (x &&& 1#64).toNat = 0 := by omega
    have hx0 : x &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hz)
    rw [hx0]; rfl

/-- Branchless `gf128StepWords` refines NIST SP 800-38D §6.3 Algorithm 1 `gf128Step` (`<= std3`). -/
theorem gf128StepWords_eq_spec (x v z : GhashBlock) :
    gf128StepWords x.hi x.lo v.hi v.lo z.hi z.lo =
      let (x', v', z') := gf128Step x v z
      (x'.hi, x'.lo, v'.hi, v'.lo, z'.hi, z'.lo) := by
  dsimp only [gf128StepWords, gf128Step, GhashBlock.xor, ghashPolyHi]
  rw [neg_ushiftRight63, neg_and_one64]
  have hones : ∀ u : BitVec 64, u &&& 0xffffffffffffffff#64 = u := by
    intro u; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
    rw [this, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]; simp [hi]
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
  rcases hx with rfl | h1
  · exact absurd rfl ha
  · exact h1

/-- `gf256Inv` is the two-sided multiplicative inverse over $\text{GF}(2^8)$ (`<= std3`). -/
theorem gf256Inv_mul_left (a : BitVec 8) (ha : a ≠ 0#8) :
    gf256Mul (gf256Inv a) a = 1#8 := by
  have hc : checkNatRange (fun n =>
      let b := BitVec.ofNat 8 n
      (b == 0#8) || (gf256Mul (gf256Inv b) b == 1#8)) 256 = true := by t_kernel_rfl
  have hx := checkNatRange_sound hc a.toNat a.isLt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with rfl | h1
  · exact absurd rfl ha
  · exact h1

end LeanQbe.T.Examples.Crypto.AesBitsliced

end
