/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesBitsliced.Program
import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.FlatLemmas

/-!
# Bitsliced AES & GHASH Word-Level Algebraic Equivalence Proofs (`AesBitsliced.Algebra`, `<= std3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.AesBitsliced

open LeanQbe.T

/-! ## 1. Public Definitions & Finite-Domain Kernel Checkers -/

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
  let (l0, h0) := b0.toWords64LE; let (l1, h1) := b1.toWords64LE
  let (l2, h2) := b2.toWords64LE; let (l3, h3) := b3.toWords64LE
  ⟨l0, h0, l1, h1, l2, h2, l3, h3⟩

/-- Canonical bitsliced encoding of 4 parallel 16-byte AES blocks into 8 64-bit bit-planes. -/
@[expose] public def encode4Blocks (b0 b1 b2 b3 : AesBlock) : BsWords :=
  pack4Bs (blocks4ToBs b0 b1 b2 b3)
private def checkNatRange (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => p i && checkNatRange p i
private theorem checkNatRange_sound {p : Nat → Bool} :
    ∀ {n : Nat}, checkNatRange p n = true → ∀ i < n, p i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    rw [checkNatRange, Bool.and_eq_true] at h
    by_cases heq : i = n
    · subst heq; exact h.1
    · exact checkNatRange_sound h.2 i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) heq)
private theorem bv8_all_eq {f g : BitVec 8 → BitVec 8}
    (hc : checkNatRange (fun n => f (BitVec.ofNat 8 n) == g (BitVec.ofNat 8 n)) 256 = true)
    (x : BitVec 8) : f x = g x := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    eq_of_beq (checkNatRange_sound hc x.toNat x.isLt)
private theorem nat_forall_eq {n : Nat} {f g : Nat → Nat}
    (hc : checkNatRange (fun i => f i == g i) n = true) (i : Nat) (hi : i < n) : f i = g i :=
  eq_of_beq (checkNatRange_sound hc i hi)
private theorem nat_forall_lt {n : Nat} {f g : Nat → Nat}
    (hc : checkNatRange (fun i => decide (f i < g i)) n = true) (i : Nat) (hi : i < n) :
    f i < g i := of_decide_eq_true (checkNatRange_sound hc i hi)
private theorem nat_forall_prop {n : Nat} {p : Nat → Prop} [DecidablePred p]
    (hc : checkNatRange (fun i => decide (p i)) n = true) (i : Nat) (hi : i < n) : p i :=
  of_decide_eq_true (checkNatRange_sound hc i hi)
private theorem not_add_lt {n k : Nat} (h : n + k < k) : False :=
  Nat.not_lt_of_ge (Nat.le_add_left k n) h
private theorem mul_add_lt {k m a b : Nat} (ha : a < m) (hb : b < k) : k * a + b < k * m := by
  have h1 : k * a + b < k * a + k := Nat.add_lt_add_left hb (k * a)
  rw [← Nat.mul_succ] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left k (Nat.succ_le_of_lt ha))
private theorem mul_add_div_eq {k a b : Nat} (hb : b < k) : (k * a + b) / k = a := by
  rw [Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le b) hb), Nat.div_eq_of_lt hb, Nat.add_zero]
private theorem mul_add_mod_eq {k a b : Nat} (hb : b < k) : (k * a + b) % k = b := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
private theorem coord_lt64 {B r c : Nat} (hB : B < 4) (hr : r < 4) (hc : c < 4) :
    16 * r + 4 * c + B < 64 := by
  rw [Nat.add_assoc]; exact mul_add_lt (k := 16) (m := 4) hr (mul_add_lt (k := 4) (m := 4) hc hB)
private theorem coord_decompose {B r c : Nat} (hB : B < 4) (hc : c < 4) :
    (16 * r + 4 * c + B) / 16 = r ∧ ((16 * r + 4 * c + B) / 4) % 4 = c ∧
    (16 * r + 4 * c + B) % 4 = B := by
  have h1 : 4 * c + B < 16 := mul_add_lt (k := 4) (m := 4) hc hB
  have h4 : 16 * r + 4 * c + B = 4 * (4 * r + c) + B := by rw [Nat.mul_add, ← Nat.mul_assoc]
  exact ⟨by rw [Nat.add_assoc, mul_add_div_eq h1],
    by rw [h4, mul_add_div_eq hB, mul_add_mod_eq hc], by rw [h4, mul_add_mod_eq hB]⟩
private theorem bsWords_ext_planes {p q : BsWords}
    (h : ∀ k < 8, bsPlaneAt p k = bsPlaneAt q k) : p = q := by
  rcases p with ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩; rcases q with ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
  have e0 := h 0 (by decide); have e1 := h 1 (by decide)
  have e2 := h 2 (by decide); have e3 := h 3 (by decide)
  have e4 := h 4 (by decide); have e5 := h 5 (by decide)
  have e6 := h 6 (by decide); have e7 := h 7 (by decide)
  dsimp only [bsPlaneAt] at e0 e1 e2 e3 e4 e5 e6 e7; subst e0 e1 e2 e3 e4 e5 e6 e7; rfl
private def bvBasis64 (i : Nat) : BitVec 64 := 1#64 <<< i
private theorem bvBasis_getLsbD {w : Nat} (i j : Nat) (hj : j < w) :
    ((BitVec.ofNat w 1) <<< i).getLsbD j = decide (j = i) := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hj, Bool.true_and]
  by_cases hlt : j < i
  · rw [decide_eq_true hlt, Bool.not_true, Bool.false_and, decide_eq_false (Nat.ne_of_lt hlt)]
  · rw [decide_eq_false hlt, Bool.not_false, Bool.true_and]
    by_cases heq : j = i
    · subst heq; rw [Nat.sub_self, decide_eq_true rfl, BitVec.getLsbD_ofNat]
      simp [Nat.lt_of_le_of_lt (Nat.zero_le j) hj]
    · have hpos := Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
      rw [decide_eq_false heq]
      cases hd : j - i with
      | zero => exact absurd hd (Nat.ne_of_gt hpos)
      | succ k => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
private def orPrefix64 (x : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 => orPrefix64 x n ||| (if x.getLsbD n then bvBasis64 n else 0#64)
private theorem orPrefix64_getLsbD (x : BitVec 64) :
    ∀ n j, j < 64 → (orPrefix64 x n).getLsbD j = (decide (j < n) && x.getLsbD j)
  | 0, _, _ => by simp [orPrefix64]
  | n + 1, j, hj => by
    rw [orPrefix64, BitVec.getLsbD_or, orPrefix64_getLsbD x n j hj]
    have hbas : (bvBasis64 n).getLsbD j = decide (j = n) := bvBasis_getLsbD n j hj
    by_cases hjn : j < n
    · cases x.getLsbD n <;> simp [hjn, Nat.lt_succ_of_lt hjn, hbas, Nat.ne_of_lt hjn]
    · by_cases heq : j = n
      · subst heq; cases hx : x.getLsbD j <;> simp [hbas]
      · have hge : ¬(j < n + 1) := fun h =>
          heq (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.le_of_not_lt hjn))
        cases x.getLsbD n <;> simp [hjn, hge, hbas, heq]
private theorem or_linear_getLsbD (f : BitVec 64 → BitVec 64) (src : Nat → Option Nat)
    (h0 : f 0#64 = 0#64) (hor : ∀ a b, f (a ||| b) = f a ||| f b)
    (hbas : checkNatRange (fun i =>
      checkNatRange (fun j =>
        (f (bvBasis64 i)).getLsbD j == decide (src j = some i)) 64) 64 = true)
    (x : BitVec 64) (j : Nat) (hj : j < 64) :
    (f x).getLsbD j = match src j with | some i => x.getLsbD i | none => false := by
  have hind : ∀ n ≤ 64, (f (orPrefix64 x n)).getLsbD j =
      match src j with | some i => decide (i < n) && x.getLsbD i | none => false := by
    intro n hn; induction n with
    | zero => rw [orPrefix64, h0, BitVec.getLsbD_zero]; cases src j <;> rfl
    | succ n ih =>
      rw [orPrefix64, hor, BitVec.getLsbD_or, ih (Nat.le_of_succ_le hn)]
      have hterm : (f (if x.getLsbD n then bvBasis64 n else 0#64)).getLsbD j =
          (decide (src j = some n) && x.getLsbD n) := by
        cases x.getLsbD n
        · simp [h0]
        · simpa using eq_of_beq (checkNatRange_sound
            (checkNatRange_sound hbas n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)) j hj)
      rw [hterm]
      cases src j with
      | none => simp
      | some i =>
        by_cases hin : i < n
        · simp [hin, Nat.lt_succ_of_lt hin, Nat.ne_of_lt hin]
        · by_cases heq : i = n
          · subst heq; simp
          · have hge : ¬(i < n + 1) := fun h =>
              heq (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.le_of_not_lt hin))
            simp [hin, hge, heq]
  have h64 := hind 64 (Nat.le_refl 64)
  have hpx : orPrefix64 x 64 = x := BitVec.eq_of_getLsbD_eq fun k hk => by
    rw [orPrefix64_getLsbD x 64 k hk, decide_eq_true hk, Bool.true_and]
  rw [hpx] at h64; rw [h64]
  cases src j with
  | none => rfl
  | some i =>
    dsimp only; by_cases hi : i < 64
    · rw [decide_eq_true hi, Bool.true_and]
    · rw [decide_eq_false hi, Bool.false_and, BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt hi)]
private theorem mask32_getLsbD (j : Nat) :
    (0x00000000ffffffff#64 : BitVec 64).getLsbD j = decide (j < 32) := by
  by_cases hj : j < 64
  · exact eq_of_beq (checkNatRange_sound (p := fun i =>
      (0x00000000ffffffff#64 : BitVec 64).getLsbD i == decide (i < 32)) (by t_kernel_rfl) j hj)
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hj),
      decide_eq_false (fun h => hj (Nat.lt_trans h (by decide)))]
public theorem mask32_ofNat_getLsbD (j : Nat) :
    (0x00000000ffffffff : BitVec 64).getLsbD j = decide (j < 32) := mask32_getLsbD j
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
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]
  by_cases hs : j / 8 = s
  · have hdm : 8 * s + j % 8 = j := by rw [← hs]; exact Nat.div_add_mod j 8
    have hle : 8 * s ≤ j := hdm ▸ Nat.le_add_right (8 * s) (j % 8)
    rw [ite_eq_left hs, decide_eq_false (Nat.not_lt_of_ge hle), Bool.not_false, Bool.true_and,
      Nat.sub_eq_of_eq_add (by rw [Nat.add_comm, hdm]),
      decide_eq_true (Nat.lt_of_le_of_lt (Nat.mod_le j 8) hj), Bool.true_and]
  · rw [ite_eq_right hs]; by_cases hlt : j < 8 * s
    · rw [decide_eq_true hlt, Bool.not_true, Bool.false_and]
    · have hle := Nat.le_of_not_lt hlt
      rcases Nat.lt_or_ge (j - 8 * s) 8 with hlt8 | hge8
      · have hlt' : j < 8 * (s + 1) := by
          have := Nat.add_lt_add_left hlt8 (8 * s)
          rwa [Nat.add_sub_of_le hle, ← Nat.mul_succ] at this
        have h1 : s ≤ j / 8 := by
          have := Nat.div_le_div_right (c := 8) hle
          rwa [Nat.mul_div_right s (by decide : 0 < 8)] at this
        have h2 : j / 8 < s + 1 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr
          (by rw [Nat.mul_comm]; exact hlt')
        exact absurd (Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1) hs
      · rw [BitVec.getLsbD_of_ge x (j - 8 * s) hge8, Bool.and_false, Bool.and_false]
private theorem getLsbD_setWidth_u8_byte {n : Nat} (x : BitVec 8) (j : Nat) (hj : j < n) :
    (x.setWidth n).getLsbD j = if j / 8 = 0 then x.getLsbD (j % 8) else false := by
  simpa only [Nat.mul_zero, BitVec.shiftLeft_zero] using getLsbD_shl_u8_byte (n := n) x 0 j hj
private theorem or4_select (f0 f1 f2 f3 : Bool) : ∀ d, d < 4 →
    ((if d = 0 then f0 else false) || (if d = 1 then f1 else false) ||
     (if d = 2 then f2 else false) || (if d = 3 then f3 else false)) =
      match d with | 0 => f0 | 1 => f1 | 2 => f2 | _ => f3 := fun d hd => by
  rcases d with _ | _ | _ | _ | d <;> first | exact (not_add_lt hd).elim | simp
private theorem or8_select (f0 f1 f2 f3 f4 f5 f6 f7 : Bool) : ∀ d, d < 8 →
    ((if d = 0 then f0 else false) || (if d = 1 then f1 else false) ||
     (if d = 2 then f2 else false) || (if d = 3 then f3 else false) ||
     (if d = 4 then f4 else false) || (if d = 5 then f5 else false) ||
     (if d = 6 then f6 else false) || (if d = 7 then f7 else false)) =
      match d with
      | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4 | 5 => f5 | 6 => f6 | _ => f7 :=
  fun d hd => by
    rcases d with _ | _ | _ | _ | _ | _ | _ | _ | d <;> first | exact (not_add_lt hd).elim | simp
public theorem packU32LE_getLsbD (b0 b1 b2 b3 : BitVec 8) (j : Nat) (hj : j < 32) :
    (packU32LE b0 b1 b2 b3).getLsbD j =
      match j / 8 with
      | 0 => b0.getLsbD (j % 8) | 1 => b1.getLsbD (j % 8)
      | 2 => b2.getLsbD (j % 8) | _ => b3.getLsbD (j % 8) := by
  dsimp only [packU32LE]
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    getLsbD_setWidth_u8_byte b0 j hj,
    getLsbD_shl_u8_byte b1 1 j hj, getLsbD_shl_u8_byte b2 2 j hj, getLsbD_shl_u8_byte b3 3 j hj]
  exact or4_select _ _ _ _ (j / 8)
    (nat_forall_lt (f := (· / 8)) (g := fun _ => 4) (by t_kernel_rfl) j hj)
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
  exact or8_select _ _ _ _ _ _ _ _ (j / 8)
    (nat_forall_lt (f := (· / 8)) (g := fun _ => 8) (by t_kernel_rfl) j hj)
public theorem pack2U32Word_getLsbD (w0 w1 : BitVec 64) (j : Nat) (hj : j < 64) :
    (pack2U32Word w0 w1).getLsbD j =
      if j < 32 then w0.getLsbD j else w1.getLsbD (j - 32) := by
  dsimp only [pack2U32Word]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    mask32_getLsbD, decide_eq_true hj, Bool.true_and]
  by_cases h : j < 32
  · simp [h]
  · simp [h, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (show j < 32 + 32 from hj)]
private theorem bv64_or4 (a1 a2 b1 b2 : BitVec 64) :
    (a1 ||| b1) ||| (a2 ||| b2) = (a1 ||| a2) ||| (b1 ||| b2) := by ac_rfl
private theorem bv64_or_shl_step (k : Nat) (m a b : BitVec 64) :
    (((a ||| b) ||| (a ||| b) <<< k) &&& m) =
      ((a ||| a <<< k) &&& m) ||| ((b ||| b <<< k) &&& m) := by
  rw [BitVec.shiftLeft_or_distrib, bv64_or4, BitVec.and_or_distrib_right]
private theorem bv64_or_shr_step (k : Nat) (m a b : BitVec 64) :
    (((a ||| b) ||| (a ||| b) >>> k) &&& m) =
      ((a ||| a >>> k) &&& m) ||| ((b ||| b >>> k) &&& m) := by
  rw [BitVec.ushiftRight_or_distrib, bv64_or4, BitVec.and_or_distrib_right]
private theorem spread32Word_or (a b : BitVec 64) :
    spread32Word (a ||| b) = spread32Word a ||| spread32Word b := by
  dsimp only [spread32Word]
  rw [show (a ||| b) &&& 0x00000000ffffffff#64 =
      (a &&& 0x00000000ffffffff#64) ||| (b &&& 0x00000000ffffffff#64) from
      BitVec.and_or_distrib_right, bv64_or_shl_step, bv64_or_shl_step]
private theorem spread32Word_getLsbD (x : BitVec 64) (j : Nat) (hj : j < 64) :
    (spread32Word x).getLsbD j =
      if (j / 8) % 2 = 0 then x.getLsbD (8 * (j / 16) + j % 8) else false := by
  have h := or_linear_getLsbD spread32Word
    (fun k => if (k / 8) % 2 = 0 then some (8 * (k / 16) + k % 8) else none)
    (by t_kernel_rfl) spread32Word_or (by t_kernel_rfl) x j hj
  by_cases h8 : (j / 8) % 2 = 0 <;> simp [h, h8]
private theorem compact32Word_or (a b : BitVec 64) :
    compact32Word (a ||| b) = compact32Word a ||| compact32Word b := by
  dsimp only [compact32Word]
  rw [show (a ||| b) &&& 0x00ff00ff00ff00ff#64 =
      (a &&& 0x00ff00ff00ff00ff#64) ||| (b &&& 0x00ff00ff00ff00ff#64) from
      BitVec.and_or_distrib_right, bv64_or_shr_step, bv64_or_shr_step, BitVec.and_or_distrib_right]
private theorem compact32Word_getLsbD (x : BitVec 64) (j : Nat) (hj : j < 64) :
    (compact32Word x).getLsbD j =
      if j < 32 then x.getLsbD (16 * (j / 8) + j % 8) else false := by
  have h := or_linear_getLsbD compact32Word
    (fun k => if k < 32 then some (16 * (k / 8) + k % 8) else none)
    (by t_kernel_rfl) compact32Word_or (by t_kernel_rfl) x j hj
  by_cases h32 : j < 32 <;> simp [h, h32]

/-! ## 2. Direct 3-Stage Bit-Level `ortho8Words` Transpose, Involution, & `pack4Bs`/`unpack4Bs` -/

private theorem orthoPair_fst_getLsbD (d : Nat) (m a b : BitVec 64) (j : Nat) (hj : j < 64) :
    (orthoPair d m a b).1.getLsbD j =
      if decide (d ≤ j ∧ m.getLsbD (j - d) = true) then b.getLsbD (j - d) else a.getLsbD j := by
  dsimp only [orthoPair]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, decide_eq_true hj, Bool.true_and]
  by_cases hdj : d ≤ j
  · simp only [Nat.not_lt_of_ge hdj, decide_false, Bool.not_false, Bool.true_and,
      Nat.add_sub_of_le hdj, hdj, true_and]
    cases m.getLsbD (j - d) <;> cases a.getLsbD j <;> cases b.getLsbD (j - d) <;> rfl
  · simp only [Nat.lt_of_not_ge hdj, decide_true, Bool.not_true, Bool.false_and, Bool.xor_false,
      hdj, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
private theorem orthoPair_snd_getLsbD (d : Nat) (m a b : BitVec 64) (j : Nat) :
    (orthoPair d m a b).2.getLsbD j = if m.getLsbD j then a.getLsbD (d + j) else b.getLsbD j := by
  dsimp only [orthoPair]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  cases m.getLsbD j <;> cases a.getLsbD (d + j) <;> cases b.getLsbD j <;> rfl
private theorem orthoPair_getLsbD_if {d : Nat} {m : BitVec 64} {p : Nat → Bool}
    (h1 : checkNatRange (fun j => decide (d ≤ j ∧ m.getLsbD (j - d) = true) == !p j) 64 = true)
    (h2 : checkNatRange (fun j => m.getLsbD j == p j) 64 = true)
    (a b : BitVec 64) (j : Nat) (hj : j < 64) :
    (orthoPair d m a b).1.getLsbD j = (if p j then a.getLsbD j else b.getLsbD (j - d)) ∧
    (orthoPair d m a b).2.getLsbD j = (if p j then a.getLsbD (d + j) else b.getLsbD j) :=
  ⟨by rw [orthoPair_fst_getLsbD d m a b j hj, eq_of_beq (checkNatRange_sound h1 j hj)]
      cases p j <;> rfl,
   by rw [orthoPair_snd_getLsbD d m a b j, eq_of_beq (checkNatRange_sound h2 j hj)]⟩
private def orthoStage1 (w : BsWords) : BsWords :=
  let (a0, a1) := orthoPair 1 0x5555555555555555#64 w.q0 w.q1
  let (a2, a3) := orthoPair 1 0x5555555555555555#64 w.q2 w.q3
  let (a4, a5) := orthoPair 1 0x5555555555555555#64 w.q4 w.q5
  let (a6, a7) := orthoPair 1 0x5555555555555555#64 w.q6 w.q7
  ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
private def orthoStage2 (a : BsWords) : BsWords :=
  let (b0, b2) := orthoPair 2 0x3333333333333333#64 a.q0 a.q2
  let (b1, b3) := orthoPair 2 0x3333333333333333#64 a.q1 a.q3
  let (b4, b6) := orthoPair 2 0x3333333333333333#64 a.q4 a.q6
  let (b5, b7) := orthoPair 2 0x3333333333333333#64 a.q5 a.q7
  ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
private def orthoStage4 (b : BsWords) : BsWords :=
  let (c0, c4) := orthoPair 4 0x0f0f0f0f0f0f0f0f#64 b.q0 b.q4
  let (c1, c5) := orthoPair 4 0x0f0f0f0f0f0f0f0f#64 b.q1 b.q5
  let (c2, c6) := orthoPair 4 0x0f0f0f0f0f0f0f0f#64 b.q2 b.q6
  let (c3, c7) := orthoPair 4 0x0f0f0f0f0f0f0f0f#64 b.q3 b.q7
  ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
private theorem orthoStage1_getLsbD (w : BsWords) (k j : Nat) (hk : k < 8) (hj : j < 64) :
    (bsPlaneAt (orthoStage1 w) k).getLsbD j =
      (bsPlaneAt w (k / 2 * 2 + j % 2)).getLsbD (j / 2 * 2 + k % 2) := by
  have hp := fun a b => orthoPair_getLsbD_if (d := 1) (m := 0x5555555555555555#64)
    (p := fun i => decide (i % 2 = 0)) (by t_kernel_rfl) (by t_kernel_rfl) a b j hj
  have ht := nat_forall_prop (p := fun i =>
    (i % 2 = 0 → i / 2 * 2 = i ∧ i / 2 * 2 + 1 = 1 + i) ∧
    (¬(i % 2 = 0) → i % 2 = 1 ∧ i / 2 * 2 = i - 1 ∧ i / 2 * 2 + 1 = i)) (by t_kernel_rfl) j hj
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals try exact (not_add_lt hk).elim
  all_goals
    simp only [orthoStage1, bsPlaneAt]
    first | rw [(hp _ _).1] | rw [(hp _ _).2]
    by_cases h0 : j % 2 = 0
    · rw [decide_eq_true h0, ite_eq_left rfl, h0]
      first | (rw [Nat.add_zero, (ht.1 h0).1]; rfl) | (rw [(ht.1 h0).2]; rfl)
    · rw [decide_eq_false h0, ite_eq_right (by decide), (ht.2 h0).1]
      first | (rw [Nat.add_zero, (ht.2 h0).2.1]; rfl) | (rw [(ht.2 h0).2.2]; rfl)
private theorem orthoStage2_getLsbD (w : BsWords) (k j : Nat) (hk : k < 8) (hj : j < 64) :
    (bsPlaneAt (orthoStage2 w) k).getLsbD j =
      (bsPlaneAt w (k / 4 * 4 + (j / 2) % 2 * 2 + k % 2)).getLsbD
        (j / 4 * 4 + (k / 2) % 2 * 2 + j % 2) := by
  have hp := fun a b => orthoPair_getLsbD_if (d := 2) (m := 0x3333333333333333#64)
    (p := fun i => decide ((i / 2) % 2 = 0)) (by t_kernel_rfl) (by t_kernel_rfl) a b j hj
  have ht := nat_forall_prop (p := fun i =>
    ((i / 2) % 2 = 0 → i / 4 * 4 + i % 2 = i ∧ i / 4 * 4 + 2 + i % 2 = 2 + i) ∧
    (¬((i / 2) % 2 = 0) → (i / 2) % 2 = 1 ∧ i / 4 * 4 + i % 2 = i - 2 ∧
      i / 4 * 4 + 2 + i % 2 = i)) (by t_kernel_rfl) j hj
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals try exact (not_add_lt hk).elim
  all_goals
    simp only [orthoStage2, bsPlaneAt, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
      Nat.add_zero, Nat.zero_add]
    first | rw [(hp _ _).1] | rw [(hp _ _).2]
    by_cases h0 : (j / 2) % 2 = 0
    · rw [decide_eq_true h0, ite_eq_left rfl, h0]
      first | (rw [(ht.1 h0).1]; rfl) | (rw [(ht.1 h0).2]; rfl)
    · rw [decide_eq_false h0, ite_eq_right (by decide), (ht.2 h0).1]
      first | (rw [(ht.2 h0).2.1]; rfl) | (rw [(ht.2 h0).2.2]; rfl)
private theorem orthoStage4_getLsbD (w : BsWords) (k j : Nat) (hk : k < 8) (hj : j < 64) :
    (bsPlaneAt (orthoStage4 w) k).getLsbD j =
      (bsPlaneAt w ((j / 4) % 2 * 4 + k % 4)).getLsbD (j / 8 * 8 + k / 4 * 4 + j % 4) := by
  have hp := fun a b => orthoPair_getLsbD_if (d := 4) (m := 0x0f0f0f0f0f0f0f0f#64)
    (p := fun i => decide ((i / 4) % 2 = 0)) (by t_kernel_rfl) (by t_kernel_rfl) a b j hj
  have ht := nat_forall_prop (p := fun i =>
    ((i / 4) % 2 = 0 → i / 8 * 8 + i % 4 = i ∧ i / 8 * 8 + 4 + i % 4 = 4 + i) ∧
    (¬((i / 4) % 2 = 0) → (i / 4) % 2 = 1 ∧ i / 8 * 8 + i % 4 = i - 4 ∧
      i / 8 * 8 + 4 + i % 4 = i)) (by t_kernel_rfl) j hj
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals try exact (not_add_lt hk).elim
  all_goals
    simp only [orthoStage4, bsPlaneAt, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
      Nat.add_zero, Nat.zero_add]
    first | rw [(hp _ _).1] | rw [(hp _ _).2]
    by_cases h0 : (j / 4) % 2 = 0
    · rw [decide_eq_true h0, ite_eq_left rfl, h0]
      first | (rw [(ht.1 h0).1]; rfl) | (rw [(ht.1 h0).2]; rfl)
    · rw [decide_eq_false h0, ite_eq_right (by decide), (ht.2 h0).1]
      first | (rw [(ht.2 h0).2.1]; rfl) | (rw [(ht.2 h0).2.2]; rfl)
private theorem ortho8_idx_table :
    checkNatRange (fun n =>
      let k := n / 64; let j := n % 64
      let p4 := (j / 4) % 2 * 4 + k % 4; let b4 := j / 8 * 8 + k / 4 * 4 + j % 4
      let p2 := p4 / 4 * 4 + (b4 / 2) % 2 * 2 + p4 % 2
      let b2 := b4 / 4 * 4 + (p4 / 2) % 2 * 2 + b4 % 2
      let p1 := p2 / 2 * 2 + b2 % 2; let b1 := b2 / 2 * 2 + p2 % 2
      decide (p4 < 8 ∧ b4 < 64 ∧ p2 < 8 ∧ b2 < 64 ∧ p1 = j % 8 ∧ b1 = 8 * (j / 8) + k))
      512 = true := by
  t_kernel_rfl

/-- Exact $8 \times 8$ bit-matrix transpose law for `ortho8Words` within every byte lane `b < 8`. -/
public theorem ortho8Words_getLsbD (w : BsWords) (b u k : Nat)
    (hb : b < 8) (hu : u < 8) (hk : k < 8) :
    (bsPlaneAt (ortho8Words w) k).getLsbD (8 * b + u) =
      (bsPlaneAt w u).getLsbD (8 * b + k) := by
  have hj : 8 * b + u < 64 := mul_add_lt (k := 8) (m := 8) hb hu
  have htab := of_decide_eq_true
    (checkNatRange_sound ortho8_idx_table (64 * k + (8 * b + u)) (mul_add_lt hk hj))
  rw [mul_add_div_eq hj, mul_add_mod_eq hj] at htab
  rcases htab with ⟨hp4, hb4, hp2, hb2, hp1, hb1⟩
  conv at hp1 => rhs; rw [mul_add_mod_eq hu]
  conv at hb1 => rhs; rw [mul_add_div_eq hu]
  change (bsPlaneAt (orthoStage4 (orthoStage2 (orthoStage1 w))) k).getLsbD (8 * b + u) = _
  rw [orthoStage4_getLsbD _ k _ hk hj, orthoStage2_getLsbD _ _ _ hp4 hb4,
    orthoStage1_getLsbD _ _ _ hp2 hb2, hp1, hb1]

/-- `ortho8Words` is an exact involution (`ortho8Words (ortho8Words q) = q`) for all `BsWords`. -/
public theorem ortho8Words_invol (q : BsWords) : ortho8Words (ortho8Words q) = q := by
  apply bsWords_ext_planes; intro k hk
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hq : j / 8 < 8 := nat_forall_lt (f := (· / 8)) (g := fun _ => 8) (by t_kernel_rfl) j hj
  have hm : j % 8 < 8 := Nat.mod_lt j (by decide)
  rw [(Nat.div_add_mod j 8).symm, ortho8Words_getLsbD _ (j / 8) (j % 8) k hq hm hk,
    ortho8Words_getLsbD _ (j / 8) k (j % 8) hq hk hm]
private theorem spread_pair_getLsbD (a b : BitVec 64) (r p k : Nat)
    (hr : r < 4) (hp : p < 2) (hk : k < 8) :
    (spread32Word a ||| spread32Word b <<< 8).getLsbD (8 * (2 * r + p) + k) =
      (if p = 0 then a else b).getLsbD (8 * r + k) := by
  have htab := nat_forall_prop (n := 64) (p := fun n =>
    let r := n / 16; let p := (n / 8) % 2; let k := n % 8; let j := 8 * (2 * r + p) + k
    j < 64 ∧
    (p = 0 → (j / 8) % 2 = 0 ∧ 8 * (j / 16) + j % 8 = 8 * r + k ∧
      (j < 8 ∨ (j - 8 < 64 ∧ ¬((j - 8) / 8 % 2 = 0)))) ∧
    (p ≠ 0 → ¬((j / 8) % 2 = 0) ∧ ¬(j < 8) ∧ j - 8 < 64 ∧
      ((j - 8) / 8) % 2 = 0 ∧ 8 * ((j - 8) / 16) + (j - 8) % 8 = 8 * r + k)) (by t_kernel_rfl)
  have h8 : 16 * r + 8 * p + k = 8 * (2 * r + p) + k := by rw [Nat.mul_add, ← Nat.mul_assoc]
  have hn : 16 * r + 8 * p + k < 64 := by
    rw [Nat.add_assoc]; exact mul_add_lt (k := 16) (m := 4) hr (mul_add_lt (k := 8) (m := 2) hp hk)
  have hrow := htab (16 * r + 8 * p + k) hn; dsimp only at hrow
  rw [show (16 * r + 8 * p + k) / 16 = r by
        rw [Nat.add_assoc, mul_add_div_eq (mul_add_lt (k := 8) (m := 2) hp hk)],
    show ((16 * r + 8 * p + k) / 8) % 2 = p by rw [h8, mul_add_div_eq hk, mul_add_mod_eq hp],
    show (16 * r + 8 * p + k) % 8 = k by rw [h8, mul_add_mod_eq hk]] at hrow
  rcases hrow with ⟨hj, hp0, hp1⟩
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, spread32Word_getLsbD _ _ hj,
    decide_eq_true hj, Bool.true_and]
  by_cases hz : p = 0
  · rcases hp0 hz with ⟨hev, hidx, hsubC⟩
    rw [ite_eq_left hev, ite_eq_left hz, hidx]
    rcases hsubC with hlt8 | ⟨hsub, hne⟩
    · rw [decide_eq_true hlt8, Bool.not_true, Bool.false_and, Bool.or_false]
    · rw [spread32Word_getLsbD _ _ hsub, ite_eq_right hne, Bool.and_false, Bool.or_false]
  · rcases hp1 hz with ⟨hne, hge8, hsub, hev, hidx⟩
    rw [ite_eq_right hne, ite_eq_right hz, Bool.false_or, decide_eq_false hge8, Bool.not_false,
      Bool.true_and, spread32Word_getLsbD _ _ hsub, ite_eq_left hev, hidx]

public theorem interleaveOut_interleaveIn (lo hi : BitVec 64) :
    interleaveOutWords (interleaveInWords lo hi).1 (interleaveInWords lo hi).2 = (lo, hi) := by
  dsimp only [interleaveOutWords, interleaveInWords]
  have hL : ∀ a b : BitVec 64, compact32Word (spread32Word a ||| spread32Word b <<< 8) =
      a &&& 0x00000000ffffffff#64 := fun a b => BitVec.eq_of_getLsbD_eq fun j hj => by
    rw [compact32Word_getLsbD _ j hj, BitVec.getLsbD_and, mask32_getLsbD]
    by_cases h32 : j < 32
    · have hr : j / 8 < 4 := nat_forall_lt (f := (· / 8)) (g := fun _ => 4) (by t_kernel_rfl) j h32
      have hidx : 16 * (j / 8) + j % 8 = 8 * (2 * (j / 8) + 0) + j % 8 := by
        rw [Nat.add_zero, ← Nat.mul_assoc]
      rw [ite_eq_left h32, decide_eq_true h32, Bool.and_true, hidx,
        spread_pair_getLsbD a b (j / 8) 0 (j % 8) hr (by decide) (Nat.mod_lt j (by decide)),
        ite_eq_left rfl, Nat.div_add_mod j 8]
    · simp only [h32, ↓reduceIte, decide_false, Bool.and_false]
  have hR : ∀ a b : BitVec 64, compact32Word ((spread32Word a ||| spread32Word b <<< 8) >>> 8) =
      b &&& 0x00000000ffffffff#64 := fun a b => BitVec.eq_of_getLsbD_eq fun j hj => by
    rw [compact32Word_getLsbD _ j hj, BitVec.getLsbD_and, mask32_getLsbD]
    by_cases h32 : j < 32
    · have hr : j / 8 < 4 := nat_forall_lt (f := (· / 8)) (g := fun _ => 4) (by t_kernel_rfl) j h32
      have hidx : 8 + (16 * (j / 8) + j % 8) = 8 * (2 * (j / 8) + 1) + j % 8 := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one, ← Nat.add_assoc,
          Nat.add_comm 8 (16 * (j / 8))]
      rw [ite_eq_left h32, decide_eq_true h32, Bool.and_true, BitVec.getLsbD_ushiftRight, hidx,
        spread_pair_getLsbD a b (j / 8) 1 (j % 8) hr (by decide) (Nat.mod_lt j (by decide)),
        ite_eq_right (by decide), Nat.div_add_mod j 8]
    · simp only [h32, ↓reduceIte, decide_false, Bool.and_false]
  have hjoin : ∀ w : BitVec 64,
      (w &&& 0x00000000ffffffff#64) ||| ((w >>> 32 &&& 0x00000000ffffffff#64) <<< 32) = w :=
    fun w => BitVec.eq_of_getLsbD_eq fun j hj => by
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, mask32_getLsbD, decide_eq_true hj, Bool.true_and]
      by_cases h32 : j < 32
      · simp [h32]
      · simp [h32, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h32) (show j < 32 + 32 from hj),
          Nat.add_sub_of_le (Nat.le_of_not_lt h32)]
  rw [hL, hL, hR, hR, hjoin lo, hjoin hi]

/-- `unpack4Bs` is the exact left-inverse of `pack4Bs`. -/
public theorem unpack4Bs_pack4Bs (w : BsWords) : unpack4Bs (pack4Bs w) = w := by
  rcases w with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
  dsimp only [pack4Bs, pack4Words, unpack4Bs]
  rw [ortho8Words_invol]; dsimp only; simp only [interleaveOut_interleaveIn]

public theorem unpack4Bs_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
    unpack4Bs (encode4Blocks b0 b1 b2 b3) = blocks4ToBs b0 b1 b2 b3 :=
  unpack4Bs_pack4Bs (blocks4ToBs b0 b1 b2 b3)

/-! ### Exact Bit-Index Formula for `encode4Blocks` (`16*r + 4*c + B`) -/

private theorem byteOfU64LE_packU64LE (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) : ∀ s, s < 8 →
    byteOfU64LE (packU64LE x0 x1 x2 x3 x4 x5 x6 x7) s =
      match s with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
      | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7 := by
  intro s hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [byteOfU64LE_getLsbD _ s i hi,
    packU64LE_getLsbD _ _ _ _ _ _ _ _ _ (mul_add_lt (k := 8) (m := 8) hs hi),
    mul_add_div_eq hi, mul_add_mod_eq hi]
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ | s <;> first | exact (not_add_lt hs).elim | rfl

public theorem AesBlock.ofWords64LE_toWords64LE (s : AesBlock) :
    AesBlock.ofWords64LE (s.toWords64LE).1 (s.toWords64LE).2 = s := by
  rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  dsimp only [AesBlock.toWords64LE, AesBlock.ofWords64LE]
  have h := byteOfU64LE_packU64LE b0 b1 b2 b3 b4 b5 b6 b7
  have g := byteOfU64LE_packU64LE b8 b9 b10 b11 b12 b13 b14 b15
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
    g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide),
    g 4 (by decide), g 5 (by decide), g 6 (by decide), g 7 (by decide)]; rfl
private theorem interleaveIn_getLsbD (s : AesBlock) (r c k : Nat)
    (hr : r < 4) (hc : c < 4) (hk : k < 8) :
    let (lo, hi) := s.toWords64LE
    let (ev, od) := interleaveInWords lo hi
    (if c % 2 = 0 then ev else od).getLsbD (8 * (2 * r + c / 2) + k) =
      (s.atRCNat r c).getLsbD k := by
  dsimp only [interleaveInWords]
  have h1 : ∀ j < 8, s.toWords64LE.1.getLsbD (8 * j + k) = (s.getByteNat j).getLsbD k := by
    intro j hj; rw [← byteOfU64LE_getLsbD _ j k hk, AesBlock.toWords64LE,
      byteOfU64LE_packU64LE _ _ _ _ _ _ _ _ j hj]
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | exact (not_add_lt hj).elim | rfl
  have h2 : ∀ j < 8, s.toWords64LE.2.getLsbD (8 * j + k) = (s.getByteNat (j + 8)).getLsbD k := by
    intro j hj; rw [← byteOfU64LE_getLsbD _ j k hk, AesBlock.toWords64LE,
      byteOfU64LE_packU64LE _ _ _ _ _ _ _ _ j hj]
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | exact (not_add_lt hj).elim | rfl
  have h32 : 32 + (8 * r + k) = 8 * (r + 4) + k := by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_comm 32 (8 * r)]
  have hlo := h1 r (Nat.lt_trans hr (by decide))
  have hhi := h2 r (Nat.lt_trans hr (by decide))
  have hlo4 : (s.toWords64LE.1 >>> 32).getLsbD (8 * r + k) = (s.getByteNat (r + 4)).getLsbD k := by
    rw [BitVec.getLsbD_ushiftRight, h32]; exact h1 (r + 4) (Nat.add_lt_add_right hr 4)
  have hhi4 : (s.toWords64LE.2 >>> 32).getLsbD (8 * r + k) = (s.getByteNat (r + 12)).getLsbD k := by
    rw [BitVec.getLsbD_ushiftRight, h32]; exact h2 (r + 4) (Nat.add_lt_add_right hr 4)
  dsimp only [AesBlock.atRCNat]
  rcases c with _ | _ | _ | _ | c
  · simpa [hlo] using spread_pair_getLsbD s.toWords64LE.1 s.toWords64LE.2 r 0 k hr (by decide) hk
  · simpa [hlo4] using
      spread_pair_getLsbD (s.toWords64LE.1 >>> 32) (s.toWords64LE.2 >>> 32) r 0 k hr (by decide) hk
  · simpa [hhi] using spread_pair_getLsbD s.toWords64LE.1 s.toWords64LE.2 r 1 k hr (by decide) hk
  · simpa [hhi4] using
      spread_pair_getLsbD (s.toWords64LE.1 >>> 32) (s.toWords64LE.2 >>> 32) r 1 k hr (by decide) hk
  · exact (not_add_lt hc).elim

/-- **Master Bitslice Coordinate Theorem (`<= std3`)**:
bit `16 * r + 4 * c + B` of plane `k` of `encode4Blocks b0 b1 b2 b3` equals bit `k` of cell
$S_B[r, c]$! -/
public theorem encode4Blocks_getLsbD (b0 b1 b2 b3 : AesBlock) (B r c k : Nat)
    (hB : B < 4) (hr : r < 4) (hc : c < 4) (hk : k < 8) :
    (bsPlaneAt (encode4Blocks b0 b1 b2 b3) k).getLsbD (16 * r + 4 * c + B) =
      ((blockAtNat b0 b1 b2 b3 B).atRCNat r c).getLsbD k := by
  dsimp only [encode4Blocks, pack4Bs, pack4Words, blocks4ToBs]
  have hc2 : c / 2 < 2 := nat_forall_lt (f := (· / 2)) (g := fun _ => 2) (by t_kernel_rfl) c hc
  have hbSlot : 2 * r + c / 2 < 8 := mul_add_lt (k := 2) (m := 4) hr hc2
  have huSlot : 4 * (c % 2) + B < 8 := mul_add_lt (k := 4) (m := 2) (Nat.mod_lt c (by decide)) hB
  have hidx : 16 * r + 4 * c + B = 8 * (2 * r + c / 2) + (4 * (c % 2) + B) := by
    have h4 : 8 * (c / 2) + 4 * (c % 2) = 4 * c := by
      rw [show 8 * (c / 2) = 4 * (2 * (c / 2)) from Nat.mul_assoc 4 2 (c / 2),
        ← Nat.mul_add, Nat.div_add_mod c 2]
    rw [Nat.mul_add, ← Nat.mul_assoc, show 8 * 2 = 16 from rfl, ← Nat.add_assoc,
      Nat.add_assoc (16 * r) (8 * (c / 2)), h4]
  rw [hidx, ortho8Words_getLsbD _ (2 * r + c / 2) (4 * (c % 2) + B) k hbSlot huSlot hk]
  have hB' := interleaveIn_getLsbD (blockAtNat b0 b1 b2 b3 B) r c k hr hc hk
  rcases B with _ | _ | _ | _ | B
  all_goals try exact (not_add_lt hB).elim
  all_goals
    dsimp only [blockAtNat] at hB' ⊢
    rcases c with _ | _ | _ | _ | c
    all_goals try exact (not_add_lt hc).elim
    all_goals exact hB'
private theorem bsWords_ext_coords {p q : BsWords}
    (h : ∀ B r c k, B < 4 → r < 4 → c < 4 → k < 8 →
      (bsPlaneAt p k).getLsbD (16 * r + 4 * c + B) =
        (bsPlaneAt q k).getLsbD (16 * r + 4 * c + B)) : p = q := by
  apply bsWords_ext_planes; intro k hk
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hjEq : j = 16 * (j / 16) + 4 * ((j / 4) % 4) + j % 4 :=
    (nat_forall_eq (f := fun j => 16 * (j / 16) + 4 * ((j / 4) % 4) + j % 4) (g := id)
      (by t_kernel_rfl) j hj).symm
  rw [hjEq]
  exact h (j % 4) (j / 16) ((j / 4) % 4) k (Nat.mod_lt j (by decide))
    (nat_forall_lt (f := (· / 16)) (g := fun _ => 4) (by t_kernel_rfl) j hj)
    (Nat.mod_lt _ (by decide)) hk

/-! ## 3. Round Equivalence Theorems (`AddRoundKey`, `SubBytes`, `ShiftRows`, `MixColumns`) -/

private theorem addRoundKey_getByteNat (a b : AesBlock) (j : Nat) (hj : j < 16) :
    (addRoundKey a b).getByteNat j = a.getByteNat j ^^^ b.getByteNat j := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    first | exact (not_add_lt hj).elim | rfl
private theorem rc_lt16 {r c : Nat} (hr : r < 4) (hc : c < 4) : r + 4 * c < 16 := by
  rw [Nat.add_comm]; exact mul_add_lt (k := 4) (m := 4) hc hr

public theorem encode4Blocks_xor (a0 a1 a2 a3 b0 b1 b2 b3 : AesBlock) :
    encode4Blocks (addRoundKey a0 b0) (addRoundKey a1 b1)
      (addRoundKey a2 b2) (addRoundKey a3 b3) =
      (encode4Blocks a0 a1 a2 a3).xor (encode4Blocks b0 b1 b2 b3) := by
  apply bsWords_ext_coords; intro B r c k hB hr hc hk
  have hplXor : ∀ (x y : BsWords), bsPlaneAt (x.xor y) k = bsPlaneAt x k ^^^ bsPlaneAt y k :=
    fun x y => by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | exact (not_add_lt hk).elim | rfl
  have hblk : blockAtNat (addRoundKey a0 b0) (addRoundKey a1 b1)
      (addRoundKey a2 b2) (addRoundKey a3 b3) B =
      addRoundKey (blockAtNat a0 a1 a2 a3 B) (blockAtNat b0 b1 b2 b3 B) := by
    rcases B with _ | _ | _ | _ | B <;> first | exact (not_add_lt hB).elim | rfl
  rw [hplXor, BitVec.getLsbD_xor, encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk,
      hblk, AesBlock.atRCNat, addRoundKey_getByteNat _ _ (r + 4 * c) (rc_lt16 hr hc),
      BitVec.getLsbD_xor]
  rfl

/-- Construct an 8-bit byte from 8 `Bool`s `(b0..b7)`. -/
private def packBits8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 8 :=
  (if b0 then 0x01#8 else 0#8) ||| (if b1 then 0x02#8 else 0#8) |||
  (if b2 then 0x04#8 else 0#8) ||| (if b3 then 0x08#8 else 0#8) |||
  (if b4 then 0x10#8 else 0#8) ||| (if b5 then 0x20#8 else 0#8) |||
  (if b6 then 0x40#8 else 0#8) ||| (if b7 then 0x80#8 else 0#8)
private theorem mask_bit8_getLsbD (b : Bool) (idx k : Nat) (hk : k < 8) :
    (if b then (1#8 <<< idx) else 0#8).getLsbD k = if k = idx then b else false := by
  cases b
  · simp
  · rw [ite_eq_left rfl, bvBasis_getLsbD idx k hk]; by_cases h : k = idx <;> simp [h]
private theorem packBits8_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ∀ k, k < 8 →
    (packBits8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD k =
      match k with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  intro k hk
  change ((if b0 then 1#8 <<< 0 else 0#8) ||| (if b1 then 1#8 <<< 1 else 0#8) |||
    (if b2 then 1#8 <<< 2 else 0#8) ||| (if b3 then 1#8 <<< 3 else 0#8) |||
    (if b4 then 1#8 <<< 4 else 0#8) ||| (if b5 then 1#8 <<< 5 else 0#8) |||
    (if b6 then 1#8 <<< 6 else 0#8) ||| (if b7 then 1#8 <<< 7 else 0#8)).getLsbD k = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    mask_bit8_getLsbD b0 0 k hk, mask_bit8_getLsbD b1 1 k hk,
    mask_bit8_getLsbD b2 2 k hk, mask_bit8_getLsbD b3 3 k hk,
    mask_bit8_getLsbD b4 4 k hk, mask_bit8_getLsbD b5 5 k hk,
    mask_bit8_getLsbD b6 6 k hk, mask_bit8_getLsbD b7 7 k hk]
  exact or8_select b0 b1 b2 b3 b4 b5 b6 b7 k hk

public def bpSboxByte (x : BitVec 8) : BitVec 8 :=
  let m (k : Nat) : BitVec 64 := if x.getLsbD k then 0xffffffffffffffff#64 else 0#64
  let s := bpSboxWords ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7⟩
  packBits8 (s.q0.getLsbD 0) (s.q1.getLsbD 0) (s.q2.getLsbD 0) (s.q3.getLsbD 0)
    (s.q4.getLsbD 0) (s.q5.getLsbD 0) (s.q6.getLsbD 0) (s.q7.getLsbD 0)
private def bpIn256 : Nat → BitVec 256
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa#256
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc#256
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#256
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00#256
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000#256
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000#256
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000#256
  | _ => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000#256
private def bpTruth256 : RegTree (BitVec 256) :=
  evalBpGates (· ^^^ ·) (· &&& ·) (~~~ ·)
    (bpInitReg (bpIn256 0) (bpIn256 1) (bpIn256 2) (bpIn256 3)
      (bpIn256 4) (bpIn256 5) (bpIn256 6) (bpIn256 7)) bpSboxGates
private theorem RegTree.get_map {α β : Type} (f : α → β) :
    ∀ (t : RegTree α) (i : Nat), (t.map f).get i = f (t.get i)
  | .leaf _, _ => rfl
  | .node l r, i => by
      simp only [RegTree.map, RegTree.get]; split
      · exact RegTree.get_map f l _
      · exact RegTree.get_map f r _
private theorem RegTree.set_map {α β : Type} (f : α → β) :
    ∀ (t : RegTree α) (i : Nat) (v : α), (t.set i v).map f = (t.map f).set i (f v)
  | .leaf _, _, _ => rfl
  | .node l r, i, v => by
      simp only [RegTree.set, RegTree.map]; split <;> simp only [RegTree.map, RegTree.set_map]
private theorem RegTree.const_map {α β : Type} (f : α → β) :
    ∀ (d : Nat) (v : α), (RegTree.const d v).map f = RegTree.const d (f v)
  | 0, _ => rfl
  | d + 1, v => by simp only [RegTree.const, RegTree.map, RegTree.const_map]
private theorem evalBpGates_map {α β : Type} (f : α → β)
    {fx1 fa1 : α → α → α} {fn1 : α → α} {fx2 fa2 : β → β → β} {fn2 : β → β}
    (hx : ∀ x y, f (fx1 x y) = fx2 (f x) (f y))
    (ha : ∀ x y, f (fa1 x y) = fa2 (f x) (f y)) (hn : ∀ x, f (fn1 x) = fn2 (f x)) :
    ∀ (reg : RegTree α) (gs : List BpGate),
      (evalBpGates fx1 fa1 fn1 reg gs).map f = evalBpGates fx2 fa2 fn2 (reg.map f) gs
  | _, [] => rfl
  | reg, .xor _ _ _ :: _ => by
      simp only [evalBpGates]
      rw [evalBpGates_map f hx ha hn, RegTree.set_map, hx, RegTree.get_map, RegTree.get_map]
  | reg, .and _ _ _ :: _ => by
      simp only [evalBpGates]
      rw [evalBpGates_map f hx ha hn, RegTree.set_map, ha, RegTree.get_map, RegTree.get_map]
  | reg, .not _ _ :: _ => by
      simp only [evalBpGates]
      rw [evalBpGates_map f hx ha hn, RegTree.set_map, hn, RegTree.get_map]
private theorem evalBpGates_get_bit {w1 w2 : Nat} (gs : List BpGate)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec w1) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec w2)
    (i1 i2 : Nat) (hi1 : i1 < w1) (hi2 : i2 < w2)
    (h0 : a0.getLsbD i1 = b0.getLsbD i2) (h1 : a1.getLsbD i1 = b1.getLsbD i2)
    (h2 : a2.getLsbD i1 = b2.getLsbD i2) (h3 : a3.getLsbD i1 = b3.getLsbD i2)
    (h4 : a4.getLsbD i1 = b4.getLsbD i2) (h5 : a5.getLsbD i1 = b5.getLsbD i2)
    (h6 : a6.getLsbD i1 = b6.getLsbD i2) (h7 : a7.getLsbD i1 = b7.getLsbD i2) (s : Nat) :
    ((evalBpGates (· ^^^ ·) (· &&& ·) (~~~ ·) (bpInitReg a0 a1 a2 a3 a4 a5 a6 a7) gs).get s
      ).getLsbD i1 =
    ((evalBpGates (· ^^^ ·) (· &&& ·) (~~~ ·) (bpInitReg b0 b1 b2 b3 b4 b5 b6 b7) gs).get s
      ).getLsbD i2 := by
  have hm1 := evalBpGates_map (fun x : BitVec w1 => x.getLsbD i1)
    (fun _ _ => BitVec.getLsbD_xor) (fun _ _ => BitVec.getLsbD_and)
    (fun _ => by rw [BitVec.getLsbD_not, decide_eq_true hi1, Bool.true_and])
    (bpInitReg a0 a1 a2 a3 a4 a5 a6 a7) gs
  have hm2 := evalBpGates_map (fun x : BitVec w2 => x.getLsbD i2)
    (fun _ _ => BitVec.getLsbD_xor) (fun _ _ => BitVec.getLsbD_and)
    (fun _ => by rw [BitVec.getLsbD_not, decide_eq_true hi2, Bool.true_and])
    (bpInitReg b0 b1 b2 b3 b4 b5 b6 b7) gs
  have hreg :
      (bpInitReg a0 a1 a2 a3 a4 a5 a6 a7).map (fun x => x.getLsbD i1) =
      (bpInitReg b0 b1 b2 b3 b4 b5 b6 b7).map (fun x => x.getLsbD i2) := by
    simp only [bpInitReg, RegTree.set_map, RegTree.const_map,
      h0, h1, h2, h3, h4, h5, h6, h7]
  rw [hreg] at hm1
  have := congrArg (fun t => t.get s) (hm1.trans hm2.symm)
  simpa only [RegTree.get_map] using this
private theorem bpTruth256_eq :
    bpTruth256 = evalBpGates (· ^^^ ·) (· &&& ·) (~~~ ·)
      (bpInitReg (bpIn256 0) (bpIn256 1) (bpIn256 2) (bpIn256 3)
        (bpIn256 4) (bpIn256 5) (bpIn256 6) (bpIn256 7)) bpSboxGates := rfl
private def checkBpAndInvOf (r : RegTree (BitVec 256)) : Bool :=
  let q0 := r.get 118; let q1 := r.get 116; let q2 := r.get 122; let q3 := r.get 121
  let q4 := r.get 120; let q5 := r.get 126; let q6 := r.get 124; let q7 := r.get 114
  checkNatRange (fun n =>
    let b := BitVec.ofNat 8 n; let inv := gf256Inv b
    (packBits8 ((bpIn256 0).getLsbD n) ((bpIn256 1).getLsbD n) ((bpIn256 2).getLsbD n)
      ((bpIn256 3).getLsbD n) ((bpIn256 4).getLsbD n) ((bpIn256 5).getLsbD n)
      ((bpIn256 6).getLsbD n) ((bpIn256 7).getLsbD n) == b) &&
    (packBits8 (q0.getLsbD n) (q1.getLsbD n) (q2.getLsbD n) (q3.getLsbD n)
      (q4.getLsbD n) (q5.getLsbD n) (q6.getLsbD n) (q7.getLsbD n) == aesAffine inv) &&
    ((b == 0#8) || ((gf256Mul b inv == 1#8) && (gf256Mul inv b == 1#8)))) 256
private theorem checkBpAndInvOf_sound {r : RegTree (BitVec 256)} (h : checkBpAndInvOf r = true)
    (x : BitVec 8) :
    let inv := gf256Inv x
    (packBits8 ((bpIn256 0).getLsbD x.toNat) ((bpIn256 1).getLsbD x.toNat)
      ((bpIn256 2).getLsbD x.toNat) ((bpIn256 3).getLsbD x.toNat) ((bpIn256 4).getLsbD x.toNat)
      ((bpIn256 5).getLsbD x.toNat) ((bpIn256 6).getLsbD x.toNat)
      ((bpIn256 7).getLsbD x.toNat) = x) ∧
    (packBits8 ((r.get 118).getLsbD x.toNat) ((r.get 116).getLsbD x.toNat)
      ((r.get 122).getLsbD x.toNat) ((r.get 121).getLsbD x.toNat) ((r.get 120).getLsbD x.toNat)
      ((r.get 126).getLsbD x.toNat) ((r.get 124).getLsbD x.toNat)
      ((r.get 114).getLsbD x.toNat) = sbox x) ∧
    (x = 0#8 ∨ (gf256Mul x inv = 1#8 ∧ gf256Mul inv x = 1#8)) := by
  have hx := checkNatRange_sound h x.toNat x.isLt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2⟩
private theorem checkBpAndInv_eq_true : checkBpAndInvOf bpTruth256 = true := by t_kernel_rfl

/-- Exhaustive kernel verification (`256/256` bytes, `<= std3`) that the 115-gate Boyar-Peralta
circuit equals the algebraic NIST FIPS-197 S-box `aesAffine (gf256Inv x)`. -/
public theorem bpSboxByte_eq_sbox (x : BitVec 8) : bpSboxByte x = sbox x := by
  rcases checkBpAndInvOf_sound checkBpAndInv_eq_true x with ⟨hIn, hOut, _⟩
  have hbit : ∀ k < 8, (bpIn256 k).getLsbD x.toNat = x.getLsbD k := fun k hk => by
    have := congrArg (fun b : BitVec 8 => b.getLsbD k) hIn
    rw [packBits8_getLsbD _ _ _ _ _ _ _ _ k hk] at this
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      first | exact (not_add_lt hk).elim | exact this
  let m (k : Nat) : BitVec 64 := if x.getLsbD k then 0xffffffffffffffff#64 else 0#64
  have hm : ∀ k < 8, (m k).getLsbD 0 = (bpIn256 k).getLsbD x.toNat := fun k hk => by
    rw [hbit k hk]; dsimp only [m]; cases x.getLsbD k <;> rfl
  have hslot := evalBpGates_get_bit bpSboxGates
    (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7)
    (bpIn256 0) (bpIn256 1) (bpIn256 2) (bpIn256 3)
    (bpIn256 4) (bpIn256 5) (bpIn256 6) (bpIn256 7) 0 x.toNat (by decide) x.isLt
    (hm 0 (by decide)) (hm 1 (by decide)) (hm 2 (by decide)) (hm 3 (by decide))
    (hm 4 (by decide)) (hm 5 (by decide)) (hm 6 (by decide)) (hm 7 (by decide))
  dsimp only [bpSboxByte, bpSboxWords, bpSboxWordsOf]
  rw [hslot 118, hslot 116, hslot 122, hslot 121, hslot 120, hslot 126, hslot 124, hslot 114,
    ← bpTruth256_eq]
  exact hOut
private def maskOfBool (b : Bool) : BitVec 64 := if b then 0xffffffffffffffff#64 else 0#64
private theorem bpSboxWordsOf_lane_eq (gs : List BpGate) (q : BsWords) (j : Nat) (hj : j < 64)
    (k : Nat) (hk : k < 8) :
    let m (i : Nat) : BitVec 64 := maskOfBool ((bsPlaneAt q i).getLsbD j)
    (bsPlaneAt (bpSboxWordsOf gs q) k).getLsbD j =
      (bsPlaneAt (bpSboxWordsOf gs ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7⟩) k).getLsbD 0 := by
  intro m
  have hm : ∀ w : BitVec 64, w.getLsbD j = (maskOfBool (w.getLsbD j)).getLsbD 0 :=
    fun w => by dsimp only [maskOfBool]; cases w.getLsbD j <;> rfl
  have hslot := evalBpGates_get_bit gs q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7
    (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) j 0 hj (by decide)
    (hm q.q0) (hm q.q1) (hm q.q2) (hm q.q3) (hm q.q4) (hm q.q5) (hm q.q6) (hm q.q7)
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact hslot 118
  · exact hslot 116
  · exact hslot 122
  · exact hslot 121
  · exact hslot 120
  · exact hslot 126
  · exact hslot 124
  · exact hslot 114
  · exact (not_add_lt hk).elim
private theorem bpSboxWords_lane_eq (q : BsWords) (j : Nat) (hj : j < 64) (k : Nat) (hk : k < 8) :
    let m (i : Nat) : BitVec 64 := maskOfBool ((bsPlaneAt q i).getLsbD j)
    (bsPlaneAt (bpSboxWords q) k).getLsbD j =
      (bsPlaneAt (bpSboxWords ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7⟩) k).getLsbD 0 :=
  bpSboxWordsOf_lane_eq bpSboxGates q j hj k hk
private theorem subBytes_getByteNat (s : AesBlock) (j : Nat) (hj : j < 16) :
    (subBytes s).getByteNat j = sbox (s.getByteNat j) := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    first | exact (not_add_lt hj).elim | rfl
private theorem bsPlaneAt_apply_eq (f : BsWords → BsWords) {q1 q2 : BsWords}
    (h : q1 = q2) : ∀ k, k < 8 →
    (bsPlaneAt (f q1) k).getLsbD 0 =
      match k with
      | 0 => (f q2).q0.getLsbD 0 | 1 => (f q2).q1.getLsbD 0 | 2 => (f q2).q2.getLsbD 0
      | 3 => (f q2).q3.getLsbD 0 | 4 => (f q2).q4.getLsbD 0 | 5 => (f q2).q5.getLsbD 0
      | 6 => (f q2).q6.getLsbD 0 | _ => (f q2).q7.getLsbD 0 := by
  intro k hk; subst h
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | exact (not_add_lt hk).elim | rfl

/-- Bitsliced 115-gate `bpSboxWords` refines 4 parallel NIST FIPS-197 `subBytes` calls
(`<= std3`). -/
public theorem bpSboxWords_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
    bpSboxWords (encode4Blocks b0 b1 b2 b3) =
      encode4Blocks (subBytes b0) (subBytes b1) (subBytes b2) (subBytes b3) := by
  apply bsWords_ext_coords; intro B r c k hB hr hc hk
  rw [bpSboxWords_lane_eq (encode4Blocks b0 b1 b2 b3) (16 * r + 4 * c + B)
      (coord_lt64 hB hr hc) k hk, encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk]
  have hblk : blockAtNat (subBytes b0) (subBytes b1) (subBytes b2) (subBytes b3) B =
      subBytes (blockAtNat b0 b1 b2 b3 B) := by
    rcases B with _ | _ | _ | _ | B <;> first | exact (not_add_lt hB).elim | rfl
  have hsubAt : (blockAtNat (subBytes b0) (subBytes b1) (subBytes b2) (subBytes b3) B).atRCNat r c =
      sbox ((blockAtNat b0 b1 b2 b3 B).atRCNat r c) := by
    rw [hblk, AesBlock.atRCNat, subBytes_getByteNat _ (r + 4 * c) (rc_lt16 hr hc)]; rfl
  rw [hsubAt, ← bpSboxByte_eq_sbox, bpSboxByte, packBits8_getLsbD _ _ _ _ _ _ _ _ k hk]
  have hf := fun i (hi : i < 8) => encode4Blocks_getLsbD b0 b1 b2 b3 B r c i hB hr hc hi
  have hq :
      (⟨maskOfBool ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) 0).getLsbD (16 * r + 4 * c + B)),
        maskOfBool ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) 1).getLsbD (16 * r + 4 * c + B)),
        maskOfBool ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) 2).getLsbD (16 * r + 4 * c + B)),
        maskOfBool ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) 3).getLsbD (16 * r + 4 * c + B)),
        maskOfBool ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) 4).getLsbD (16 * r + 4 * c + B)),
        maskOfBool ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) 5).getLsbD (16 * r + 4 * c + B)),
        maskOfBool ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) 6).getLsbD (16 * r + 4 * c + B)),
        maskOfBool ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) 7).getLsbD (16 * r + 4 * c + B))⟩ :
          BsWords) =
      ⟨maskOfBool (((blockAtNat b0 b1 b2 b3 B).atRCNat r c).getLsbD 0),
       maskOfBool (((blockAtNat b0 b1 b2 b3 B).atRCNat r c).getLsbD 1),
       maskOfBool (((blockAtNat b0 b1 b2 b3 B).atRCNat r c).getLsbD 2),
       maskOfBool (((blockAtNat b0 b1 b2 b3 B).atRCNat r c).getLsbD 3),
       maskOfBool (((blockAtNat b0 b1 b2 b3 B).atRCNat r c).getLsbD 4),
       maskOfBool (((blockAtNat b0 b1 b2 b3 B).atRCNat r c).getLsbD 5),
       maskOfBool (((blockAtNat b0 b1 b2 b3 B).atRCNat r c).getLsbD 6),
       maskOfBool (((blockAtNat b0 b1 b2 b3 B).atRCNat r c).getLsbD 7)⟩ := by
    rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide),
      hf 4 (by decide), hf 5 (by decide), hf 6 (by decide), hf 7 (by decide)]
  exact bsPlaneAt_apply_eq bpSboxWords hq k hk
private theorem bv64_row_or (m1 m2 : BitVec 64) (s1 s2 : Nat) (a b : BitVec 64) :
    (((a ||| b) &&& m1) >>> s1 ||| ((a ||| b) &&& m2) <<< s2) =
      ((a &&& m1) >>> s1 ||| (a &&& m2) <<< s2) |||
      ((b &&& m1) >>> s1 ||| (b &&& m2) <<< s2) := by
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
    BitVec.ushiftRight_or_distrib, BitVec.shiftLeft_or_distrib, bv64_or4]
private theorem bv64_or8 (a0 b0 a1 b1 a2 b2 a3 b3 : BitVec 64) :
    (a0 ||| b0) ||| (a1 ||| b1) ||| (a2 ||| b2) ||| (a3 ||| b3) =
      (a0 ||| a1 ||| a2 ||| a3) ||| (b0 ||| b1 ||| b2 ||| b3) := by ac_rfl
private theorem shiftRowsWord_or (a b : BitVec 64) :
    shiftRowsWord (a ||| b) = shiftRowsWord a ||| shiftRowsWord b := by
  dsimp only [shiftRowsWord]
  rw [BitVec.and_or_distrib_right (x := a) (y := b) (z := 0x000000000000ffff#64),
    bv64_row_or, bv64_row_or, bv64_row_or, bv64_or8]
private theorem shiftRowsWord_getLsbD (x : BitVec 64) (B r c : Nat)
    (hB : B < 4) (hr : r < 4) (hc : c < 4) :
    (shiftRowsWord x).getLsbD (16 * r + 4 * c + B) =
      x.getLsbD (16 * r + 4 * ((c + r) % 4) + B) := by
  have h := or_linear_getLsbD shiftRowsWord
    (fun k => some (16 * (k / 16) + 4 * (((k / 4) % 4 + k / 16) % 4) + k % 4))
    (by t_kernel_rfl) shiftRowsWord_or (by t_kernel_rfl) x (16 * r + 4 * c + B)
    (coord_lt64 hB hr hc)
  rcases coord_decompose hB hc with ⟨hd16, hd4, hm4⟩; rw [h, hd16, hd4, hm4]

/-- Bitsliced `shiftRowsWords` refines 4 parallel NIST FIPS-197 `shiftRows` calls (`<= std3`). -/
public theorem shiftRowsWords_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
    shiftRowsWords (encode4Blocks b0 b1 b2 b3) =
      encode4Blocks (shiftRows b0) (shiftRows b1) (shiftRows b2) (shiftRows b3) := by
  apply bsWords_ext_coords; intro B r c k hB hr hc hk
  have hpl : bsPlaneAt (shiftRowsWords (encode4Blocks b0 b1 b2 b3)) k =
      shiftRowsWord (bsPlaneAt (encode4Blocks b0 b1 b2 b3) k) := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | exact (not_add_lt hk).elim | rfl
  rw [hpl, shiftRowsWord_getLsbD _ B r c hB hr hc,
      encode4Blocks_getLsbD _ _ _ _ B r ((c + r) % 4) k hB hr (Nat.mod_lt _ (by decide)) hk,
      encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk]
  have hblk : blockAtNat (shiftRows b0) (shiftRows b1) (shiftRows b2) (shiftRows b3) B =
      shiftRows (blockAtNat b0 b1 b2 b3 B) := by
    rcases B with _ | _ | _ | _ | B <;> first | exact (not_add_lt hB).elim | rfl
  rw [hblk]
  rcases r with _ | _ | _ | _ | r
  all_goals try exact (not_add_lt hr).elim
  all_goals rcases c with _ | _ | _ | _ | c <;> first | exact (not_add_lt hc).elim | rfl
private theorem rotr16_idx_table :
    checkNatRange (fun n =>
      let d := n / 64; let j := n % 64; let r := j / 16; let c := (j / 4) % 4; let B := j % 4
      let s := (16 * d) % 64
      decide ((if j < 64 - s then s + j else j - (64 - s)) = 16 * ((r + d) % 4) + 4 * c + B))
      256 = true := by t_kernel_rfl
private theorem rotr16_getLsbD (x : BitVec 64) (d B r c : Nat)
    (hd : d < 4) (hB : B < 4) (hr : r < 4) (hc : c < 4) :
    (x.rotateRight (16 * d)).getLsbD (16 * r + 4 * c + B) =
      x.getLsbD (16 * ((r + d) % 4) + 4 * c + B) := by
  have hj := coord_lt64 hB hr hc
  have hrow := of_decide_eq_true
    (checkNatRange_sound rotr16_idx_table (64 * d + (16 * r + 4 * c + B)) (mul_add_lt hd hj))
  rcases coord_decompose hB hc with ⟨hd16, hd4, hm4⟩
  rw [mul_add_div_eq hj, mul_add_mod_eq hj, hd16, hd4, hm4] at hrow
  rw [BitVec.getLsbD_rotateRight]
  by_cases hlt : 16 * r + 4 * c + B < 64 - (16 * d) % 64
  · rw [ite_eq_left hlt]; rw [ite_eq_left hlt] at hrow; rw [hrow]
  · rw [ite_eq_right hlt, decide_eq_true hj, Bool.true_and]
    rw [ite_eq_right hlt] at hrow; rw [hrow]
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
  have hshl : (a0 ^^^ a1) <<< 1 = (a0 <<< 1) ^^^ (a1 <<< 1) :=
    BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
      cases i with | zero => rfl | succ _ => simp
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
  conv => rhs; rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  rw [packBits8_getLsbD _ _ _ _ _ _ _ _ k hk, packBits8_getLsbD _ _ _ _ _ _ _ _ k hk]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | exact (not_add_lt hk).elim | rfl
private theorem mixColumn_at (a0 a1 a2 a3 : BitVec 8) : ∀ r, r < 4 →
    let (c0, c1, c2, c3) := mixColumn a0 a1 a2 a3
    (match r with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) =
      let get (i : Nat) := match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
      gf256Mul 0x02#8 (get r) ^^^ gf256Mul 0x03#8 (get ((r + 1) % 4)) ^^^
        get ((r + 2) % 4) ^^^ get ((r + 3) % 4) := fun r hr => by
  dsimp only [mixColumn]
  rcases r with _ | _ | _ | _ | r <;> first | exact (not_add_lt hr).elim | (simp only; try ac_rfl)
private theorem mixColumns_atRCNat (s : AesBlock) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    (mixColumns s).atRCNat r c =
      gf256Mul 0x02#8 (s.atRCNat r c) ^^^ gf256Mul 0x03#8 (s.atRCNat ((r + 1) % 4) c) ^^^
      s.atRCNat ((r + 2) % 4) c ^^^ s.atRCNat ((r + 3) % 4) c := by
  dsimp only [mixColumns, AesBlock.atRCNat]
  rcases c with _ | _ | _ | _ | c
  all_goals try exact (not_add_lt hc).elim
  all_goals rcases r with _ | _ | _ | _ | r <;>
    first | exact (not_add_lt hr).elim | exact mixColumn_at _ _ _ _ _ hr
private theorem mixCol_xor5 {a b c d e : BitVec 64} {j : Nat} {x y : BitVec 8} {i : Nat}
    {bc bd be : Bool} (ha : a.getLsbD j = x.getLsbD i) (hb : b.getLsbD j = y.getLsbD i)
    (hc : c.getLsbD j = bc) (hd : d.getLsbD j = bd) (he : e.getLsbD j = be) :
    (a ^^^ b ^^^ c ^^^ d ^^^ e).getLsbD j = ((x ^^^ y).getLsbD i ^^ bc ^^ bd ^^ be) := by
  simp only [BitVec.getLsbD_xor, ha, hb, hc, hd, he]
private theorem mixCol_xor7 {a b c d e f g : BitVec 64} {j : Nat} {x y : BitVec 8} {i1 i2 : Nat}
    {be bf bg : Bool} (ha : a.getLsbD j = x.getLsbD i1) (hb : b.getLsbD j = y.getLsbD i1)
    (hc : c.getLsbD j = x.getLsbD i2) (hd : d.getLsbD j = y.getLsbD i2)
    (he : e.getLsbD j = be) (hf : f.getLsbD j = bf) (hg : g.getLsbD j = bg) :
    (a ^^^ b ^^^ (c ^^^ d) ^^^ e ^^^ f ^^^ g).getLsbD j =
      ((x ^^^ y).getLsbD i1 ^^ (x ^^^ y).getLsbD i2 ^^ be ^^ bf ^^ bg) := by
  simp only [BitVec.getLsbD_xor, ha, hb, hc, hd, he, hf, hg]

/-- Bitsliced `mixColumnsWords` refines 4 parallel NIST FIPS-197 `mixColumns` calls (`<= std3`). -/
public theorem mixColumnsWords_encode4Blocks (b0 b1 b2 b3 : AesBlock) :
    mixColumnsWords (encode4Blocks b0 b1 b2 b3) =
      encode4Blocks (mixColumns b0) (mixColumns b1) (mixColumns b2) (mixColumns b3) := by
  apply bsWords_ext_coords; intro B r c k hB hr hc hk
  let s := blockAtNat b0 b1 b2 b3 B
  let a0 := s.atRCNat r c; let a1 := s.atRCNat ((r + 1) % 4) c
  let a2 := s.atRCNat ((r + 2) % 4) c; let a3 := s.atRCNat ((r + 3) % 4) c
  have hmcAt :
      (blockAtNat (mixColumns b0) (mixColumns b1) (mixColumns b2) (mixColumns b3) B).atRCNat
        r c = gf256Mul 0x02#8 a0 ^^^ gf256Mul 0x03#8 a1 ^^^ a2 ^^^ a3 := by
    have hblk : blockAtNat (mixColumns b0) (mixColumns b1) (mixColumns b2) (mixColumns b3) B =
        mixColumns s := by
      rcases B with _ | _ | _ | _ | B <;> first | exact (not_add_lt hB).elim | rfl
    rw [hblk]; exact mixColumns_atRCNat s r c hr hc
  rw [encode4Blocks_getLsbD _ _ _ _ B r c k hB hr hc hk, hmcAt,
      ← mixColByte_bits_eq a0 a1 a2 a3, packBits8_getLsbD _ _ _ _ _ _ _ _ k hk]
  have h0 : ∀ i < 8, (bsPlaneAt (encode4Blocks b0 b1 b2 b3) i).getLsbD (16 * r + 4 * c + B) =
      a0.getLsbD i := fun i hi => encode4Blocks_getLsbD b0 b1 b2 b3 B r c i hB hr hc hi
  have hrot : ∀ (d i : Nat), d < 4 → i < 8 →
      ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) i).rotateRight (16 * d)).getLsbD
        (16 * r + 4 * c + B) = (s.atRCNat ((r + d) % 4) c).getLsbD i := fun d i hd hi => by
    rw [rotr16_getLsbD _ d B r c hd hB hr hc,
      encode4Blocks_getLsbD b0 b1 b2 b3 B ((r + d) % 4) c i hB (Nat.mod_lt _ (by decide)) hc hi]
  have h1 : ∀ i < 8, ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) i).rotateRight 16).getLsbD
      (16 * r + 4 * c + B) = a1.getLsbD i := fun i hi => hrot 1 i (by decide) hi
  have h2 : ∀ i < 8, ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) i).rotateRight 32).getLsbD
      (16 * r + 4 * c + B) = a2.getLsbD i := fun i hi => hrot 2 i (by decide) hi
  have h3 : ∀ i < 8, ((bsPlaneAt (encode4Blocks b0 b1 b2 b3) i).rotateRight 48).getLsbD
      (16 * r + 4 * c + B) = a3.getLsbD i := fun i hi => hrot 3 i (by decide) hi
  generalize encode4Blocks b0 b1 b2 b3 = q at h0 h1 h2 h3 ⊢
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact mixCol_xor5 (h0 7 (by decide)) (h1 7 (by decide)) (h1 0 (by decide))
      (h2 0 (by decide)) (h3 0 (by decide))
  · exact mixCol_xor7 (h0 0 (by decide)) (h1 0 (by decide)) (h0 7 (by decide)) (h1 7 (by decide))
      (h1 1 (by decide)) (h2 1 (by decide)) (h3 1 (by decide))
  · exact mixCol_xor5 (h0 1 (by decide)) (h1 1 (by decide)) (h1 2 (by decide))
      (h2 2 (by decide)) (h3 2 (by decide))
  · exact mixCol_xor7 (h0 2 (by decide)) (h1 2 (by decide)) (h0 7 (by decide)) (h1 7 (by decide))
      (h1 3 (by decide)) (h2 3 (by decide)) (h3 3 (by decide))
  · exact mixCol_xor7 (h0 3 (by decide)) (h1 3 (by decide)) (h0 7 (by decide)) (h1 7 (by decide))
      (h1 4 (by decide)) (h2 4 (by decide)) (h3 4 (by decide))
  · exact mixCol_xor5 (h0 4 (by decide)) (h1 4 (by decide)) (h1 5 (by decide))
      (h2 5 (by decide)) (h3 5 (by decide))
  · exact mixCol_xor5 (h0 5 (by decide)) (h1 5 (by decide)) (h1 6 (by decide))
      (h2 6 (by decide)) (h3 6 (by decide))
  · exact mixCol_xor5 (h0 6 (by decide)) (h1 6 (by decide)) (h1 7 (by decide))
      (h2 7 (by decide)) (h3 7 (by decide))
  · exact (not_add_lt hk).elim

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
        (byteOfU64LE w 4) (byteOfU64LE w 5) (byteOfU64LE w 6) (byteOfU64LE w 7) = w :=
    fun w => BitVec.eq_of_getLsbD_eq fun j hj => by
      rw [packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj]
      have hd : j / 8 < 8 := nat_forall_lt (f := (· / 8)) (g := fun _ => 8) (by t_kernel_rfl) j hj
      have hdm := Nat.div_add_mod j 8; have hm : j % 8 < 8 := Nat.mod_lt j (by decide)
      generalize j / 8 = d at hd hdm ⊢
      rcases d with _ | _ | _ | _ | _ | _ | _ | _ | d
      all_goals try exact (not_add_lt hd).elim
      all_goals simp only [byteOfU64LE_getLsbD _ _ _ hm, hdm]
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
    have hd : j / 8 < 4 := nat_forall_lt (f := (· / 8)) (g := fun _ => 4) (by t_kernel_rfl) j h32
    generalize j / 8 = q at hd ⊢
    rcases q with _ | _ | _ | _ | q <;> first | exact (not_add_lt hd).elim | rfl
  · simp [h32, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h32)]
private theorem byteOfU64LE_low32 (w : BitVec 64) (s : Nat) (hs : s < 4) :
    byteOfU64LE (w &&& 0x00000000ffffffff#64) s = byteOfU32LE (w.setWidth 32) s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [byteOfU64LE_getLsbD _ s i hi, byteOfU32LE_getLsbD _ s i hi,
    BitVec.getLsbD_and, mask32_getLsbD, BitVec.getLsbD_setWidth]
  simp [mul_add_lt (k := 8) (m := 4) hs hi]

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
      byteOfU64LE_low32 w 0 (by decide), byteOfU64LE_low32 w 1 (by decide),
      byteOfU64LE_low32 w 2 (by decide), byteOfU64LE_low32 w 3 (by decide)]

public theorem bswapBits64_eq_bswap64 (x : BitVec 64) : bswapBits x = bswap64 x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [bswapBits, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and,
    CtKit.bswapBits_go_getLsbD x 8 j hj, bswap64, packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj]
  have hm : j % 8 < 8 := Nat.mod_lt j (by decide)
  have hd : j / 8 < 8 := nat_forall_lt (f := (· / 8)) (g := fun _ => 8) (by t_kernel_rfl) j hj
  generalize j / 8 = d at hd ⊢
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | d
  all_goals try exact (not_add_lt hd).elim
  all_goals simp only [byteOfU64LE_getLsbD _ _ _ hm]
private theorem neg_bit64 (x : BitVec 64) (b : Bool) (h : x.toNat = if b then 1 else 0) :
    -x = if b then 0xffffffffffffffff#64 else 0#64 := by
  cases b
  · rw [show x = 0#64 from BitVec.eq_of_toNat_eq (by simpa using h)]; rfl
  · rw [show x = 1#64 from BitVec.eq_of_toNat_eq (by simpa using h)]; rfl
private theorem neg_ushiftRight63 (x : BitVec 64) :
    -(x >>> 63) = if x.getLsbD 63 then 0xffffffffffffffff#64 else 0#64 := by
  apply neg_bit64
  have hlt2 : x.toNat / 2 ^ 63 < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 63)).mpr x.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD,
    Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hlt2]
  rcases hd : x.toNat / 2 ^ 63 with _ | _ | k <;>
    first | rfl | (rw [hd] at hlt2; exact (not_add_lt hlt2).elim)
private theorem neg_and_one64 (x : BitVec 64) :
    -(x &&& 1#64) = if x.getLsbD 0 then 0xffffffffffffffff#64 else 0#64 := by
  apply neg_bit64
  have hlt2 : x.toNat % 2 < 2 := Nat.mod_lt x.toNat (by decide)
  rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.getLsbD,
    Nat.testBit_zero]
  rcases hm : x.toNat % 2 with _ | _ | k <;>
    first | rfl | (rw [hm] at hlt2; exact (not_add_lt hlt2).elim)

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
    gf256Mul a (gf256Inv a) = 1#8 :=
  ((checkBpAndInvOf_sound checkBpAndInv_eq_true a).2.2.resolve_left ha).1

/-- `gf256Inv` is the two-sided multiplicative inverse over $\text{GF}(2^8)$ (`<= std3`). -/
public theorem gf256Inv_mul_left (a : BitVec 8) (ha : a ≠ 0#8) :
    gf256Mul (gf256Inv a) a = 1#8 :=
  ((checkBpAndInvOf_sound checkBpAndInv_eq_true a).2.2.resolve_left ha).2

end LeanQbe.T.Examples.Crypto.AesBitsliced
