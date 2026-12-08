/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesBitsliced.Program
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.C0Grind

/-!
# Bitsliced AES & GHASH Word-Level Algebraic Equivalence Proofs (`AesBitsliced.Algebra`, `<= std3`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Crypto.AesBitsliced

open LeanQbe.T LeanQbe.T.C0Grind
open scoped LeanQbe.T.C0Grind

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
  dsimp only [interleaveOutWords, interleaveInWords, compact32Word, spread32Word]
  refine Prod.ext ?_ ?_ <;> c0_bv_bit_grind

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
  dsimp only [byteOfU64LE, packU64LE]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> c0_bv_bit_grind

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
  have hs := AesBlock.ofWords64LE_toWords64LE s
  conv => rhs; rw [← hs]
  dsimp only [interleaveInWords, spread32Word]
  rcases c with _ | _ | _ | _ | _ <;> try omega
  all_goals
    rcases r with _ | _ | _ | _ | _ <;> try omega
    all_goals
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
      all_goals
        dsimp only [AesBlock.ofWords64LE, AesBlock.atRCNat, AesBlock.getByteNat, byteOfU64LE]
        simp (config := { decide := true })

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
theorem bpSboxByte_eq_sbox (x : BitVec 8) : bpSboxByte x = sbox x :=
  bv8_all_eq (by t_kernel_rfl) x

private theorem bpSboxWords_lane_eq (q : BsWords) (j : Nat) (hj : j < 64) (k : Nat) (hk : k < 8) :
    let m (i : Nat) : BitVec 64 :=
      if (bsPlaneAt q i).getLsbD j then 0xffffffffffffffff#64 else 0#64
    (bsPlaneAt (bpSboxWords q) k).getLsbD j =
      (bsPlaneAt (bpSboxWords ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7⟩) k).getLsbD 0 := by
  dsimp only
  have hm : ∀ w : BitVec 64,
      (if w.getLsbD j then (0xffffffffffffffff#64 : BitVec 64) else 0#64).getLsbD 0 =
        w.getLsbD j := fun w => by cases w.getLsbD j <;> rfl
  have hdj : decide (j < 64) = true := decide_eq_true hj
  have hd0 : decide (0 < 64) = true := rfl
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals
    simp only [bsPlaneAt, bpSboxWords, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      BitVec.getLsbD_not, hdj, hd0, Bool.true_and, hm]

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

private theorem shiftRowsWord_getLsbD (x : BitVec 64) (B r c : Nat)
    (hB : B < 4) (hr : r < 4) (hc : c < 4) :
    (shiftRowsWord x).getLsbD (16 * r + 4 * c + B) =
      x.getLsbD (16 * r + 4 * ((c + r) % 4) + B) := by
  dsimp only [shiftRowsWord]
  rcases r with _ | _ | _ | _ | _ <;> try omega
  all_goals
    rcases c with _ | _ | _ | _ | _ <;> try omega
    all_goals
      rcases B with _ | _ | _ | _ | _ <;> try omega
      all_goals
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_ushiftRight]
        simp (config := { decide := true })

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
  have h02 : ∀ x : BitVec 8, gf256Mul 0x02#8 x = xtime x := bv8_all_eq (by t_kernel_rfl)
  have h03 : ∀ x : BitVec 8, gf256Mul 0x03#8 x = xtime x ^^^ x := bv8_all_eq (by t_kernel_rfl)
  have hxt : ∀ d : BitVec 8,
      packBits8 (d.getLsbD 7) (d.getLsbD 0 ^^ d.getLsbD 7) (d.getLsbD 1)
        (d.getLsbD 2 ^^ d.getLsbD 7) (d.getLsbD 3 ^^ d.getLsbD 7)
        (d.getLsbD 4) (d.getLsbD 5) (d.getLsbD 6) = xtime d := bv8_all_eq (by t_kernel_rfl)
  have hxtx : xtime (a0 ^^^ a1) = xtime a0 ^^^ xtime a1 := by
    clear h02 h03 hxt
    dsimp only [xtime]; rw [BitVec.getLsbD_xor]
    cases a0.getLsbD 7 <;> cases a1.getLsbD 7 <;>
      (simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, ↓reduceIte];
       apply BitVec.eq_of_getLsbD_eq; intro i _
       simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]; grind)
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
      dsimp only [mixColumns, mixColumn, AesBlock.atRCNat, AesBlock.getByteNat]
      c0_bv_bit_grind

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
    intro w; dsimp only [packU64LE, byteOfU64LE]; c0_bv_bit_grind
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
  dsimp only [packU64LE, packU32LE]; c0_bv_bit_grind

private theorem byteOfU64LE_low32 (w : BitVec 64) (s : Nat) (_hs : s < 4) :
    byteOfU64LE (w &&& 0x00000000ffffffff#64) s = byteOfU32LE (w.setWidth 32) s := by
  dsimp only [byteOfU64LE, byteOfU32LE]; c0_bv_bit_grind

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
  simp only [bswapBits, bswapBits.go, bswap64, packU64LE, byteOfU64LE,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  have : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) ∨
      (32 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 56) ∨ (56 ≤ j ∧ j < 64) := by omega
  rcases this with h | h | h | h | h | h | h | h <;> grind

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
  have hones : ∀ u : BitVec 64, u &&& 0xffffffffffffffff#64 = u := fun u => by c0_bv_bit_grind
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
