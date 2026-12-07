/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Wire
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Logic.Bytes

/-!
# `GrindCheckers.AC.Bytes`: 32-bit word arrays, byte buffers, and `SizedBytes` streams

Connects the three representations used across the C0 solver, native ABI, and kernel `denoteAcK`:
* `exists_words32` & `array32_eq_bytes`: every buffer of `4 * k` bytes is an `array (t := i32)`
  of `k` 32-bit words;
* `littleEndian_bytesOf32_eq_stream32`: the little-endian `Nat` value of `bytesOf (t := i32) ws`
  is `stream32 ws`;
* `sizedBytes_eq_stream32_add`: for any `b : SizedBytes` whose `b.toList = bytesOf (t := i32) ws`,
  `b.n = stream32 ws + 2 ^ (32 * ws.length) * (b.n / 2 ^ (8 * b.len))`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native

private theorem int_ofBytes_eq_littleEndian (bs : List UInt8) :
    Int.ofBytes bs = (littleEndian bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [Int.ofBytes_cons, ih, littleEndian]
    omega

private theorem toBytes4_ofInt32_eq (x : Int) :
    Int.toBytes 4 (BitVec.ofInt 32 x).toInt = Int.toBytes 4 x := by
  rw [← Int.toBytes_emod 4, ← Int.toBytes_emod 4 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 32 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 32 x).toNat : Int) = x % (2 ^ 32 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 32 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 32 = ((2 ^ 32 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

private theorem bv32_toInt_take32 (w : BitVec 32) :
    (w.toInt).take 32 = (w.toNat : Int) := by
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hw := w.isLt
  cases w.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · simp only [↓reduceIte]
    have hsub : ((w.toNat : Int) - 4294967296) % 4294967296 = (w.toNat : Int) % 4294967296 :=
      Int.sub_emod_right _ _
    change ((w.toNat : Int) - 4294967296) % 4294967296 = _
    rw [hsub]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem littleEndian_toBytes4 (w : BitVec 32) :
    littleEndian (Int.toBytes 4 w.toInt) = w.toNat := by
  have h := ofBytes_toBytes 4 w.toInt
  rw [int_ofBytes_eq_littleEndian, show 8 * 4 = 32 from rfl, bv32_toInt_take32] at h
  exact Int.ofNat.inj h

/-- Every byte list of length `4 * k` decodes to `k` little-endian `BitVec 32` words. -/
public theorem exists_words32 :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 4 * k → ∃ ws : List (BitVec 32), ws.length = k ∧ bytesOf (t := i32) ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h4 : 4 ≤ bs.length := by omega
    have hlen1 : (bs.take 4).length = 4 := List.length_take_of_le h4
    have hlen2 : (bs.drop 4).length = 4 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words32 k (bs.drop 4) hlen2
    refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.take 4)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes (bs.take 4))).toInt ++
      bytesOf (t := i32) ws = bs
    rw [hbw, toBytes4_ofInt32_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 4)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 4 bs

/-- An `array (t := i32)` of 32-bit words is spatially equal to its `bytesOf` buffer. -/
public theorem array32_eq_bytes (p : BitVec 64) (ws : List (BitVec 32))
    (h : 4 * ws.length ≤ 2 ^ 64) : array (t := i32) p ws = bytes p (bytesOf (t := i32) ws) := by
  funext m
  apply propext
  constructor
  · intro hm
    exact (array_eq_bytesOf (t := i32) p ws h hm).symm
  · intro hm
    rw [← hm]
    exact array_bytes (t := i32) p ws h

/-- Little-endian `Nat` value of `bytesOf (t := i32) ws` equals `stream32 ws`. -/
public theorem littleEndian_bytesOf32_eq_stream32 (ws : List (BitVec 32)) :
    littleEndian (bytesOf (t := i32) ws) = stream32 ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hcons : bytesOf (t := i32) (w :: rest) =
        Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest := rfl
    rw [hcons, littleEndian_append, Int.toBytes_length, littleEndian_toBytes4, ih]
    rfl

/-- Any `b : SizedBytes` whose decoded byte list is `bytesOf (t := i32) ws` satisfies
`b.n = stream32 ws + 2 ^ (32 * ws.length) * (b.n / 2 ^ (8 * b.len))`. -/
public theorem sizedBytes_eq_stream32_add (b : SizedBytes) (ws : List (BitVec 32))
    (hbs : bytesOf (t := i32) ws = b.toList) :
    b.n = stream32 ws + 2 ^ (32 * ws.length) * (b.n / 2 ^ (8 * b.len)) := by
  have hlen : b.len = 4 * ws.length := by
    have h1 := congrArg List.length hbs
    have h2 : (bytesOf (t := i32) ws).length = 4 * ws.length := by
      simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) ws
    rw [h2, SizedBytes.toList_length] at h1
    exact h1.symm
  have hle : b.toNat = stream32 ws := by
    rw [← SizedBytes.littleEndian_toList, ← hbs, littleEndian_bytesOf32_eq_stream32]
  have hdm := Nat.div_add_mod b.n (2 ^ (8 * b.len))
  change _ = b.n at hdm
  have h8 : 8 * b.len = 32 * ws.length := by omega
  unfold SizedBytes.toNat at hle
  rw [hle, h8] at hdm
  rw [h8]
  omega

/-- Split a byte buffer at byte offset `i` into two adjacent `bytes` assertions. -/
public theorem bytes_split_at (a : BitVec 64) (bs : List UInt8) (i : Nat)
    (hi : i ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    bytes a bs = (bytes a (bs.take i) ⋆ bytes (a + BitVec.ofNat 64 i) (bs.drop i)) := by
  conv => lhs; rw [← List.take_append_drop i bs]
  rw [show bytes a (bs.take i ++ bs.drop i) = _ from
    eq_append_At a (bs.take i) (bs.drop i) (by simp; omega), List.length_take_of_le hi]
  rfl

/-- Split an `array (t := i32)` of length `4 * cap` into 4 disjoint slices of length `cap`. -/
public theorem array32_split4 (w : BitVec 64) (ws : List (BitVec 32)) (cap : Nat)
    (hlen : ws.length = 4 * cap) (hfit : 16 * cap ≤ 2 ^ 64) :
    ∃ s0 s1 s2 s3 : List (BitVec 32),
      s0.length = cap ∧ s1.length = cap ∧ s2.length = cap ∧ s3.length = cap ∧
      array (t := i32) w ws =
        (array (t := i32) w s0 ⋆
          array (t := i32) (w + BitVec.ofNat 64 (4 * cap)) s1 ⋆
          array (t := i32) (w + BitVec.ofNat 64 (8 * cap)) s2 ⋆
          array (t := i32) (w + BitVec.ofNat 64 (12 * cap)) s3) := by
  let s0 := ws.take cap
  let r1 := ws.drop cap
  let s1 := r1.take cap
  let r2 := r1.drop cap
  let s2 := r2.take cap
  let s3 := r2.drop cap
  have hs0 : s0.length = cap := by simp [s0, hlen]; omega
  have hr1 : r1.length = 3 * cap := by simp [r1, hlen]; omega
  have hs1 : s1.length = cap := by simp [s1, hr1]; omega
  have hr2 : r2.length = 2 * cap := by simp [r2, hr1]; omega
  have hs2 : s2.length = cap := by simp [s2, hr2]; omega
  have hs3 : s3.length = cap := by simp [s3, hr2]; omega
  have hws : ws = s0 ++ (s1 ++ (s2 ++ s3)) := by
    dsimp only [s0, r1, s1, r2, s2, s3]
    rw [List.take_append_drop, List.take_append_drop, List.take_append_drop]
  refine ⟨s0, s1, s2, s3, hs0, hs1, hs2, hs3, ?_⟩
  conv => lhs; rw [hws]
  have hsp1 := array_append (t := i32) w s0 (s1 ++ (s2 ++ s3))
  have hsp2 := array_append (t := i32) (w + BitVec.ofNat 64 (4 * cap)) s1 (s2 ++ s3)
  have hsp3 := array_append (t := i32) (w + BitVec.ofNat 64 (8 * cap)) s2 s3
  have hb : (i32 : Ty).bytes = 4 := rfl
  simp only [hb, hs0, hs1, hs2] at hsp1 hsp2 hsp3
  have ha2 : w + BitVec.ofNat 64 (4 * cap) + BitVec.ofNat 64 (4 * cap) =
      w + BitVec.ofNat 64 (8 * cap) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha3 : w + BitVec.ofNat 64 (8 * cap) + BitVec.ofNat 64 (4 * cap) =
      w + BitVec.ofNat 64 (12 * cap) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha2] at hsp2
  rw [ha3] at hsp3
  rw [hsp1, hsp2, hsp3]
  ac_rfl

/-- Recombine 4 adjacent `array (t := i32)` slices of length `cap` into `bytes w wb'` of length
`16 * cap`. -/
public theorem array32_join4_to_bytes (w : BitVec 64)
    (s0 s1 s2 s3 : List (BitVec 32)) (cap : Nat)
    (hs0 : s0.length = cap) (hs1 : s1.length = cap)
    (hs2 : s2.length = cap) (hs3 : s3.length = cap)
    (hfit : 16 * cap ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) w s0 ⋆
      array (t := i32) (w + BitVec.ofNat 64 (4 * cap)) s1 ⋆
      array (t := i32) (w + BitVec.ofNat 64 (8 * cap)) s2 ⋆
      array (t := i32) (w + BitVec.ofNat 64 (12 * cap)) s3 ⋆ R) m) :
    ∃ wb' : List UInt8, wb'.length = 16 * cap ∧ (bytes w wb' ⋆ R) m := by
  let ws' := s0 ++ (s1 ++ (s2 ++ s3))
  have hsp1 := array_append (t := i32) w s0 (s1 ++ (s2 ++ s3))
  have hsp2 := array_append (t := i32) (w + BitVec.ofNat 64 (4 * cap)) s1 (s2 ++ s3)
  have hsp3 := array_append (t := i32) (w + BitVec.ofNat 64 (8 * cap)) s2 s3
  have hb : (i32 : Ty).bytes = 4 := rfl
  simp only [hb, hs0, hs1, hs2] at hsp1 hsp2 hsp3
  have ha2 : w + BitVec.ofNat 64 (4 * cap) + BitVec.ofNat 64 (4 * cap) =
      w + BitVec.ofNat 64 (8 * cap) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha3 : w + BitVec.ofNat 64 (8 * cap) + BitVec.ofNat 64 (4 * cap) =
      w + BitVec.ofNat 64 (12 * cap) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha2] at hsp2
  rw [ha3] at hsp3
  have heq : array (t := i32) w ws' =
      (array (t := i32) w s0 ⋆
        array (t := i32) (w + BitVec.ofNat 64 (4 * cap)) s1 ⋆
        array (t := i32) (w + BitVec.ofNat 64 (8 * cap)) s2 ⋆
        array (t := i32) (w + BitVec.ofNat 64 (12 * cap)) s3) := by
    dsimp only [ws']; rw [hsp1, hsp2, hsp3]; ac_rfl
  have hwsLen : ws'.length = 4 * cap := by simp [ws', hs0, hs1, hs2, hs3]; omega
  have hmArr : (array (t := i32) w ws' ⋆ R) m := by
    refine sep_cast hm ?_
    rw [heq]
  rw [array32_eq_bytes w ws' (by omega)] at hmArr
  refine ⟨bytesOf (t := i32) ws', ?_, hmArr⟩
  have hbl : (bytesOf (t := i32) ws').length = 4 * ws'.length := by
    simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) ws'
  omega

end LeanQbe.T.Examples.GrindCheckers.AC
