module

public import PolyDenote.Records
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.Bytes

/-!
# `PolyNorm.Bytes`: byte buffers as word arrays, and as the kernel's `Nat`

The native ABI hands the normalizer byte buffers; the C0 code reads them as `u64` words; the
kernel sees them as one `Nat` (`SizedBytes`). This file connects the three:

* `exists_words`, `array64_eq_bytes`: a buffer of `8 * k` bytes is an `array64` of `k` words;
* `lcB bs n`: the first `n` records of a byte string, read from its little-endian `Nat` exactly
  as `PolyDenote.denoteK` reads them;
* `lcB_bytes64`: on the bytes of a word array these are the records of the words.
-/

set_option autoImplicit false

namespace PolyNorm

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native PolyDenote
open LeanQbe.T.Examples.Native.Curve25519Limbs

/-- The first `n` records of a byte string, as a linear combination. -/
@[expose] public noncomputable def lcB (bs : List UInt8) (n : Nat) : LC :=
  lcOf n (littleEndian bs)

private theorem limbsVal_eq_streamOf (ws : List (BitVec 64)) : limbsVal ws = streamOf ws := by
  induction ws with
  | nil => rfl
  | cons w t ih => show w.toNat + 2 ^ 64 * limbsVal t = _; rw [ih]; rfl

/-- The little-endian value of the bytes of a word array is the kernel's `Nat` for it. -/
public theorem littleEndian_bytes64_eq (ws : List (BitVec 64)) :
    littleEndian (bytes64 ws) = streamOf ws := by
  rw [littleEndian_bytes64, limbsVal_eq_streamOf]

/-- The records of the bytes of a word array are the records of the words. -/
public theorem lcB_bytes64 (ws : List (BitVec 64)) (n : Nat) (h : 2 * n ≤ ws.length) :
    lcB (bytes64 ws) n = toLC (recsW ws n) := by
  rw [lcB, littleEndian_bytes64_eq, lcOf_streamOf ws n h]

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

/-- Every string of `8 * k` bytes is the bytes of `k` words. -/
public theorem exists_words :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytes64 ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++ bytes64 ws = bs
    rw [hbw, toBytes_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 8 bs

private theorem bytesOf_i64_eq_bytes64 (ws : List (BitVec 64)) :
    bytesOf (t := i64) ws = bytes64 ws := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 ((toBits i64 w).setWidth 64).toInt ++ bytesOf (t := i64) t =
      Int.toBytes 8 w.toInt ++ bytes64 t
    rw [ih]
    rfl

/-- An array of 64-bit words is exactly its bytes. -/
public theorem array64_eq_bytes (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytes64 ws) := by
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p ws h hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 ws))).symm
  · intro hm
    rw [← hm]
    exact array64_bytes p ws h

/-- A byte buffer splits at any offset into two adjacent buffers. -/
public theorem bytes_split_at (a : BitVec 64) (bs : List UInt8) (i : Nat)
    (hi : i ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    bytes a bs = (bytes a (bs.take i) ⋆ bytes (a + BitVec.ofNat 64 i) (bs.drop i)) := by
  conv => lhs; rw [← List.take_append_drop i bs]
  rw [show bytes a (bs.take i ++ bs.drop i) = _ from
    eq_append_At a (bs.take i) (bs.drop i) (by simp; omega), List.length_take_of_le hi]
  rfl

end PolyNorm
