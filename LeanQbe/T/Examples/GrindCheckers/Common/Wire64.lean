/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesWord

/-!
# `GrindCheckers.Common.Wire64`: Shared 64-Bit Word Streams, `coefK`, & `bytes64`/`array64` Bridges

Kernel-reducible (`@[expose]`) 64-bit little-endian stream primitives (`mask64`, `mask32`, `mask24`,
`mask8`, `low64`, `next64`, `skip64`, `coefK`, `signedMagK`, `streamOf` / `wordStream`) and
`bytes64`/`array64`/`SizedBytes` equivalence theorems shared across `Linarith`, `CommRing`,
`Cutsat`, `Field`, and `BvPoly` (`<= std3`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.GrindCheckers.Common

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.Curve25519Limbs

/-! ## 1. Masks, Stream Readers, & Two's-Complement `coefK` -/

/-- Mask for low 64 bits (`2^64 - 1`). -/
abbrev mask64 : Nat := 18446744073709551615

/-- Mask for low 32 bits (`2^32 - 1`). -/
abbrev mask32 : Nat := 4294967295

/-- Mask for low 24 bits (`2^24 - 1`). -/
abbrev mask24 : Nat := 16777215

/-- Mask for low 8 bits (`2^8 - 1`). -/
abbrev mask8 : Nat := 255

/-- Low 64-bit word of a little-endian `Nat` stream `r`. -/
abbrev low64 (r : Nat) : Nat := Nat.land r 18446744073709551615

/-- Advance a little-endian `Nat` stream `r` by one 64-bit word. -/
abbrev next64 (r : Nat) : Nat := Nat.shiftRight r 64

/-- Advance a little-endian `Nat` stream `r` by `k` 64-bit words. -/
abbrev skip64 (r k : Nat) : Nat := Nat.shiftRight r (Nat.mul 64 k)

/-- Signed two's-complement value of a 64-bit word `w < 2^64` (kernel-fast via `Bool.rec`). -/
noncomputable def coefK (w : Nat) : Int :=
  Bool.rec (Int.negSucc (Nat.sub 18446744073709551615 w)) (Int.ofNat w)
    (Nat.blt w 9223372036854775808)

/-- Alias for `coefK` used in `Field.Wire`. -/
noncomputable abbrev i64WordK (w : Nat) : Int := coefK w

/-- Signed `Int` from `(isNeg : Bool)` and `mag : Nat` (kernel-fast via `Bool.rec`). -/
noncomputable def signedMagK (isNeg : Bool) (mag : Nat) : Int :=
  Bool.rec (Int.ofNat mag)
    (Bool.rec (Int.negSucc (Nat.sub mag 1)) (Int.ofNat 0) (Nat.beq mag 0))
    isNeg

/-- Little-endian `Nat` stream of a list of 64-bit words. -/
def streamOf : List (BitVec 64) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * streamOf ws

/-- Alias for `streamOf` used in `CommRing.Wire` (`def`, not `abbrev`, so `simp` preserves head). -/
def wordStream : List (BitVec 64) → Nat := streamOf

end LeanQbe.T.Examples.GrindCheckers.Common

end

public section

namespace LeanQbe.T.Examples.GrindCheckers.Common

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.Curve25519Limbs

theorem coefK_eq_toInt (w : BitVec 64) : coefK w.toNat = w.toInt := by
  unfold coefK
  have hlt := w.isLt
  by_cases h : w.toNat < 9223372036854775808
  · have hb : Nat.blt w.toNat 9223372036854775808 = true := by rw [Nat.blt_eq]; exact h
    rw [hb]
    show Int.ofNat w.toNat = w.toInt
    rw [BitVec.toInt_eq_toNat_cond]
    have h2 : 2 * w.toNat < 2 ^ 64 := by omega
    simp [h2]
  · have hb : Nat.blt w.toNat 9223372036854775808 = false :=
      Bool.eq_false_iff.mpr (fun h' => h (Nat.blt_eq.mp h'))
    rw [hb]
    show Int.negSucc (18446744073709551615 - w.toNat) = w.toInt
    rw [BitVec.toInt_eq_toNat_cond]
    have h2 : ¬ 2 * w.toNat < 2 ^ 64 := by omega
    simp only [h2, ↓reduceIte]; omega

theorem i64WordK_eq (w : Nat) (hw : w < 2 ^ 64) :
    i64WordK w = (BitVec.ofNat 64 w).toInt := by
  have h1 := coefK_eq_toInt (BitVec.ofNat 64 w)
  simpa [i64WordK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] using h1

theorem signedMagK_eq (neg : Bool) (mag : Nat) :
    signedMagK neg mag = if neg then -(mag : Int) else (mag : Int) := by
  unfold signedMagK
  cases neg
  · rfl
  · cases mag with
    | zero => rfl
    | succ m =>
      have hb : Nat.beq (m + 1) 0 = false := by simp [Nat.beq]
      rw [hb]; dsimp only; simp [Int.negSucc_eq]

theorem land_mask64 (n : Nat) : Nat.land n mask64 = n % 2 ^ 64 :=
  Nat.and_two_pow_sub_one_eq_mod n 64

theorem land_mask32 (n : Nat) : Nat.land n mask32 = n % 2 ^ 32 :=
  Nat.and_two_pow_sub_one_eq_mod n 32

theorem land_mask24 (n : Nat) : Nat.land n mask24 = n % 2 ^ 24 :=
  Nat.and_two_pow_sub_one_eq_mod n 24

theorem land_mask8 (n : Nat) : Nat.land n mask8 = n % 2 ^ 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 8

theorem low64_eq_mod (r : Nat) : low64 r = r % 2 ^ 64 := land_mask64 r

theorem next64_eq_div (r : Nat) : next64 r = r / 2 ^ 64 :=
  Nat.shiftRight_eq_div_pow r 64

theorem skip64_eq_div (r k : Nat) : skip64 r k = r / 2 ^ (64 * k) :=
  Nat.shiftRight_eq_div_pow r (64 * k)

theorem low64_lt (r : Nat) : low64 r < 2 ^ 64 := by
  rw [low64_eq_mod]; exact Nat.mod_lt r (by decide)

theorem low64_mod_ge (r m : Nat) (h : 64 ≤ m) :
    low64 (r % 2 ^ m) = low64 r := by
  rw [low64_eq_mod, low64_eq_mod]
  exact Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 2 h)

theorem next64_mod_ge (r m : Nat) (h : 64 ≤ m) :
    next64 (r % 2 ^ m) = next64 r % 2 ^ (m - 64) := by
  rw [next64_eq_div, next64_eq_div]
  have hm : m = (m - 64) + 64 := by omega
  conv => lhs; rw [hm, Nat.pow_add]
  rw [Nat.mod_mul_left_div_self]

theorem skip64_mod_ge (r k m : Nat) (h : 64 * k ≤ m) :
    skip64 (r % 2 ^ m) k = skip64 r k % 2 ^ (m - 64 * k) := by
  rw [skip64_eq_div, skip64_eq_div]
  have hm : m = (m - 64 * k) + 64 * k := by omega
  conv => lhs; rw [hm, Nat.pow_add]
  rw [Nat.mod_mul_left_div_self]

theorem shiftRight_add_eq (n a b : Nat) :
    Nat.shiftRight (Nat.shiftRight n a) b = Nat.shiftRight n (a + b) := by
  change (n >>> a) >>> b = n >>> (a + b)
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]

theorem shiftRight_mod_pow_land (x k off w : Nat) (h : off + w ≤ k) :
    Nat.land (Nat.shiftRight (x % 2 ^ k) off) (2 ^ w - 1) =
      Nat.land (Nat.shiftRight x off) (2 ^ w - 1) := by
  change ((x % 2 ^ k) >>> off) &&& (2 ^ w - 1) = (x >>> off) &&& (2 ^ w - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k = 2 ^ off * 2 ^ (k - off) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  rw [hpow, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd (x / 2 ^ off) (Nat.pow_dvd_pow 2 (by omega))

theorem nat_mod_land_mask64 {s rem : Nat} (hrem : 1 ≤ rem) :
    (s % 2 ^ (64 * rem)) &&& mask64 = s &&& mask64 :=
  shiftRight_mod_pow_land s (64 * rem) 0 64 (by omega)

theorem nat_mod_shift_sub {s rem k : Nat} (hk : k ≤ rem) :
    (s % 2 ^ (64 * rem)) >>> (64 * k) = (s >>> (64 * k)) % 2 ^ (64 * (rem - k)) := by
  have h := skip64_mod_ge s k (64 * rem) (by omega)
  rwa [show 64 * rem - 64 * k = 64 * (rem - k) by omega] at h

theorem nat_mod_low_le {s rem k : Nat} (hk : k ≤ rem) :
    (s % 2 ^ (64 * rem)) % 2 ^ (64 * k) = s % 2 ^ (64 * k) :=
  Nat.mod_mod_of_dvd s (Nat.pow_dvd_pow 2 (by omega))

/-! ## 2. `streamOf` / `wordStream` Indexing & Shifting -/

theorem land_mask64_streamOf_cons (w : BitVec 64) (ws : List (BitVec 64)) :
    Nat.land (streamOf (w :: ws)) mask64 = w.toNat := by
  rw [land_mask64, streamOf, Nat.mul_comm (2 ^ 64), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt w.isLt]

theorem low64_wordStream_cons (w : BitVec 64) (t : List (BitVec 64)) :
    low64 (wordStream (w :: t)) = w.toNat :=
  land_mask64_streamOf_cons w t

theorem next64_wordStream_cons (w : BitVec 64) (t : List (BitVec 64)) :
    next64 (wordStream (w :: t)) = wordStream t := by
  rw [next64_eq_div]
  change (w.toNat + 2 ^ 64 * streamOf t) / 2 ^ 64 = streamOf t
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt w.isLt, Nat.zero_add]

theorem shiftRight_streamOf_drop (ws : List (BitVec 64)) :
    ∀ k, Nat.shiftRight (streamOf ws) (64 * k) = streamOf (ws.drop k)
  | 0 => by simp [Nat.shiftRight]
  | k + 1 => by
    cases ws with
    | nil =>
      change streamOf [] >>> (64 * (k + 1)) = streamOf []
      simp [streamOf, Nat.shiftRight_eq_div_pow]
    | cons w rest =>
      rw [show 64 * (k + 1) = 64 + 64 * k by omega, ← shiftRight_add_eq]
      change Nat.shiftRight (next64 (wordStream (w :: rest))) (64 * k) = _
      rw [next64_wordStream_cons]
      exact shiftRight_streamOf_drop rest k

theorem skip64_wordStream (ws : List (BitVec 64)) (k : Nat) :
    skip64 (wordStream ws) k = wordStream (ws.drop k) :=
  shiftRight_streamOf_drop ws k

theorem streamOf_getD_eq (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    Nat.land (Nat.shiftRight (streamOf ws) (64 * k)) mask64 = (ws[k]'hk).toNat := by
  rw [shiftRight_streamOf_drop, List.drop_eq_getElem_cons hk, land_mask64_streamOf_cons]

theorem wordStream_mod_pow64 (ws : List (BitVec 64)) (k : Nat) (h : ws.length ≤ k) :
    wordStream ws < 2 ^ (64 * k) := by
  induction ws generalizing k with
  | nil => simp [wordStream, streamOf]; exact Nat.pow_pos (by decide)
  | cons w t ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons] at h
      have ht := ih k (by omega)
      have hw := w.isLt
      change w.toNat + 2 ^ 64 * wordStream t < 2 ^ (64 * (k + 1))
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (64 * k))]
      have hpos : 1 ≤ 2 ^ (64 * k) := Nat.pow_pos (by decide)
      have h2 : 2 ^ 64 * wordStream t ≤ 2 ^ 64 * (2 ^ (64 * k) - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      calc w.toNat + 2 ^ 64 * wordStream t
          < 2 ^ 64 + 2 ^ 64 * (2 ^ (64 * k) - 1) := by omega
        _ = 2 ^ 64 * (1 + (2 ^ (64 * k) - 1)) := by rw [Nat.mul_add, Nat.mul_one]
        _ = 2 ^ 64 * 2 ^ (64 * k) := by rw [Nat.add_sub_cancel' hpos]

/-! ## 3. `bytes64` ↔ `limbsVal` / `streamOf`, `array64`, & `SizedBytes` -/

theorem limbsVal_eq_streamOf (ws : List (BitVec 64)) : limbsVal ws = streamOf ws := by
  induction ws with
  | nil => rfl
  | cons w t ih => show w.toNat + 2 ^ 64 * limbsVal t = _; rw [ih]; rfl

/-- Little-endian `Nat` value of `bytes64 ws` equals `limbsVal ws`. -/
theorem littleEndian_bytes64_limbsVal (ws : List (BitVec 64)) :
    littleEndian (bytes64 ws) = limbsVal ws :=
  LeanQbe.T.Examples.Native.Curve25519Limbs.littleEndian_bytes64 ws

/-- Little-endian `Nat` value of `bytes64 ws` equals `streamOf ws` (`wordStream ws`). -/
theorem littleEndian_bytes64_eq (ws : List (BitVec 64)) :
    littleEndian (bytes64 ws) = streamOf ws := by
  rw [littleEndian_bytes64_limbsVal, limbsVal_eq_streamOf]

/-- Length of `bytes64 ws` is `8 * ws.length`. -/
theorem bytes64_length_eq (ws : List (BitVec 64)) :
    (bytes64 ws).length = 8 * ws.length :=
  bytes64_length ws

theorem sizedBytes_mod_limbsVal {P : SizedBytes} {ws : List (BitVec 64)}
    (h : bytes64 ws = P.toList) :
    P.n % 2 ^ (64 * ws.length) = limbsVal ws := by
  have hlen : P.len = 8 * ws.length := by
    have h1 := congrArg List.length h
    rw [bytes64_length_eq, SizedBytes.toList_length] at h1
    exact h1.symm
  have hmod : P.toNat = P.n % 2 ^ (64 * ws.length) := by
    rw [SizedBytes.toNat, hlen, show 8 * (8 * ws.length) = 64 * ws.length by omega]
  rw [← hmod, ← SizedBytes.littleEndian_toList, ← h, littleEndian_bytes64_limbsVal]

private theorem bytes64_eq_wordsToBytes64 (ws : List (BitVec 64)) :
    bytes64 ws = BytesWord.wordsToBytes64 ws := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 t =
      BytesWord.u64ToBytesLE w ++ BytesWord.wordsToBytes64 t
    rw [BytesWord.int_toBytes8_eq_u64ToBytesLE, ih]

/-- Every byte list of length `8 * k` equals `bytes64 ws` for a `k`-word list `ws`. -/
theorem exists_words64 (k : Nat) (bs : List UInt8) (hlen : bs.length = 8 * k) :
    ∃ ws : List (BitVec 64), ws.length = k ∧ bytes64 ws = bs :=
  ⟨BytesWord.bytesToWords64 bs, by rw [BytesWord.bytesToWords64_length, hlen]; omega,
    by rw [bytes64_eq_wordsToBytes64, BytesWord.wordsToBytes64_bytesToWords64 (by omega)]⟩

/-- Alias for `exists_words64`. -/
abbrev exists_words := @exists_words64

theorem bytesOf_i64_eq_bytes64 (ws : List (BitVec 64)) :
    bytesOf (t := i64) ws = bytes64 ws := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 ((toBits i64 w).setWidth 64).toInt ++ bytesOf (t := i64) t =
      Int.toBytes 8 w.toInt ++ bytes64 t
    rw [ih]; rfl

/-- `bytesOf (t := i64)` is injective on `List (BitVec 64)`. -/
theorem bytesOf64_inj {xs ys : List (BitVec 64)}
    (h : bytesOf (t := i64) xs = bytesOf (t := i64) ys) : xs = ys := by
  rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64,
    bytes64_eq_wordsToBytes64, bytes64_eq_wordsToBytes64] at h
  rw [← BytesWord.bytesToWords64_wordsToBytes64 xs, ← BytesWord.bytesToWords64_wordsToBytes64 ys, h]

/-- An `array64` of 64-bit words is spatially equal to `bytes p (bytes64 ws)`. -/
theorem array64_eq_bytes (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytes64 ws) := by
  rw [bytes64_eq_wordsToBytes64]
  exact BytesWord.array64_eq_bytes_wordsToBytes64 p ws h

/-- Split an `array64` at word index `k ≤ ws.length`. -/
theorem array64_split (p : BitVec 64) (ws : List (BitVec 64)) (k : Nat)
    (hk : k ≤ ws.length) (_h : 8 * ws.length ≤ 2 ^ 64 := by omega) :
    array64 p ws =
      (array64 p (ws.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k ws]
  rw [array64_append, List.length_take_of_le hk]

end LeanQbe.T.Examples.GrindCheckers.Common

end
