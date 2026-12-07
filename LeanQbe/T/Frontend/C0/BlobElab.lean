module

public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.Arith
public meta import Lean.Elab.Command
public meta import Lean.Elab.Eval

/-!
# Large Read-Only Constant Data Blobs (`c0_rodata_blob!`)

Provides `O(1)`-`.olean` compile-time elaboration of large read-only byte/integer blobs
without `List UInt8` literal explosion or `maxRecDepth` failures in the kernel:

* `hexDecodeExact n s`: `ByteArray.mk (Array.ofFn ...)` decoder from a compact hex `String`
  with an `O(1)` length theorem `hexDecodeExact_toList_length`.
* `bytesReadU{8,16,32,64}`: explicit little-endian readers on `List UInt8`, with FrameCalc
  `Int.ofBytes`/`Int.toBytes` slice bridges and pure `loadVal` lemmas over caller-supplied
  `(bytes p bs ⋆ R) m` slabs (`0` legacy `@[c0_load]` or `C0StepRules` dependencies).
* `c0_rodata_blob! [(ty := u8|u16|u32|u64)] Name (<hexStr> | <byteArrayTerm>)`: emits
  non-`@[expose]` `Name.ba` / `Name.bytes`, `[grind hom] Name.bytes_length`, `Name.TableWf` +
  `O(1)` `Name.bytes_wf`, typed `Name.read` / `Name.readByte` accessors, FrameCalc slice lemmas
  (`Name.read_of_slice`, `Name.readByte_of_slice`), and explicit `Name.load_*` theorems.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

open Lean Elab Meta Std Std.ExtHashMap
open LeanQbe.T

/-! ## Hex Codec & `O(1)` Length Proof -/

@[inline] private def hexNibbleByte (b : UInt8) : UInt8 :=
  if 48 ≤ b && b ≤ 57 then b - 48
  else if 97 ≤ b && b ≤ 102 then b - 87
  else if 65 ≤ b && b ≤ 70 then b - 55
  else 0

/-- Decode `n` bytes from hex string `s`. Proving `(hexDecodeExact n s).data.toList.length = n`
touches only `Array.ofFn` size (`O(1)` in kernel time/memory). -/
def hexDecodeExact (n : Nat) (s : String) : ByteArray :=
  let raw := s.toUTF8.data
  ByteArray.mk (Array.ofFn fun i : Fin n =>
    let hi := raw[2 * i.val]?.getD 48
    let lo := raw[2 * i.val + 1]?.getD 48
    (hexNibbleByte hi <<< 4) ||| hexNibbleByte lo)

theorem hexDecodeExact_toList_length (n : Nat) (s : String) :
    (hexDecodeExact n s).data.toList.length = n := by
  simp [hexDecodeExact]

/-! ## Explicit Little-Endian Byte-Slice Readers -/

/-- Read an 8-bit lane from `bs` at byte offset `off` (0-padded out of bounds). -/
@[expose] def bytesReadU8 (bs : List UInt8) (off : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (bs[off]?.getD 0).toNat

/-- Read a 16-bit little-endian lane from `bs` at byte offset `off`. -/
@[expose] def bytesReadU16 (bs : List UInt8) (off : Nat) : BitVec 16 :=
  let b0 := BitVec.ofNat 16 (bs[off]?.getD 0).toNat
  let b1 := BitVec.ofNat 16 (bs[off + 1]?.getD 0).toNat
  b0 ||| (b1 <<< 8)

/-- Read a 32-bit little-endian lane from `bs` at byte offset `off`. -/
@[expose] def bytesReadU32 (bs : List UInt8) (off : Nat) : BitVec 32 :=
  let b0 := BitVec.ofNat 32 (bs[off]?.getD 0).toNat
  let b1 := BitVec.ofNat 32 (bs[off + 1]?.getD 0).toNat
  let b2 := BitVec.ofNat 32 (bs[off + 2]?.getD 0).toNat
  let b3 := BitVec.ofNat 32 (bs[off + 3]?.getD 0).toNat
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Read a 64-bit little-endian lane from `bs` at byte offset `off`. -/
@[expose] def bytesReadU64 (bs : List UInt8) (off : Nat) : BitVec 64 :=
  let b0 := BitVec.ofNat 64 (bs[off]?.getD 0).toNat
  let b1 := BitVec.ofNat 64 (bs[off + 1]?.getD 0).toNat
  let b2 := BitVec.ofNat 64 (bs[off + 2]?.getD 0).toNat
  let b3 := BitVec.ofNat 64 (bs[off + 3]?.getD 0).toNat
  let b4 := BitVec.ofNat 64 (bs[off + 4]?.getD 0).toNat
  let b5 := BitVec.ofNat 64 (bs[off + 5]?.getD 0).toNat
  let b6 := BitVec.ofNat 64 (bs[off + 6]?.getD 0).toNat
  let b7 := BitVec.ofNat 64 (bs[off + 7]?.getD 0).toNat
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
    (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

/-! ## Multi-Byte `bytes` Separation Load Lemmas -/

private theorem lor_shift8_eq_add {b y : Nat} (hb : b < 256) :
    b ||| (y <<< 8) = b + 256 * y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.shiftLeft_eq, show 2 ^ 8 = 256 by rfl]
  by_cases hi : i < 8
  · have h1 : (y * 256).testBit i = false := by
      rw [← show 2 ^ 8 = 256 by rfl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show ¬(8 ≤ i) by omega]
    have hpow : 2 ^ i ∣ 256 := by
      refine ⟨2 ^ (8 - i), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (b + 256 * y) / 2 ^ i = b / 2 ^ i + 2 ^ (8 - i) * y := by
      obtain ⟨k, hk⟩ := hpow
      have hk_eq : k = 2 ^ (8 - i) := by
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
        have hmul : 2 ^ i * k = 2 ^ i * 2 ^ (8 - i) := by
          rw [← hk, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        exact Nat.eq_of_mul_eq_mul_left hpos hmul
      rw [Nat.mul_comm 256 y, hk, hk_eq, Nat.mul_comm y _, Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
    have heven : 2 ∣ 2 ^ (8 - i) := by
      refine ⟨2 ^ (8 - i - 1), ?_⟩
      have hsub : 8 - i = (8 - i - 1) + 1 := by omega
      conv => lhs; rw [hsub, Nat.pow_succ, Nat.mul_comm]
    have h2 : (b + 256 * y).testBit i = b.testBit i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two]
      obtain ⟨m, hm⟩ := heven
      rw [hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    simp [h1, h2]
  · have hge : 8 ≤ i := by omega
    have hnb : b.testBit i = false :=
      Nat.testBit_lt_two_pow (by
        have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
        omega)
    have h1 : (y * 256).testBit i = y.testBit (i - 8) := by
      rw [← show 2 ^ 8 = 256 by rfl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [hge]
    have hdiv8 : (b + 256 * y) / 2 ^ 8 = y := by
      rw [show (2 ^ 8 : Nat) = 256 by rfl, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hb, Nat.zero_add]
    have h2 : (b + 256 * y).testBit i = y.testBit (i - 8) := by
      conv => lhs; rw [show i = (i - 8) + 8 by omega, Nat.testBit_add, hdiv8]
    simp [hnb, h1, h2]

private theorem toBytes_cons_u8 (b : UInt8) (n x : Nat) :
    Int.toBytes (n + 1) (↑(b.toNat + 256 * x) : Int) = b :: Int.toBytes n (↑x : Int) := by
  simp only [Int.toBytes, Int.take]
  have hb : b.toNat < 256 := b.toNat_lt
  have hmod : ((↑(b.toNat + 256 * x) : Int) % (2 : Int) ^ 8) = ↑b.toNat := by
    rw [show (2 : Int) ^ 8 = 256 by rfl]; omega
  have hdiv : ((↑(b.toNat + 256 * x) : Int) / 256) = ↑x := by omega
  rw [hmod, hdiv]
  simp [UInt8.ofNat_toNat]

private theorem bv_horner_step {w n : Nat} (hw : 8 * (n + 1) ≤ w)
    (b : UInt8) (y : BitVec w) (hy : y.toNat < 2 ^ (8 * n)) :
    (BitVec.ofNat w b.toNat ||| (y <<< 8)).toNat = b.toNat + 256 * y.toNat ∧
      (BitVec.ofNat w b.toNat ||| (y <<< 8)).toNat < 2 ^ (8 * (n + 1)) := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
  have hpow_le : 2 ^ (8 * (n + 1)) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hb_w : b.toNat < 2 ^ w := by
    have : 256 ≤ 2 ^ (8 * (n + 1)) := by
      rw [hpow]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    omega
  have hy_bound : b.toNat + 256 * y.toNat < 2 ^ (8 * (n + 1)) := by
    have hmul : 256 * (y.toNat + 1) ≤ 256 * 2 ^ (8 * n) := Nat.mul_le_mul_left 256 hy
    rw [Nat.mul_succ] at hmul
    rw [hpow]; omega
  have hy_shl_lt : y.toNat <<< 8 < 2 ^ w := by
    rw [Nat.shiftLeft_eq, show 2 ^ 8 = 256 by rfl]
    omega
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_w,
    BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hy_shl_lt, lor_shift8_eq_add hb]
  exact ⟨rfl, hy_bound⟩

private def packFold (w : Nat) (bs : List UInt8) : BitVec w :=
  bs.foldr (fun b acc => BitVec.ofNat w b.toNat ||| (acc <<< 8)) (BitVec.zero w)

private theorem toBytes_pack_list :
    ∀ (k : Nat) (bs : List UInt8) (w : Nat), 8 * k ≤ w → bs.length = k →
      Int.toBytes k (((packFold w bs).toNat : Nat) : Int) = bs ∧ (packFold w bs).toNat < 2 ^ (8 * k)
  | 0, [], w, _, _ => by simp [packFold, Int.toBytes]
  | k + 1, b :: bs, w, hw, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ih := toBytes_pack_list k bs w (by omega) hlen
    have hstep := bv_horner_step hw b (packFold w bs) ih.2
    have hfold : packFold w (b :: bs) = BitVec.ofNat w b.toNat ||| (packFold w bs <<< 8) := rfl
    rw [hfold]
    exact ⟨by rw [hstep.1, toBytes_cons_u8, ih.1], hstep.2⟩

private theorem bv_shiftLeft_add {w : Nat} (x : BitVec w) (m n : Nat) :
    (x <<< m) <<< n = x <<< (m + n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h1 : i < n
  · have hlt : i < m + n := by omega
    simp [h1, hlt]
  · by_cases h2 : i - n < m
    · have hlt : i < m + n := by omega
      simp [h1, h2, hlt]
    · have hge : ¬(i < m + n) := by omega
      have hsub : i - (m + n) < w := by omega
      have hin : i - n < w := by omega
      simp [h1, h2, hge, hsub, hin, show i - n - m = i - (m + n) by omega]

private theorem toBytes_pack2 (b0 b1 : UInt8) :
    Int.toBytes 2
        (↑(BitVec.ofNat 16 b0.toNat ||| (BitVec.ofNat 16 b1.toNat <<< 8)).toNat : Int) =
      [b0, b1] := by
  have h := (toBytes_pack_list 2 [b0, b1] 16 (by decide) rfl).1
  simpa [packFold, BitVec.zero_eq] using h

private theorem toBytes_pack4 (b0 b1 b2 b3 : UInt8) :
    Int.toBytes 4 (↑(BitVec.ofNat 32 b0.toNat ||| (BitVec.ofNat 32 b1.toNat <<< 8) |||
        (BitVec.ofNat 32 b2.toNat <<< 16) ||| (BitVec.ofNat 32 b3.toNat <<< 24)).toNat : Int) =
      [b0, b1, b2, b3] := by
  have h := (toBytes_pack_list 4 [b0, b1, b2, b3] 32 (by decide) rfl).1
  simpa only [packFold, BitVec.zero_eq, List.foldr_cons, List.foldr_nil, BitVec.zero_shiftLeft,
    BitVec.or_zero, BitVec.shiftLeft_or_distrib, bv_shiftLeft_add, Nat.reduceAdd,
    BitVec.or_assoc] using h

private theorem toBytes_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    Int.toBytes 8 (↑(BitVec.ofNat 64 b0.toNat ||| (BitVec.ofNat 64 b1.toNat <<< 8) |||
        (BitVec.ofNat 64 b2.toNat <<< 16) ||| (BitVec.ofNat 64 b3.toNat <<< 24) |||
        (BitVec.ofNat 64 b4.toNat <<< 32) ||| (BitVec.ofNat 64 b5.toNat <<< 40) |||
        (BitVec.ofNat 64 b6.toNat <<< 48) ||| (BitVec.ofNat 64 b7.toNat <<< 56)).toNat : Int) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h := (toBytes_pack_list 8 [b0, b1, b2, b3, b4, b5, b6, b7] 64 (by decide) rfl).1
  simpa only [packFold, BitVec.zero_eq, List.foldr_cons, List.foldr_nil, BitVec.zero_shiftLeft,
    BitVec.or_zero, BitVec.shiftLeft_or_distrib, bv_shiftLeft_add, Nat.reduceAdd,
    BitVec.or_assoc] using h

private theorem bytes_slice_At {base : BitVec 64} {bs : List UInt8}
    {off k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : off + k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (Eq (((bs.drop off).take k).At (base + BitVec.ofNat 64 off)) ⋆
      ((Eq ((bs.take off).At base) ⋆
        Eq ((bs.drop (off + k)).At (base + BitVec.ofNat 64 off + BitVec.ofNat 64 k))) ⋆ R)) m := by
  have hsplit : bs = bs.take off ++ ((bs.drop off).take k ++ bs.drop (off + k)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have htk : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hslice : ((bs.drop off).take k).length = k :=
    List.length_take_of_le (by simp; omega)
  have heq : Eq (bs.At base) =
      (Eq (((bs.drop off).take k).At (base + BitVec.ofNat 64 off)) ⋆
        (Eq ((bs.take off).At base) ⋆
          Eq ((bs.drop (off + k)).At (base + BitVec.ofNat 64 off + BitVec.ofNat 64 k)))) := by
    conv => lhs; rw [hsplit]
    rw [eq_append_At base (bs.take off) _ (by simp [htk, hslice]; omega),
      htk,
      eq_append_At (base + BitVec.ofNat 64 off) ((bs.drop off).take k) _ (by simp [hslice]; omega),
      hslice]
    ac_rfl
  change (Eq (bs.At base) ⋆ R) m at hm
  rw [heq] at hm
  exact sep_cast hm (by ac_rfl)

/-- Decode `BitVec 8` from a 1-byte `Int.ofBytes` slice as `bytesReadU8`. -/
theorem bytesReadU8_eq_ofInt_ofBytes {bs : List UInt8} {off : Nat} (h : off + 1 ≤ bs.length) :
    BitVec.ofInt 8 (Int.ofBytes ((bs.drop off).take 1)) = bytesReadU8 bs off := by
  have h1 : off < bs.length := by omega
  simpa [bytesReadU8, List.getElem?_eq_getElem h1] using LeanQbe.T.FC.ofInt_ofBytes_take1 bs off h1

/-- Decode `BitVec 16` from a 2-byte `Int.ofBytes` slice as `bytesReadU16`. -/
theorem bytesReadU16_eq_ofInt_ofBytes {bs : List UInt8} {off : Nat} (h : off + 2 ≤ bs.length) :
    BitVec.ofInt 16 (Int.ofBytes ((bs.drop off).take 2)) = bytesReadU16 bs off := by
  have hsl : (bs.drop off).take 2 = [bs[off], bs[off + 1]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hval : bytesReadU16 bs off =
      BitVec.ofNat 16 bs[off].toNat ||| (BitVec.ofNat 16 bs[off + 1].toNat <<< 8) := by
    simp only [bytesReadU16, List.getElem?_eq_getElem (by omega : off < bs.length),
      List.getElem?_eq_getElem (by omega : off + 1 < bs.length), Option.getD_some]
  rw [hsl, ← toBytes_pack2 bs[off] bs[off + 1], FC.int_toBytes_2_eq_bv_toInt,
    BitVec.ofInt_ofBytes_toBytes 16 2 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, hval]

/-- Decode `BitVec 32` from a 4-byte `Int.ofBytes` slice as `bytesReadU32`. -/
theorem bytesReadU32_eq_ofInt_ofBytes {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    BitVec.ofInt 32 (Int.ofBytes ((bs.drop off).take 4)) = bytesReadU32 bs off := by
  have hsl : (bs.drop off).take 4 = [bs[off], bs[off + 1], bs[off + 2], bs[off + 3]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hval : bytesReadU32 bs off =
      BitVec.ofNat 32 bs[off].toNat ||| (BitVec.ofNat 32 bs[off + 1].toNat <<< 8) |||
        (BitVec.ofNat 32 bs[off + 2].toNat <<< 16) |||
        (BitVec.ofNat 32 bs[off + 3].toNat <<< 24) := by
    simp only [bytesReadU32,
      List.getElem?_eq_getElem (by omega : off < bs.length),
      List.getElem?_eq_getElem (by omega : off + 1 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 2 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 3 < bs.length),
      Option.getD_some]
  rw [hsl, ← toBytes_pack4 bs[off] bs[off + 1] bs[off + 2] bs[off + 3],
    FC.int_toBytes_4_eq_bv_toInt, BitVec.ofInt_ofBytes_toBytes 32 4 rfl,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, hval]

/-- Decode `BitVec 64` from an 8-byte `Int.ofBytes` slice as `bytesReadU64`. -/
theorem bytesReadU64_eq_ofInt_ofBytes {bs : List UInt8} {off : Nat} (h : off + 8 ≤ bs.length) :
    BitVec.ofInt 64 (Int.ofBytes ((bs.drop off).take 8)) = bytesReadU64 bs off := by
  have hsl : (bs.drop off).take 8 =
      [bs[off], bs[off + 1], bs[off + 2], bs[off + 3],
       bs[off + 4], bs[off + 5], bs[off + 6], bs[off + 7]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hval : bytesReadU64 bs off =
      BitVec.ofNat 64 bs[off].toNat ||| (BitVec.ofNat 64 bs[off + 1].toNat <<< 8) |||
        (BitVec.ofNat 64 bs[off + 2].toNat <<< 16) |||
        (BitVec.ofNat 64 bs[off + 3].toNat <<< 24) |||
        (BitVec.ofNat 64 bs[off + 4].toNat <<< 32) |||
        (BitVec.ofNat 64 bs[off + 5].toNat <<< 40) |||
        (BitVec.ofNat 64 bs[off + 6].toNat <<< 48) |||
        (BitVec.ofNat 64 bs[off + 7].toNat <<< 56) := by
    simp only [bytesReadU64,
      List.getElem?_eq_getElem (by omega : off < bs.length),
      List.getElem?_eq_getElem (by omega : off + 1 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 2 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 3 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 4 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 5 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 6 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 7 < bs.length),
      Option.getD_some]
  rw [hsl, ← toBytes_pack8 bs[off] bs[off + 1] bs[off + 2] bs[off + 3]
    bs[off + 4] bs[off + 5] bs[off + 6] bs[off + 7],
    FC.int_toBytes_8_eq_bv_toInt, BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, hval]

theorem bv64_mul_ofNat (i : BitVec 64) (b : Nat) :
    i * BitVec.ofNat 64 b = BitVec.ofNat 64 (b * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_comm]

theorem bv64_add_mul_ofNat (off k : BitVec 64) (b : Nat) :
    (off + k) * BitVec.ofNat 64 b = BitVec.ofNat 64 (b * (off.toNat + k.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mul_mod_mod, Nat.mul_comm]

theorem bv64_shl2_ofNat (i : BitVec 64) : i <<< 2 = BitVec.ofNat 64 (4 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, show (2 ^ 2 : Nat) = 4 from rfl, Nat.mul_comm]

theorem bv64_shl3_ofNat (i : BitVec 64) : i <<< 3 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm]

theorem bv64_add_shl2_ofNat (off k : BitVec 64) :
    (off + k) <<< 2 = BitVec.ofNat 64 (4 * (off.toNat + k.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, show (2 ^ 2 : Nat) = 4 from rfl, Nat.mul_comm, Nat.mul_mod_mod]

theorem bv64_add_shl3_ofNat (off k : BitVec 64) :
    (off + k) <<< 3 = BitVec.ofNat 64 (8 * (off.toNat + k.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm, Nat.mul_mod_mod]

theorem bv64_u32_mul_ofNat (i : BitVec 32) (b : Nat) :
    i.setWidth 64 * BitVec.ofNat 64 b = BitVec.ofNat 64 (b * i.toNat) := by
  rw [bv64_mul_ofNat, zext_toNat i (by decide)]

theorem bv64_u32_shl2_ofNat (i : BitVec 32) :
    i.setWidth 64 <<< 2 = BitVec.ofNat 64 (4 * i.toNat) := by
  rw [bv64_shl2_ofNat, zext_toNat i (by decide)]

theorem bv64_u32_shl3_ofNat (i : BitVec 32) :
    i.setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * i.toNat) := by
  rw [bv64_shl3_ofNat, zext_toNat i (by decide)]

theorem bv64_u32_add_shl2_ofNat (off k : BitVec 32) :
    (off.setWidth 64 + k.setWidth 64) <<< 2 = BitVec.ofNat 64 (4 * (off.toNat + k.toNat)) := by
  rw [bv64_add_shl2_ofNat, zext_toNat off (by decide), zext_toNat k (by decide)]

theorem bv64_u32_add_mul_ofNat (off k : BitVec 32) (b : Nat) :
    (off.setWidth 64 + k.setWidth 64) * BitVec.ofNat 64 b =
      BitVec.ofNat 64 (b * (off.toNat + k.toNat)) := by
  rw [bv64_add_mul_ofNat, zext_toNat off (by decide), zext_toNat k (by decide)]

theorem loadVal_bytes_u8 {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i8 (base + BitVec.ofNat 64 off) = some (bytesReadU8 bs off) := by
  have hlt : off < bs.length := by omega
  simpa [bytesReadU8, List.getElem?_eq_getElem hlt] using load_bytes_at hlt hlen hm

theorem loadVal_bytes_u16 {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 2 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i16 (base + BitVec.ofNat 64 off) = some (bytesReadU16 bs off) := by
  have hm' := bytes_slice_At hoff hlen hm
  have hsl : (bs.drop off).take 2 = [bs[off], bs[off + 1]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hval : bytesReadU16 bs off =
      BitVec.ofNat 16 bs[off].toNat ||| (BitVec.ofNat 16 bs[off + 1].toNat <<< 8) := by
    simp only [bytesReadU16, List.getElem?_eq_getElem (by omega : off < bs.length),
      List.getElem?_eq_getElem (by omega : off + 1 < bs.length), Option.getD_some]
  rw [hsl, ← toBytes_pack2 bs[off] bs[off + 1]] at hm'
  rw [hval, loadVal_toBytes_bits (n := 16) (by decide) hm']
  simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem loadVal_bytes_u32 {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 off) = some (bytesReadU32 bs off) := by
  have hm' := bytes_slice_At hoff hlen hm
  have hsl : (bs.drop off).take 4 = [bs[off], bs[off + 1], bs[off + 2], bs[off + 3]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hval : bytesReadU32 bs off =
      BitVec.ofNat 32 bs[off].toNat ||| (BitVec.ofNat 32 bs[off + 1].toNat <<< 8) |||
        (BitVec.ofNat 32 bs[off + 2].toNat <<< 16) |||
        (BitVec.ofNat 32 bs[off + 3].toNat <<< 24) := by
    simp only [bytesReadU32,
      List.getElem?_eq_getElem (by omega : off < bs.length),
      List.getElem?_eq_getElem (by omega : off + 1 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 2 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 3 < bs.length),
      Option.getD_some]
  rw [hsl, ← toBytes_pack4 bs[off] bs[off + 1] bs[off + 2] bs[off + 3]] at hm'
  rw [hval, loadVal_toBytes_bits (n := 32) (by decide) hm']
  simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem loadVal_bytes_u64 {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 off) = some (bytesReadU64 bs off) := by
  have hm' := bytes_slice_At hoff hlen hm
  have hsl : (bs.drop off).take 8 =
      [bs[off], bs[off + 1], bs[off + 2], bs[off + 3],
       bs[off + 4], bs[off + 5], bs[off + 6], bs[off + 7]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hval : bytesReadU64 bs off =
      BitVec.ofNat 64 bs[off].toNat ||| (BitVec.ofNat 64 bs[off + 1].toNat <<< 8) |||
        (BitVec.ofNat 64 bs[off + 2].toNat <<< 16) |||
        (BitVec.ofNat 64 bs[off + 3].toNat <<< 24) |||
        (BitVec.ofNat 64 bs[off + 4].toNat <<< 32) |||
        (BitVec.ofNat 64 bs[off + 5].toNat <<< 40) |||
        (BitVec.ofNat 64 bs[off + 6].toNat <<< 48) |||
        (BitVec.ofNat 64 bs[off + 7].toNat <<< 56) := by
    simp only [bytesReadU64,
      List.getElem?_eq_getElem (by omega : off < bs.length),
      List.getElem?_eq_getElem (by omega : off + 1 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 2 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 3 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 4 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 5 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 6 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 7 < bs.length),
      Option.getD_some]
  rw [hsl, ← toBytes_pack8 bs[off] bs[off + 1] bs[off + 2] bs[off + 3]
    bs[off + 4] bs[off + 5] bs[off + 6] bs[off + 7]] at hm'
  rw [hval, loadVal_toBytes_bits (n := 64) (by decide) hm']
  simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem loadVal_bytes_u8_zero {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i8 base = some (bytesReadU8 bs 0) := by
  simpa using loadVal_bytes_u8 hoff hlen hm

theorem loadVal_bytes_u16_zero {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : 2 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i16 base = some (bytesReadU16 bs 0) := by
  simpa using loadVal_bytes_u16 hoff hlen hm

theorem loadVal_bytes_u32_zero {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i32 base = some (bytesReadU32 bs 0) := by
  simpa using loadVal_bytes_u32 hoff hlen hm

theorem loadVal_bytes_u64_zero {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i64 base = some (bytesReadU64 bs 0) := by
  simpa using loadVal_bytes_u64 hoff hlen hm

theorem loadVal_bytes_u8_u64 {base i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat + 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i8 (base + i) = some (bytesReadU8 bs i.toNat) := by
  simpa [BitVec.ofNat_toNat] using loadVal_bytes_u8 hi hlen hm

theorem loadVal_bytes_u8_u32 {base : BitVec 64} {i : BitVec 32} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat + 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i8 (base + i.setWidth 64) = some (bytesReadU8 bs i.toNat) := by
  have hi64 : (i.setWidth 64).toNat + 1 ≤ bs.length := by
    rw [zext_toNat i (by decide)]; exact hi
  have h1 := loadVal_bytes_u8_u64 hi64 hlen hm
  rwa [zext_toNat i (by decide)] at h1

theorem loadVal_bytes_u16_mul {base i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : 2 * i.toNat + 2 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i16 (base + i * BitVec.ofNat 64 2) = some (bytesReadU16 bs (2 * i.toNat)) := by
  rw [bv64_mul_ofNat]; exact loadVal_bytes_u16 hi hlen hm

theorem loadVal_bytes_u16_shl1 {base i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : 2 * i.toNat + 2 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i16 (base + (i <<< 1)) = some (bytesReadU16 bs (2 * i.toNat)) := by
  have hshl : i <<< 1 = BitVec.ofNat 64 (2 * i.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  rw [hshl]; exact loadVal_bytes_u16 hi hlen hm

theorem loadVal_bytes_u32_mul {base i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : 4 * i.toNat + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i32 (base + i * BitVec.ofNat 64 4) = some (bytesReadU32 bs (4 * i.toNat)) := by
  rw [bv64_mul_ofNat]; exact loadVal_bytes_u32 hi hlen hm

theorem loadVal_bytes_u32_shl2 {base i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : 4 * i.toNat + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i32 (base + (i <<< 2)) = some (bytesReadU32 bs (4 * i.toNat)) := by
  rw [bv64_shl2_ofNat]; exact loadVal_bytes_u32 hi hlen hm

theorem loadVal_bytes_u64_mul {base i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : 8 * i.toNat + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i64 (base + i * BitVec.ofNat 64 8) = some (bytesReadU64 bs (8 * i.toNat)) := by
  rw [bv64_mul_ofNat]; exact loadVal_bytes_u64 hi hlen hm

theorem loadVal_bytes_u64_shl3 {base i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : 8 * i.toNat + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i64 (base + (i <<< 3)) = some (bytesReadU64 bs (8 * i.toNat)) := by
  rw [bv64_shl3_ofNat]; exact loadVal_bytes_u64 hi hlen hm

theorem loadVal_bytes_u32_u32_mul {base : BitVec 64} {i : BitVec 32}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : 4 * i.toNat + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i32 (base + i.setWidth 64 * BitVec.ofNat 64 4) =
      some (bytesReadU32 bs (4 * i.toNat)) := by
  rw [bv64_u32_mul_ofNat]; exact loadVal_bytes_u32 hi hlen hm

theorem loadVal_bytes_u32_u32_shl2 {base : BitVec 64} {i : BitVec 32}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : 4 * i.toNat + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i32 (base + (i.setWidth 64 <<< 2)) = some (bytesReadU32 bs (4 * i.toNat)) := by
  rw [bv64_u32_shl2_ofNat]; exact loadVal_bytes_u32 hi hlen hm

theorem loadVal_bytes_u64_u32_mul {base : BitVec 64} {i : BitVec 32}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : 8 * i.toNat + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i64 (base + i.setWidth 64 * BitVec.ofNat 64 8) =
      some (bytesReadU64 bs (8 * i.toNat)) := by
  rw [bv64_u32_mul_ofNat]; exact loadVal_bytes_u64 hi hlen hm

theorem loadVal_bytes_u64_u32_shl3 {base : BitVec 64} {i : BitVec 32}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : 8 * i.toNat + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    loadVal m i64 (base + (i.setWidth 64 <<< 3)) = some (bytesReadU64 bs (8 * i.toNat)) := by
  rw [bv64_u32_shl3_ofNat]; exact loadVal_bytes_u64 hi hlen hm

/-! ## Arithmetic Bridge Helpers for Generated Blob Lemmas -/

theorem bv64_shl1_ofNat (i : BitVec 64) : i <<< 1 = BitVec.ofNat 64 (2 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]

theorem bv64_u32_shl1_ofNat (i : BitVec 32) :
    i.setWidth 64 <<< 1 = BitVec.ofNat 64 (2 * i.toNat) := by
  rw [bv64_shl1_ofNat, zext_toNat i (by decide)]

theorem bv64_add_shl1_ofNat (off k : BitVec 64) :
    (off + k) <<< 1 = BitVec.ofNat 64 (2 * (off.toNat + k.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mul_mod_mod]

theorem bv64_u32_add_shl1_ofNat (off k : BitVec 32) :
    (off.setWidth 64 + k.setWidth 64) <<< 1 = BitVec.ofNat 64 (2 * (off.toNat + k.toNat)) := by
  rw [bv64_add_shl1_ofNat, zext_toNat off (by decide), zext_toNat k (by decide)]

theorem bv64_u32_add_shl3_ofNat (off k : BitVec 32) :
    (off.setWidth 64 + k.setWidth 64) <<< 3 = BitVec.ofNat 64 (8 * (off.toNat + k.toNat)) := by
  rw [bv64_add_shl3_ofNat, zext_toNat off (by decide), zext_toNat k (by decide)]

theorem bv64_add_pair_ofNat (off k : BitVec 64) :
    off + k = BitVec.ofNat 64 (off.toNat + k.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem bv64_ptr_add_u64_ofNat (p off k : BitVec 64) :
    p + off + k = p + BitVec.ofNat 64 (off.toNat + k.toNat) := by
  rw [BitVec.add_assoc, bv64_add_pair_ofNat off k]

theorem bv64_u32_add_pair_ofNat (off k : BitVec 32) :
    off.setWidth 64 + k.setWidth 64 = BitVec.ofNat 64 (off.toNat + k.toNat) := by
  rw [bv64_add_pair_ofNat, zext_toNat off (by decide), zext_toNat k (by decide)]

/-! ## `c0_rodata_blob!` Command Elaborator -/

private meta def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private meta def hexCharOfNat (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + n - 10)

private meta def encodeHexLower (ba : ByteArray) : String := Id.run do
  let mut out : String := ""
  for i in [:ba.size] do
    let b := ba[i]!.toNat
    out := out.push (hexCharOfNat (b >>> 4)) |>.push (hexCharOfNat (b &&& 0xf))
  return out

private meta def parseHexToByteArray (s : String) : Except String ByteArray := do
  let mut nibs : Array Nat := #[]
  for c in s.toList do
    if c == ' ' || c == '\n' || c == '\r' || c == '\t' then
      continue
    match hexDigitVal? c with
    | some d => nibs := nibs.push d
    | none => throw s!"c0_rodata_blob!: invalid hex character '{c}'"
  if nibs.size % 2 != 0 then
    throw s!"c0_rodata_blob!: hex string must have even number of digits, got {nibs.size}"
  let nBytes := nibs.size / 2
  let mut ba := ByteArray.emptyWithCapacity nBytes
  for i in [:nBytes] do
    let hi := nibs[2 * i]!
    let lo := nibs[2 * i + 1]!
    ba := ba.push (UInt8.ofNat ((hi <<< 4) ||| lo))
  pure ba

private meta def elabBlobCmdStr (src : String) : Elab.Command.CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<c0_rodata_blob!>" with
  | .ok stx => Elab.Command.elabCommand stx
  | .error err =>
    throwError "c0_rodata_blob!: generated code failed to parse: {err}\n{src}"

private meta def blobLoadThms (nm : String) (bits elemBytes len byteLen : Nat) :
    List String :=
  let ty := s!"LeanQbe.T.i{bits}"
  let bv := s!"BitVec {bits}"
  let baseHyps :=
    "{p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}\n" ++
    s!"    (hwf : {nm}.TableWf bs) (hm : (LeanQbe.T.bytes p bs ⋆ R) m)"
  let hlenPf := s!"(by rw [hwf.length_eq]; decide : bs.length ≤ 2 ^ 64)"
  let hOffPf := "(by rw [hwf.length_eq]; omega)"
  let rwBase := s!"  have hlen : bs.length ≤ 2 ^ 64 := {hlenPf}\n" ++
    s!"  have hb : bs = {nm}.bytes := hwf.eq_bytes\n"
  let reader := s!"LeanQbe.T.Frontend.C0.bytesReadU{bits}"
  let loadLem := s!"LeanQbe.T.Frontend.C0.loadVal_bytes_u{bits}"
  let mulStep :=
    match elemBytes with
    | 1 =>
      s!"  have := {loadLem} (base := p) (off := idx) {hOffPf} hlen hm\n" ++
      s!"  simpa [{nm}.read, hb] using this"
    | 2 =>
      s!"  have := {loadLem} (base := p) (off := 2 * idx) {hOffPf} hlen hm\n" ++
      s!"  simpa [{nm}.read, hb] using this"
    | _ =>
      s!"  have := {loadLem} (base := p) (off := {elemBytes} * idx) {hOffPf} hlen hm\n" ++
      s!"  simpa [{nm}.read, hb] using this"
  let zeroHyps :=
    "{p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}\n" ++
    s!"    (hwf : {nm}.TableWf bs) (hm : (LeanQbe.T.bytes p bs ⋆ R) m)"
  let zPf :=
    s!"  have hoff : 0 + {elemBytes} ≤ bs.length := by rw [hwf.length_eq]; decide\n" ++
    s!"  have hlen : bs.length ≤ 2 ^ 64 := {hlenPf}\n" ++
    s!"  simpa [{nm}.read, hwf.eq_bytes] using {loadLem}_zero hoff hlen hm"
  let t0 :=
    s!"theorem {nm}.load_zero {zeroHyps} :\n" ++
    s!"    LeanQbe.T.loadVal m {ty} p = some ({nm}.read 0) := by\n" ++ zPf
  let t0a :=
    s!"theorem {nm}.load_add_zero {zeroHyps} :\n" ++
    s!"    LeanQbe.T.loadVal m {ty} (p + 0#64) = some ({nm}.read 0) := by\n" ++
    "  rw [BitVec.add_zero]\n" ++ zPf
  let t0b :=
    s!"theorem {nm}.load_add_zero_imm {zeroHyps} :\n" ++
    s!"    LeanQbe.T.loadVal m {ty} (p + (0 : BitVec 64)) = some ({nm}.read 0) := by\n" ++
    "  rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]\n" ++ zPf
  let tOff :=
    s!"theorem {nm}.load_nat_off {baseHyps} (off : Nat)\n" ++
    s!"    (hoff : off + {elemBytes} ≤ {byteLen}) :\n" ++
    s!"    LeanQbe.T.loadVal m {ty} (p + BitVec.ofNat 64 off) =\n" ++
    s!"      some ({reader} {nm}.bytes off) := by\n" ++
    rwBase ++
    s!"  simpa [hb] using {loadLem} {hOffPf} hlen hm"
  let sh := match elemBytes with | 2 => 1 | 4 => 2 | 8 => 3 | _ => 0
  let mulOfNatTac (rwTerm : String) (idxExpr : String) :=
    rwBase ++
    "  rw [" ++ rwTerm ++ "]\n" ++
    (mulStep.replace "idx" idxExpr)
  if elemBytes == 1 then
    let _ := mulOfNatTac
    [ t0, t0a, t0b, tOff
    , s!"theorem {nm}.load_u64 {baseHyps} (i : BitVec 64)\n" ++
      s!"    (hi : i.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + i) = some ({nm}.read i.toNat) := by\n" ++
      rwBase ++
      s!"  have h := {loadLem}_u64 (base := p) (i := i) {hOffPf} hlen hm\n" ++
      s!"  simpa [{nm}.read, hb] using h"
    , s!"theorem {nm}.load_u32 {baseHyps} (i : BitVec 32)\n" ++
      s!"    (hi : i.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + i.setWidth 64) = some ({nm}.read i.toNat) := by\n" ++
      rwBase ++
      s!"  have h := {loadLem}_u32 (base := p) (i := i) {hOffPf} hlen hm\n" ++
      s!"  simpa [{nm}.read, hb] using h"
    , s!"theorem {nm}.load_off_u64 {baseHyps} (off k : BitVec 64)\n" ++
      s!"    (hi : off.toNat + k.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + (off + k)) =\n" ++
      s!"      some ({nm}.read (off.toNat + k.toNat)) := by\n" ++
      mulOfNatTac "LeanQbe.T.Frontend.C0.bv64_add_pair_ofNat off k" "(off.toNat + k.toNat)"
    , s!"theorem {nm}.load_ptr_off_u64 {baseHyps} (off k : BitVec 64)\n" ++
      s!"    (hi : off.toNat + k.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + off + k) =\n" ++
      s!"      some ({nm}.read (off.toNat + k.toNat)) := by\n" ++
      mulOfNatTac "LeanQbe.T.Frontend.C0.bv64_ptr_add_u64_ofNat p off k" "(off.toNat + k.toNat)"
    , s!"theorem {nm}.load_off_u32 {baseHyps} (off k : BitVec 32)\n" ++
      s!"    (hi : off.toNat + k.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + (off.setWidth 64 + k.setWidth 64)) =\n" ++
      s!"      some ({nm}.read (off.toNat + k.toNat)) := by\n" ++
      mulOfNatTac "LeanQbe.T.Frontend.C0.bv64_u32_add_pair_ofNat off k" "(off.toNat + k.toNat)"
    ]
  else
    let shlLemmaU64 := match elemBytes with
      | 2 => "LeanQbe.T.Frontend.C0.bv64_shl1_ofNat"
      | 4 => "LeanQbe.T.Frontend.C0.bv64_shl2_ofNat"
      | _ => "LeanQbe.T.Frontend.C0.bv64_shl3_ofNat"
    let shlLemmaU32 := match elemBytes with
      | 2 => "LeanQbe.T.Frontend.C0.bv64_u32_shl1_ofNat"
      | 4 => "LeanQbe.T.Frontend.C0.bv64_u32_shl2_ofNat"
      | _ => "LeanQbe.T.Frontend.C0.bv64_u32_shl3_ofNat"
    let addShlLemmaU64 := match elemBytes with
      | 2 => "LeanQbe.T.Frontend.C0.bv64_add_shl1_ofNat"
      | 4 => "LeanQbe.T.Frontend.C0.bv64_add_shl2_ofNat"
      | _ => "LeanQbe.T.Frontend.C0.bv64_add_shl3_ofNat"
    let addShlLemmaU32 := match elemBytes with
      | 2 => "LeanQbe.T.Frontend.C0.bv64_u32_add_shl1_ofNat"
      | 4 => "LeanQbe.T.Frontend.C0.bv64_u32_add_shl2_ofNat"
      | _ => "LeanQbe.T.Frontend.C0.bv64_u32_add_shl3_ofNat"
    let _ := bv
    [ t0, t0a, t0b, tOff
    , s!"theorem {nm}.load_nat {baseHyps} (i : Nat) (hi : i < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + BitVec.ofNat 64 ({elemBytes} * i)) =\n" ++
      s!"      some ({nm}.read i) := by\n" ++
      rwBase ++ (mulStep.replace "idx" "i")
    , s!"theorem {nm}.load_u64_mul {baseHyps} (i : BitVec 64)\n" ++
      s!"    (hi : i.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + i * BitVec.ofNat 64 {elemBytes}) =\n" ++
      s!"      some ({nm}.read i.toNat) := by\n" ++
      mulOfNatTac "LeanQbe.T.Frontend.C0.bv64_mul_ofNat" "i.toNat"
    , s!"theorem {nm}.load_u64_mul_lit {baseHyps} (i : BitVec 64)\n" ++
      s!"    (hi : i.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + i * {elemBytes}) = some ({nm}.read i.toNat) := by\n" ++
      s!"  have heq : ({elemBytes} : BitVec 64) = BitVec.ofNat 64 {elemBytes} := rfl\n" ++
      "  rw [heq]\n" ++
      mulOfNatTac "LeanQbe.T.Frontend.C0.bv64_mul_ofNat" "i.toNat"
    , s!"theorem {nm}.load_u64_shl {baseHyps} (i : BitVec 64)\n" ++
      s!"    (hi : i.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + (i <<< {sh})) = some ({nm}.read i.toNat) := by\n" ++
      mulOfNatTac shlLemmaU64 "i.toNat"
    , s!"theorem {nm}.load_u32_mul {baseHyps} (i : BitVec 32)\n" ++
      s!"    (hi : i.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + i.setWidth 64 * BitVec.ofNat 64 {elemBytes}) =\n" ++
      s!"      some ({nm}.read i.toNat) := by\n" ++
      mulOfNatTac "LeanQbe.T.Frontend.C0.bv64_u32_mul_ofNat" "i.toNat"
    , s!"theorem {nm}.load_u32_mul_lit {baseHyps} (i : BitVec 32)\n" ++
      s!"    (hi : i.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + i.setWidth 64 * {elemBytes}) =\n" ++
      s!"      some ({nm}.read i.toNat) := by\n" ++
      s!"  have heq : ({elemBytes} : BitVec 64) = BitVec.ofNat 64 {elemBytes} := rfl\n" ++
      "  rw [heq]\n" ++
      mulOfNatTac "LeanQbe.T.Frontend.C0.bv64_u32_mul_ofNat" "i.toNat"
    , s!"theorem {nm}.load_u32_shl {baseHyps} (i : BitVec 32)\n" ++
      s!"    (hi : i.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + (i.setWidth 64 <<< {sh})) =\n" ++
      s!"      some ({nm}.read i.toNat) := by\n" ++
      mulOfNatTac shlLemmaU32 "i.toNat"
    , s!"theorem {nm}.load_off_u64_mul {baseHyps} (off k : BitVec 64)\n" ++
      s!"    (hi : off.toNat + k.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + (off + k) * BitVec.ofNat 64 {elemBytes}) =\n" ++
      s!"      some ({nm}.read (off.toNat + k.toNat)) := by\n" ++
      mulOfNatTac "LeanQbe.T.Frontend.C0.bv64_add_mul_ofNat" "(off.toNat + k.toNat)"
    , s!"theorem {nm}.load_off_u64_shl {baseHyps} (off k : BitVec 64)\n" ++
      s!"    (hi : off.toNat + k.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + ((off + k) <<< {sh})) =\n" ++
      s!"      some ({nm}.read (off.toNat + k.toNat)) := by\n" ++
      mulOfNatTac addShlLemmaU64 "(off.toNat + k.toNat)"
    , s!"theorem {nm}.load_off_u32_mul {baseHyps} (off k : BitVec 32)\n" ++
      s!"    (hi : off.toNat + k.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty}\n" ++
      s!"        (p + (off.setWidth 64 + k.setWidth 64) * BitVec.ofNat 64 {elemBytes}) =\n" ++
      s!"      some ({nm}.read (off.toNat + k.toNat)) := by\n" ++
      mulOfNatTac "LeanQbe.T.Frontend.C0.bv64_u32_add_mul_ofNat" "(off.toNat + k.toNat)"
    , s!"theorem {nm}.load_off_u32_shl {baseHyps} (off k : BitVec 32)\n" ++
      s!"    (hi : off.toNat + k.toNat < {len}) :\n" ++
      s!"    LeanQbe.T.loadVal m {ty} (p + ((off.setWidth 64 + k.setWidth 64) <<< {sh})) =\n" ++
      s!"      some ({nm}.read (off.toNat + k.toNat)) := by\n" ++
      mulOfNatTac addShlLemmaU32 "(off.toNat + k.toNat)"
    ]

/-- `c0_rodata_blob! [(ty := u8|u16|u32|u64)] Name (hexStr | byteArrayTerm)`:
emits a compact non-`@[expose]` `ByteArray`/hex table, `[grind hom] Name.bytes_length`,
`Name.TableWf`, `Name.bytes_wf`, typed accessors `Name.read` / `Name.readByte`, FrameCalc slice
lemmas (`Name.readByte_of_slice` / `Name.read_of_slice`), and explicit `Name.load_*` lemmas. -/
syntax (name := c0RodataBlobCmd)
  "c0_rodata_blob! " ("(" &"ty" " := " ident ")")? ident term : command

@[command_elab c0RodataBlobCmd]
meta unsafe def elabC0RodataBlob : Elab.Command.CommandElab := fun stx => do
  let `(c0RodataBlobCmd|
      c0_rodata_blob! $[(ty := $tyId?:ident)]? $blobId:ident $dataTerm:term) := stx
    | Elab.throwUnsupportedSyntax
  let tyOpt? := tyId?.map (·.getId.toString)
  let bits ← match tyOpt? with
    | none | some "u8" | some "uint8_t" => pure 8
    | some "u16" | some "uint16_t" => pure 16
    | some "u32" | some "uint32_t" => pure 32
    | some "u64" | some "uint64_t" => pure 64
    | some other =>
      throwError (m!"c0_rodata_blob!: unsupported element type '{other}' " ++
        "(expected u8, u16, u32, or u64)")
  let nm := blobId.getId.toString
  let ba : ByteArray ←
    match dataTerm.raw.isStrLit? with
    | some hexStr =>
      match parseHexToByteArray hexStr with
      | .ok ba => pure ba
      | .error err => throwErrorAt dataTerm err
    | none =>
      Elab.Command.liftTermElabM do
        let e ← Term.elabTermEnsuringType dataTerm (mkConst ``ByteArray)
        Term.synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        Lean.Meta.evalExpr ByteArray (mkConst ``ByteArray) e
  let byteLen := ba.size
  let elemBytes := bits / 8
  if byteLen == 0 then
    throwErrorAt dataTerm "c0_rodata_blob!: blob '{nm}' cannot be empty"
  if byteLen % elemBytes != 0 then
    throwErrorAt dataTerm
      "c0_rodata_blob!: blob '{nm}' size {byteLen} is not a multiple of {elemBytes}"
  let len := byteLen / elemBytes
  let hexLit := encodeHexLower ba
  let ns ← getCurrNamespace
  let hexName := Lean.Name.str (ns ++ Name.mkSimple nm) "hex"
  let hexDecl : Declaration := .defnDecl {
    name := hexName
    levelParams := []
    type := mkConst ``String
    value := mkStrLit hexLit
    hints := .regular 0
    safety := .safe
  }
  Elab.Command.liftCoreM do
    addDecl hexDecl (forceExpose := false)
    compileDecl hexDecl
    enableRealizationsForConst hexName
  let readExpr :=
    if elemBytes == 1 then s!"LeanQbe.T.Frontend.C0.bytesReadU8 {nm}.bytes i"
    else s!"LeanQbe.T.Frontend.C0.bytesReadU{bits} {nm}.bytes ({elemBytes} * i)"
  let coreCmds : List String :=
    [ s!"def {nm}.ba : ByteArray :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.hexDecodeExact {byteLen} {nm}.hex"
    , s!"def {nm}.bytes : List UInt8 := {nm}.ba.data.toList"
    , s!"@[reducible] def {nm}.byteLen : Nat := {byteLen}"
    , s!"@[reducible] def {nm}.elemBytes : Nat := {elemBytes}"
    , s!"@[reducible] def {nm}.len : Nat := {len}"
    , s!"theorem {nm}.bytes_length : {nm}.bytes.length = {byteLen} :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.hexDecodeExact_toList_length {byteLen} {nm}.hex"
    , s!"structure {nm}.TableWf (bs : List UInt8) : Prop where\n" ++
      s!"  eq_bytes : bs = {nm}.bytes"
    , s!"theorem {nm}.TableWf.length_eq " ++
      "{bs : List UInt8} " ++ s!"(h : {nm}.TableWf bs) :\n" ++
      s!"    bs.length = {byteLen} := by\n" ++
      "  rw [h.eq_bytes]\n" ++
      s!"  exact {nm}.bytes_length"
    , s!"theorem {nm}.bytes_wf : {nm}.TableWf {nm}.bytes := ⟨rfl⟩"
    , s!"def {nm}.readByte (off : Nat) : BitVec 8 :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.bytesReadU8 {nm}.bytes off"
    , s!"def {nm}.read (i : Nat) : BitVec {bits} :=\n" ++
      s!"  {readExpr}"
    , s!"theorem {nm}.readByte_of_slice " ++ "{bs : List UInt8} " ++
      s!"(hwf : {nm}.TableWf bs) (off : Nat) (hoff : off + 1 ≤ {byteLen}) :\n" ++
      s!"    BitVec.ofInt 8 (Int.ofBytes ((bs.drop off).take 1)) = {nm}.readByte off := by\n" ++
      s!"  rw [hwf.eq_bytes, {nm}.readByte,\n" ++
      s!"    LeanQbe.T.Frontend.C0.bytesReadU8_eq_ofInt_ofBytes " ++
      s!"(by rw [{nm}.bytes_length]; exact hoff)]"
    , if elemBytes == 1 then
        s!"theorem {nm}.read_of_slice_zero " ++ "{bs : List UInt8} " ++
        s!"(hwf : {nm}.TableWf bs) :\n" ++
        s!"    BitVec.ofInt 8 (Int.ofBytes (bs.take 1)) = {nm}.read 0 := by\n" ++
        s!"  rw [hwf.eq_bytes, {nm}.read]\n" ++
        s!"  simpa only [List.drop_zero] using " ++
        s!"LeanQbe.T.Frontend.C0.bytesReadU8_eq_ofInt_ofBytes " ++
        s!"(bs := {nm}.bytes) (off := 0) (by rw [{nm}.bytes_length]; decide)"
      else
        s!"theorem {nm}.read_of_slice_zero " ++ "{bs : List UInt8} " ++
        s!"(hwf : {nm}.TableWf bs) :\n" ++
        s!"    BitVec.ofInt {bits} (Int.ofBytes (bs.take {elemBytes})) = {nm}.read 0 := by\n" ++
        s!"  rw [hwf.eq_bytes, {nm}.read, show {elemBytes} * 0 = 0 from rfl]\n" ++
        s!"  simpa only [List.drop_zero] using " ++
        s!"LeanQbe.T.Frontend.C0.bytesReadU{bits}_eq_ofInt_ofBytes " ++
        s!"(bs := {nm}.bytes) (off := 0) (by rw [{nm}.bytes_length]; decide)"
    , if elemBytes == 1 then
        s!"theorem {nm}.read_of_slice " ++ "{bs : List UInt8} " ++
        s!"(hwf : {nm}.TableWf bs) (i : Nat) (hi : i < {len}) :\n" ++
        s!"    BitVec.ofInt 8 (Int.ofBytes ((bs.drop i).take 1)) = {nm}.read i := by\n" ++
        s!"  rw [hwf.eq_bytes, {nm}.read,\n" ++
        s!"    LeanQbe.T.Frontend.C0.bytesReadU8_eq_ofInt_ofBytes " ++
        s!"(by rw [{nm}.bytes_length]; omega)]"
      else
        s!"theorem {nm}.read_of_slice " ++ "{bs : List UInt8} " ++
        s!"(hwf : {nm}.TableWf bs) (i : Nat) (hi : i < {len}) :\n" ++
        s!"    BitVec.ofInt {bits} " ++
        s!"(Int.ofBytes ((bs.drop ({elemBytes} * i)).take {elemBytes})) = {nm}.read i := by\n" ++
        s!"  rw [hwf.eq_bytes, {nm}.read,\n" ++
        s!"    LeanQbe.T.Frontend.C0.bytesReadU{bits}_eq_ofInt_ofBytes " ++
        s!"(by rw [{nm}.bytes_length]; omega)]"
    ]
  for cmdSrc in coreCmds do
    elabBlobCmdStr cmdSrc
  let isPub := (← getEnv).contains (ns ++ Name.mkSimple nm ++ `bytes)
  let grindAttr := if isPub then "grind hom" else "local grind hom"
  elabBlobCmdStr s!"attribute [{grindAttr}] {nm}.bytes_length"
  for thmSrc in blobLoadThms nm bits elemBytes len byteLen do
    elabBlobCmdStr thmSrc

end LeanQbe.T.Frontend.C0
