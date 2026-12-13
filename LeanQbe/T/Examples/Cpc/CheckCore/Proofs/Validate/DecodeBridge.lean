/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import Init.Omega

/-!
# Forward Byte-Level C0 → `Cpc.Wire.Decode` Bridge (`DecodeBridge`)

Pure `<= std3` forward decoding bridge proving that C0 Pass-1 byte-level validation invariants
(`RawProbValid` and `RawCertTablesValid`) imply `Wire.splitIn0 in0 = some (p, rom)` and
`Wire.decodeCert cert = some c` with exact per-element byte-slice equations.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs

/-! ## 1. 8-Byte Alignment, `pad8Count`, and Primitive Slice Decoders -/

public theorem le_align8_self (m : Nat) : m ≤ Wire.align8 m := by
  unfold Wire.align8
  omega

public theorem align8_add_of_mod8 {off : Nat} (hoff : off % 8 = 0) (m : Nat) :
    Wire.align8 (off + m) = off + Wire.align8 m := by
  unfold Wire.align8
  omega

private theorem add_pad8Count_of_mod8 {off : Nat} (hoff : off % 8 = 0) (m : Nat) :
    off + m + pad8Count m = Wire.align8 (off + m) := by
  unfold pad8Count
  rw [align8_add_of_mod8 hoff m]
  have := le_align8_self m
  omega

private theorem pad8Count_eq_zero_of_mod8 {m : Nat} (hm : m % 8 = 0) :
    pad8Count m = 0 := by
  unfold pad8Count Wire.align8
  omega

private theorem splitAtExact_eq_take_drop {α : Type} {k : Nat} {bs : List α}
    (hk : k ≤ bs.length) :
    splitAtExact k bs = some (bs.take k, bs.drop k) := by
  have hcat := (List.take_append_drop k bs).symm
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  conv => lhs; rw [hcat]
  exact splitAtExact_append hlen

private theorem take_eq_replicate_zero_of_getD {bs : List UInt8} {off p : Nat}
    (hbnd : off + p ≤ bs.length)
    (hz : ∀ k, off ≤ k → k < off + p → bs.getD k 0 = 0) :
    (bs.drop off).take p = List.replicate p 0 := by
  apply List.ext_getElem
  · rw [List.length_take_of_le (by simp; omega), List.length_replicate]
  · intro i _ hi2
    rw [List.length_replicate] at hi2
    rw [List.getElem_replicate, List.getElem_take, List.getElem_drop]
    have hlt : off + i < bs.length := by omega
    have hgd := hz (off + i) (by omega) (by omega)
    simpa [List.getD, hlt] using hgd

private theorem consumeZeroBytes_drop {bs : List UInt8} {off p : Nat}
    (hbnd : off + p ≤ bs.length)
    (hz : ∀ k, off ≤ k → k < off + p → bs.getD k 0 = 0) :
    consumeZeroBytes p (bs.drop off) = some (bs.drop (off + p)) := by
  have hsplit : bs.drop off = (bs.drop off).take p ++ (bs.drop off).drop p :=
    (List.take_append_drop p (bs.drop off)).symm
  rw [hsplit, take_eq_replicate_zero_of_getD hbnd hz, List.drop_drop,
    consumeZeroBytes_replicate]

public theorem u32OfBytesLE?_drop_word {bs : List UInt8} {w : Nat}
    (hbnd : 4 * w + 4 ≤ bs.length) :
    u32OfBytesLE? ((bs.drop (4 * w)).take 4) = some (UInt32.ofNat (u32AtBytes bs w)) := by
  have hlen : ((bs.drop (4 * w)).take 4).length = 4 := by simp; omega
  have hbytes : (bs.drop (4 * w)).take 4 = u32ToBytesLE (UInt32.ofNat (u32AtBytes bs w)) := by
    rw [← toBytes_ofInt_ofBytes_eq 4 _ hlen, ofInt32_ofBytes_take4 bs w hbnd,
      int_toBytes4_eq_u32ToBytesLE]
    rfl
  rw [hbytes, u32OfBytesLE?_toBytesLE]

private theorem toBytes_bv_eq_toNat (k : Nat) (v : BitVec (8 * k)) :
    Int.toBytes k v.toInt = Int.toBytes k (v.toNat : Int) := by
  have hv : BitVec.ofInt (8 * k) (v.toNat : Int) = v := by
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]
  rw [int_toBytes_eq_bv_toInt k (v.toNat : Int), hv]

public theorem int_toBytes8_eq_u64ToBytesLE (v : BitVec 64) :
    Int.toBytes 8 v.toInt = u64ToBytesLE (UInt64.ofBitVec v) := by
  have htb : Int.toBytes 8 v.toInt = Int.toBytes 8 (v.toNat : Int) :=
    toBytes_bv_eq_toNat 8 v
  have hstep (k : Nat) (n : Nat) :
      Int.toBytes (k + 1) (n : Int) =
        UInt8.ofNat (n % 256) :: Int.toBytes k ((n / 256 : Nat) : Int) := by
    simp only [Int.toBytes, Int.take]
    have hmod : ((n : Int) % (2 : Int) ^ 8).toNat = n % 256 := by omega
    have hdiv : (n : Int) / 256 = ((n / 256 : Nat) : Int) := by omega
    rw [hmod, hdiv]
  have hsplit :
      Int.toBytes 8 (v.toNat : Int) =
        Int.toBytes 4 ((v.toNat % 2 ^ 32 : Nat) : Int) ++
          Int.toBytes 4 ((v.toNat / 2 ^ 32 : Nat) : Int) := by
    rw [hstep 7, hstep 6, hstep 5, hstep 4]
    rw [hstep 3 (v.toNat % 2 ^ 32), hstep 2, hstep 1, hstep 0]
    simp only [Int.toBytes, List.cons_append, List.nil_append, Nat.div_div_eq_div_mul]
    have h0 : v.toNat % 4294967296 % 256 = v.toNat % 256 := by omega
    have h1 : v.toNat % 4294967296 / 256 % 256 = v.toNat / 256 % 256 := by omega
    have h2 : v.toNat % 4294967296 / 65536 % 256 = v.toNat / 65536 % 256 := by omega
    have h3 : v.toNat % 4294967296 / 16777216 % 256 = v.toNat / 16777216 % 256 := by omega
    rw [show (2 ^ 32 : Nat) = 4294967296 from rfl, h0, h1, h2, h3]
  have hlo : Int.toBytes 4 ((v.toNat % 2 ^ 32 : Nat) : Int) =
      u32ToBytesLE (UInt64.ofBitVec v).toUInt32 := by
    have h1 : ((v.toNat % 2 ^ 32 : Nat) : Int) = ((BitVec.setWidth 32 v).toNat : Int) := by
      rw [BitVec.toNat_setWidth]
    rw [h1, ← toBytes_bv_eq_toNat 4 (BitVec.setWidth 32 v), int_toBytes4_eq_u32ToBytesLE]
    rfl
  have hhi : Int.toBytes 4 ((v.toNat / 2 ^ 32 : Nat) : Int) =
      u32ToBytesLE ((UInt64.ofBitVec v) >>> 32).toUInt32 := by
    have hv := v.isLt
    have h1 : ((v.toNat / 2 ^ 32 : Nat) : Int) =
        ((BitVec.setWidth 32 (v >>> 32)).toNat : Int) := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, ← toBytes_bv_eq_toNat 4 (BitVec.setWidth 32 (v >>> 32)),
      int_toBytes4_eq_u32ToBytesLE]
    rfl
  rw [htb, hsplit, hlo, hhi]
  rfl

public theorem u64OfBytesLE?_drop_qword {bs : List UInt8} {byteOff i : Nat}
    (hbnd : byteOff + 8 * i + 8 ≤ bs.length) :
    u64OfBytesLE? ((bs.drop (byteOff + 8 * i)).take 8) =
      some (UInt64.ofBitVec (u64AtByteOff bs byteOff i)) := by
  have hlen : ((bs.drop (byteOff + 8 * i)).take 8).length = 8 := by simp; omega
  have hbytes : (bs.drop (byteOff + 8 * i)).take 8 =
      u64ToBytesLE (UInt64.ofBitVec (u64AtByteOff bs byteOff i)) := by
    unfold u64AtByteOff
    rw [← int_toBytes8_eq_u64ToBytesLE, toBytes_ofInt_ofBytes_eq 8 _ hlen]
  rw [hbytes, u64OfBytesLE?_toBytesLE]

/-! ## 2. Generic `decodeChunks` & `decodeAlignedChunks` over `bs.drop off` -/

private theorem decodeChunksLoop_drop {α : Type} (k : Nat) (dec : List UInt8 → Option α)
    (getAt : Nat → α) (bs : List UInt8) :
    ∀ (m idx off : Nat) (acc : List α),
      off + m * k ≤ bs.length →
      (∀ j < m, dec ((bs.drop (off + j * k)).take k) = some (getAt (idx + j))) →
      decodeChunksLoop k dec m (bs.drop off) acc =
        some (acc.reverse ++ (List.range m).map (fun j => getAt (idx + j)),
              bs.drop (off + m * k))
  | 0, _, off, acc, _, _ => by
    dsimp only [decodeChunksLoop]; simp
  | m + 1, idx, off, acc, hbnd, hdec => by
    have hmul : (m + 1) * k = k + m * k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hkLe : k ≤ (bs.drop off).length := by
      simp only [List.length_drop]; omega
    have h0 := hdec 0 (Nat.zero_lt_succ m)
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    dsimp only [decodeChunksLoop]
    simp only [splitAtExact_eq_take_drop hkLe, h0, List.drop_drop]
    have htailBnd : (off + k) + m * k ≤ bs.length := by omega
    have htailDec : ∀ j < m,
        dec ((bs.drop ((off + k) + j * k)).take k) = some (getAt ((idx + 1) + j)) := by
      intro j hj
      have h1 := hdec (j + 1) (Nat.succ_lt_succ hj)
      have hadd1 : off + (j + 1) * k = (off + k) + j * k := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hadd2 : idx + (j + 1) = (idx + 1) + j := by omega
      rwa [hadd1, hadd2] at h1
    rw [decodeChunksLoop_drop k dec getAt bs m (idx + 1) (off + k) (getAt idx :: acc)
      htailBnd htailDec]
    have hrange : (List.range (m + 1)).map (fun j => getAt (idx + j)) =
        getAt idx :: (List.range m).map (fun j => getAt ((idx + 1) + j)) := by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _; dsimp only [Function.comp]; congr 1; omega
    have hoffEq : (off + k) + m * k = off + (m + 1) * k := by omega
    rw [hrange, List.reverse_cons, List.append_assoc, List.singleton_append, hoffEq]

private theorem decodeChunks_drop {α : Type} (k : Nat) (dec : List UInt8 → Option α)
    (getAt : Nat → α) (bs : List UInt8) (off n : Nat)
    (hbnd : off + n * k ≤ bs.length)
    (hdec : ∀ i < n, dec ((bs.drop (off + i * k)).take k) = some (getAt i)) :
    decodeChunks k dec n (bs.drop off) =
      some ((List.range n).map getAt, bs.drop (off + n * k)) := by
  unfold decodeChunks
  have h := decodeChunksLoop_drop k dec getAt bs n 0 off [] hbnd
    (fun j hj => by simpa using hdec j hj)
  simpa using h

private theorem decodeAlignedChunks_drop_mod8 {α : Type} {k : Nat} (hk8 : k % 8 = 0)
    (dec : List UInt8 → Option α) (getAt : Nat → α) (bs : List UInt8)
    {off : Nat} (hoff8 : off % 8 = 0) (n : Nat)
    (hbnd : off + n * k ≤ bs.length)
    (hdec : ∀ i < n, dec ((bs.drop (off + i * k)).take k) = some (getAt i)) :
    decodeAlignedChunks k dec n (bs.drop off) =
      some ((List.range n).map getAt, bs.drop (Wire.align8 (off + n * k))) := by
  have hnk8 : (n * k) % 8 = 0 := by
    rw [Nat.mul_mod, hk8, Nat.mul_zero]
  have hal : Wire.align8 (off + n * k) = off + n * k := by
    unfold Wire.align8; omega
  unfold decodeAlignedChunks
  rw [decodeChunks_drop k dec getAt bs off n hbnd hdec,
    pad8Count_eq_zero_of_mod8 hnk8, hal]
  rfl

private theorem decodeAlignedChunks_u32_drop (bs : List UInt8) {off : Nat} (hoff8 : off % 8 = 0)
    (n : Nat) (hbnd : Wire.align8 (off + n * 4) ≤ bs.length)
    (hpad : n % 2 = 1 → u32AtBytes bs (off / 4 + n) = 0) :
    decodeAlignedChunks 4 u32OfBytesLE? n (bs.drop off) =
      some ((List.range n).map (fun i => UInt32.ofNat (u32AtBytes bs (off / 4 + i))),
            bs.drop (Wire.align8 (off + n * 4))) := by
  have hleAl := le_align8_self (off + n * 4)
  have hdec : ∀ i < n,
      u32OfBytesLE? ((bs.drop (off + i * 4)).take 4) =
        some (UInt32.ofNat (u32AtBytes bs (off / 4 + i))) := by
    intro i hi
    have hidx : off + i * 4 = 4 * (off / 4 + i) := by omega
    rw [hidx]
    exact u32OfBytesLE?_drop_word (by omega)
  unfold decodeAlignedChunks
  rw [decodeChunks_drop 4 u32OfBytesLE? _ bs off n (by omega) hdec]
  dsimp only
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with heven | hodd
  · have hpad0 : pad8Count (n * 4) = 0 := pad8Count_eq_zero_of_mod8 (by omega)
    have hal : Wire.align8 (off + n * 4) = off + n * 4 := by unfold Wire.align8; omega
    rw [hpad0, hal]; rfl
  · have hpad4 : pad8Count (n * 4) = 4 := by unfold pad8Count Wire.align8; omega
    have hal : Wire.align8 (off + n * 4) = off + n * 4 + 4 := by unfold Wire.align8; omega
    have hidx : off + n * 4 = 4 * (off / 4 + n) := by omega
    have hu32 := u32OfBytesLE?_drop_word (bs := bs) (w := off / 4 + n) (by omega)
    rw [hpad hodd] at hu32
    have htake0 : (bs.drop (off + n * 4)).take 4 = List.replicate 4 0 := by
      rw [hidx]
      exact (toBytesLE_of_u32OfBytesLE? hu32).symm
    have hsplit : bs.drop (off + n * 4) =
        (bs.drop (off + n * 4)).take 4 ++ (bs.drop (off + n * 4)).drop 4 :=
      (List.take_append_drop 4 (bs.drop (off + n * 4))).symm
    rw [hpad4, hsplit, htake0, List.drop_drop, ← hal, consumeZeroBytes_replicate]

/-! ## 3. 16-Byte Record Tag Witness Lemmas (`SortRec`, `SymRec`, `NodeRec`) -/

public theorem CpcSortRec.toWire?_of_rawOneSortOk {sr : CpcSortRec} {gid : Nat}
    (h : RawOneSortOk sr gid) :
    ∃ r : SortRec,
      sr.toWire? = some r ∧
      r.self.toNat = gid ∧
      r.b = 0 ∧
      ((r.kind = .bool ∧ r.a = 0 ∧ sr.kind = 0#32 ∧ sr.a = 0#32) ∨
       (r.kind = .int ∧ r.a = 0 ∧ sr.kind = 1#32 ∧ sr.a = 0#32) ∨
       (r.kind = .bv ∧ r.a = UInt32.ofBitVec sr.a ∧
         1 ≤ sr.a.toNat ∧ sr.a.toNat < maxBvWidth ∧ sr.kind = 3#32) ∨
       (r.kind = .usort ∧ r.a = UInt32.ofBitVec sr.a ∧ sr.kind = 5#32)) := by
  rcases h with ⟨hself, hb0, hkind⟩
  have hbU : UInt32.ofBitVec sr.b = 0 := by rw [hb0]; rfl
  have hselfU : (UInt32.ofBitVec sr.self_id).toNat = gid := hself
  rcases hkind with ⟨hk, ha⟩ | ⟨hk, ha⟩ | ⟨hk, hw1, hwM⟩ | hk
  · refine ⟨⟨UInt32.ofBitVec sr.self_id, .bool, 0, 0⟩, ?_, hselfU, rfl,
      Or.inl ⟨rfl, rfl, hk, ha⟩⟩
    unfold CpcSortRec.toWire? SortRec.ofRaw?
    rw [hk, ha, hbU]; rfl
  · refine ⟨⟨UInt32.ofBitVec sr.self_id, .int, 0, 0⟩, ?_, hselfU, rfl,
      Or.inr (Or.inl ⟨rfl, rfl, hk, ha⟩)⟩
    unfold CpcSortRec.toWire? SortRec.ofRaw?
    rw [hk, ha, hbU]; rfl
  · refine ⟨⟨UInt32.ofBitVec sr.self_id, .bv, UInt32.ofBitVec sr.a, 0⟩, ?_, hselfU, rfl,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hw1, hwM, hk⟩))⟩
    unfold CpcSortRec.toWire? SortRec.ofRaw?
    rw [hk, hbU]; rfl
  · refine ⟨⟨UInt32.ofBitVec sr.self_id, .usort, UInt32.ofBitVec sr.a, 0⟩, ?_, hselfU, rfl,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hk⟩))⟩
    unfold CpcSortRec.toWire? SortRec.ofRaw?
    rw [hk, hbU]; rfl

public theorem CpcSymRec.toWire?_of_rawOneSymOk {bs : List UInt8}
    {poolWordOff nPool sortBound gid : Nat} {yr : CpcSymRec}
    (h : RawOneSymOk bs poolWordOff nPool sortBound gid yr) :
    yr.toWire? =
      some ⟨UInt32.ofBitVec yr.self_id, .funSym,
            (UInt32.ofBitVec yr.kind_arity) >>> 8,
            UInt32.ofBitVec yr.ret_sort,
            UInt32.ofBitVec yr.arg_pool_off⟩ := by
  have hk0 : yr.kind_arity &&& 0xFF#32 = 0#32 := h.2.1
  have hu8 : (UInt32.ofBitVec yr.kind_arity).toUInt8 = 0 := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat hk0
    rw [BitVec.toNat_and, show (0xFF#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0#32 : BitVec 32).toNat = 0 from rfl] at h1
    simp only [UInt32.toBitVec_toUInt8, BitVec.toNat_setWidth]
    exact h1
  unfold CpcSymRec.toWire? SymRec.ofRaw?
  rw [hu8]; rfl

public theorem CpcNodeRec.toWire?_of_ar_le6 {nr : CpcNodeRec}
    (har : (nr.op_ar >>> 16).toNat ≤ 6) :
    ∃ ar : ArityCode,
      ar.toUInt16.toNat = (nr.op_ar >>> 16).toNat ∧
      nr.toWire? =
        some ⟨UInt32.ofBitVec nr.a0, UInt32.ofBitVec nr.a1,
              (UInt32.ofBitVec nr.op_ar).toUInt16, ar,
              UInt32.ofBitVec nr.sort_id⟩ := by
  have hu16 : (((UInt32.ofBitVec nr.op_ar) >>> 16).toUInt16).toNat =
      (nr.op_ar >>> 16).toNat := by
    have hlt : (nr.op_ar >>> 16).toNat < 65536 := by omega
    simp only [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight]
    change (nr.op_ar.toNat >>> 16) % 65536 = (nr.op_ar >>> 16).toNat
    rw [BitVec.toNat_ushiftRight] at hlt ⊢
    exact Nat.mod_eq_of_lt hlt
  unfold CpcNodeRec.toWire? NodeRec.ofRaw?
  rcases (show (nr.op_ar >>> 16).toNat = 0 ∨ (nr.op_ar >>> 16).toNat = 1 ∨
      (nr.op_ar >>> 16).toNat = 2 ∨ (nr.op_ar >>> 16).toNat = 3 ∨
      (nr.op_ar >>> 16).toNat = 4 ∨ (nr.op_ar >>> 16).toNat = 5 ∨
      (nr.op_ar >>> 16).toNat = 6 by omega) with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · have hq : ((UInt32.ofBitVec nr.op_ar) >>> 16).toUInt16 = 0 :=
      UInt16.toNat_inj.mp (by rw [hu16, h0]; rfl)
    exact ⟨.inline0, h0.symm, by rw [hq]; rfl⟩
  · have hq : ((UInt32.ofBitVec nr.op_ar) >>> 16).toUInt16 = 1 :=
      UInt16.toNat_inj.mp (by rw [hu16, h1]; rfl)
    exact ⟨.inline1, h1.symm, by rw [hq]; rfl⟩
  · have hq : ((UInt32.ofBitVec nr.op_ar) >>> 16).toUInt16 = 2 :=
      UInt16.toNat_inj.mp (by rw [hu16, h2]; rfl)
    exact ⟨.inline2, h2.symm, by rw [hq]; rfl⟩
  · have hq : ((UInt32.ofBitVec nr.op_ar) >>> 16).toUInt16 = 3 :=
      UInt16.toNat_inj.mp (by rw [hu16, h3]; rfl)
    exact ⟨.pooled, h3.symm, by rw [hq]; rfl⟩
  · have hq : ((UInt32.ofBitVec nr.op_ar) >>> 16).toUInt16 = 4 :=
      UInt16.toNat_inj.mp (by rw [hu16, h4]; rfl)
    exact ⟨.literal, h4.symm, by rw [hq]; rfl⟩
  · have hq : ((UInt32.ofBitVec nr.op_ar) >>> 16).toUInt16 = 5 :=
      UInt16.toNat_inj.mp (by rw [hu16, h5]; rfl)
    exact ⟨.symRef, h5.symm, by rw [hq]; rfl⟩
  · have hq : ((UInt32.ofBitVec nr.op_ar) >>> 16).toUInt16 = 6 :=
      UInt16.toNat_inj.mp (by rw [hu16, h6]; rfl)
    exact ⟨.symApp, h6.symm, by rw [hq]; rfl⟩

/-! ## 4. `RawStepsWalk` → `Wire.decodeSteps` Bridge -/

public theorem stepHeader_ofRaw_eq_stepHdrAt {bs : List UInt8} {stepOff pos : Nat}
    (hoff4 : stepOff % 4 = 0)
    (hbnd : stepOff + 4 * pos + 16 ≤ bs.length) :
    let w (k : Nat) := UInt32.ofNat (u32AtBytes bs (stepOff / 4 + pos + k))
    StepHeader.ofRaw ⟨w 0, w 1, w 2, w 3⟩ = (stepHdrAt bs (stepOff + 4 * pos)).toWire := by
  dsimp only
  let raw : RawRecord :=
    ⟨UInt32.ofNat (u32AtBytes bs (stepOff / 4 + pos + 0)),
     UInt32.ofNat (u32AtBytes bs (stepOff / 4 + pos + 1)),
     UInt32.ofNat (u32AtBytes bs (stepOff / 4 + pos + 2)),
     UInt32.ofNat (u32AtBytes bs (stepOff / 4 + pos + 3))⟩
  have hslice (k : Nat) (hk : k < 4) :
      (bs.drop (stepOff + 4 * pos + 4 * k)).take 4 =
        u32ToBytesLE (UInt32.ofNat (u32AtBytes bs (stepOff / 4 + pos + k))) := by
    have hidx : stepOff + 4 * pos + 4 * k = 4 * (stepOff / 4 + pos + k) := by omega
    rw [hidx]
    exact (toBytesLE_of_u32OfBytesLE? (u32OfBytesLE?_drop_word (by omega))).symm
  have htake16 : (bs.drop (stepOff + 4 * pos)).take 16 = raw.toBytesLE := by
    have h16 : ∀ (l : List UInt8), 16 ≤ l.length →
        l.take 16 = l.take 4 ++ (l.drop 4).take 4 ++
          (l.drop 8).take 4 ++ (l.drop 12).take 4 := by
      intro l hl
      rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
        _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15,
          _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at hl; done)
      rfl
    rw [h16 _ (by simp; omega)]
    simp only [List.drop_drop]
    have s0 := hslice 0 (by decide); simp only [Nat.mul_zero, Nat.add_zero] at s0
    rw [s0, hslice 1 (by decide), hslice 2 (by decide), hslice 3 (by decide)]
    rfl
  have hdec1 := CpcStepHdr.ofBytesLE?_toBytes (stepHdrAt bs (stepOff + 4 * pos))
  rw [stepHdrAt_toBytes hbnd, htake16] at hdec1
  unfold StepHeader.ofBytesLE? at hdec1
  rw [RawRecord.ofBytesLE?_toBytesLE] at hdec1
  exact Option.some.inj hdec1

private theorem decodeStepsLoop_of_rawStepsWalk {bs : List UInt8} {stepOff stepWords : Nat}
    (hoff4 : stepOff % 4 = 0)
    (hbnd : stepOff + 4 * stepWords ≤ bs.length) :
    let stepWs := (List.range stepWords).map
      (fun j => UInt32.ofNat (u32AtBytes bs (stepOff / 4 + j)))
    ∀ (rem pos : Nat) (acc : List StepRec),
      RawStepsWalk bs stepOff pos rem stepWords →
      ∃ stepsL : List StepRec,
        decodeStepsLoop rem (stepWs.drop pos) acc = some (acc.reverse ++ stepsL) := by
  intro stepWs rem
  have hwsLen : stepWs.length = stepWords := by simp [stepWs]
  have hwsElem (k : Nat) (hk : k < stepWords) :
      stepWs[k]'(by rw [hwsLen]; exact hk) =
        UInt32.ofNat (u32AtBytes bs (stepOff / 4 + k)) := by
    simp [stepWs]
  induction rem with
  | zero =>
    intro pos acc hwalk
    dsimp only [RawStepsWalk] at hwalk
    subst hwalk
    have hnil : stepWs.drop pos = [] := List.drop_eq_nil_of_le (by rw [hwsLen]; exact Nat.le_refl _)
    exact ⟨[], by rw [hnil]; dsimp only [decodeStepsLoop]; simp⟩
  | succ rem ih =>
    intro pos acc hwalk
    rcases hwalk with ⟨hpos4, hopcNe, hnextLe, hrest⟩
    have hd0 : stepWs.drop pos =
        stepWs[pos]'(by omega) :: stepWs[pos + 1]'(by omega) ::
          stepWs[pos + 2]'(by omega) :: stepWs[pos + 3]'(by omega) ::
          stepWs.drop (pos + 4) := by
      rw [List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega)]
    rw [hd0, hwsElem pos (by omega), hwsElem (pos + 1) (by omega),
        hwsElem (pos + 2) (by omega), hwsElem (pos + 3) (by omega)]
    dsimp only [decodeStepsLoop]
    have hhdrEq :
        StepHeader.ofRaw
          ⟨UInt32.ofNat (u32AtBytes bs (stepOff / 4 + pos)),
           UInt32.ofNat (u32AtBytes bs (stepOff / 4 + (pos + 1))),
           UInt32.ofNat (u32AtBytes bs (stepOff / 4 + (pos + 2))),
           UInt32.ofNat (u32AtBytes bs (stepOff / 4 + (pos + 3)))⟩ =
        (stepHdrAt bs (stepOff + 4 * pos)).toWire := by
      have h1 := stepHeader_ofRaw_eq_stepHdrAt (bs := bs) (stepOff := stepOff) (pos := pos)
        hoff4 (by omega)
      simpa [Nat.add_assoc] using h1
    rw [hhdrEq]
    have hopcF : ((stepHdrAt bs (stepOff + 4 * pos)).toWire.opc == 0) = false :=
      beq_eq_false_iff_ne.mpr hopcNe
    rw [hopcF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsp1 :
        splitAtExact (stepHdrAt bs (stepOff + 4 * pos)).toWire.nPrem.toNat
          (stepWs.drop (pos + 4)) =
        some ((stepWs.drop (pos + 4)).take
                (stepHdrAt bs (stepOff + 4 * pos)).toWire.nPrem.toNat,
              stepWs.drop (pos + 4 +
                (stepHdrAt bs (stepOff + 4 * pos)).toWire.nPrem.toNat)) := by
      rw [splitAtExact_eq_take_drop (by simp only [List.length_drop, hwsLen]; omega),
        List.drop_drop]
    rw [hsp1]; dsimp only
    have hsp2 :
        splitAtExact (stepHdrAt bs (stepOff + 4 * pos)).toWire.nArg.toNat
          (stepWs.drop (pos + 4 + (stepHdrAt bs (stepOff + 4 * pos)).toWire.nPrem.toNat)) =
        some ((stepWs.drop (pos + 4 +
                (stepHdrAt bs (stepOff + 4 * pos)).toWire.nPrem.toNat)).take
                (stepHdrAt bs (stepOff + 4 * pos)).toWire.nArg.toNat,
              stepWs.drop (pos + 4 +
                (stepHdrAt bs (stepOff + 4 * pos)).toWire.nPrem.toNat +
                (stepHdrAt bs (stepOff + 4 * pos)).toWire.nArg.toNat)) := by
      rw [splitAtExact_eq_take_drop (by simp only [List.length_drop, hwsLen]; omega),
        List.drop_drop]
    rw [hsp2]; dsimp only
    let step0 : StepRec :=
      { header := (stepHdrAt bs (stepOff + 4 * pos)).toWire
        prems := ((stepWs.drop (pos + 4)).take
          (stepHdrAt bs (stepOff + 4 * pos)).toWire.nPrem.toNat).toArray
        args := ((stepWs.drop (pos + 4 +
          (stepHdrAt bs (stepOff + 4 * pos)).toWire.nPrem.toNat)).take
          (stepHdrAt bs (stepOff + 4 * pos)).toWire.nArg.toNat).toArray }
    rcases ih
      (pos + 4 + (stepHdrAt bs (stepOff + 4 * pos)).toWire.nPrem.toNat +
        (stepHdrAt bs (stepOff + 4 * pos)).toWire.nArg.toNat)
      (step0 :: acc)
      hrest with ⟨tailSteps, htailDec⟩
    refine ⟨step0 :: tailSteps, ?_⟩
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at htailDec
    exact htailDec

/-! ## 5. Forward Top-Level Decoding (`RawProbValid` → `splitIn0`, `RawCertTablesValid`) -/

public theorem splitIn0_of_rawProbFramed_recs {in0 : List UInt8}
    (hpf : RawProbFramed in0)
    (hSortW : ∀ i < (probHdrAt in0).toWire.nSorts.toNat,
      ∃ r : SortRec, (sortRecAt in0 (64 + 16 * i)).toWire? = some r)
    (hSymW : ∀ i < (probHdrAt in0).toWire.nSyms.toNat,
      ∃ r : SymRec,
        (symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * i)).toWire? = some r)
    (hNodeW : ∀ i < (probHdrAt in0).toWire.nNodes.toNat,
      ∃ r : NodeRec,
        (nodeRecAt in0 ((probHdrAt in0).toWire.layout.nodeOff + 16 * i)).toWire? = some r) :
    ∃ (p : Prob) (rom : List UInt8),
      splitIn0 in0 = some (p, rom) ∧
      p.header = (probHdrAt in0).toWire ∧
      p.WellFramed ∧
      rom = in0.drop p.header.layout.totalBytes ∧
      (∀ i (hi : i < p.sorts.size),
        (sortRecAt in0 (64 + 16 * i)).toWire? = some p.sorts[i]) ∧
      (∀ i (hi : i < p.syms.size),
        (symRecAt in0 (p.header.layout.symOff + 16 * i)).toWire? = some p.syms[i]) ∧
      (∀ i (hi : i < p.nodes.size),
        (nodeRecAt in0 (p.header.layout.nodeOff + 16 * i)).toWire? = some p.nodes[i]) ∧
      (∀ i (hi : i < p.pool.size),
        p.pool[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.poolOff / 4 + i))) ∧
      (∀ i (hi : i < p.lits.size),
        p.lits[i] = UInt64.ofBitVec (u64AtByteOff in0 p.header.layout.litOff i)) ∧
      (∀ i (hi : i < p.asserts.size),
        p.asserts[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.assertOff / 4 + i))) ∧
      (∀ i (hi : i < p.lemmas.size),
        p.lemmas[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.lemmaOff / 4 + i))) ∧
      (∀ i (hi : i < p.dt.size),
        p.dt[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.dtOff / 4 + i))) := by
  have hpb := probLayout_bounds hpf
  dsimp only at hpb
  have htotLe : (probHdrAt in0).toWire.layout.totalBytes ≤ in0.length := by
    have := hpf.2.2.2.2.2.2.2.1; omega
  have hhdrSplit : in0 =
      encodeChunks u32ToBytesLE (probHdrAt in0).toWire.toWords.toList ++ in0.drop 64 := by
    rw [CpcProbHdr.toWire_toBytes (probHdrAt in0), probHdrAt_toBytes hpf.1,
      List.take_append_drop]
  have hhdrChunk : ∀ x ∈ (probHdrAt in0).toWire.toWords.toList,
      (u32ToBytesLE x).length = 4 ∧ u32OfBytesLE? (u32ToBytesLE x) = some x :=
    fun x _ => ⟨rfl, u32OfBytesLE?_toBytesLE x⟩
  have hhdrLen : (probHdrAt in0).toWire.toWords.toList.length = probHeaderWords := by
    simpa using ProbHeader.toWords_size (probHdrAt in0).toWire
  have hdecHdr : decodeChunks 4 u32OfBytesLE? probHeaderWords in0 =
      some ((probHdrAt in0).toWire.toWords.toList, in0.drop 64) := by
    conv => lhs; rw [hhdrSplit, ← hhdrLen]
    exact decodeChunks_encodeChunks 4 u32ToBytesLE u32OfBytesLE? _ _ hhdrChunk
  let getSort (i : Nat) : SortRec := ((sortRecAt in0 (64 + 16 * i)).toWire?).getD default
  have hSortAt : ∀ i < (probHdrAt in0).toWire.nSorts.toNat,
      (sortRecAt in0 (64 + 16 * i)).toWire? = some (getSort i) ∧
      SortRec.ofBytesLE? ((in0.drop (64 + i * 16)).take 16) = some (getSort i) := by
    intro i hi
    rcases hSortW i hi with ⟨r, hr⟩
    have hget : getSort i = r := by dsimp [getSort]; rw [hr]; rfl
    rw [hget]
    refine ⟨hr, ?_⟩
    rw [Nat.mul_comm i 16, ← sortRecAt_toBytes (by omega), CpcSortRec.ofBytesLE?_toBytes, hr]
  let getSym (i : Nat) : SymRec :=
    ((symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * i)).toWire?).getD default
  have hSymAt : ∀ i < (probHdrAt in0).toWire.nSyms.toNat,
      (symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * i)).toWire? =
        some (getSym i) ∧
      SymRec.ofBytesLE?
        ((in0.drop ((probHdrAt in0).toWire.layout.symOff + i * 16)).take 16) =
        some (getSym i) := by
    intro i hi
    rcases hSymW i hi with ⟨r, hr⟩
    have hget : getSym i = r := by dsimp [getSym]; rw [hr]; rfl
    rw [hget]
    refine ⟨hr, ?_⟩
    rw [Nat.mul_comm i 16, ← symRecAt_toBytes (by omega), CpcSymRec.ofBytesLE?_toBytes, hr]
  let getNode (i : Nat) : NodeRec :=
    ((nodeRecAt in0 ((probHdrAt in0).toWire.layout.nodeOff + 16 * i)).toWire?).getD default
  have hNodeAt : ∀ i < (probHdrAt in0).toWire.nNodes.toNat,
      (nodeRecAt in0 ((probHdrAt in0).toWire.layout.nodeOff + 16 * i)).toWire? =
        some (getNode i) ∧
      NodeRec.ofBytesLE?
        ((in0.drop ((probHdrAt in0).toWire.layout.nodeOff + i * 16)).take 16) =
        some (getNode i) := by
    intro i hi
    rcases hNodeW i hi with ⟨r, hr⟩
    have hget : getNode i = r := by dsimp [getNode]; rw [hr]; rfl
    rw [hget]
    refine ⟨hr, ?_⟩
    rw [Nat.mul_comm i 16, ← nodeRecAt_toBytes (by omega), CpcNodeRec.ofBytesLE?_toBytes, hr]
  have hdSorts := decodeAlignedChunks_drop_mod8 (k := 16) (by decide) SortRec.ofBytesLE? getSort
    in0 (off := 64) (by decide) (probHdrAt in0).toWire.nSorts.toNat (by omega)
    (fun i hi => (hSortAt i hi).2)
  have hsymAl : Wire.align8 (64 + (probHdrAt in0).toWire.nSorts.toNat * 16) =
      (probHdrAt in0).toWire.layout.symOff := rfl
  rw [hsymAl] at hdSorts
  have hsym8 : (probHdrAt in0).toWire.layout.symOff % 8 = 0 := Wire.align8_mod _
  have hdSyms := decodeAlignedChunks_drop_mod8 (k := 16) (by decide) SymRec.ofBytesLE? getSym
    in0 hsym8 (probHdrAt in0).toWire.nSyms.toNat (by omega)
    (fun i hi => (hSymAt i hi).2)
  have hnodeAl :
      Wire.align8 ((probHdrAt in0).toWire.layout.symOff +
        (probHdrAt in0).toWire.nSyms.toNat * 16) =
      (probHdrAt in0).toWire.layout.nodeOff := rfl
  rw [hnodeAl] at hdSyms
  have hnode8 : (probHdrAt in0).toWire.layout.nodeOff % 8 = 0 := Wire.align8_mod _
  have hdNodes := decodeAlignedChunks_drop_mod8 (k := 16) (by decide) NodeRec.ofBytesLE? getNode
    in0 hnode8 (probHdrAt in0).toWire.nNodes.toNat (by omega)
    (fun i hi => (hNodeAt i hi).2)
  have hpoolAl :
      Wire.align8 ((probHdrAt in0).toWire.layout.nodeOff +
        (probHdrAt in0).toWire.nNodes.toNat * 16) =
      (probHdrAt in0).toWire.layout.poolOff := rfl
  rw [hpoolAl] at hdNodes
  have hpool8 : (probHdrAt in0).toWire.layout.poolOff % 8 = 0 := Wire.align8_mod _
  have hlitAl :
      Wire.align8 ((probHdrAt in0).toWire.layout.poolOff +
        (probHdrAt in0).toWire.nPool.toNat * 4) =
      (probHdrAt in0).toWire.layout.litOff := rfl
  have hdPool := decodeAlignedChunks_u32_drop in0 hpool8 (probHdrAt in0).toWire.nPool.toNat
    (by rw [hlitAl]; omega) hpf.2.2.2.2.2.2.2.2.1
  rw [hlitAl] at hdPool
  have hlit8 : (probHdrAt in0).toWire.layout.litOff % 8 = 0 := Wire.align8_mod _
  let getLit (i : Nat) : UInt64 :=
    UInt64.ofBitVec (u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff i)
  have hdLits := decodeAlignedChunks_drop_mod8 (k := 8) (by decide) u64OfBytesLE? getLit
    in0 hlit8 (probHdrAt in0).toWire.nLit.toNat (by omega)
    (fun i hi => by rw [Nat.mul_comm i 8]; exact u64OfBytesLE?_drop_qword (by omega))
  have hassAl :
      Wire.align8 ((probHdrAt in0).toWire.layout.litOff +
        (probHdrAt in0).toWire.nLit.toNat * 8) =
      (probHdrAt in0).toWire.layout.assertOff := rfl
  rw [hassAl] at hdLits
  have hass8 : (probHdrAt in0).toWire.layout.assertOff % 8 = 0 := Wire.align8_mod _
  have hlemAl :
      Wire.align8 ((probHdrAt in0).toWire.layout.assertOff +
        (probHdrAt in0).toWire.nAsserts.toNat * 4) =
      (probHdrAt in0).toWire.layout.lemmaOff := rfl
  have hdAsserts := decodeAlignedChunks_u32_drop in0 hass8 (probHdrAt in0).toWire.nAsserts.toNat
    (by rw [hlemAl]; omega) hpf.2.2.2.2.2.2.2.2.2.1
  rw [hlemAl] at hdAsserts
  have hdtB := probLayout_dt_bounds hpf
  dsimp only at hdtB
  have hlem8 : (probHdrAt in0).toWire.layout.lemmaOff % 8 = 0 := Wire.align8_mod _
  have hdtAl :
      Wire.align8 ((probHdrAt in0).toWire.layout.lemmaOff +
        (probHdrAt in0).toWire.nLemmas.toNat * 4) =
      (probHdrAt in0).toWire.layout.dtOff := rfl
  have hdLemmas := decodeAlignedChunks_u32_drop in0 hlem8 (probHdrAt in0).toWire.nLemmas.toNat
    (by rw [hdtAl]; omega) hpf.2.2.2.2.2.2.2.2.2.2
  rw [hdtAl] at hdLemmas
  have hdt8 : (probHdrAt in0).toWire.layout.dtOff % 8 = 0 := hdtB.1
  have htotAl :
      Wire.align8 ((probHdrAt in0).toWire.layout.dtOff +
        (probHdrAt in0).toWire.nDt.toNat * 4) =
      (probHdrAt in0).toWire.layout.totalBytes := rfl
  have hdDt := decodeAlignedChunks_u32_drop in0 hdt8 (probHdrAt in0).toWire.nDt.toNat
    (by rw [htotAl]; exact htotLe) hpf.2.2.1
  rw [htotAl] at hdDt
  have hbadF :
      (!(probHdrAt in0).toWire.headerValid ||
        (probHdrAt in0).toWire.probBytes.toNat !=
          (probHdrAt in0).toWire.layout.totalBytes) = false := by
    simp [hpf.2.1, hpf.2.2.2.2.2.2.1]
  let pOut : Prob :=
    { header  := (probHdrAt in0).toWire
      sorts   := ((List.range (probHdrAt in0).toWire.nSorts.toNat).map getSort).toArray
      syms    := ((List.range (probHdrAt in0).toWire.nSyms.toNat).map getSym).toArray
      nodes   := ((List.range (probHdrAt in0).toWire.nNodes.toNat).map getNode).toArray
      pool    := ((List.range (probHdrAt in0).toWire.nPool.toNat).map
        (fun i => UInt32.ofNat
          (u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + i)))).toArray
      lits    := ((List.range (probHdrAt in0).toWire.nLit.toNat).map getLit).toArray
      asserts := ((List.range (probHdrAt in0).toWire.nAsserts.toNat).map
        (fun i => UInt32.ofNat
          (u32AtBytes in0 ((probHdrAt in0).toWire.layout.assertOff / 4 + i)))).toArray
      lemmas  := ((List.range (probHdrAt in0).toWire.nLemmas.toNat).map
        (fun i => UInt32.ofNat
          (u32AtBytes in0 ((probHdrAt in0).toWire.layout.lemmaOff / 4 + i)))).toArray
      dt      := ((List.range (probHdrAt in0).toWire.nDt.toNat).map
        (fun i => UInt32.ofNat
          (u32AtBytes in0 ((probHdrAt in0).toWire.layout.dtOff / 4 + i)))).toArray }
  have hdPfx :
      decodeProbPrefix in0 =
        some (pOut, in0.drop (probHdrAt in0).toWire.layout.totalBytes) := by
    unfold decodeProbPrefix
    rw [hdecHdr]
    simp only [bind, Option.bind, Array.toArray_toList, ProbHeader.ofWords?_toWords]
    rw [hbadF]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (do
      let (sortsL, bs2) ←
        decodeAlignedChunks 16 SortRec.ofBytesLE? (probHdrAt in0).toWire.nSorts.toNat (in0.drop 64)
      let (symsL, bs3) ←
        decodeAlignedChunks 16 SymRec.ofBytesLE? (probHdrAt in0).toWire.nSyms.toNat bs2
      let (nodesL, bs4) ←
        decodeAlignedChunks 16 NodeRec.ofBytesLE? (probHdrAt in0).toWire.nNodes.toNat bs3
      let (poolL, bs5) ←
        decodeAlignedChunks 4 u32OfBytesLE? (probHdrAt in0).toWire.nPool.toNat bs4
      let (litsL, bs6) ←
        decodeAlignedChunks 8 u64OfBytesLE? (probHdrAt in0).toWire.nLit.toNat bs5
      let (assertsL, bs7) ←
        decodeAlignedChunks 4 u32OfBytesLE? (probHdrAt in0).toWire.nAsserts.toNat bs6
      let (lemmasL, bs8) ←
        decodeAlignedChunks 4 u32OfBytesLE? (probHdrAt in0).toWire.nLemmas.toNat bs7
      let (dtL, bs9) ←
        decodeAlignedChunks 4 u32OfBytesLE? (probHdrAt in0).toWire.nDt.toNat bs8
      some (({ header := (probHdrAt in0).toWire, sorts := sortsL.toArray,
               syms := symsL.toArray, nodes := nodesL.toArray, pool := poolL.toArray,
               lits := litsL.toArray, asserts := assertsL.toArray,
               lemmas := lemmasL.toArray, dt := dtL.toArray } : Prob), bs9)) = _
    rw [hdSorts]; dsimp only [bind, Option.bind]
    rw [hdSyms]; dsimp only [bind, Option.bind]
    rw [hdNodes]; dsimp only [bind, Option.bind]
    rw [hdPool]; dsimp only [bind, Option.bind]
    rw [hdLits]; dsimp only [bind, Option.bind]
    rw [hdAsserts]; dsimp only [bind, Option.bind]
    rw [hdLemmas]; dsimp only [bind, Option.bind]
    rw [hdDt]
  have hromLen :
      (in0.drop (probHdrAt in0).toWire.layout.totalBytes).length =
        pOut.header.romBytes.toNat := by
    dsimp [pOut]
    have := hpf.2.2.2.2.2.2.2.1; simp only [List.length_drop]; omega
  have hsp : splitIn0 in0 = some (pOut, in0.drop (probHdrAt in0).toWire.layout.totalBytes) := by
    unfold splitIn0; rw [hdPfx]; simp [hromLen]
  rcases eq_append_of_splitIn0 hsp with ⟨hwf, _, _⟩
  refine ⟨pOut, in0.drop (probHdrAt in0).toWire.layout.totalBytes,
    hsp, rfl, hwf, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; dsimp only [pOut] at hi ⊢
    simp only [List.size_toArray, List.length_map, List.length_range] at hi
    simpa using (hSortAt i hi).1
  · intro i hi; dsimp only [pOut] at hi ⊢
    simp only [List.size_toArray, List.length_map, List.length_range] at hi
    simpa using (hSymAt i hi).1
  · intro i hi; dsimp only [pOut] at hi ⊢
    simp only [List.size_toArray, List.length_map, List.length_range] at hi
    simpa using (hNodeAt i hi).1
  · intro i hi; dsimp only [pOut] at hi ⊢; simp
  · intro i hi; dsimp only [pOut] at hi ⊢; simp [getLit]
  · intro i hi; dsimp only [pOut] at hi ⊢; simp
  · intro i hi; dsimp only [pOut] at hi ⊢; simp
  · intro i hi; dsimp only [pOut] at hi ⊢; simp

public theorem splitIn0_of_rawProbValid {in0 : List UInt8} (hv : RawProbValid in0) :
    ∃ (p : Prob) (rom : List UInt8),
      splitIn0 in0 = some (p, rom) ∧
      p.header = (probHdrAt in0).toWire ∧
      p.WellFramed ∧
      rom = in0.drop p.header.layout.totalBytes ∧
      (∀ i (hi : i < p.sorts.size),
        (sortRecAt in0 (64 + 16 * i)).toWire? = some p.sorts[i]) ∧
      (∀ i (hi : i < p.syms.size),
        (symRecAt in0 (p.header.layout.symOff + 16 * i)).toWire? = some p.syms[i]) ∧
      (∀ i (hi : i < p.nodes.size),
        (nodeRecAt in0 (p.header.layout.nodeOff + 16 * i)).toWire? = some p.nodes[i]) ∧
      (∀ i (hi : i < p.pool.size),
        p.pool[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.poolOff / 4 + i))) ∧
      (∀ i (hi : i < p.lits.size),
        p.lits[i] = UInt64.ofBitVec (u64AtByteOff in0 p.header.layout.litOff i)) ∧
      (∀ i (hi : i < p.asserts.size),
        p.asserts[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.assertOff / 4 + i))) ∧
      (∀ i (hi : i < p.lemmas.size),
        p.lemmas[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.lemmaOff / 4 + i))) := by
  rcases hv with ⟨hpf, hSorts, hSyms, hNodes, _, _, _⟩
  have hpb := probLayout_bounds hpf
  rcases splitIn0_of_rawProbFramed_recs hpf
    (fun i hi => by
      have hok := hSorts i hi; rw [hpb.1] at hok
      rcases CpcSortRec.toWire?_of_rawOneSortOk hok with ⟨r, hr, _⟩; exact ⟨r, hr⟩)
    (fun i hi => ⟨_, CpcSymRec.toWire?_of_rawOneSymOk (hSyms i hi)⟩)
    (fun i hi => by
      have h1 : RawOneNodeOk false in0 [] i := by simpa using hNodes i hi
      have hnr : rawNodeRec in0 [] i =
          nodeRecAt in0 ((probHdrAt in0).toWire.layout.nodeOff + 16 * i) := by
        unfold rawNodeRec; dsimp only; simp only [hi, ↓reduceIte]; congr 1; omega
      have harLe6 : ((nodeRecAt in0
          ((probHdrAt in0).toWire.layout.nodeOff + 16 * i)).op_ar >>> 16).toNat ≤ 6 := by
        rw [← hnr]; exact h1.2.1
      rcases CpcNodeRec.toWire?_of_ar_le6 harLe6 with ⟨_, _, hr⟩
      exact ⟨_, hr⟩) with
    ⟨p, rom, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩
  exact ⟨p, rom, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

public theorem decodeCert_of_rawCertFramed_recs {cert : List UInt8}
    (hcf : RawCertFramed cert)
    (hSortXW : ∀ i < (certHdrAt cert).toWire.nSortsX.toNat,
      ∃ r : SortRec, (sortRecAt cert (64 + 16 * i)).toWire? = some r)
    (hSymXW : ∀ i < (certHdrAt cert).toWire.nSymsX.toNat,
      ∃ r : SymRec,
        (symRecAt cert ((certHdrAt cert).toWire.layout.symXOff + 16 * i)).toWire? = some r)
    (hNodeXW : ∀ i < (certHdrAt cert).toWire.nNodesX.toNat,
      ∃ r : NodeRec,
        (nodeRecAt cert ((certHdrAt cert).toWire.layout.nodeXOff + 16 * i)).toWire? = some r) :
    ∃ c : Cert,
      decodeCert cert = some c ∧
      c.header = (certHdrAt cert).toWire ∧
      c.WellFramed ∧
      (∀ i (hi : i < c.sortsX.size),
        (sortRecAt cert (64 + 16 * i)).toWire? = some c.sortsX[i]) ∧
      (∀ i (hi : i < c.symsX.size),
        (symRecAt cert (c.header.layout.symXOff + 16 * i)).toWire? = some c.symsX[i]) ∧
      (∀ i (hi : i < c.nodesX.size),
        (nodeRecAt cert (c.header.layout.nodeXOff + 16 * i)).toWire? = some c.nodesX[i]) ∧
      (∀ i (hi : i < c.poolX.size),
        c.poolX[i] = UInt32.ofNat (u32AtBytes cert (c.header.layout.poolXOff / 4 + i))) ∧
      (∀ i (hi : i < c.litsX.size),
        c.litsX[i] = UInt64.ofBitVec (u64AtByteOff cert c.header.layout.litXOff i)) := by
  have hcb := certLayout_bounds hcf
  dsimp only at hcb
  have hhdrSplit : cert =
      encodeChunks u32ToBytesLE (certHdrAt cert).toWire.toWords.toList ++ cert.drop 64 := by
    rw [CpcCertHdr.toWire_toBytes (certHdrAt cert), certHdrAt_toBytes hcf.1,
      List.take_append_drop]
  have hhdrChunk : ∀ x ∈ (certHdrAt cert).toWire.toWords.toList,
      (u32ToBytesLE x).length = 4 ∧ u32OfBytesLE? (u32ToBytesLE x) = some x :=
    fun x _ => ⟨rfl, u32OfBytesLE?_toBytesLE x⟩
  have hhdrLen : (certHdrAt cert).toWire.toWords.toList.length = certHeaderWords := by
    simpa using CertHeader.toWords_size (certHdrAt cert).toWire
  have hdecHdr : decodeChunks 4 u32OfBytesLE? certHeaderWords cert =
      some ((certHdrAt cert).toWire.toWords.toList, cert.drop 64) := by
    conv => lhs; rw [hhdrSplit, ← hhdrLen]
    exact decodeChunks_encodeChunks 4 u32ToBytesLE u32OfBytesLE? _ _ hhdrChunk
  let getSortX (i : Nat) : SortRec := ((sortRecAt cert (64 + 16 * i)).toWire?).getD default
  have hSortXAt : ∀ i < (certHdrAt cert).toWire.nSortsX.toNat,
      (sortRecAt cert (64 + 16 * i)).toWire? = some (getSortX i) ∧
      SortRec.ofBytesLE? ((cert.drop (64 + i * 16)).take 16) = some (getSortX i) := by
    intro i hi
    rcases hSortXW i hi with ⟨r, hr⟩
    have hget : getSortX i = r := by dsimp [getSortX]; rw [hr]; rfl
    rw [hget]
    refine ⟨hr, ?_⟩
    rw [Nat.mul_comm i 16, ← sortRecAt_toBytes (by omega), CpcSortRec.ofBytesLE?_toBytes, hr]
  let getSymX (i : Nat) : SymRec :=
    ((symRecAt cert ((certHdrAt cert).toWire.layout.symXOff + 16 * i)).toWire?).getD default
  have hSymXAt : ∀ i < (certHdrAt cert).toWire.nSymsX.toNat,
      (symRecAt cert ((certHdrAt cert).toWire.layout.symXOff + 16 * i)).toWire? =
        some (getSymX i) ∧
      SymRec.ofBytesLE?
        ((cert.drop ((certHdrAt cert).toWire.layout.symXOff + i * 16)).take 16) =
        some (getSymX i) := by
    intro i hi
    rcases hSymXW i hi with ⟨r, hr⟩
    have hget : getSymX i = r := by dsimp [getSymX]; rw [hr]; rfl
    rw [hget]
    refine ⟨hr, ?_⟩
    rw [Nat.mul_comm i 16, ← symRecAt_toBytes (by omega), CpcSymRec.ofBytesLE?_toBytes, hr]
  let getNodeX (i : Nat) : NodeRec :=
    ((nodeRecAt cert ((certHdrAt cert).toWire.layout.nodeXOff + 16 * i)).toWire?).getD default
  have hNodeXAt : ∀ i < (certHdrAt cert).toWire.nNodesX.toNat,
      (nodeRecAt cert ((certHdrAt cert).toWire.layout.nodeXOff + 16 * i)).toWire? =
        some (getNodeX i) ∧
      NodeRec.ofBytesLE?
        ((cert.drop ((certHdrAt cert).toWire.layout.nodeXOff + i * 16)).take 16) =
        some (getNodeX i) := by
    intro i hi
    rcases hNodeXW i hi with ⟨r, hr⟩
    have hget : getNodeX i = r := by dsimp [getNodeX]; rw [hr]; rfl
    rw [hget]
    refine ⟨hr, ?_⟩
    rw [Nat.mul_comm i 16, ← nodeRecAt_toBytes (by omega), CpcNodeRec.ofBytesLE?_toBytes, hr]
  have hdSortsX := decodeAlignedChunks_drop_mod8 (k := 16) (by decide) SortRec.ofBytesLE? getSortX
    cert (off := 64) (by decide) (certHdrAt cert).toWire.nSortsX.toNat (by omega)
    (fun i hi => (hSortXAt i hi).2)
  have hsymXAl : Wire.align8 (64 + (certHdrAt cert).toWire.nSortsX.toNat * 16) =
      (certHdrAt cert).toWire.layout.symXOff := rfl
  rw [hsymXAl] at hdSortsX
  have hsymX8 : (certHdrAt cert).toWire.layout.symXOff % 8 = 0 := Wire.align8_mod _
  have hdSymsX := decodeAlignedChunks_drop_mod8 (k := 16) (by decide) SymRec.ofBytesLE? getSymX
    cert hsymX8 (certHdrAt cert).toWire.nSymsX.toNat (by omega)
    (fun i hi => (hSymXAt i hi).2)
  have hnodeXAl :
      Wire.align8 ((certHdrAt cert).toWire.layout.symXOff +
        (certHdrAt cert).toWire.nSymsX.toNat * 16) =
      (certHdrAt cert).toWire.layout.nodeXOff := rfl
  rw [hnodeXAl] at hdSymsX
  have hnodeX8 : (certHdrAt cert).toWire.layout.nodeXOff % 8 = 0 := Wire.align8_mod _
  have hdNodesX := decodeAlignedChunks_drop_mod8 (k := 16) (by decide) NodeRec.ofBytesLE? getNodeX
    cert hnodeX8 (certHdrAt cert).toWire.nNodesX.toNat (by omega)
    (fun i hi => (hNodeXAt i hi).2)
  have hpoolXAl :
      Wire.align8 ((certHdrAt cert).toWire.layout.nodeXOff +
        (certHdrAt cert).toWire.nNodesX.toNat * 16) =
      (certHdrAt cert).toWire.layout.poolXOff := rfl
  rw [hpoolXAl] at hdNodesX
  have hpoolX8 : (certHdrAt cert).toWire.layout.poolXOff % 8 = 0 := Wire.align8_mod _
  have hlitXAl :
      Wire.align8 ((certHdrAt cert).toWire.layout.poolXOff +
        (certHdrAt cert).toWire.nPoolX.toNat * 4) =
      (certHdrAt cert).toWire.layout.litXOff := rfl
  have hdPoolX := decodeAlignedChunks_u32_drop cert hpoolX8 (certHdrAt cert).toWire.nPoolX.toNat
    (by rw [hlitXAl]; omega) hcf.2.2.2.2.2.1
  rw [hlitXAl] at hdPoolX
  have hlitX8 : (certHdrAt cert).toWire.layout.litXOff % 8 = 0 := Wire.align8_mod _
  let getLitX (i : Nat) : UInt64 :=
    UInt64.ofBitVec (u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff i)
  have hdLitsX := decodeAlignedChunks_drop_mod8 (k := 8) (by decide) u64OfBytesLE? getLitX
    cert hlitX8 (certHdrAt cert).toWire.nLitX.toNat (by omega)
    (fun i hi => by rw [Nat.mul_comm i 8]; exact u64OfBytesLE?_drop_qword (by omega))
  have hstepAl :
      Wire.align8 ((certHdrAt cert).toWire.layout.litXOff +
        (certHdrAt cert).toWire.nLitX.toNat * 8) =
      (certHdrAt cert).toWire.layout.stepOff := rfl
  rw [hstepAl] at hdLitsX
  have hstep8 : (certHdrAt cert).toWire.layout.stepOff % 8 = 0 := Wire.align8_mod _
  have hauxAl :
      Wire.align8 ((certHdrAt cert).toWire.layout.stepOff +
        (certHdrAt cert).toWire.stepWords.toNat * 4) =
      (certHdrAt cert).toWire.layout.auxOff := rfl
  have hdStepWs := decodeAlignedChunks_u32_drop cert hstep8
    (certHdrAt cert).toWire.stepWords.toNat (by rw [hauxAl]; omega) hcf.2.2.2.2.2.2.1
  rw [hauxAl] at hdStepWs
  have hstepWalk := decodeStepsLoop_of_rawStepsWalk (bs := cert)
    (stepOff := (certHdrAt cert).toWire.layout.stepOff)
    (stepWords := (certHdrAt cert).toWire.stepWords.toNat)
    (by omega) (by omega)
    (certHdrAt cert).toWire.nSteps.toNat 0 [] hcf.2.2.2.2.2.2.2.2
  rcases hstepWalk with ⟨stepsL, hstepsDec⟩
  simp only [List.drop_zero, List.reverse_nil, List.nil_append] at hstepsDec
  have hdSteps : decodeSteps (certHdrAt cert).toWire.nSteps.toNat
      ((List.range (certHdrAt cert).toWire.stepWords.toNat).map
        (fun i => UInt32.ofNat
          (u32AtBytes cert ((certHdrAt cert).toWire.layout.stepOff / 4 + i)))) =
      some stepsL := hstepsDec
  have hauxSp :
      splitAtExact (certHdrAt cert).toWire.auxBytes.toNat
        (cert.drop (certHdrAt cert).toWire.layout.auxOff) =
      some ((cert.drop (certHdrAt cert).toWire.layout.auxOff).take
              (certHdrAt cert).toWire.auxBytes.toNat,
            cert.drop ((certHdrAt cert).toWire.layout.auxOff +
              (certHdrAt cert).toWire.auxBytes.toNat)) := by
    rw [splitAtExact_eq_take_drop (by simp only [List.length_drop]; omega), List.drop_drop]
  have haux8 : (certHdrAt cert).toWire.layout.auxOff % 8 = 0 := Wire.align8_mod _
  have htotPad :
      (certHdrAt cert).toWire.layout.auxOff + (certHdrAt cert).toWire.auxBytes.toNat +
        pad8Count (certHdrAt cert).toWire.auxBytes.toNat =
      (certHdrAt cert).toWire.layout.totalBytes :=
    add_pad8Count_of_mod8 haux8 (certHdrAt cert).toWire.auxBytes.toNat
  have hauxPad := consumeZeroBytes_drop (bs := cert)
    (off := (certHdrAt cert).toWire.layout.auxOff + (certHdrAt cert).toWire.auxBytes.toNat)
    (p := pad8Count (certHdrAt cert).toWire.auxBytes.toNat)
    (by omega) (fun k hk1 hk2 => hcf.2.2.2.2.2.2.2.1 k hk1 (by omega))
  rw [htotPad, hcf.2.2.2.2.1, List.drop_length] at hauxPad
  have hbadF :
      (!(certHdrAt cert).toWire.headerValid ||
        (certHdrAt cert).toWire.scratchBytes.toNat % 8 != 0) = false := by
    simp [hcf.2.1, hcf.2.2.1]
  let cOut : Cert :=
    { header := (certHdrAt cert).toWire
      sortsX := ((List.range (certHdrAt cert).toWire.nSortsX.toNat).map getSortX).toArray
      symsX  := ((List.range (certHdrAt cert).toWire.nSymsX.toNat).map getSymX).toArray
      nodesX := ((List.range (certHdrAt cert).toWire.nNodesX.toNat).map getNodeX).toArray
      poolX  := ((List.range (certHdrAt cert).toWire.nPoolX.toNat).map
        (fun i => UInt32.ofNat
          (u32AtBytes cert ((certHdrAt cert).toWire.layout.poolXOff / 4 + i)))).toArray
      litsX  := ((List.range (certHdrAt cert).toWire.nLitX.toNat).map getLitX).toArray
      steps  := stepsL.toArray
      aux    := (cert.drop (certHdrAt cert).toWire.layout.auxOff).take
                  (certHdrAt cert).toWire.auxBytes.toNat }
  have hdCert : decodeCert cert = some cOut := by
    dsimp only [decodeCert]
    rw [hdecHdr]
    simp only [bind, Option.bind, Array.toArray_toList, CertHeader.ofWords?_toWords]
    rw [hbadF]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (do
      let (sortsXL, bs2) ←
        decodeAlignedChunks 16 SortRec.ofBytesLE?
          (certHdrAt cert).toWire.nSortsX.toNat (cert.drop 64)
      let (symsXL, bs3) ←
        decodeAlignedChunks 16 SymRec.ofBytesLE? (certHdrAt cert).toWire.nSymsX.toNat bs2
      let (nodesXL, bs4) ←
        decodeAlignedChunks 16 NodeRec.ofBytesLE? (certHdrAt cert).toWire.nNodesX.toNat bs3
      let (poolXL, bs5) ←
        decodeAlignedChunks 4 u32OfBytesLE? (certHdrAt cert).toWire.nPoolX.toNat bs4
      let (litsXL, bs6) ←
        decodeAlignedChunks 8 u64OfBytesLE? (certHdrAt cert).toWire.nLitX.toNat bs5
      let (stepWs, bs7) ←
        decodeAlignedChunks 4 u32OfBytesLE? (certHdrAt cert).toWire.stepWords.toNat bs6
      let stL ← decodeSteps (certHdrAt cert).toWire.nSteps.toNat stepWs
      let (auxB, bs8) ← splitAtExact (certHdrAt cert).toWire.auxBytes.toNat bs7
      let bs9 ← consumeZeroBytes (pad8Count (certHdrAt cert).toWire.auxBytes.toNat) bs8
      match bs9 with
      | [] => some ({ header := (certHdrAt cert).toWire, sortsX := sortsXL.toArray,
                      symsX := symsXL.toArray, nodesX := nodesXL.toArray,
                      poolX := poolXL.toArray, litsX := litsXL.toArray,
                      steps := stL.toArray, aux := auxB } : Cert)
      | _ :: _ => none) = _
    rw [hdSortsX]; dsimp only [bind, Option.bind]
    rw [hdSymsX]; dsimp only [bind, Option.bind]
    rw [hdNodesX]; dsimp only [bind, Option.bind]
    rw [hdPoolX]; dsimp only [bind, Option.bind]
    rw [hdLitsX]; dsimp only [bind, Option.bind]
    rw [hdStepWs]; dsimp only [bind, Option.bind]
    rw [hdSteps]; dsimp only [bind, Option.bind]
    rw [hauxSp]; dsimp only [bind, Option.bind]
    rw [hauxPad]
  rcases toBytes_of_decodeCert hdCert with ⟨_, hwf⟩
  refine ⟨cOut, hdCert, rfl, hwf, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; dsimp only [cOut] at hi ⊢
    simp only [List.size_toArray, List.length_map, List.length_range] at hi
    simpa using (hSortXAt i hi).1
  · intro i hi; dsimp only [cOut] at hi ⊢
    simp only [List.size_toArray, List.length_map, List.length_range] at hi
    simpa using (hSymXAt i hi).1
  · intro i hi; dsimp only [cOut] at hi ⊢
    simp only [List.size_toArray, List.length_map, List.length_range] at hi
    simpa using (hNodeXAt i hi).1
  · intro i hi; dsimp only [cOut] at hi ⊢; simp
  · intro i hi; dsimp only [cOut] at hi ⊢; simp [getLitX]

public theorem decodeCert_of_rawCertTablesValid {in0 cert : List UInt8}
    (hv : RawCertTablesValid in0 cert) :
    ∃ c : Cert,
      decodeCert cert = some c ∧
      c.header = (certHdrAt cert).toWire ∧
      c.WellFramed ∧
      (∀ i (hi : i < c.sortsX.size),
        (sortRecAt cert (64 + 16 * i)).toWire? = some c.sortsX[i]) ∧
      (∀ i (hi : i < c.symsX.size),
        (symRecAt cert (c.header.layout.symXOff + 16 * i)).toWire? = some c.symsX[i]) ∧
      (∀ i (hi : i < c.nodesX.size),
        (nodeRecAt cert (c.header.layout.nodeXOff + 16 * i)).toWire? = some c.nodesX[i]) ∧
      (∀ i (hi : i < c.poolX.size),
        c.poolX[i] = UInt32.ofNat (u32AtBytes cert (c.header.layout.poolXOff / 4 + i))) ∧
      (∀ i (hi : i < c.litsX.size),
        c.litsX[i] = UInt64.ofBitVec (u64AtByteOff cert c.header.layout.litXOff i)) := by
  rcases hv with ⟨_, hcf, _, _, _, hSortsX, hSymsX, hNodesX⟩
  have hcb := certLayout_bounds hcf
  exact decodeCert_of_rawCertFramed_recs hcf
    (fun i hi => by
      have hok := hSortsX i hi; rw [hcb.1] at hok
      rcases CpcSortRec.toWire?_of_rawOneSortOk hok with ⟨r, hr, _⟩; exact ⟨r, hr⟩)
    (fun i hi => ⟨_, CpcSymRec.toWire?_of_rawOneSymOk (hSymsX i hi)⟩)
    (fun i hi => by
      have h1 := hNodesX i hi
      have hnr : rawNodeRec in0 cert ((probHdrAt in0).toWire.nNodes.toNat + i) =
          nodeRecAt cert ((certHdrAt cert).toWire.layout.nodeXOff + 16 * i) := by
        unfold rawNodeRec; dsimp only
        have hnotLt : ¬ (probHdrAt in0).toWire.nNodes.toNat + i <
            (probHdrAt in0).toWire.nNodes.toNat := by omega
        simp only [hnotLt, ↓reduceIte]; congr 1; omega
      have harLe6 : ((nodeRecAt cert
          ((certHdrAt cert).toWire.layout.nodeXOff + 16 * i)).op_ar >>> 16).toNat ≤ 6 := by
        rw [← hnr]; exact h1.2.1
      rcases CpcNodeRec.toWire?_of_ar_le6 harLe6 with ⟨_, _, hr⟩
      exact ⟨_, hr⟩)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
