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
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs

/-! ## 1. 8-Byte Alignment, `pad8Count`, and Primitive Slice Decoders -/

public theorem le_align8_self (m : Nat) : m ≤ Wire.align8 m :=
  Wire.align8_ge m

public theorem align8_add_of_mod8 {off : Nat} (hoff : off % 8 = 0) (m : Nat) :
    Wire.align8 (off + m) = off + Wire.align8 m := by
  have h8 : off = (off / 8) * 8 := by
    have h := Nat.div_add_mod off 8
    rw [hoff, Nat.add_zero, Nat.mul_comm] at h
    exact h.symm
  unfold Wire.align8
  conv =>
    lhs
    rw [h8, Nat.add_assoc, Nat.add_comm ((off / 8) * 8),
      Nat.add_mul_div_right _ _ (by decide : 0 < 8), Nat.add_mul, ← h8, Nat.add_comm]

private theorem align8_of_mod8 {m : Nat} (hm : m % 8 = 0) : Wire.align8 m = m :=
  align8_add_of_mod8 hm 0

private theorem mod4_of_mod8 {n : Nat} (h : n % 8 = 0) : n % 4 = 0 := by
  have hd := Nat.div_add_mod n 8
  rw [h, Nat.add_zero] at hd
  rw [← hd, show (8 : Nat) = 4 * 2 from rfl, Nat.mul_assoc, Nat.mul_mod_right]

private theorem mul4_div4_of_mod4 {n : Nat} (h : n % 4 = 0) : 4 * (n / 4) = n := by
  have hd := Nat.div_add_mod n 4
  rw [h, Nat.add_zero] at hd
  exact hd

private theorem mul4_div4_add_of_mod8 {off : Nat} (h : off % 8 = 0) (i : Nat) :
    off + i * 4 = 4 * (off / 4 + i) := by
  rw [Nat.mul_add, mul4_div4_of_mod4 (mod4_of_mod8 h), Nat.mul_comm 4 i]

private theorem off_mul_add_le {off k i n len : Nat}
    (hi : i < n) (hbnd : off + k * n ≤ len) : off + k * i + k ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left k hi) off) hbnd

private theorem mod2_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  match h : n % 2 with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | k + 2 =>
    exact absurd (Nat.mod_lt n (by decide : 0 < 2))
      (by rw [h]; exact Nat.not_lt.mpr (Nat.le_add_left 2 k))

private theorem add_pad8Count_of_mod8 {off : Nat} (hoff : off % 8 = 0) (m : Nat) :
    off + m + pad8Count m = Wire.align8 (off + m) := by
  unfold pad8Count
  rw [align8_add_of_mod8 hoff m, Nat.add_assoc, Nat.add_sub_of_le (le_align8_self m)]

private theorem pad8Count_eq_zero_of_mod8 {m : Nat} (hm : m % 8 = 0) :
    pad8Count m = 0 := by
  unfold pad8Count
  rw [align8_of_mod8 hm, Nat.sub_self]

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
  · rw [List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hbnd),
      List.length_replicate]
  · intro i _ hi2
    rw [List.length_replicate] at hi2
    rw [List.getElem_replicate, List.getElem_take, List.getElem_drop]
    have hlt : off + i < bs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi2 off) hbnd
    have hgd := hz (off + i) (Nat.le_add_right off i) (Nat.add_lt_add_left hi2 off)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hgd
    exact hgd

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
  have hlen : ((bs.drop (4 * w)).take 4).length = 4 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hbnd)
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

private theorem nat_mod_div_mod256 (n d k : Nat) (hd : 0 < d) :
    n % (k * 256 * d) / d % 256 = n / d % 256 := by
  have h := Nat.div_add_mod n (k * 256 * d)
  conv =>
    rhs
    rw [← h, Nat.add_comm, Nat.mul_assoc (k * 256) d, Nat.mul_comm d,
      ← Nat.mul_assoc (k * 256), Nat.add_mul_div_right _ _ hd,
      Nat.mul_assoc k 256, Nat.mul_comm k 256, Nat.mul_assoc 256,
      Nat.add_mul_mod_self_left]
  rw [Nat.mul_assoc]

public theorem int_toBytes8_eq_u64ToBytesLE (v : BitVec 64) :
    Int.toBytes 8 v.toInt = u64ToBytesLE (UInt64.ofBitVec v) := by
  have htb : Int.toBytes 8 v.toInt = Int.toBytes 8 (v.toNat : Int) :=
    toBytes_bv_eq_toNat 8 v
  have hstep (k : Nat) (n : Nat) :
      Int.toBytes (k + 1) (n : Int) =
        UInt8.ofNat (n % 256) :: Int.toBytes k ((n / 256 : Nat) : Int) := by
    dsimp only [Int.toBytes, Int.take]
    rw [show (2 : Int) ^ 8 = ((256 : Nat) : Int) from rfl, ← Int.natCast_emod, Int.toNat_natCast,
      show (256 : Int) = ((256 : Nat) : Int) from rfl, ← Int.natCast_ediv]
  have hsplit :
      Int.toBytes 8 (v.toNat : Int) =
        Int.toBytes 4 ((v.toNat % 2 ^ 32 : Nat) : Int) ++
          Int.toBytes 4 ((v.toNat / 2 ^ 32 : Nat) : Int) := by
    rw [hstep 7, hstep 6, hstep 5, hstep 4]
    rw [hstep 3 (v.toNat % 2 ^ 32), hstep 2, hstep 1, hstep 0]
    simp only [Int.toBytes, List.cons_append, List.nil_append, Nat.div_div_eq_div_mul]
    have h0 : v.toNat % 4294967296 % 256 = v.toNat % 256 := by
      simpa only [Nat.div_one] using nat_mod_div_mod256 v.toNat 1 16777216 (by decide)
    have h1 : v.toNat % 4294967296 / 256 % 256 = v.toNat / 256 % 256 :=
      nat_mod_div_mod256 v.toNat 256 65536 (by decide)
    have h2 : v.toNat % 4294967296 / 65536 % 256 = v.toNat / 65536 % 256 :=
      nat_mod_div_mod256 v.toNat 65536 256 (by decide)
    have h3 : v.toNat % 4294967296 / 16777216 % 256 = v.toNat / 16777216 % 256 :=
      nat_mod_div_mod256 v.toNat 16777216 1 (by decide)
    rw [show (2 ^ 32 : Nat) = 4294967296 from rfl, h0, h1, h2, h3]
  have hlo : Int.toBytes 4 ((v.toNat % 2 ^ 32 : Nat) : Int) =
      u32ToBytesLE (UInt64.ofBitVec v).toUInt32 := by
    have h1 : ((v.toNat % 2 ^ 32 : Nat) : Int) = ((BitVec.setWidth 32 v).toNat : Int) := by
      rw [BitVec.toNat_setWidth]
    rw [h1, ← toBytes_bv_eq_toNat 4 (BitVec.setWidth 32 v), int_toBytes4_eq_u32ToBytesLE]
    rfl
  have hhi : Int.toBytes 4 ((v.toNat / 2 ^ 32 : Nat) : Int) =
      u32ToBytesLE ((UInt64.ofBitVec v) >>> 32).toUInt32 := by
    have h1 : ((v.toNat / 2 ^ 32 : Nat) : Int) =
        ((BitVec.setWidth 32 (v >>> 32)).toNat : Int) := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show v.toNat < 2 ^ 32 * 2 ^ 32 from v.isLt))]
    rw [h1, ← toBytes_bv_eq_toNat 4 (BitVec.setWidth 32 (v >>> 32)),
      int_toBytes4_eq_u32ToBytesLE]
    rfl
  rw [htb, hsplit, hlo, hhi]
  rfl

public theorem u64OfBytesLE?_drop_qword {bs : List UInt8} {byteOff i : Nat}
    (hbnd : byteOff + 8 * i + 8 ≤ bs.length) :
    u64OfBytesLE? ((bs.drop (byteOff + 8 * i)).take 8) =
      some (UInt64.ofBitVec (u64AtByteOff bs byteOff i)) := by
  have hlen : ((bs.drop (byteOff + 8 * i)).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hbnd)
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
    dsimp only [decodeChunksLoop, List.range_zero]
    rw [List.map_nil, List.append_nil, Nat.zero_mul, Nat.add_zero]
  | m + 1, idx, off, acc, hbnd, hdec => by
    have hmul : (m + 1) * k = k + m * k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have htailBnd : (off + k) + m * k ≤ bs.length := by
      rw [Nat.add_assoc, ← hmul]; exact hbnd
    have hkLe : k ≤ (bs.drop off).length := by
      rw [List.length_drop]
      exact Nat.le_sub_of_add_le' (Nat.le_trans (Nat.le_add_right (off + k) (m * k)) htailBnd)
    have h0 := hdec 0 (Nat.zero_lt_succ m)
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero] at h0
    dsimp only [decodeChunksLoop]
    rw [splitAtExact_eq_take_drop hkLe]; dsimp only
    rw [h0, List.drop_drop]; dsimp only
    have htailDec : ∀ j < m,
        dec ((bs.drop ((off + k) + j * k)).take k) = some (getAt ((idx + 1) + j)) := by
      intro j hj
      have h1 := hdec (j + 1) (Nat.succ_lt_succ hj)
      have hadd1 : off + (j + 1) * k = (off + k) + j * k := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (j * k) k, Nat.add_assoc]
      have hadd2 : idx + (j + 1) = (idx + 1) + j := by
        rw [← Nat.add_assoc, Nat.add_right_comm]
      rwa [hadd1, hadd2] at h1
    rw [decodeChunksLoop_drop k dec getAt bs m (idx + 1) (off + k) (getAt idx :: acc)
      htailBnd htailDec]
    have hrange : (List.range (m + 1)).map (fun j => getAt (idx + j)) =
        getAt idx :: (List.range m).map (fun j => getAt ((idx + 1) + j)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      dsimp only [Function.comp]
      rw [Nat.add_succ, ← Nat.succ_add]
    have hoffEq : (off + k) + m * k = off + (m + 1) * k := by rw [hmul, Nat.add_assoc]
    rw [hrange, List.reverse_cons, List.append_assoc, List.singleton_append, hoffEq]

private theorem decodeChunks_drop {α : Type} (k : Nat) (dec : List UInt8 → Option α)
    (getAt : Nat → α) (bs : List UInt8) (off n : Nat)
    (hbnd : off + n * k ≤ bs.length)
    (hdec : ∀ i < n, dec ((bs.drop (off + i * k)).take k) = some (getAt i)) :
    decodeChunks k dec n (bs.drop off) =
      some ((List.range n).map getAt, bs.drop (off + n * k)) := by
  unfold decodeChunks
  have h := decodeChunksLoop_drop k dec getAt bs n 0 off [] hbnd
    (fun j hj => by rw [Nat.zero_add]; exact hdec j hj)
  rw [List.reverse_nil, List.nil_append] at h
  have hmap : (List.range n).map (fun j => getAt (0 + j)) = (List.range n).map getAt := by
    apply List.map_congr_left; intro j _; rw [Nat.zero_add]
  rwa [hmap] at h

private theorem decodeAlignedChunks_drop_mod8 {α : Type} {k : Nat} (hk8 : k % 8 = 0)
    (dec : List UInt8 → Option α) (getAt : Nat → α) (bs : List UInt8)
    {off : Nat} (hoff8 : off % 8 = 0) (n : Nat)
    (hbnd : off + n * k ≤ bs.length)
    (hdec : ∀ i < n, dec ((bs.drop (off + i * k)).take k) = some (getAt i)) :
    decodeAlignedChunks k dec n (bs.drop off) =
      some ((List.range n).map getAt, bs.drop (Wire.align8 (off + n * k))) := by
  have hnk8 : (n * k) % 8 = 0 := by rw [Nat.mul_mod, hk8, Nat.mul_zero]
  have hal : Wire.align8 (off + n * k) = off + n * k :=
    align8_of_mod8 (by rw [Nat.add_mod, hoff8, hnk8])
  unfold decodeAlignedChunks
  rw [decodeChunks_drop k dec getAt bs off n hbnd hdec,
    pad8Count_eq_zero_of_mod8 hnk8, hal]
  rfl

private theorem decodeAligned16_rec_drop {Raw Rec : Type} [Inhabited Rec]
    (recAt : List UInt8 → Nat → Raw) (toBytes : Raw → List UInt8)
    (toWire? : Raw → Option Rec) (ofBytesLE? : List UInt8 → Option Rec)
    (hToBytes : ∀ {bs o}, o + 16 ≤ bs.length → toBytes (recAt bs o) = (bs.drop o).take 16)
    (hRound : ∀ x, ofBytesLE? (toBytes x) = toWire? x)
    {bs : List UInt8} {off n : Nat} (hoff8 : off % 8 = 0) (hbnd : off + 16 * n ≤ bs.length)
    (hW : ∀ i < n, ∃ r, toWire? (recAt bs (off + 16 * i)) = some r) :
    let f (i : Nat) : Rec := (toWire? (recAt bs (off + 16 * i))).getD default
    decodeAlignedChunks 16 ofBytesLE? n (bs.drop off) =
      some ((List.range n).map f, bs.drop (Wire.align8 (off + n * 16))) ∧
    ∀ i < n, toWire? (recAt bs (off + 16 * i)) = some (f i) := by
  intro f
  have hAt : ∀ i < n, toWire? (recAt bs (off + 16 * i)) = some (f i) := by
    intro i hi
    rcases hW i hi with ⟨r, hr⟩
    have hget : f i = r := by dsimp only [f]; rw [hr]; rfl
    rwa [hget]
  refine ⟨decodeAlignedChunks_drop_mod8 (k := 16) (by decide) ofBytesLE? f bs hoff8 n
    (Nat.mul_comm n 16 ▸ hbnd) (fun i hi => ?_), hAt⟩
  rw [Nat.mul_comm i 16, ← hToBytes (off_mul_add_le hi hbnd), hRound, hAt i hi]

private theorem decodeAlignedChunks_u32_drop (bs : List UInt8) {off : Nat} (hoff8 : off % 8 = 0)
    (n : Nat) (hbnd : Wire.align8 (off + n * 4) ≤ bs.length)
    (hpad : n % 2 = 1 → u32AtBytes bs (off / 4 + n) = 0) :
    decodeAlignedChunks 4 u32OfBytesLE? n (bs.drop off) =
      some ((List.range n).map (fun i => UInt32.ofNat (u32AtBytes bs (off / 4 + i))),
            bs.drop (Wire.align8 (off + n * 4))) := by
  have hleAl : off + n * 4 ≤ bs.length := Nat.le_trans (le_align8_self _) hbnd
  have hdec : ∀ i < n,
      u32OfBytesLE? ((bs.drop (off + i * 4)).take 4) =
        some (UInt32.ofNat (u32AtBytes bs (off / 4 + i))) := by
    intro i hi
    have hidx := mul4_div4_add_of_mod8 hoff8 i
    rw [hidx]
    apply u32OfBytesLE?_drop_word
    rw [← hidx, Nat.mul_comm i 4]
    exact off_mul_add_le hi (Nat.mul_comm n 4 ▸ hleAl)
  unfold decodeAlignedChunks
  rw [decodeChunks_drop 4 u32OfBytesLE? _ bs off n hleAl hdec]
  dsimp only
  rcases mod2_cases n with heven | hodd
  · have hn4 : (n * 4) % 8 = 0 := by
      have hq := Nat.div_add_mod n 2
      rw [heven, Nat.add_zero] at hq
      rw [← hq, Nat.mul_right_comm, show (2 * 4 : Nat) = 8 from rfl, Nat.mul_mod_right]
    have hpad0 : pad8Count (n * 4) = 0 := pad8Count_eq_zero_of_mod8 hn4
    have hal : Wire.align8 (off + n * 4) = off + n * 4 :=
      align8_of_mod8 (by rw [Nat.add_mod, hoff8, hn4])
    rw [hpad0, hal]; rfl
  · have hn4Al : Wire.align8 (n * 4) = n * 4 + 4 := by
      have hq : n = 2 * (n / 2) + 1 := by rw [← hodd]; exact (Nat.div_add_mod n 2).symm
      have h8 : n * 4 = 8 * (n / 2) + 4 := by
        conv => lhs; rw [hq, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm]
      rw [h8, align8_add_of_mod8 (Nat.mul_mod_right 8 (n / 2)) 4, Nat.add_assoc]; rfl
    have hpad4 : pad8Count (n * 4) = 4 := by
      unfold pad8Count; rw [hn4Al, Nat.add_sub_cancel_left]
    have hal : Wire.align8 (off + n * 4) = off + n * 4 + 4 := by
      rw [align8_add_of_mod8 hoff8, hn4Al, Nat.add_assoc]
    have hidx := mul4_div4_add_of_mod8 hoff8 n
    have hu32 := u32OfBytesLE?_drop_word (bs := bs) (w := off / 4 + n) (by
      rw [← hidx, ← hal]; exact hbnd)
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
  rcases hkind with ⟨hk, ha⟩ | ⟨hk, ha⟩ | ⟨hk, hw1, hwM⟩ | hk
  · exact ⟨⟨UInt32.ofBitVec sr.self_id, .bool, 0, 0⟩,
      by unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk, ha, hbU]; rfl,
      hself, rfl, Or.inl ⟨rfl, rfl, hk, ha⟩⟩
  · exact ⟨⟨UInt32.ofBitVec sr.self_id, .int, 0, 0⟩,
      by unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk, ha, hbU]; rfl,
      hself, rfl, Or.inr (Or.inl ⟨rfl, rfl, hk, ha⟩)⟩
  · exact ⟨⟨UInt32.ofBitVec sr.self_id, .bv, UInt32.ofBitVec sr.a, 0⟩,
      by unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk, hbU]; rfl,
      hself, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hw1, hwM, hk⟩))⟩
  · exact ⟨⟨UInt32.ofBitVec sr.self_id, .usort, UInt32.ofBitVec sr.a, 0⟩,
      by unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk, hbU]; rfl,
      hself, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hk⟩))⟩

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

private theorem arityCode_of_le6 {n : Nat} (h : n ≤ 6) :
    ∃ ar : ArityCode, ar.toUInt16.toNat = n ∧ ArityCode.ofUInt16? (UInt16.ofNat n) = some ar := by
  match n with
  | 0 => exact ⟨.inline0, rfl, rfl⟩
  | 1 => exact ⟨.inline1, rfl, rfl⟩
  | 2 => exact ⟨.inline2, rfl, rfl⟩
  | 3 => exact ⟨.pooled, rfl, rfl⟩
  | 4 => exact ⟨.literal, rfl, rfl⟩
  | 5 => exact ⟨.symRef, rfl, rfl⟩
  | 6 => exact ⟨.symApp, rfl, rfl⟩
  | k + 7 => exact absurd (Nat.le_trans (Nat.le_add_left 7 k) h) (by decide)

public theorem CpcNodeRec.toWire?_of_ar_le6 {nr : CpcNodeRec}
    (har : (nr.op_ar >>> 16).toNat ≤ 6) :
    ∃ ar : ArityCode,
      ar.toUInt16.toNat = (nr.op_ar >>> 16).toNat ∧
      nr.toWire? =
        some ⟨UInt32.ofBitVec nr.a0, UInt32.ofBitVec nr.a1,
              (UInt32.ofBitVec nr.op_ar).toUInt16, ar,
              UInt32.ofBitVec nr.sort_id⟩ := by
  have hlt : (nr.op_ar >>> 16).toNat < 65536 := Nat.lt_of_le_of_lt har (by decide)
  have hu16 : ((UInt32.ofBitVec nr.op_ar) >>> 16).toUInt16 =
      UInt16.ofNat (nr.op_ar >>> 16).toNat := by
    apply UInt16.toNat_inj.mp
    rw [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, UInt16.toNat_ofNat']
    change (nr.op_ar.toNat >>> 16) % 65536 = (nr.op_ar >>> 16).toNat % 65536
    rw [BitVec.toNat_ushiftRight]
  rcases arityCode_of_le6 har with ⟨ar, harNat, harOf⟩
  refine ⟨ar, harNat, ?_⟩
  unfold CpcNodeRec.toWire? NodeRec.ofRaw?
  dsimp only
  rw [hu16, harOf]; rfl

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
    have hidx : stepOff + 4 * pos + 4 * k = 4 * (stepOff / 4 + pos + k) := by
      rw [Nat.mul_add, Nat.mul_add, mul4_div4_of_mod4 hoff4]
    have hbndK : 4 * (stepOff / 4 + pos + k) + 4 ≤ bs.length := by
      rw [← hidx, Nat.add_assoc]
      have hk16 : 4 * k + 4 ≤ 16 := Nat.mul_le_mul_left 4 hk
      exact Nat.le_trans (Nat.add_le_add_left hk16 _) hbnd
    rw [hidx]
    exact (toBytesLE_of_u32OfBytesLE? (u32OfBytesLE?_drop_word hbndK)).symm
  have htake16 : (bs.drop (stepOff + 4 * pos)).take 16 = raw.toBytesLE := by
    rw [show (16 : Nat) = 12 + 4 from rfl, List.take_add,
      show (12 : Nat) = 8 + 4 from rfl, List.take_add,
      show (8 : Nat) = 4 + 4 from rfl, List.take_add]
    simp only [List.drop_drop]
    have s0 := hslice 0 (by decide)
    rw [Nat.mul_zero, Nat.add_zero] at s0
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
  have hwsLen : stepWs.length = stepWords := by
    rw [List.length_map, List.length_range]
  have hwsElem (k : Nat) (hk : k < stepWords) :
      stepWs[k]'(hwsLen.symm ▸ hk) =
        UInt32.ofNat (u32AtBytes bs (stepOff / 4 + k)) := by
    rw [List.getElem_map, List.getElem_range]
  induction rem with
  | zero =>
    intro pos acc hwalk
    dsimp only [RawStepsWalk] at hwalk
    subst hwalk
    have hnil : stepWs.drop pos = [] := List.drop_eq_nil_of_le (hwsLen ▸ Nat.le_refl pos)
    exact ⟨[], by rw [hnil]; dsimp only [decodeStepsLoop]; rw [List.append_nil]⟩
  | succ rem ih =>
    intro pos acc hwalk
    rcases hwalk with ⟨hpos4, hopcNe, hnextLe, hrest⟩
    let sh := (stepHdrAt bs (stepOff + 4 * pos)).toWire
    have hlt (k : Nat) (hk : k < 4) : pos + k < stepWords :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk pos) hpos4
    have hlt0 : pos < stepWords := Nat.add_zero pos ▸ hlt 0 (by decide)
    have hlt1 : pos + 1 < stepWords := hlt 1 (by decide)
    have hlt2 : pos + 2 < stepWords := hlt 2 (by decide)
    have hlt3 : pos + 3 < stepWords := hlt 3 (by decide)
    have hd0 : stepWs.drop pos =
        stepWs[pos]'(hwsLen.symm ▸ hlt0) :: stepWs[pos + 1]'(hwsLen.symm ▸ hlt1) ::
          stepWs[pos + 2]'(hwsLen.symm ▸ hlt2) :: stepWs[pos + 3]'(hwsLen.symm ▸ hlt3) ::
          stepWs.drop (pos + 4) := by
      rw [List.drop_eq_getElem_cons (hwsLen.symm ▸ hlt0),
          List.drop_eq_getElem_cons (hwsLen.symm ▸ hlt1),
          List.drop_eq_getElem_cons (hwsLen.symm ▸ hlt2),
          List.drop_eq_getElem_cons (hwsLen.symm ▸ hlt3)]
    rw [hd0, hwsElem pos hlt0, hwsElem (pos + 1) hlt1,
        hwsElem (pos + 2) hlt2, hwsElem (pos + 3) hlt3]
    dsimp only [decodeStepsLoop]
    have hbnd16 : stepOff + 4 * pos + 16 ≤ bs.length := by
      rw [Nat.add_assoc, show (16 : Nat) = 4 * 4 from rfl, ← Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hpos4) stepOff) hbnd
    have hhdrEq :
        StepHeader.ofRaw
          ⟨UInt32.ofNat (u32AtBytes bs (stepOff / 4 + pos)),
           UInt32.ofNat (u32AtBytes bs (stepOff / 4 + (pos + 1))),
           UInt32.ofNat (u32AtBytes bs (stepOff / 4 + (pos + 2))),
           UInt32.ofNat (u32AtBytes bs (stepOff / 4 + (pos + 3)))⟩ = sh := by
      have h1 := stepHeader_ofRaw_eq_stepHdrAt (bs := bs) (stepOff := stepOff) (pos := pos)
        hoff4 hbnd16
      dsimp only at h1
      rw [Nat.add_zero, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc] at h1
      exact h1
    rw [hhdrEq]
    have hopcF : (sh.opc == 0) = false := beq_eq_false_iff_ne.mpr hopcNe
    rw [hopcF, ite_eq_right Bool.false_ne_true]
    have hpremBnd : sh.nPrem.toNat ≤ (stepWs.drop (pos + 4)).length := by
      rw [List.length_drop, hwsLen]
      exact Nat.le_sub_of_add_le' (Nat.le_trans (Nat.le_add_right _ _) hnextLe)
    have hargBnd : sh.nArg.toNat ≤ (stepWs.drop (pos + 4 + sh.nPrem.toNat)).length := by
      rw [List.length_drop, hwsLen]
      exact Nat.le_sub_of_add_le' hnextLe
    rw [splitAtExact_eq_take_drop hpremBnd]; dsimp only
    rw [List.drop_drop, splitAtExact_eq_take_drop hargBnd]; dsimp only
    rw [List.drop_drop]
    let step0 : StepRec :=
      { header := sh
        prems := ((stepWs.drop (pos + 4)).take sh.nPrem.toNat).toArray
        args := ((stepWs.drop (pos + 4 + sh.nPrem.toNat)).take sh.nArg.toNat).toArray }
    rcases ih (pos + 4 + sh.nPrem.toNat + sh.nArg.toNat) (step0 :: acc) hrest with
      ⟨tailSteps, htailDec⟩
    refine ⟨step0 :: tailSteps, ?_⟩
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at htailDec
    exact htailDec

/-! ## 5. Forward Top-Level Decoding (`RawProbValid` → `splitIn0`, `RawCertTablesValid`) -/

private theorem array_getElem_range_map {α : Type} (n : Nat) (f : Nat → α) {i : Nat}
    (hi : i < ((List.range n).map f).toArray.size) :
    ((List.range n).map f).toArray[i]'hi = f i := by
  rw [List.getElem_toArray, List.getElem_map, List.getElem_range]

private theorem lt_of_lt_range_map_size {α : Type} {n : Nat} {f : Nat → α} {i : Nat}
    (hi : i < ((List.range n).map f).toArray.size) : i < n := by
  rw [List.size_toArray, List.length_map, List.length_range] at hi; exact hi

private theorem decodeProbPrefix_of_parts {in0 : List UInt8} {ph : ProbHeader}
    {sortsL : List SortRec} {symsL : List SymRec} {nodesL : List NodeRec}
    {poolL assertsL lemmasL dtL : List UInt32} {litsL : List UInt64}
    {bs2 bs3 bs4 bs5 bs6 bs7 bs8 bs9 : List UInt8}
    (hdecHdr : decodeChunks 4 u32OfBytesLE? probHeaderWords in0 =
      some (ph.toWords.toList, in0.drop 64))
    (hvalid : ph.headerValid = true) (hprobB : ph.probBytes.toNat = ph.layout.totalBytes)
    (h1 : decodeAlignedChunks 16 SortRec.ofBytesLE? ph.nSorts.toNat (in0.drop 64) =
      some (sortsL, bs2))
    (h2 : decodeAlignedChunks 16 SymRec.ofBytesLE? ph.nSyms.toNat bs2 = some (symsL, bs3))
    (h3 : decodeAlignedChunks 16 NodeRec.ofBytesLE? ph.nNodes.toNat bs3 = some (nodesL, bs4))
    (h4 : decodeAlignedChunks 4 u32OfBytesLE? ph.nPool.toNat bs4 = some (poolL, bs5))
    (h5 : decodeAlignedChunks 8 u64OfBytesLE? ph.nLit.toNat bs5 = some (litsL, bs6))
    (h6 : decodeAlignedChunks 4 u32OfBytesLE? ph.nAsserts.toNat bs6 = some (assertsL, bs7))
    (h7 : decodeAlignedChunks 4 u32OfBytesLE? ph.nLemmas.toNat bs7 = some (lemmasL, bs8))
    (h8 : decodeAlignedChunks 4 u32OfBytesLE? ph.nDt.toNat bs8 = some (dtL, bs9)) :
    decodeProbPrefix in0 =
      some ({ header := ph, sorts := sortsL.toArray, syms := symsL.toArray, nodes := nodesL.toArray,
              pool := poolL.toArray, lits := litsL.toArray, asserts := assertsL.toArray,
              lemmas := lemmasL.toArray, dt := dtL.toArray }, bs9) := by
  have hbad : (!ph.headerValid || ph.probBytes.toNat != ph.layout.totalBytes) = false := by
    rw [hvalid, hprobB, bne_self_eq_false]; rfl
  unfold decodeProbPrefix
  rw [hdecHdr]; dsimp only [Bind.bind, Option.bind]
  rw [Array.toArray_toList, ProbHeader.ofWords?_toWords]; dsimp only [Bind.bind, Option.bind]
  rw [hbad, ite_eq_right Bool.false_ne_true]; dsimp only [recordBytes]
  rw [h1]; dsimp only [Bind.bind, Option.bind]
  rw [h2]; dsimp only [Bind.bind, Option.bind]
  rw [h3]; dsimp only [Bind.bind, Option.bind]
  rw [h4]; dsimp only [Bind.bind, Option.bind]
  rw [h5]; dsimp only [Bind.bind, Option.bind]
  rw [h6]; dsimp only [Bind.bind, Option.bind]
  rw [h7]; dsimp only [Bind.bind, Option.bind]
  rw [h8]

private theorem splitIn0_of_decodeProbPrefix {in0 rom : List UInt8} {p : Prob}
    (h : decodeProbPrefix in0 = some (p, rom)) (hlen : rom.length = p.header.romBytes.toNat) :
    splitIn0 in0 = some (p, rom) := by
  unfold splitIn0; rw [h]; dsimp only [Bind.bind, Option.bind]
  rw [hlen, beq_self_eq_true, ite_eq_left rfl]

private theorem decodeCert_of_parts {cert : List UInt8} {ch : CertHeader}
    {sortsXL : List SortRec} {symsXL : List SymRec} {nodesXL : List NodeRec}
    {poolXL stepWs : List UInt32} {litsXL : List UInt64} {stepsL : List StepRec}
    {auxB bs2 bs3 bs4 bs5 bs6 bs7 bs8 : List UInt8}
    (hdecHdr : decodeChunks 4 u32OfBytesLE? certHeaderWords cert =
      some (ch.toWords.toList, cert.drop 64))
    (hvalid : ch.headerValid = true) (hscr8 : ch.scratchBytes.toNat % 8 = 0)
    (h1 : decodeAlignedChunks 16 SortRec.ofBytesLE? ch.nSortsX.toNat (cert.drop 64) =
      some (sortsXL, bs2))
    (h2 : decodeAlignedChunks 16 SymRec.ofBytesLE? ch.nSymsX.toNat bs2 = some (symsXL, bs3))
    (h3 : decodeAlignedChunks 16 NodeRec.ofBytesLE? ch.nNodesX.toNat bs3 = some (nodesXL, bs4))
    (h4 : decodeAlignedChunks 4 u32OfBytesLE? ch.nPoolX.toNat bs4 = some (poolXL, bs5))
    (h5 : decodeAlignedChunks 8 u64OfBytesLE? ch.nLitX.toNat bs5 = some (litsXL, bs6))
    (h6 : decodeAlignedChunks 4 u32OfBytesLE? ch.stepWords.toNat bs6 = some (stepWs, bs7))
    (h7 : decodeSteps ch.nSteps.toNat stepWs = some stepsL)
    (h8 : splitAtExact ch.auxBytes.toNat bs7 = some (auxB, bs8))
    (h9 : consumeZeroBytes (pad8Count ch.auxBytes.toNat) bs8 = some []) :
    decodeCert cert =
      some { header := ch, sortsX := sortsXL.toArray, symsX := symsXL.toArray,
             nodesX := nodesXL.toArray, poolX := poolXL.toArray, litsX := litsXL.toArray,
             steps := stepsL.toArray, aux := auxB } := by
  have hbad : (!ch.headerValid || ch.scratchBytes.toNat % 8 != 0) = false := by
    rw [hvalid, hscr8]; rfl
  unfold decodeCert
  rw [hdecHdr]; dsimp only [Bind.bind, Option.bind]
  rw [Array.toArray_toList, CertHeader.ofWords?_toWords]; dsimp only [Bind.bind, Option.bind]
  rw [hbad, ite_eq_right Bool.false_ne_true]; dsimp only [recordBytes]
  rw [h1]; dsimp only [Bind.bind, Option.bind]
  rw [h2]; dsimp only [Bind.bind, Option.bind]
  rw [h3]; dsimp only [Bind.bind, Option.bind]
  rw [h4]; dsimp only [Bind.bind, Option.bind]
  rw [h5]; dsimp only [Bind.bind, Option.bind]
  rw [h6]; dsimp only [Bind.bind, Option.bind]
  rw [h7]; dsimp only [Bind.bind, Option.bind]
  rw [h8]; dsimp only [Bind.bind, Option.bind]
  rw [h9]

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
  let ph := (probHdrAt in0).toWire
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  rcases hpb with ⟨_, hsymEq, hnodeEq, hpoolEq, _, hpoolLeLit, _, hassEq, _, hassLeLem, _, _,
    _, _, htotLe⟩
  have hdtB := probLayout_dt_bounds hpf; dsimp only at hdtB
  rcases hdtB with ⟨hdt8, _, hlemLeDt, hdtLeTot, _, _⟩
  have hdtLe : ph.layout.dtOff ≤ in0.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hdtLeTot htotLe)
  have hlemLe : ph.layout.lemmaOff ≤ in0.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hlemLeDt hdtLe)
  have hassLe : ph.layout.assertOff ≤ in0.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hassLeLem hlemLe)
  have hlitBnd : ph.layout.litOff + 8 * ph.nLit.toNat ≤ in0.length := hassEq ▸ hassLe
  have hlitLe : ph.layout.litOff ≤ in0.length := Nat.le_trans (Nat.le_add_right _ _) hlitBnd
  have hpoolLe : ph.layout.poolOff ≤ in0.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hpoolLeLit hlitLe)
  have hnodeBnd : ph.layout.nodeOff + 16 * ph.nNodes.toNat ≤ in0.length := by
    rw [hnodeEq, Nat.add_assoc, ← Nat.mul_add, ← hpoolEq]; exact hpoolLe
  have hnodeLe : ph.layout.nodeOff ≤ in0.length := Nat.le_trans (Nat.le_add_right _ _) hnodeBnd
  have hsymBnd : ph.layout.symOff + 16 * ph.nSyms.toNat ≤ in0.length := by
    rw [hsymEq, Nat.add_assoc, ← Nat.mul_add, ← hnodeEq]; exact hnodeLe
  have hsymLe : ph.layout.symOff ≤ in0.length := Nat.le_trans (Nat.le_add_right _ _) hsymBnd
  have hsortBnd : 64 + 16 * ph.nSorts.toNat ≤ in0.length := hsymEq ▸ hsymLe
  have hhdrSplit : in0 = encodeChunks u32ToBytesLE ph.toWords.toList ++ in0.drop 64 := by
    rw [CpcProbHdr.toWire_toBytes (probHdrAt in0), probHdrAt_toBytes hpf.1, List.take_append_drop]
  have hhdrLen : ph.toWords.toList.length = probHeaderWords := by
    rw [Array.length_toList]; exact ProbHeader.toWords_size ph
  have hdecHdr : decodeChunks 4 u32OfBytesLE? probHeaderWords in0 =
      some (ph.toWords.toList, in0.drop 64) := by
    conv => lhs; rw [hhdrSplit, ← hhdrLen]
    exact decodeChunks_encodeChunks 4 u32ToBytesLE u32OfBytesLE? _ _
      (fun x _ => ⟨rfl, u32OfBytesLE?_toBytesLE x⟩)
  rcases decodeAligned16_rec_drop sortRecAt CpcSortRec.toBytes CpcSortRec.toWire?
      SortRec.ofBytesLE? (fun h => sortRecAt_toBytes h) CpcSortRec.ofBytesLE?_toBytes
      (by decide) hsortBnd hSortW with ⟨hdSorts, hSortAt⟩
  rcases decodeAligned16_rec_drop symRecAt CpcSymRec.toBytes CpcSymRec.toWire?
      SymRec.ofBytesLE? (fun h => symRecAt_toBytes h) CpcSymRec.ofBytesLE?_toBytes
      (Wire.align8_mod _) hsymBnd hSymW with ⟨hdSyms, hSymAt⟩
  rcases decodeAligned16_rec_drop nodeRecAt CpcNodeRec.toBytes CpcNodeRec.toWire?
      NodeRec.ofBytesLE? (fun h => nodeRecAt_toBytes h) CpcNodeRec.ofBytesLE?_toBytes
      (Wire.align8_mod _) hnodeBnd hNodeW with ⟨hdNodes, hNodeAt⟩
  have hdPool := decodeAlignedChunks_u32_drop in0 (Wire.align8_mod _) ph.nPool.toNat
    hlitLe hpf.2.2.2.2.2.2.2.2.1
  let getLit (i : Nat) : UInt64 := UInt64.ofBitVec (u64AtByteOff in0 ph.layout.litOff i)
  have hdLits := decodeAlignedChunks_drop_mod8 (k := 8) (by decide) u64OfBytesLE? getLit
    in0 (Wire.align8_mod _) ph.nLit.toNat (Nat.mul_comm _ 8 ▸ hlitBnd)
    (fun i hi => by
      rw [Nat.mul_comm i 8]
      exact u64OfBytesLE?_drop_qword (off_mul_add_le hi hlitBnd))
  have hdAsserts := decodeAlignedChunks_u32_drop in0 (Wire.align8_mod _) ph.nAsserts.toNat
    hlemLe hpf.2.2.2.2.2.2.2.2.2.1
  have hdLemmas := decodeAlignedChunks_u32_drop in0 (Wire.align8_mod _) ph.nLemmas.toNat
    hdtLe hpf.2.2.2.2.2.2.2.2.2.2
  have hdDt := decodeAlignedChunks_u32_drop in0 hdt8 ph.nDt.toNat htotLe hpf.2.2.1
  have hdPfx := decodeProbPrefix_of_parts hdecHdr hpf.2.1 hpf.2.2.2.2.2.2.1
    hdSorts hdSyms hdNodes hdPool hdLits hdAsserts hdLemmas hdDt
  have hromLen : (in0.drop ph.layout.totalBytes).length = ph.romBytes.toNat := by
    rw [List.length_drop, ← hpf.2.2.2.2.2.2.2.1, Nat.add_sub_cancel_left]
  have hsp := splitIn0_of_decodeProbPrefix hdPfx hromLen
  rcases eq_append_of_splitIn0 hsp with ⟨hwf, _, _⟩
  refine ⟨_, in0.drop ph.layout.totalBytes, hsp, rfl, hwf, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [array_getElem_range_map]; exact hSortAt i (lt_of_lt_range_map_size hi)
  · intro i hi; rw [array_getElem_range_map]; exact hSymAt i (lt_of_lt_range_map_size hi)
  · intro i hi; rw [array_getElem_range_map]; exact hNodeAt i (lt_of_lt_range_map_size hi)
  · intro i hi; exact array_getElem_range_map _ _ hi
  · intro i hi; exact array_getElem_range_map _ _ hi
  · intro i hi; exact array_getElem_range_map _ _ hi
  · intro i hi; exact array_getElem_range_map _ _ hi
  · intro i hi; exact array_getElem_range_map _ _ hi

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
      have h1 : RawOneNodeOk false in0 [] i := by
        have h0 := hNodes i hi
        rw [ite_eq_right Bool.false_ne_true, Nat.zero_add] at h0; exact h0
      have hnr : rawNodeRec in0 [] i =
          nodeRecAt in0 ((probHdrAt in0).toWire.layout.nodeOff + 16 * i) := by
        unfold rawNodeRec; dsimp only; rw [ite_eq_left hi, hpb.2.2.1, Nat.mul_add, ← Nat.add_assoc]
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
  let ch := (certHdrAt cert).toWire
  have hcb := certLayout_bounds hcf; dsimp only at hcb
  rcases hcb with ⟨_, hsymEq, hnodeEq, hpoolEq, _, hpoolLeLit, _, hstepEq, hstep4, hstepLeAux,
    _, hauxLeTot, _, htotEq⟩
  have hauxBnd : ch.layout.auxOff + ch.auxBytes.toNat ≤ cert.length := htotEq ▸ hauxLeTot
  have hauxLe : ch.layout.auxOff ≤ cert.length := Nat.le_trans (Nat.le_add_right _ _) hauxBnd
  have hstepBnd : ch.layout.stepOff + 4 * ch.stepWords.toNat ≤ cert.length :=
    Nat.le_trans hstepLeAux hauxLe
  have hstepLe : ch.layout.stepOff ≤ cert.length := Nat.le_trans (Nat.le_add_right _ _) hstepBnd
  have hlitBnd : ch.layout.litXOff + 8 * ch.nLitX.toNat ≤ cert.length := hstepEq ▸ hstepLe
  have hlitLe : ch.layout.litXOff ≤ cert.length := Nat.le_trans (Nat.le_add_right _ _) hlitBnd
  have hpoolLe : ch.layout.poolXOff ≤ cert.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hpoolLeLit hlitLe)
  have hnodeBnd : ch.layout.nodeXOff + 16 * ch.nNodesX.toNat ≤ cert.length := by
    rw [hnodeEq, Nat.add_assoc, ← Nat.mul_add, ← hpoolEq]; exact hpoolLe
  have hnodeLe : ch.layout.nodeXOff ≤ cert.length := Nat.le_trans (Nat.le_add_right _ _) hnodeBnd
  have hsymBnd : ch.layout.symXOff + 16 * ch.nSymsX.toNat ≤ cert.length := by
    rw [hsymEq, Nat.add_assoc, ← Nat.mul_add, ← hnodeEq]; exact hnodeLe
  have hsymLe : ch.layout.symXOff ≤ cert.length := Nat.le_trans (Nat.le_add_right _ _) hsymBnd
  have hsortBnd : 64 + 16 * ch.nSortsX.toNat ≤ cert.length := hsymEq ▸ hsymLe
  have hhdrSplit : cert = encodeChunks u32ToBytesLE ch.toWords.toList ++ cert.drop 64 := by
    rw [CpcCertHdr.toWire_toBytes (certHdrAt cert), certHdrAt_toBytes hcf.1, List.take_append_drop]
  have hhdrLen : ch.toWords.toList.length = certHeaderWords := by
    rw [Array.length_toList]; exact CertHeader.toWords_size ch
  have hdecHdr : decodeChunks 4 u32OfBytesLE? certHeaderWords cert =
      some (ch.toWords.toList, cert.drop 64) := by
    conv => lhs; rw [hhdrSplit, ← hhdrLen]
    exact decodeChunks_encodeChunks 4 u32ToBytesLE u32OfBytesLE? _ _
      (fun x _ => ⟨rfl, u32OfBytesLE?_toBytesLE x⟩)
  rcases decodeAligned16_rec_drop sortRecAt CpcSortRec.toBytes CpcSortRec.toWire?
      SortRec.ofBytesLE? (fun h => sortRecAt_toBytes h) CpcSortRec.ofBytesLE?_toBytes
      (by decide) hsortBnd hSortXW with ⟨hdSortsX, hSortXAt⟩
  rcases decodeAligned16_rec_drop symRecAt CpcSymRec.toBytes CpcSymRec.toWire?
      SymRec.ofBytesLE? (fun h => symRecAt_toBytes h) CpcSymRec.ofBytesLE?_toBytes
      (Wire.align8_mod _) hsymBnd hSymXW with ⟨hdSymsX, hSymXAt⟩
  rcases decodeAligned16_rec_drop nodeRecAt CpcNodeRec.toBytes CpcNodeRec.toWire?
      NodeRec.ofBytesLE? (fun h => nodeRecAt_toBytes h) CpcNodeRec.ofBytesLE?_toBytes
      (Wire.align8_mod _) hnodeBnd hNodeXW with ⟨hdNodesX, hNodeXAt⟩
  have hdPoolX := decodeAlignedChunks_u32_drop cert (Wire.align8_mod _) ch.nPoolX.toNat
    hlitLe hcf.2.2.2.2.2.1
  let getLitX (i : Nat) : UInt64 := UInt64.ofBitVec (u64AtByteOff cert ch.layout.litXOff i)
  have hdLitsX := decodeAlignedChunks_drop_mod8 (k := 8) (by decide) u64OfBytesLE? getLitX
    cert (Wire.align8_mod _) ch.nLitX.toNat (Nat.mul_comm _ 8 ▸ hlitBnd)
    (fun i hi => by
      rw [Nat.mul_comm i 8]
      exact u64OfBytesLE?_drop_qword (off_mul_add_le hi hlitBnd))
  have hdStepWs := decodeAlignedChunks_u32_drop cert (Wire.align8_mod _) ch.stepWords.toNat
    hauxLe hcf.2.2.2.2.2.2.1
  rcases decodeStepsLoop_of_rawStepsWalk (bs := cert) (stepOff := ch.layout.stepOff)
      (stepWords := ch.stepWords.toNat) hstep4 hstepBnd ch.nSteps.toNat 0 []
      hcf.2.2.2.2.2.2.2.2 with ⟨stepsL, hstepsDec⟩
  rw [List.drop_zero, List.reverse_nil, List.nil_append] at hstepsDec
  have hauxSp :
      splitAtExact ch.auxBytes.toNat (cert.drop ch.layout.auxOff) =
      some ((cert.drop ch.layout.auxOff).take ch.auxBytes.toNat,
            cert.drop (ch.layout.auxOff + ch.auxBytes.toNat)) := by
    rw [splitAtExact_eq_take_drop (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hauxBnd),
      List.drop_drop]
  have htotPad :
      ch.layout.auxOff + ch.auxBytes.toNat + pad8Count ch.auxBytes.toNat =
      ch.layout.totalBytes :=
    add_pad8Count_of_mod8 (Wire.align8_mod _) ch.auxBytes.toNat
  have hauxPad := consumeZeroBytes_drop (bs := cert)
    (off := ch.layout.auxOff + ch.auxBytes.toNat) (p := pad8Count ch.auxBytes.toNat)
    (htotPad ▸ htotEq ▸ Nat.le_refl _)
    (fun k hk1 hk2 => hcf.2.2.2.2.2.2.2.1 k hk1 (htotPad ▸ hk2))
  rw [htotPad, htotEq, List.drop_length] at hauxPad
  have hdCert := decodeCert_of_parts hdecHdr hcf.2.1 hcf.2.2.1
    hdSortsX hdSymsX hdNodesX hdPoolX hdLitsX hdStepWs hstepsDec hauxSp hauxPad
  rcases toBytes_of_decodeCert hdCert with ⟨_, hwf⟩
  refine ⟨_, hdCert, rfl, hwf, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [array_getElem_range_map]; exact hSortXAt i (lt_of_lt_range_map_size hi)
  · intro i hi; rw [array_getElem_range_map]; exact hSymXAt i (lt_of_lt_range_map_size hi)
  · intro i hi; rw [array_getElem_range_map]; exact hNodeXAt i (lt_of_lt_range_map_size hi)
  · intro i hi; exact array_getElem_range_map _ _ hi
  · intro i hi; exact array_getElem_range_map _ _ hi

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
        rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
          hcb.2.2.1, Nat.mul_add, ← Nat.add_assoc]
      have harLe6 : ((nodeRecAt cert
          ((certHdrAt cert).toWire.layout.nodeXOff + 16 * i)).op_ar >>> 16).toNat ≤ 6 := by
        rw [← hnr]; exact h1.2.1
      rcases CpcNodeRec.toWire?_of_ar_le6 harLe6 with ⟨_, _, hr⟩
      exact ⟨_, hr⟩)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
