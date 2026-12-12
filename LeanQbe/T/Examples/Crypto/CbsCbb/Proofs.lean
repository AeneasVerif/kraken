/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.CbsCbb.Spec
public import LeanQbe.T.Examples.Crypto.CbsCbb.Program
public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc `wp` & `ModuleOk` Proofs for BoringSSL `CBS` / `CBB` (`CbsCbb.Proofs`)

Architecture-free (`0` ISA imports, `<= std3`, `framecalc.check true`) separation-logic
specifications and `Func.wp` proofs for all 22 functions of `cbsCbb_module`, plus closed
`cbsCbbEnv : Env`, `cbsCbbMod_acyclic`, and `cbsCbbMod_ok : ModuleOk cbsCbbEnv cbsCbb_module`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Crypto.CbsCbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open scoped LeanQbe.T.FC

/-! ## 1. Pure BitVec & Byte-Slice Helpers (`<= std3`) -/

private theorem toBytes_1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofNat v.toNat] := by
  have hv : (UInt8.ofNat v.toNat).toBitVec = v := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.isLt]
  have h := FC.toBytes_ofInt_ofBytes_eq 1 [UInt8.ofNat v.toNat] rfl
  rwa [show (8 * 1 : Nat) = 8 from rfl, FC.ofInt_ofBytes_singleton, hv] at h

private theorem sep_eq_target {A : Mem 64 → Prop} {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (A ⋆ Eq (bs₂.At p) ⋆ R) m := heq ▸ hm

private theorem sep_eq_target2 {A B : Mem 64 → Prop} {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ B ⋆ Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (A ⋆ B ⋆ Eq (bs₂.At p) ⋆ R) m := heq ▸ hm

private theorem sep_eq_target_2of4 {A B : Mem 64 → Prop} {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ Eq (bs₁.At p) ⋆ B ⋆ R) m) (heq : bs₁ = bs₂) :
    (A ⋆ Eq (bs₂.At p) ⋆ B ⋆ R) m := heq ▸ hm

private theorem nat_shl_or_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

private theorem decodeU16BE_bv16 (b0 b1 : UInt8) :
    ((b0.toBitVec.setWidth 32 <<< 8) ||| b1.toBitVec.setWidth 32).setWidth 16 =
      BitVec.ofNat 16 (decodeU16BE b0 b1) := by
  apply BitVec.eq_of_toNat_eq; have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32)]
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 8 < 2 ^ 32),
    nat_shl_or_lt (by omega : b1.toNat < 2 ^ 8)]
  simp only [decodeU16BE, Nat.mod_eq_of_lt (by omega : b0.toNat * 256 + b1.toNat < 2 ^ 16)]

private theorem decodeU16BE_bv64 (b0 b1 : UInt8) :
    (b0.toBitVec.setWidth 64 <<< 8) ||| b1.toBitVec.setWidth 64 =
      BitVec.ofNat 64 (decodeU16BE b0 b1) := by
  apply BitVec.eq_of_toNat_eq; have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 64)]
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 8 < 2 ^ 64),
    nat_shl_or_lt (by omega : b1.toNat < 2 ^ 8)]
  simp only [decodeU16BE, Nat.mod_eq_of_lt (by omega : b0.toNat * 256 + b1.toNat < 2 ^ 64)]

private theorem decodeU24BE_bv32 (b0 b1 b2 : UInt8) :
    ((b0.toBitVec.setWidth 32 <<< 16) ||| (b1.toBitVec.setWidth 32 <<< 8)) |||
        b2.toBitVec.setWidth 32 = BitVec.ofNat 32 (decodeU24BE b0 b1 b2) := by
  apply BitVec.eq_of_toNat_eq
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32)]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 16 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat * 2 ^ 8 < 2 ^ 32),
    nat_shl_or_lt (by omega : b1.toNat * 2 ^ 8 < 2 ^ 16),
    show b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 = (b0.toNat * 256 + b1.toNat) * 2 ^ 8 by omega,
    nat_shl_or_lt (by omega : b2.toNat < 2 ^ 8)]
  simp only [decodeU24BE]; rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem decodeU32BE_bv32 (b0 b1 b2 b3 : UInt8) :
    (((b0.toBitVec.setWidth 32 <<< 24) ||| (b1.toBitVec.setWidth 32 <<< 16)) |||
        (b2.toBitVec.setWidth 32 <<< 8)) ||| b3.toBitVec.setWidth 32 =
      BitVec.ofNat 32 (decodeU32BE b0 b1 b2 b3) := by
  apply BitVec.eq_of_toNat_eq; have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b3.toNat < 2 ^ 32)]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 24 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat * 2 ^ 16 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b2.toNat * 2 ^ 8 < 2 ^ 32),
    nat_shl_or_lt (by omega : b1.toNat * 2 ^ 16 < 2 ^ 24),
    show b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 = (b0.toNat * 256 + b1.toNat) * 2 ^ 16 by omega,
    nat_shl_or_lt (by omega : b2.toNat * 2 ^ 8 < 2 ^ 16),
    show (b0.toNat * 256 + b1.toNat) * 2 ^ 16 + b2.toNat * 2 ^ 8 =
      (b0.toNat * 65536 + b1.toNat * 256 + b2.toNat) * 2 ^ 8 by omega,
    nat_shl_or_lt (by omega : b3.toNat < 2 ^ 8)]
  simp only [decodeU32BE]; rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv_byte_shr_and {w : Nat} (v : BitVec w) (s : Nat) (hw : 8 ≤ w) :
    (((v >>> s) &&& BitVec.ofNat w 0xff).setWidth 8).toNat = (v.toNat / 2 ^ s) % 256 := by
  have hlt : 255 < 2 ^ w :=
    Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hw)
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem encodeU16BE_bv16_bytes (v : BitVec 16) :
    let b0 := ((v.setWidth 32 >>> 8) &&& 0xff#32).setWidth 8
    let b1 := (v.setWidth 32 &&& 0xff#32).setWidth 8
    [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] = encodeU16BE v.toNat := by
  have hv : (v.setWidth 32).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 16 < 2 ^ 32))]
  have hb0 := bv_byte_shr_and (v.setWidth 32) 8 (by decide)
  have hb1 := bv_byte_shr_and (v.setWidth 32) 0 (by decide)
  simp only [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one, hv] at hb0 hb1
  simp only [hb0, hb1, encodeU16BE]

private theorem encodeU16BE_bv64_bytes (v : BitVec 64) :
    let b0 := ((v >>> 8) &&& 0xff#64).setWidth 8
    let b1 := (v &&& 0xff#64).setWidth 8
    [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] = encodeU16BE v.toNat := by
  have hb0 := bv_byte_shr_and v 8 (by decide)
  have hb1 := bv_byte_shr_and v 0 (by decide)
  simp only [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one] at hb0 hb1
  simp only [hb0, hb1, encodeU16BE]

private theorem encodeU24BE_bv32_bytes (v : BitVec 32) :
    let b0 := ((v >>> 16) &&& 0xff#32).setWidth 8
    let b1 := ((v >>> 8) &&& 0xff#32).setWidth 8
    let b2 := (v &&& 0xff#32).setWidth 8
    [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat] = encodeU24BE v.toNat := by
  have hb0 := bv_byte_shr_and v 16 (by decide)
  have hb1 := bv_byte_shr_and v 8 (by decide)
  have hb2 := bv_byte_shr_and v 0 (by decide)
  simp only [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one] at hb0 hb1 hb2
  simp only [hb0, hb1, hb2, encodeU24BE]

private theorem write_2_eq (buf : List UInt8) (pos : Nat) (b0 b1 : BitVec 8)
    (h : pos + 2 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] ++ buf.drop (pos + 2) := by
  intro pk1
  have hpk1 : pk1 = (buf.take pos ++ [UInt8.ofNat b0.toNat]) ++ buf.drop (pos + 1) := by
    dsimp only [pk1]; rw [toBytes_1_bv8, List.append_assoc]
  have hlen1 : (buf.take pos ++ [UInt8.ofNat b0.toNat]).length = pos + 1 := by
    rw [List.length_append, List.length_take_of_le (by omega), List.length_singleton]
  have htk : pk1.take (pos + 1) = buf.take pos ++ [UInt8.ofNat b0.toNat] := by
    rw [hpk1, List.take_left' hlen1]
  have hdp : pk1.drop (pos + 2) = buf.drop (pos + 2) := by
    rw [show pos + 2 = (pos + 1) + 1 by omega, ← List.drop_drop, hpk1,
      List.drop_left' hlen1, List.drop_drop]
  rw [htk, toBytes_1_bv8, hdp]; simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem write_3_eq (buf : List UInt8) (pos : Nat) (b0 b1 b2 : BitVec 8)
    (h : pos + 3 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    let pk2 := pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2)
    pk2.take (pos + 2) ++ Int.toBytes 1 b2.toInt ++ pk2.drop (pos + 3) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat] ++
        buf.drop (pos + 3) := by
  intro pk1 pk2
  have hpk2 : pk2 = (buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat]) ++
      buf.drop (pos + 2) := by
    have h2 := write_2_eq buf pos b0 b1 (by omega); dsimp only [pk2, pk1]
    rw [h2, List.append_assoc]
  have hlen2 : (buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat]).length = pos + 2 := by
    rw [List.length_append, List.length_take_of_le (by omega), List.length_cons,
      List.length_singleton]
  have htk : pk2.take (pos + 2) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] := by
    rw [hpk2, List.take_left' hlen2]
  have hdp : pk2.drop (pos + 3) = buf.drop (pos + 3) := by
    rw [show pos + 3 = (pos + 2) + 1 by omega, ← List.drop_drop, hpk2,
      List.drop_left' hlen2, List.drop_drop]
  rw [htk, toBytes_1_bv8, hdp]; simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem list_write_step (buf pfx data : List UInt8) (pos i : Nat)
    (hi : i < data.length) (hfit : pos + pfx.length + data.length ≤ buf.length) :
    let cur := buf.take pos ++ (pfx ++ data.take i) ++ buf.drop (pos + pfx.length + i)
    cur.take (pos + pfx.length + i) ++ [data[i]] ++ cur.drop (pos + pfx.length + i + 1) =
      buf.take pos ++ (pfx ++ data.take (i + 1)) ++ buf.drop (pos + pfx.length + (i + 1)) := by
  intro cur
  have hlen : (buf.take pos ++ (pfx ++ data.take i)).length = pos + pfx.length + i := by
    rw [List.length_append, List.length_append,
      List.length_take_of_le (by omega : pos ≤ buf.length),
      List.length_take_of_le (by omega : i ≤ data.length), Nat.add_assoc]
  have htk : cur.take (pos + pfx.length + i) = buf.take pos ++ (pfx ++ data.take i) :=
    List.take_left' hlen
  have hdp : cur.drop (pos + pfx.length + i + 1) = buf.drop (pos + pfx.length + (i + 1)) := by
    dsimp only [cur]; rw [← List.drop_drop, List.drop_left' hlen, List.drop_drop]; congr 1
  rw [htk, hdp, List.take_succ_eq_append_getElem hi]; simp only [List.append_assoc]

private theorem bv8_setWidth_toNat_lt256 (len : BitVec 64) (hlen : len.toNat < 256) :
    (len.setWidth 8).toNat = len.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlen]

private theorem getD_eq_getElem {α : Type} (xs : List α) (d : α) (i : Nat) (h : i < xs.length) :
    xs.getD i d = xs[i] := by simp [List.getD, List.getElem?_eq_getElem h]

private theorem drop_take_1_getElem {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    (xs.drop i).take 1 = [xs[i]] := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]

private theorem split_1_byte_At (p : BitVec 64) (b0 : UInt8) (rest : List UInt8)
    (h : 1 + rest.length ≤ 2 ^ 64) :
    Eq ((b0 :: rest).At p) =
      (Eq ((Int.toBytes 1 b0.toBitVec.toInt).At p) ⋆ Eq (rest.At (p + 1#64))) := by
  have h1 := eq_append_At p [b0] rest (by simpa [List.length_singleton] using h)
  have htb : [b0] = Int.toBytes 1 b0.toBitVec.toInt := by
    simpa using (toBytes_1_bv8 b0.toBitVec).symm
  rwa [List.length_singleton, List.singleton_append, htb] at h1

private theorem split_2_bytes_At (p : BitVec 64) (b0 b1 : UInt8) (rest : List UInt8)
    (h : 2 + rest.length ≤ 2 ^ 64) :
    Eq ((b0 :: b1 :: rest).At p) =
      (Eq ((Int.toBytes 1 b0.toBitVec.toInt).At p) ⋆
        Eq ((Int.toBytes 1 b1.toBitVec.toInt).At (p + 1#64)) ⋆ Eq (rest.At (p + 2#64))) := by
  have h0 := split_1_byte_At p b0 (b1 :: rest) (by simp only [List.length_cons]; omega)
  have h1 := split_1_byte_At (p + 1#64) b1 rest (by omega)
  rwa [h1, ptr_add_ofNat_assoc, ← sep_assoc] at h0

private theorem length_splice_eq {α : Type} (xs mid : List α) (pos : Nat)
    (h : pos + mid.length ≤ xs.length) :
    (xs.take pos ++ mid ++ xs.drop (pos + mid.length)).length = xs.length := by
  rw [List.length_append, List.length_append, List.length_take_of_le (by omega), List.length_drop]
  omega

/-! ## 2. FrameCalc Contracts (`Spec`) for All 22 `cbsCbb_module` Functions -/

public section

@[expose] def cbsInitSpec : Spec [i64, i64, i64] [] := fun (cbsPtr, dataPtr, len, ()) m Q _ =>
  ∃ (cbs0 : CBS) (R : Mem 64 → Prop), (Eq (cbs0.At cbsPtr) ⋆ R) m ∧
    ∀ m', (Eq (({ data := dataPtr, len := len } : CBS).At cbsPtr) ⋆ R) m' → Q () m'

@[expose] def cbsLenSpec : Spec [i64] [i64] := fun (cbsPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (R : Mem 64 → Prop), (Eq (cbs.At cbsPtr) ⋆ R) m ∧ Q (cbs.len, ()) m

@[expose] def cbsGetU8Spec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 8) (R : Mem 64 → Prop), bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i8) outPtr out0 ⋆ R) m ∧
    if h : 1 ≤ bs.length then
      ∀ m', (Eq (({ data := cbs.data + 1#64, len := cbs.len - 1#64 } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbs.data) ⋆ cell (t := i8) outPtr (bs[0]'(by omega)).toBitVec ⋆ R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbsGetU16Spec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 16) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i16) outPtr out0 ⋆ R) m ∧
    if h : 2 ≤ bs.length then
      let v := decodeU16BE (bs[0]'(by omega)) (bs[1]'(by omega))
      ∀ m', (Eq (({ data := cbs.data + 2#64, len := cbs.len - 2#64 } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbs.data) ⋆ cell (t := i16) outPtr (BitVec.ofNat 16 v) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbsGetU24Spec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 32) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr out0 ⋆ R) m ∧
    if h : 3 ≤ bs.length then
      let v := decodeU24BE (bs[0]'(by omega)) (bs[1]'(by omega)) (bs[2]'(by omega))
      ∀ m', (Eq (({ data := cbs.data + 3#64, len := cbs.len - 3#64 } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr (BitVec.ofNat 32 v) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbsGetU32Spec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 32) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr out0 ⋆ R) m ∧
    if h : 4 ≤ bs.length then
      let v := decodeU32BE (bs[0]'(by omega)) (bs[1]'(by omega))
        (bs[2]'(by omega)) (bs[3]'(by omega))
      ∀ m', (Eq (({ data := cbs.data + 4#64, len := cbs.len - 4#64 } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr (BitVec.ofNat 32 v) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbsGetBytesSpec : Spec [i64, i64, i64] [i32] := fun (cbsPtr, outPtr, len, ()) m Q _ =>
  ∃ (cbs out0 : CBS) (bs : List UInt8) (R : Mem 64 → Prop), bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m ∧
    if len.toNat ≤ bs.length then
      ∀ m', (Eq (({ data := cbs.data + len, len := cbs.len - len } : CBS).At cbsPtr) ⋆
        Eq (({ data := cbs.data, len := len } : CBS).At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbsGetU8LenPrefixedSpec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs out0 : CBS) (bs : List UInt8) (R : Mem 64 → Prop), bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m ∧
    if 1 ≤ bs.length ∧ 1 + (bs.getD 0 0).toNat ≤ bs.length then
      let n := (bs.getD 0 0).toNat
      ∀ m', (Eq (({ data := cbs.data + BitVec.ofNat 64 (1 + n),
                    len := cbs.len - BitVec.ofNat 64 (1 + n) } : CBS).At cbsPtr) ⋆
        Eq (({ data := cbs.data + 1#64, len := BitVec.ofNat 64 n } : CBS).At outPtr) ⋆
        Eq (bs.At cbs.data) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbsGetU16LenPrefixedSpec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs out0 : CBS) (bs : List UInt8) (R : Mem 64 → Prop), bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m ∧
    if 2 ≤ bs.length ∧ 2 + decodeU16BE (bs.getD 0 0) (bs.getD 1 0) ≤ bs.length then
      let n := decodeU16BE (bs.getD 0 0) (bs.getD 1 0)
      ∀ m', (Eq (({ data := cbs.data + BitVec.ofNat 64 (2 + n),
                    len := cbs.len - BitVec.ofNat 64 (2 + n) } : CBS).At cbsPtr) ⋆
        Eq (({ data := cbs.data + 2#64, len := BitVec.ofNat 64 n } : CBS).At outPtr) ⋆
        Eq (bs.At cbs.data) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbbInitFixedSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, bufPtr, cap, ()) m Q _ =>
  ∃ (cbb0 : CBB) (R : Mem 64 → Prop), (Eq (cbb0.At cbbPtr) ⋆ R) m ∧
    ∀ m', (Eq (({ buf := bufPtr, len := 0#64, cap := cap } : CBB).At cbbPtr) ⋆ R) m' →
      Q (1#32, ()) m'

@[expose] def cbbLenSpec : Spec [i64] [i64] := fun (cbbPtr, ()) m Q _ =>
  ∃ (cbb : CBB) (R : Mem 64 → Prop), (Eq (cbb.At cbbPtr) ⋆ R) m ∧ Q (cbb.len, ()) m

@[expose] def cbbAddU8Spec : Spec [i64, i8] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  ∃ (cbb : CBB) (bufBs : List UInt8) (R : Mem 64 → Prop), bufBs.length = cbb.cap.toNat ∧
    (Eq (cbb.At cbbPtr) ⋆ Eq (bufBs.At cbb.buf) ⋆ R) m ∧
    if cbb.len.toNat + 1 ≤ cbb.cap.toNat then
      let bufBs' := bufBs.take cbb.len.toNat ++ [UInt8.ofNat v.toNat] ++ bufBs.drop (cbb.len.toNat
        + 1)
      ∀ m', (Eq (({ cbb with len := cbb.len + 1#64 } : CBB).At cbbPtr) ⋆ Eq (bufBs'.At cbb.buf) ⋆
        R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbbAddU16Spec : Spec [i64, i16] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  ∃ (cbb : CBB) (bufBs : List UInt8) (R : Mem 64 → Prop), bufBs.length = cbb.cap.toNat ∧
    (Eq (cbb.At cbbPtr) ⋆ Eq (bufBs.At cbb.buf) ⋆ R) m ∧
    if cbb.len.toNat + 2 ≤ cbb.cap.toNat then
      let bufBs' := bufBs.take cbb.len.toNat ++ encodeU16BE v.toNat ++ bufBs.drop (cbb.len.toNat +
        2)
      ∀ m', (Eq (({ cbb with len := cbb.len + 2#64 } : CBB).At cbbPtr) ⋆ Eq (bufBs'.At cbb.buf) ⋆
        R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbbAddU24Spec : Spec [i64, i32] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  ∃ (cbb : CBB) (bufBs : List UInt8) (R : Mem 64 → Prop), bufBs.length = cbb.cap.toNat ∧
    (Eq (cbb.At cbbPtr) ⋆ Eq (bufBs.At cbb.buf) ⋆ R) m ∧
    if v.toNat < 2 ^ 24 ∧ cbb.len.toNat + 3 ≤ cbb.cap.toNat then
      let bufBs' := bufBs.take cbb.len.toNat ++ encodeU24BE v.toNat ++ bufBs.drop (cbb.len.toNat +
        3)
      ∀ m', (Eq (({ cbb with len := cbb.len + 3#64 } : CBB).At cbbPtr) ⋆ Eq (bufBs'.At cbb.buf) ⋆
        R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbbAddBytesSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, dataPtr, len, ()) m Q _ =>
  ∃ (cbb : CBB) (bufBs dataBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbb.cap.toNat ∧ dataBs.length = len.toNat ∧
    (Eq (cbb.At cbbPtr) ⋆ Eq (bufBs.At cbb.buf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m ∧
    if cbb.len.toNat + len.toNat ≤ cbb.cap.toNat then
      let bufBs' := bufBs.take cbb.len.toNat ++ dataBs ++ bufBs.drop (cbb.len.toNat + len.toNat)
      ∀ m', (Eq (({ cbb with len := cbb.len + len } : CBB).At cbbPtr) ⋆ Eq (bufBs'.At cbb.buf) ⋆
        Eq (dataBs.At dataPtr) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbbAddU8LenPrefixedBytesSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, dataPtr, len, ()) m Q _ =>
    ∃ (cbb : CBB) (bufBs dataBs : List UInt8) (R : Mem 64 → Prop),
      bufBs.length = cbb.cap.toNat ∧ dataBs.length = len.toNat ∧
      (Eq (cbb.At cbbPtr) ⋆ Eq (bufBs.At cbb.buf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m ∧
      if len.toNat < 256 ∧ cbb.len.toNat + 1 + len.toNat ≤ cbb.cap.toNat then
        let bufBs' := bufBs.take cbb.len.toNat ++ ([UInt8.ofNat len.toNat] ++ dataBs) ++
          bufBs.drop (cbb.len.toNat + 1 + len.toNat)
        ∀ m', (Eq (({ cbb with len := cbb.len + 1#64 + len } : CBB).At cbbPtr) ⋆
          Eq (bufBs'.At cbb.buf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m' → Q (1#32, ()) m'
      else Q (0#32, ()) m

@[expose] def cbbAddU16LenPrefixedBytesSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, dataPtr, len, ()) m Q _ =>
    ∃ (cbb : CBB) (bufBs dataBs : List UInt8) (R : Mem 64 → Prop),
      bufBs.length = cbb.cap.toNat ∧ dataBs.length = len.toNat ∧
      (Eq (cbb.At cbbPtr) ⋆ Eq (bufBs.At cbb.buf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m ∧
      if len.toNat < 65536 ∧ cbb.len.toNat + 2 + len.toNat ≤ cbb.cap.toNat then
        let bufBs' := bufBs.take cbb.len.toNat ++ (encodeU16BE len.toNat ++ dataBs) ++
          bufBs.drop (cbb.len.toNat + 2 + len.toNat)
        ∀ m', (Eq (({ cbb with len := cbb.len + 2#64 + len } : CBB).At cbbPtr) ⋆
          Eq (bufBs'.At cbb.buf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m' → Q (1#32, ()) m'
      else Q (0#32, ()) m

@[expose] def cbbAddU8LenPrefixedBeginSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, childPtr, ()) m Q _ =>
  ∃ (cbb : CBB) (child0 : CBBChild) (bufBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbb.cap.toNat ∧
    (Eq (cbb.At cbbPtr) ⋆ Eq (child0.At childPtr) ⋆ Eq (bufBs.At cbb.buf) ⋆ R) m ∧
    if cbb.len.toNat + 1 ≤ cbb.cap.toNat then
      let bufBs' := bufBs.take cbb.len.toNat ++ [0] ++ bufBs.drop (cbb.len.toNat + 1)
      ∀ m', (Eq (({ cbb with len := cbb.len + 1#64 } : CBB).At cbbPtr) ⋆
        Eq (({ len_off := cbb.len } : CBBChild).At childPtr) ⋆ Eq (bufBs'.At cbb.buf) ⋆ R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbbAddU8LenPrefixedFinishSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, childPtr, ()) m Q _ =>
  ∃ (cbb : CBB) (child : CBBChild) (bufBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbb.cap.toNat ∧
    (Eq (cbb.At cbbPtr) ⋆ Eq (child.At childPtr) ⋆ Eq (bufBs.At cbb.buf) ⋆ R) m ∧
    if child.len_off.toNat < cbb.len.toNat ∧ cbb.len.toNat ≤ cbb.cap.toNat ∧
        cbb.len.toNat - child.len_off.toNat - 1 ≤ 255 then
      let childLen := cbb.len.toNat - child.len_off.toNat - 1
      let bufBs' := bufBs.take child.len_off.toNat ++ [UInt8.ofNat childLen] ++
        bufBs.drop (child.len_off.toNat + 1)
      ∀ m', (Eq (cbb.At cbbPtr) ⋆ Eq (child.At childPtr) ⋆ Eq (bufBs'.At cbb.buf) ⋆ R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbbAddU16LenPrefixedBeginSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, childPtr, ()) m Q _ =>
  ∃ (cbb : CBB) (child0 : CBBChild) (bufBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbb.cap.toNat ∧
    (Eq (cbb.At cbbPtr) ⋆ Eq (child0.At childPtr) ⋆ Eq (bufBs.At cbb.buf) ⋆ R) m ∧
    if cbb.len.toNat + 2 ≤ cbb.cap.toNat then
      let bufBs' := bufBs.take cbb.len.toNat ++ [0, 0] ++ bufBs.drop (cbb.len.toNat + 2)
      ∀ m', (Eq (({ cbb with len := cbb.len + 2#64 } : CBB).At cbbPtr) ⋆
        Eq (({ len_off := cbb.len } : CBBChild).At childPtr) ⋆ Eq (bufBs'.At cbb.buf) ⋆ R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] def cbbAddU16LenPrefixedFinishSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, childPtr, ()) m Q _ =>
    ∃ (cbb : CBB) (child : CBBChild) (bufBs : List UInt8) (R : Mem 64 → Prop),
      bufBs.length = cbb.cap.toNat ∧
      (Eq (cbb.At cbbPtr) ⋆ Eq (child.At childPtr) ⋆ Eq (bufBs.At cbb.buf) ⋆ R) m ∧
      if child.len_off.toNat + 2 ≤ cbb.len.toNat ∧ cbb.len.toNat ≤ cbb.cap.toNat ∧
          cbb.len.toNat - child.len_off.toNat - 2 ≤ 65535 then
        let childLen := cbb.len.toNat - child.len_off.toNat - 2
        let bufBs' := bufBs.take child.len_off.toNat ++ encodeU16BE childLen ++
          bufBs.drop (child.len_off.toNat + 2)
        ∀ m', (Eq (cbb.At cbbPtr) ⋆ Eq (child.At childPtr) ⋆ Eq (bufBs'.At cbb.buf) ⋆ R) m' →
          Q (1#32, ()) m'
      else Q (0#32, ()) m

@[expose] def cbsRoundtripEntrySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (scrPtr, labelPtr, labelLen, ctxPtr, ctxLen, ()) m Q _ =>
    ∃ (scrBs labelBs ctxBs : List UInt8) (R : Mem 64 → Prop),
      scrBs.length = 688 ∧
      labelBs.length = labelLen.toNat ∧
      ctxBs.length = ctxLen.toNat ∧
      (Eq (scrBs.At scrPtr) ⋆ Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R) m ∧
      if labelBs.length ≤ 249 ∧ ctxBs.length ≤ 255 then
        let hkdf := encodeHkdfLabel 32 labelBs ctxBs
        let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
        ∀ (outTail : List UInt8) m', outTail.length = 688 - expected.length →
          (Eq ((expected ++ outTail).At scrPtr) ⋆ Eq (labelBs.At labelPtr) ⋆
            Eq (ctxBs.At ctxPtr) ⋆ R) m' → Q (1#64, ()) m'
      else
        Q (0#64, ()) m

/-! ## 3. `CBS` `Func.wp` Proofs -/

theorem CBS_init_wp (Γ : Env) :
    ∀ a m Q X, cbsInitSpec a m Q X → Func.wp Γ CBS_init_body a m Q X := by
  rintro ⟨cbsPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨cbs0, R, hm, hQ⟩
  unfold Func.wp CBS_init_body
  sym =>
    fsteps; framecalc

theorem CBS_len_wp (Γ : Env) :
    ∀ a m Q X, cbsLenSpec a m Q X → Func.wp Γ CBS_len_body a m Q X := by
  rintro ⟨cbsPtr, ⟨⟩⟩ m Q X ⟨cbs, R, hm, hQ⟩
  unfold Func.wp CBS_len_body
  sym => fsteps

theorem CBS_get_u8_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU8Spec a m Q X → Func.wp Γ CBS_get_u8_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u8_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  cases bs with
  | nil =>
    simp only [List.length_nil] at hlen hpost
    simp only [show ¬ (1 ≤ 0) by decide, ↓reduceDIte] at hpost
    have hlt : cbs.len < 1#64 := by bv_omega
    sym => fsteps
  | cons b0 rest =>
    simp only [List.length_cons] at hlen
    simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte, List.getElem_cons_zero] at hpost
    have hge : ¬ (cbs.len < 1#64) := by bv_omega
    sym =>
      fsteps
      tactic =>
        simp (config := { zetaDelta := true }) only
          [List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
        framecalc

theorem CBS_get_u16_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU16Spec a m Q X → Func.wp Γ CBS_get_u16_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u16_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt : bs.length < 2
  · simp only [show ¬ (2 ≤ bs.length) by omega, ↓reduceDIte] at hpost
    have hbv : cbs.len < 2#64 := (by bv_omega); sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · simp at hlt
    · simp at hlt
    · simp only [List.length_cons] at hlen
      simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte,
        List.getElem_cons_zero, List.getElem_cons_succ] at hpost
      have hbv : ¬ (cbs.len < 2#64) := by bv_omega
      sym =>
        fsteps
        tactic =>
          simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
            List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
          rw [← decodeU16BE_bv16]; framecalc

theorem CBS_get_u24_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU24Spec a m Q X → Func.wp Γ CBS_get_u24_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u24_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt : bs.length < 3
  · simp only [show ¬ (3 ≤ bs.length) by omega, ↓reduceDIte] at hpost
    have hbv : cbs.len < 3#64 := (by bv_omega); sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp at hlt
    · simp at hlt
    · simp at hlt
    · simp only [List.length_cons] at hlen
      simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte,
        List.getElem_cons_zero, List.getElem_cons_succ] at hpost
      have hbv : ¬ (cbs.len < 3#64) := by bv_omega
      sym =>
        fsteps
        tactic =>
          simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
            List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
          rw [← decodeU24BE_bv32]; framecalc

theorem CBS_get_u32_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU32Spec a m Q X → Func.wp Γ CBS_get_u32_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u32_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt : bs.length < 4
  · simp only [show ¬ (4 ≤ bs.length) by omega, ↓reduceDIte] at hpost
    have hbv : cbs.len < 4#64 := (by bv_omega); sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp at hlt
    · simp at hlt
    · simp at hlt
    · simp at hlt
    · simp only [List.length_cons] at hlen
      simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte,
        List.getElem_cons_zero, List.getElem_cons_succ] at hpost
      have hbv : ¬ (cbs.len < 4#64) := by bv_omega
      sym =>
        fsteps
        tactic =>
          simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
            List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
          rw [← decodeU32BE_bv32]; framecalc

theorem CBS_get_bytes_wp (Γ : Env) :
    ∀ a m Q X, cbsGetBytesSpec a m Q X → Func.wp Γ CBS_get_bytes_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, len, ⟨⟩⟩ m Q X ⟨cbs, out0, bs, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_bytes_body
  by_cases hle : len.toNat ≤ bs.length
  · rw [ite_eq_left hle] at hpost; have hbv : ¬ (cbs.len < len) := by bv_omega
    sym => fsteps; framecalc
  · rw [ite_eq_right hle] at hpost; have hbv : cbs.len < len := (by bv_omega); sym => fsteps

theorem CBS_get_u8_length_prefixed_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU8LenPrefixedSpec a m Q X →
      Func.wp Γ CBS_get_u8_length_prefixed_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, bs, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u8_length_prefixed_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  cases bs with
  | nil =>
    simp only [List.length_nil] at hlen; rw [ite_eq_right (by simp)] at hpost
    have hbv : cbs.len < 1#64 := by bv_omega
    sym => fsteps
  | cons b0 rest =>
    simp only [List.length_cons] at hlen
    have hbv1 : ¬ (cbs.len < 1#64) := by bv_omega
    have hsplit := split_1_byte_At cbs.data b0 rest (by omega)
    have hb0 : (b0.toBitVec.setWidth 64).toNat = b0.toNat := by
      rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
        Nat.mod_eq_of_lt (Nat.lt_trans b0.toNat_lt (by decide : 2 ^ 8 < 2 ^ 64))]
    by_cases hsub : b0.toNat ≤ rest.length
    · have hcond : 1 ≤ (b0 :: rest).length ∧
          1 + ((b0 :: rest).getD 0 0).toNat ≤ (b0 :: rest).length := by simp [List.getD]; omega
      rw [ite_eq_left hcond] at hpost
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hpost
      have hbv2 : ¬ (cbs.len - 1#64 < b0.toBitVec.setWidth 64) := by bv_omega
      have hset : b0.toBitVec.setWidth 64 = BitVec.ofNat 64 b0.toNat :=
        BitVec.eq_of_toNat_eq (by simp [hb0])
      rw [hsplit] at hm hpost
      sym =>
        fsteps; tactic => rw [hset, show (1#64 + BitVec.ofNat 64 b0.toNat) =
          BitVec.ofNat 64 (1 + b0.toNat) from (BitVec.ofNat_add 1 b0.toNat).symm] at *; framecalc
    · rw [ite_eq_right (by simp [List.getD]; omega)] at hpost
      have hbv2 : cbs.len - 1#64 < b0.toBitVec.setWidth 64 := by bv_omega
      rw [hsplit] at hm; sym => fsteps

theorem CBS_get_u16_length_prefixed_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU16LenPrefixedSpec a m Q X →
      Func.wp Γ CBS_get_u16_length_prefixed_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, bs, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u16_length_prefixed_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt2 : bs.length < 2
  · rw [ite_eq_right (by omega)] at hpost; have hbv : cbs.len < 2#64 := (by bv_omega); sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · simp at hlt2
    · simp at hlt2
    · simp only [List.length_cons] at hlen
      have hbv1 : ¬ (cbs.len < 2#64) := by bv_omega
      have hdec := decodeU16BE_bv64 b0 b1
      have hsplit := split_2_bytes_At cbs.data b0 b1 rest (by omega)
      have hdl : decodeU16BE b0 b1 < 2 ^ 64 := by
        have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; dsimp [decodeU16BE]; omega
      by_cases hsub : decodeU16BE b0 b1 ≤ rest.length
      · have hcond : 2 ≤ (b0 :: b1 :: rest).length ∧
            2 + decodeU16BE ((b0 :: b1 :: rest).getD 0 0)
              ((b0 :: b1 :: rest).getD 1 0) ≤ (b0 :: b1 :: rest).length := by
          simp [List.getD]; omega
        rw [ite_eq_left hcond] at hpost
        dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some] at hpost
        have hbv2 : ¬ (cbs.len - 2#64 < (b0.toBitVec.setWidth 64 <<< (8 : Nat) |||
            b1.toBitVec.setWidth 64)) := by rw [hdec]; bv_omega
        rw [hsplit] at hm hpost
        sym =>
          fsteps; tactic => rw [hdec, show (2#64 + BitVec.ofNat 64 (decodeU16BE b0 b1)) =
            BitVec.ofNat 64 (2 + decodeU16BE b0 b1) from
            (BitVec.ofNat_add 2 (decodeU16BE b0 b1)).symm] at *; framecalc
      · rw [ite_eq_right (by simp [List.getD]; omega)] at hpost
        have hbv2 : cbs.len - 2#64 < (b0.toBitVec.setWidth 64 <<< (8 : Nat) |||
            b1.toBitVec.setWidth 64) := by rw [hdec]; bv_omega
        rw [hsplit] at hm; sym => fsteps

/-! ## 4. `CBB` `Func.wp` Proofs -/

theorem CBB_init_fixed_wp (Γ : Env) :
    ∀ a m Q X, cbbInitFixedSpec a m Q X → Func.wp Γ CBB_init_fixed_body a m Q X := by
  rintro ⟨cbbPtr, bufPtr, cap, ⟨⟩⟩ m Q X ⟨cbb0, R, hm, hQ⟩
  unfold Func.wp CBB_init_fixed_body; sym => fsteps; framecalc

theorem CBB_len_wp (Γ : Env) :
    ∀ a m Q X, cbbLenSpec a m Q X → Func.wp Γ CBB_len_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨cbb, R, hm, hQ⟩
  unfold Func.wp CBB_len_body; sym => fsteps

theorem CBB_add_u8_wp (Γ : Env) :
    ∀ a m Q X, cbbAddU8Spec a m Q X → Func.wp Γ CBB_add_u8_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X ⟨cbb, bufBs, R, hlen, hm, hpost⟩
  unfold Func.wp CBB_add_u8_body
  have hfit : bufBs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbb.cap.isLt
  by_cases hok : cbb.len.toNat + 1 ≤ cbb.cap.toNat
  · rw [ite_eq_left hok] at hpost
    have hbv1 : ¬ (cbb.cap < cbb.len) := by bv_omega
    have hbv2 : ¬ (cbb.cap - cbb.len < 1#64) := by bv_omega
    sym => fsteps; tactic => refine sep_eq_target (by framecalc) ?_; fold_pk; rw [toBytes_1_bv8]
  · rw [ite_eq_right hok] at hpost
    by_cases hcap : cbb.cap < cbb.len
    · sym => fsteps
    · have hrem : cbb.cap - cbb.len < 1#64 := (by bv_omega); sym => fsteps

theorem CBB_add_u16_wp (Γ : Env) :
    ∀ a m Q X, cbbAddU16Spec a m Q X → Func.wp Γ CBB_add_u16_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X ⟨cbb, bufBs, R, hlen, hm, hpost⟩
  unfold Func.wp CBB_add_u16_body
  have hfit : bufBs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbb.cap.isLt
  by_cases hok : cbb.len.toNat + 2 ≤ cbb.cap.toNat
  · rw [ite_eq_left hok] at hpost
    have hbv1 : ¬ (cbb.cap < cbb.len) := by bv_omega
    have hbv2 : ¬ (cbb.cap - cbb.len < 2#64) := by bv_omega
    have hpos1 : (cbb.len + 1#64).toNat = cbb.len.toNat + 1 := by bv_omega
    have hpos2 : cbb.len.toNat + 2 ≤ bufBs.length := by omega
    sym =>
      fsteps
      tactic =>
        refine sep_eq_target (by framecalc) ?_
        fold_pk; rw [hpos1]; have hw := write_2_eq bufBs cbb.len.toNat
          (((v.setWidth 32 >>> 8) &&& 0xff#32).setWidth 8)
          ((v.setWidth 32 &&& 0xff#32).setWidth 8) hpos2
        rw [hw, encodeU16BE_bv16_bytes v]
  · rw [ite_eq_right hok] at hpost
    by_cases hcap : cbb.cap < cbb.len
    · sym => fsteps
    · have hrem : cbb.cap - cbb.len < 2#64 := (by bv_omega); sym => fsteps

theorem CBB_add_u24_wp (Γ : Env) :
    ∀ a m Q X, cbbAddU24Spec a m Q X → Func.wp Γ CBB_add_u24_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X ⟨cbb, bufBs, R, hlen, hm, hpost⟩
  unfold Func.wp CBB_add_u24_body
  have hfit : bufBs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbb.cap.isLt
  by_cases hv : 0xffffff#32 < v
  · have hnot : ¬ (v.toNat < 2 ^ 24 ∧ cbb.len.toNat + 3 ≤ cbb.cap.toNat) := by bv_omega
    rw [ite_eq_right hnot] at hpost; sym => fsteps
  · have hvLt : v.toNat < 2 ^ 24 := by bv_omega
    by_cases hok : cbb.len.toNat + 3 ≤ cbb.cap.toNat
    · rw [ite_eq_left ⟨hvLt, hok⟩] at hpost
      have hbv1 : ¬ (cbb.cap < cbb.len) := by bv_omega
      have hbv2 : ¬ (cbb.cap - cbb.len < 3#64) := by bv_omega
      have hpos1 : (cbb.len + 1#64).toNat = cbb.len.toNat + 1 := by bv_omega
      have hpos2 : (cbb.len + 2#64).toNat = cbb.len.toNat + 2 := by bv_omega
      have hpos3 : cbb.len.toNat + 3 ≤ bufBs.length := by omega
      sym =>
        fsteps
        tactic =>
          refine sep_eq_target (by framecalc) ?_
          fold_pk; simp only [hpos1, hpos2, Nat.add_assoc]
          have hw := write_3_eq bufBs cbb.len.toNat
            (((v >>> 16) &&& 0xff#32).setWidth 8) (((v >>> 8) &&& 0xff#32).setWidth 8)
            ((v &&& 0xff#32).setWidth 8) hpos3
          simpa only [Nat.add_assoc, encodeU24BE_bv32_bytes v] using hw
    · rw [ite_eq_right (by omega)] at hpost
      by_cases hcap : cbb.cap < cbb.len
      · sym => fsteps
      · have hrem : cbb.cap - cbb.len < 3#64 := (by bv_omega); sym => fsteps

theorem CBB_add_bytes_wp (Γ : Env) :
    ∀ a m Q X, cbbAddBytesSpec a m Q X → Func.wp Γ CBB_add_bytes_body a m Q X := by
  rintro ⟨cbbPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨cbb, bufBs, dataBs, R, hbufL, hdataL, hm, hpost⟩
  unfold Func.wp CBB_add_bytes_body
  have hfitBuf : bufBs.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt cbb.cap.isLt
  have hfitData : dataBs.length ≤ 2 ^ 64 := hdataL ▸ Nat.le_of_lt len.isLt
  by_cases hok : cbb.len.toNat + len.toNat ≤ cbb.cap.toNat
  · rw [ite_eq_left hok] at hpost
    have hbv1 : ¬ (cbb.cap < cbb.len) := by bv_omega
    have hbv2 : ¬ (cbb.cap - cbb.len < len) := by bv_omega
    let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
      i.toNat ≤ len.toNat ∧
      (bufBs.take cbb.len.toNat ++ dataBs.take i.toNat ++
        bufBs.drop (cbb.len.toNat + i.toNat)).length = cbb.cap.toNat ∧
      (Eq (cbb.At cbbPtr) ⋆
        Eq ((bufBs.take cbb.len.toNat ++ dataBs.take i.toNat ++
          bufBs.drop (cbb.len.toNat + i.toNat)).At cbb.buf) ⋆
        Eq (dataBs.At dataPtr) ⋆ R) m'
    sym =>
      fsteps
      ftactic =>
        refine wp_loop_inv Inv (fun (i, ()) _ => len.toNat - i.toNat)
          (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
      · fsteps
        tactic =>
          refine ⟨Nat.zero_le _, by simp [List.take_append_drop, hbufL], ?_⟩
          rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.append_nil,
            Nat.add_zero, List.take_append_drop]
          framecalc
      · fsteps
        · tactic => bv_omega
        · tactic =>
            refine ⟨by bv_omega, ?_, ?_⟩
            · simp only [List.length_append]
              rw [List.length_take_of_le (by omega), List.length_take_of_le (by bv_omega),
                List.length_drop, hbufL]
              bv_omega
            · refine sep_eq_target_2of4 (by framecalc) ?_
              fold_pk
              have hiLt : i.toNat < dataBs.length := by bv_omega
              have hadd : (cbb.len + i).toNat = cbb.len.toNat + i.toNat := by bv_omega
              have h0 := FC.ofInt_ofBytes_singleton (dataBs[i.toNat]'hiLt)
              have hd1 : (dataBs.drop i.toNat).take 1 = [dataBs[i.toNat]'hiLt] :=
                drop_take_1_getElem dataBs i.toNat hiLt
              rw [hadd]; simp (config := { zetaDelta := true }) only [hd1, h0, toBytes_1_bv8]
              simp only [UInt8.ofNat_toNat, UInt8.toNat_toBitVec]
              have hst := list_write_step bufBs [] dataBs cbb.len.toNat i.toNat hiLt
                (by simpa [hbufL, hdataL] using hok)
              simp only [List.nil_append, List.length_nil, Nat.add_zero] at hst
              rw [show (i + 1).toNat = i.toNat + 1 by bv_omega]
              simpa only [List.append_assoc] using hst
        · tactic =>
            have hiEq : i.toNat = len.toNat := by bv_omega
            have htk : dataBs.take i.toNat = dataBs := by rw [hiEq, ← hdataL, List.take_length]
            refine sep_eq_target_2of4 (by framecalc) ?_
            fold_pk; rw [htk, hiEq]
  · rw [ite_eq_right hok] at hpost
    by_cases hcap : cbb.cap < cbb.len
    · sym => fsteps
    · have hrem : cbb.cap - cbb.len < len := by bv_omega
      sym => fsteps

theorem CBB_add_u8_length_prefixed_bytes_wp (Γ : Env) :
    ∀ a m Q X, cbbAddU8LenPrefixedBytesSpec a m Q X →
      Func.wp Γ CBB_add_u8_length_prefixed_bytes_body a m Q X := by
  rintro ⟨cbbPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨cbb, bufBs, dataBs, R, hbufL, hdataL, hm, hpost⟩
  unfold Func.wp CBB_add_u8_length_prefixed_bytes_body
  have hfitBuf : bufBs.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt cbb.cap.isLt
  have hfitData : dataBs.length ≤ 2 ^ 64 := hdataL ▸ Nat.le_of_lt len.isLt
  by_cases h255 : 255 < len.toNat
  · rw [ite_eq_right (by omega)] at hpost
    have hbv : 255#64 < len := by bv_omega
    sym => fsteps
  · have h255' : ¬ (255#64 < len) := by bv_omega
    by_cases hok : cbb.len.toNat + 1 + len.toNat ≤ cbb.cap.toNat
    · rw [ite_eq_left ⟨by omega, hok⟩] at hpost
      have hbv1 : ¬ (cbb.cap < cbb.len) := by bv_omega
      have hbv2 : ¬ (cbb.cap - cbb.len < 1#64 + len) := by bv_omega
      have hpos1 : cbb.len.toNat + 1 ≤ bufBs.length := by omega
      let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
        i.toNat ≤ len.toNat ∧
        (bufBs.take cbb.len.toNat ++ ([UInt8.ofNat len.toNat] ++ dataBs.take i.toNat) ++
          bufBs.drop (cbb.len.toNat + 1 + i.toNat)).length = cbb.cap.toNat ∧
        (Eq (cbb.At cbbPtr) ⋆
          Eq ((bufBs.take cbb.len.toNat ++ ([UInt8.ofNat len.toNat] ++ dataBs.take i.toNat) ++
            bufBs.drop (cbb.len.toNat + 1 + i.toNat)).At cbb.buf) ⋆
          Eq (dataBs.At dataPtr) ⋆ R) m'
      sym =>
        fsteps
        ftactic =>
          refine wp_loop_inv Inv (fun (i, ()) _ => len.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
        · fsteps
          tactic =>
            refine ⟨Nat.zero_le _, ?_, ?_⟩
            · simp only [List.length_append, List.length_cons, List.length_nil]
              rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.length_nil,
                List.length_take_of_le (by omega), List.length_drop, hbufL]
              omega
            · refine sep_eq_target_2of4 (by framecalc) ?_
              fold_pk; rw [toBytes_1_bv8, bv8_setWidth_toNat_lt256 len (by omega),
                show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.append_nil,
                Nat.add_zero]
        · fsteps
          · tactic => bv_omega
          · tactic =>
              refine ⟨by bv_omega, ?_, ?_⟩
              · simp only [List.length_append, List.length_cons, List.length_nil]
                rw [List.length_take_of_le (by omega), List.length_take_of_le (by bv_omega),
                  List.length_drop, hbufL]
                bv_omega
              · refine sep_eq_target_2of4 (by framecalc) ?_
                fold_pk
                have hiLt : i.toNat < dataBs.length := by bv_omega
                have hadd : (cbb.len + 1#64 + i).toNat = cbb.len.toNat + 1 + i.toNat := by bv_omega
                have h0 := FC.ofInt_ofBytes_singleton (dataBs[i.toNat]'hiLt)
                have hd1 : (dataBs.drop i.toNat).take 1 = [dataBs[i.toNat]'hiLt] :=
                  drop_take_1_getElem dataBs i.toNat hiLt
                rw [hadd]; simp (config := { zetaDelta := true }) only [hd1, h0, toBytes_1_bv8]
                simp only [UInt8.ofNat_toNat, UInt8.toNat_toBitVec]
                have hst := list_write_step bufBs [UInt8.ofNat len.toNat] dataBs
                  cbb.len.toNat i.toNat hiLt (by simp [hbufL, hdataL]; omega)
                simp only [List.length_singleton] at hst
                rw [show (i + 1).toNat = i.toNat + 1 by bv_omega]; exact hst
          · tactic =>
              have hiEq : i.toNat = len.toNat := by bv_omega
              have htk : dataBs.take i.toNat = dataBs := by rw [hiEq, ← hdataL, List.take_length]
              refine sep_eq_target_2of4 (by framecalc) ?_
              fold_pk; rw [htk, hiEq]
    · rw [ite_eq_right (by omega)] at hpost
      by_cases hcap : cbb.cap < cbb.len
      · sym => fsteps
      · have hrem : cbb.cap - cbb.len < 1#64 + len := by bv_omega
        sym => fsteps

theorem CBB_add_u16_length_prefixed_bytes_wp (Γ : Env) :
    ∀ a m Q X, cbbAddU16LenPrefixedBytesSpec a m Q X →
      Func.wp Γ CBB_add_u16_length_prefixed_bytes_body a m Q X := by
  rintro ⟨cbbPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨cbb, bufBs, dataBs, R, hbufL, hdataL, hm, hpost⟩
  unfold Func.wp CBB_add_u16_length_prefixed_bytes_body
  have hfitBuf : bufBs.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt cbb.cap.isLt
  have hfitData : dataBs.length ≤ 2 ^ 64 := hdataL ▸ Nat.le_of_lt len.isLt
  by_cases h65535 : 65535 < len.toNat
  · rw [ite_eq_right (by omega)] at hpost
    have hbv : 65535#64 < len := by bv_omega
    sym => fsteps
  · have h65535' : ¬ (65535#64 < len) := by bv_omega
    by_cases hok : cbb.len.toNat + 2 + len.toNat ≤ cbb.cap.toNat
    · rw [ite_eq_left ⟨by omega, hok⟩] at hpost
      have hbv1 : ¬ (cbb.cap < cbb.len) := by bv_omega
      have hbv2 : ¬ (cbb.cap - cbb.len < 2#64 + len) := by bv_omega
      have hpos1 : (cbb.len + 1#64).toNat = cbb.len.toNat + 1 := by bv_omega
      have hpos2 : cbb.len.toNat + 2 ≤ bufBs.length := by omega
      let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
        i.toNat ≤ len.toNat ∧
        (bufBs.take cbb.len.toNat ++ (encodeU16BE len.toNat ++ dataBs.take i.toNat) ++
          bufBs.drop (cbb.len.toNat + 2 + i.toNat)).length = cbb.cap.toNat ∧
        (Eq (cbb.At cbbPtr) ⋆
          Eq ((bufBs.take cbb.len.toNat ++ (encodeU16BE len.toNat ++ dataBs.take i.toNat) ++
            bufBs.drop (cbb.len.toNat + 2 + i.toNat)).At cbb.buf) ⋆
          Eq (dataBs.At dataPtr) ⋆ R) m'
      sym =>
        fsteps
        ftactic =>
          refine wp_loop_inv Inv (fun (i, ()) _ => len.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
        · fsteps
          tactic =>
            refine ⟨Nat.zero_le _, ?_, ?_⟩
            · simp only [List.length_append, encodeU16BE, List.length_cons, List.length_nil]
              rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.length_nil,
                List.length_take_of_le (by omega), List.length_drop, hbufL]; omega
            · refine sep_eq_target_2of4 (by framecalc) ?_; fold_pk; rw [hpos1]
              have hw := write_2_eq bufBs cbb.len.toNat (((len >>> 8) &&& 0xff#64).setWidth 8)
                ((len &&& 0xff#64).setWidth 8) hpos2
              rw [hw, encodeU16BE_bv64_bytes len, show (0 : BitVec 64).toNat = 0 from rfl,
                List.take_zero, List.append_nil, Nat.add_zero]
        · fsteps
          · tactic => bv_omega
          · tactic =>
              refine ⟨by bv_omega, ?_, ?_⟩
              · simp only [List.length_append, encodeU16BE, List.length_cons, List.length_nil]
                rw [List.length_take_of_le (by omega), List.length_take_of_le (by bv_omega),
                  List.length_drop, hbufL]; bv_omega
              · refine sep_eq_target_2of4 (by framecalc) ?_; fold_pk
                have hiLt : i.toNat < dataBs.length := by bv_omega
                have hadd : (cbb.len + 2#64 + i).toNat = cbb.len.toNat + 2 + i.toNat := by bv_omega
                have h0 := FC.ofInt_ofBytes_singleton (dataBs[i.toNat]'hiLt)
                have hd1 : (dataBs.drop i.toNat).take 1 = [dataBs[i.toNat]'hiLt] :=
                  drop_take_1_getElem dataBs i.toNat hiLt
                rw [hadd]; simp (config := { zetaDelta := true }) only [hd1, h0, toBytes_1_bv8]
                simp only [UInt8.ofNat_toNat, UInt8.toNat_toBitVec]
                have hst := list_write_step bufBs (encodeU16BE len.toNat) dataBs
                  cbb.len.toNat i.toNat hiLt (by simp [hbufL, hdataL, encodeU16BE]; omega)
                simp only [encodeU16BE, List.length_cons, List.length_nil, Nat.zero_add,
                  Nat.reduceAdd] at hst ⊢
                rw [show (i + 1).toNat = i.toNat + 1 by bv_omega]; exact hst
          · tactic =>
              have hiEq : i.toNat = len.toNat := by bv_omega
              have htk : dataBs.take i.toNat = dataBs := by rw [hiEq, ← hdataL, List.take_length]
              refine sep_eq_target_2of4 (by framecalc) ?_; fold_pk; rw [htk, hiEq]
    · rw [ite_eq_right (by omega)] at hpost
      by_cases hcap : cbb.cap < cbb.len
      · sym => fsteps
      · have hrem : cbb.cap - cbb.len < 2#64 + len := (by bv_omega); sym => fsteps

theorem CBB_add_u8_length_prefixed_begin_wp (Γ : Env) :
    ∀ a m Q X, cbbAddU8LenPrefixedBeginSpec a m Q X →
      Func.wp Γ CBB_add_u8_length_prefixed_begin_body a m Q X := by
  rintro ⟨cbbPtr, childPtr, ⟨⟩⟩ m Q X ⟨cbb, child0, bufBs, R, hlen, hm, hpost⟩
  unfold Func.wp CBB_add_u8_length_prefixed_begin_body
  have hfit : bufBs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbb.cap.isLt
  by_cases hok : cbb.len.toNat + 1 ≤ cbb.cap.toNat
  · rw [ite_eq_left hok] at hpost
    have hbv1 : ¬ (cbb.cap < cbb.len) := by bv_omega
    have hbv2 : ¬ (cbb.cap - cbb.len < 1#64) := by bv_omega
    sym =>
      fsteps
      tactic => refine sep_eq_target2 (by framecalc) ?_; fold_pk; rw [toBytes_1_bv8]; rfl
  · rw [ite_eq_right hok] at hpost
    by_cases hcap : cbb.cap < cbb.len
    · sym => fsteps
    · have hrem : cbb.cap - cbb.len < 1#64 := (by bv_omega); sym => fsteps

theorem CBB_add_u8_length_prefixed_finish_wp (Γ : Env) :
    ∀ a m Q X, cbbAddU8LenPrefixedFinishSpec a m Q X →
      Func.wp Γ CBB_add_u8_length_prefixed_finish_body a m Q X := by
  rintro ⟨cbbPtr, childPtr, ⟨⟩⟩ m Q X ⟨cbb, child, bufBs, R, hlen, hm, hpost⟩
  unfold Func.wp CBB_add_u8_length_prefixed_finish_body
  have hfit : bufBs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbb.cap.isLt
  by_cases h1 : cbb.len ≤ child.len_off ∨ cbb.cap < cbb.len
  · rw [ite_eq_right (by bv_omega)] at hpost
    rcases h1 with hle | hcap
    · sym => fsteps
    · sym => fsteps
  · have hlt : child.len_off.toNat < cbb.len.toNat := by bv_omega
    have hcapLe : cbb.len.toNat ≤ cbb.cap.toNat := by bv_omega
    by_cases h255 : 255 < cbb.len.toNat - child.len_off.toNat - 1
    · rw [ite_eq_right (by omega)] at hpost
      have hbv255 : 255#64 < cbb.len - child.len_off - 1#64 := (by bv_omega); sym => fsteps
    · have hle255 : cbb.len.toNat - child.len_off.toNat - 1 ≤ 255 := by omega
      rw [ite_eq_left ⟨hlt, hcapLe, hle255⟩] at hpost
      have hbv255 : ¬ (255#64 < cbb.len - child.len_off - 1#64) := by bv_omega
      have hclEq : ((cbb.len - child.len_off - 1#64).setWidth 8).toNat =
          cbb.len.toNat - child.len_off.toNat - 1 := by
        rw [BitVec.toNat_setWidth]; have : (cbb.len - child.len_off - 1#64).toNat =
            cbb.len.toNat - child.len_off.toNat - 1 := by bv_omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      sym =>
        fsteps
        tactic => refine sep_eq_target2 (by framecalc) ?_; fold_pk; rw [toBytes_1_bv8, hclEq]

theorem CBB_add_u16_length_prefixed_begin_wp (Γ : Env) :
    ∀ a m Q X, cbbAddU16LenPrefixedBeginSpec a m Q X →
      Func.wp Γ CBB_add_u16_length_prefixed_begin_body a m Q X := by
  rintro ⟨cbbPtr, childPtr, ⟨⟩⟩ m Q X ⟨cbb, child0, bufBs, R, hlen, hm, hpost⟩
  unfold Func.wp CBB_add_u16_length_prefixed_begin_body
  have hfit : bufBs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbb.cap.isLt
  by_cases hok : cbb.len.toNat + 2 ≤ cbb.cap.toNat
  · rw [ite_eq_left hok] at hpost
    have hbv1 : ¬ (cbb.cap < cbb.len) := by bv_omega
    have hbv2 : ¬ (cbb.cap - cbb.len < 2#64) := by bv_omega
    have hpos1 : (cbb.len + 1#64).toNat = cbb.len.toNat + 1 := by bv_omega
    have hpos2 : cbb.len.toNat + 2 ≤ bufBs.length := by omega
    sym =>
      fsteps
      tactic =>
        refine sep_eq_target2 (by framecalc) ?_; fold_pk; rw [hpos1]
        have hw := write_2_eq bufBs cbb.len.toNat 0#8 0#8 hpos2; simpa using hw
  · rw [ite_eq_right hok] at hpost
    by_cases hcap : cbb.cap < cbb.len
    · sym => fsteps
    · have hrem : cbb.cap - cbb.len < 2#64 := (by bv_omega); sym => fsteps

theorem CBB_add_u16_length_prefixed_finish_wp (Γ : Env) :
    ∀ a m Q X, cbbAddU16LenPrefixedFinishSpec a m Q X →
      Func.wp Γ CBB_add_u16_length_prefixed_finish_body a m Q X := by
  rintro ⟨cbbPtr, childPtr, ⟨⟩⟩ m Q X ⟨cbb, child, bufBs, R, hlen, hm, hpost⟩
  unfold Func.wp CBB_add_u16_length_prefixed_finish_body
  have hfit : bufBs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbb.cap.isLt
  by_cases h1 : cbb.len < child.len_off ∨ cbb.len - child.len_off < 2#64 ∨ cbb.cap < cbb.len
  · rw [ite_eq_right (by bv_omega)] at hpost
    rcases h1 with hlt | hrem | hcap
    · sym => fsteps
    · by_cases hlt : cbb.len < child.len_off
      · sym => fsteps
      · sym => fsteps
    · by_cases hlt : cbb.len < child.len_off
      · sym => fsteps
      · by_cases hrem : cbb.len - child.len_off < 2#64
        · sym => fsteps
        · sym => fsteps
  · have hleOff : child.len_off.toNat + 2 ≤ cbb.len.toNat := by bv_omega
    have hcapLe : cbb.len.toNat ≤ cbb.cap.toNat := by bv_omega
    by_cases h65535 : 65535 < cbb.len.toNat - child.len_off.toNat - 2
    · rw [ite_eq_right (by omega)] at hpost
      have hbv65535 : 65535#64 < cbb.len - child.len_off - 2#64 := (by bv_omega); sym => fsteps
    · have hle65535 : cbb.len.toNat - child.len_off.toNat - 2 ≤ 65535 := by omega
      rw [ite_eq_left ⟨hleOff, hcapLe, hle65535⟩] at hpost
      have hbv65535 : ¬ (65535#64 < cbb.len - child.len_off - 2#64) := by bv_omega
      have hoff1 : (child.len_off + 1#64).toNat = child.len_off.toNat + 1 := by bv_omega
      have hoff2 : child.len_off.toNat + 2 ≤ bufBs.length := by omega
      have hclEq : (cbb.len - child.len_off - 2#64).toNat =
          cbb.len.toNat - child.len_off.toNat - 2 := by bv_omega
      sym =>
        fsteps
        tactic =>
          refine sep_eq_target2 (by framecalc) ?_; fold_pk; rw [hoff1]
          have hw := write_2_eq bufBs child.len_off.toNat
            ((((cbb.len - child.len_off - 2#64) >>> 8) &&& 0xff#64).setWidth 8)
            (((cbb.len - child.len_off - 2#64) &&& 0xff#64).setWidth 8) hoff2
          rw [hw, encodeU16BE_bv64_bytes, hclEq]

/-! ## 5. Specification Table & `Env` Wiring -/

@[expose] def cbsCbbTable : List SpecEntry :=
  [ ⟨"CBS_init", [i64, i64, i64], [], cbsInitSpec, true⟩,
    ⟨"CBS_len", [i64], [i64], cbsLenSpec, true⟩,
    ⟨"CBS_get_u8", [i64, i64], [i32], cbsGetU8Spec, true⟩,
    ⟨"CBS_get_u16", [i64, i64], [i32], cbsGetU16Spec, true⟩,
    ⟨"CBS_get_u24", [i64, i64], [i32], cbsGetU24Spec, true⟩,
    ⟨"CBS_get_u32", [i64, i64], [i32], cbsGetU32Spec, true⟩,
    ⟨"CBS_get_bytes", [i64, i64, i64], [i32], cbsGetBytesSpec, true⟩,
    ⟨"CBS_get_u8_length_prefixed", [i64, i64], [i32], cbsGetU8LenPrefixedSpec, true⟩,
    ⟨"CBS_get_u16_length_prefixed", [i64, i64], [i32], cbsGetU16LenPrefixedSpec, true⟩,
    ⟨"CBB_init_fixed", [i64, i64, i64], [i32], cbbInitFixedSpec, true⟩,
    ⟨"CBB_len", [i64], [i64], cbbLenSpec, true⟩,
    ⟨"CBB_add_u8", [i64, i8], [i32], cbbAddU8Spec, true⟩,
    ⟨"CBB_add_u16", [i64, i16], [i32], cbbAddU16Spec, true⟩,
    ⟨"CBB_add_u24", [i64, i32], [i32], cbbAddU24Spec, true⟩,
    ⟨"CBB_add_bytes", [i64, i64, i64], [i32], cbbAddBytesSpec, true⟩,
    ⟨"CBB_add_u8_length_prefixed_bytes", [i64, i64, i64], [i32], cbbAddU8LenPrefixedBytesSpec,
      true⟩,
    ⟨"CBB_add_u16_length_prefixed_bytes", [i64, i64, i64], [i32], cbbAddU16LenPrefixedBytesSpec,
      true⟩,
    ⟨"CBB_add_u8_length_prefixed_begin", [i64, i64], [i32], cbbAddU8LenPrefixedBeginSpec, true⟩,
    ⟨"CBB_add_u8_length_prefixed_finish", [i64, i64], [i32], cbbAddU8LenPrefixedFinishSpec, true⟩,
    ⟨"CBB_add_u16_length_prefixed_begin", [i64, i64], [i32], cbbAddU16LenPrefixedBeginSpec, true⟩,
    ⟨"CBB_add_u16_length_prefixed_finish", [i64, i64], [i32], cbbAddU16LenPrefixedFinishSpec, true⟩,
    ⟨"cbs_cbb_roundtrip_entry", [i64, i64, i64, i64, i64], [i64], cbsRoundtripEntrySpec, true⟩ ]

@[expose] def cbsCbbEnv : Env := Env.ofTable cbsCbbTable

theorem cbsCbbEnv_sat : cbsCbbEnv.Sat cbsCbbTable :=
  Env.Sat.ofTable (by decide) fun _ h => h

end

/-! ## 6. Branchless Success & Cursor-Advancing Call Helpers for `cbs_cbb_roundtrip_entry` -/

private theorem split_scr_688 (scrPtr : BitVec 64) (scrBs : List UInt8)
    (hlen : scrBs.length = 688) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (Eq (scrBs.At scrPtr) ⋆ R) m) :
    ∃ (buf0 : List UInt8) (cbb0 : CBB) (fc0 lc0 : CBBChild)
      (cbs0 frame0 fl0 pfx0 gctx0 u32c0 : CBS)
      (gol0 : BitVec 16) (tu80 : BitVec 8) (tu320 : BitVec 32), buf0.length = 520 ∧
      (Eq (buf0.At scrPtr) ⋆ Eq (cbb0.At (scrPtr + 520#64)) ⋆ Eq (fc0.At (scrPtr + 544#64)) ⋆
        Eq (lc0.At (scrPtr + 552#64)) ⋆ Eq (cbs0.At (scrPtr + 560#64)) ⋆
        Eq (frame0.At (scrPtr + 576#64)) ⋆ Eq (fl0.At (scrPtr + 592#64)) ⋆
        Eq (pfx0.At (scrPtr + 608#64)) ⋆ Eq (gctx0.At (scrPtr + 624#64)) ⋆
        cell (t := i16) (scrPtr + 640#64) gol0 ⋆ region (scrPtr + 642#64) 6 ⋆
        cell (t := i8) (scrPtr + 648#64) tu80 ⋆ region (scrPtr + 649#64) 7 ⋆
        cell (t := i32) (scrPtr + 656#64) tu320 ⋆ region (scrPtr + 660#64) 4 ⋆
        Eq (u32c0.At (scrPtr + 664#64)) ⋆ region (scrPtr + 680#64) 8 ⋆ R) m := by
  have hm1 : (Eq ((scrBs.take 520).At scrPtr) ⋆ region (scrPtr + 520#64) 168 ⋆ R) m := by
    have hsp : scrBs = scrBs.take 520 ++ scrBs.drop 520 := (List.take_append_drop 520 scrBs).symm
    rw [hsp, eq_append_At scrPtr _ _ (by simp [hlen])] at hm
    rw [List.length_take_of_le (by omega : 520 ≤ scrBs.length)] at hm
    have hreg : ∀ m0, Eq ((scrBs.drop 520).At (scrPtr + 520#64)) m0 →
        region (scrPtr + 520#64) 168 m0 := fun _ h => h ▸ ⟨scrBs.drop 520, by simp [hlen], rfl⟩
    have hm0 : (Eq ((scrBs.take 520).At scrPtr) ⋆
        (Eq ((scrBs.drop 520).At (scrPtr + 520#64)) ⋆ R)) m := by framecalc using hm
    have hm1' : (Eq ((scrBs.take 520).At scrPtr) ⋆ (region (scrPtr + 520#64) 168 ⋆ R)) m :=
      sep_mono_r (fun _ h => sep_mono hreg h) hm0
    framecalc using hm1'
  let carve (a : BitVec 64) (n1 n2 : Nat) (h : n1 + n2 ≤ 2 ^ 64) :=
    region_split_eq (a := a) (n1 := n1) (n2 := n2) rfl h
  rw [carve (scrPtr + 520#64) 24 144 (by decide)] at hm1
  obtain ⟨cbb0, hm1⟩ := CBB.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 544#64) 8 136 (by decide)] at hm1
  obtain ⟨fc0, hm1⟩ := CBBChild.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 552#64) 8 128 (by decide)] at hm1
  obtain ⟨lc0, hm1⟩ := CBBChild.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 560#64) 16 112 (by decide)] at hm1
  obtain ⟨cbs0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 576#64) 16 96 (by decide)] at hm1
  obtain ⟨frame0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 592#64) 16 80 (by decide)] at hm1
  obtain ⟨fl0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 608#64) 16 64 (by decide)] at hm1
  obtain ⟨pfx0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 624#64) 16 48 (by decide)] at hm1
  obtain ⟨gctx0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 640#64) 2 46 (by decide)] at hm1
  obtain ⟨golBs, hgolL, hm1⟩ := region_sep_elim (a := scrPtr + 640#64) (n := 2) (M := m)
    (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 642#64) 6 40 (by decide)] at hm1
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 648#64) 1 39 (by decide)] at hm1
  obtain ⟨tu8Bs, htu8L, hm1⟩ := region_sep_elim (a := scrPtr + 648#64) (n := 1) (M := m)
    (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 649#64) 7 32 (by decide)] at hm1
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 656#64) 4 28 (by decide)] at hm1
  obtain ⟨tu32Bs, htu32L, hm1⟩ := region_sep_elim (a := scrPtr + 656#64) (n := 4) (M := m)
    (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 660#64) 4 24 (by decide)] at hm1
  rw [ptr_add_ofNat_assoc, carve (scrPtr + 664#64) 16 8 (by decide)] at hm1
  obtain ⟨u32c0, hm1⟩ := CBS.of_region_frame (m := m) (by framecalc using hm1)
  rw [ptr_add_ofNat_assoc] at hm1
  have hgol := fun m0 h0 => FC.cell_i16_of_bytes (scrPtr + 640#64) golBs hgolL m0 h0
  have htu8 := fun m0 h0 => FC.cell_i8_of_bytes (scrPtr + 648#64) tu8Bs htu8L m0 h0
  have htu32 := fun m0 h0 => FC.cell_i32_of_bytes (scrPtr + 656#64) tu32Bs htu32L m0 h0
  refine ⟨scrBs.take 520, cbb0, fc0, lc0, cbs0, frame0, fl0, pfx0, gctx0, u32c0,
    BitVec.ofInt 16 (Int.ofBytes golBs), BitVec.ofInt 8 (Int.ofBytes tu8Bs),
    BitVec.ofInt 32 (Int.ofBytes tu32Bs),
    by rw [List.length_take_of_le (by omega : 520 ≤ scrBs.length)], ?_⟩
  have hmA : (Eq (golBs.At (scrPtr + 640#64)) ⋆ (Eq (tu8Bs.At (scrPtr + 648#64)) ⋆
      (Eq (tu32Bs.At (scrPtr + 656#64)) ⋆ (Eq ((scrBs.take 520).At scrPtr) ⋆
      Eq (cbb0.At (scrPtr + 520#64)) ⋆ Eq (fc0.At (scrPtr + 544#64)) ⋆
      Eq (lc0.At (scrPtr + 552#64)) ⋆ Eq (cbs0.At (scrPtr + 560#64)) ⋆
      Eq (frame0.At (scrPtr + 576#64)) ⋆ Eq (fl0.At (scrPtr + 592#64)) ⋆
      Eq (pfx0.At (scrPtr + 608#64)) ⋆ Eq (gctx0.At (scrPtr + 624#64)) ⋆
      region (scrPtr + 642#64) 6 ⋆ region (scrPtr + 649#64) 7 ⋆ region (scrPtr + 660#64) 4 ⋆
      Eq (u32c0.At (scrPtr + 664#64)) ⋆ region (scrPtr + 680#64) 8 ⋆ R)))) m := by
    framecalc using hm1
  have hmB : (cell (t := i16) (scrPtr + 640#64) (BitVec.ofInt 16 (Int.ofBytes golBs)) ⋆
      (cell (t := i8) (scrPtr + 648#64) (BitVec.ofInt 8 (Int.ofBytes tu8Bs)) ⋆
      (cell (t := i32) (scrPtr + 656#64) (BitVec.ofInt 32 (Int.ofBytes tu32Bs)) ⋆
      (Eq ((scrBs.take 520).At scrPtr) ⋆ Eq (cbb0.At (scrPtr + 520#64)) ⋆
        Eq (fc0.At (scrPtr + 544#64)) ⋆ Eq (lc0.At (scrPtr + 552#64)) ⋆
        Eq (cbs0.At (scrPtr + 560#64)) ⋆ Eq (frame0.At (scrPtr + 576#64)) ⋆
        Eq (fl0.At (scrPtr + 592#64)) ⋆ Eq (pfx0.At (scrPtr + 608#64)) ⋆
        Eq (gctx0.At (scrPtr + 624#64)) ⋆ region (scrPtr + 642#64) 6 ⋆
        region (scrPtr + 649#64) 7 ⋆ region (scrPtr + 660#64) 4 ⋆
        Eq (u32c0.At (scrPtr + 664#64)) ⋆ region (scrPtr + 680#64) 8 ⋆ R)))) m :=
    sep_mono hgol (sep_mono_r (fun _ h => sep_mono htu8
      (sep_mono_r (fun _ h' => sep_mono htu32 h') h)) hmA)
  framecalc using hmB

private theorem merge_scr_688 (scrPtr : BitVec 64) (expected slack520 : List UInt8)
    (hsl : expected.length + slack520.length = 520)
    (cbb : CBB) (fc lc : CBBChild) (cbs frame fl pfx gctx u32c : CBS)
    (gol : BitVec 16) (tu8 : BitVec 8) (tu32 : BitVec 32)
    (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (Eq (expected.At scrPtr) ⋆ Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
        Eq (cbb.At (scrPtr + 520#64)) ⋆ Eq (fc.At (scrPtr + 544#64)) ⋆
        Eq (lc.At (scrPtr + 552#64)) ⋆ Eq (cbs.At (scrPtr + 560#64)) ⋆
        Eq (frame.At (scrPtr + 576#64)) ⋆ Eq (fl.At (scrPtr + 592#64)) ⋆
        Eq (pfx.At (scrPtr + 608#64)) ⋆ Eq (gctx.At (scrPtr + 624#64)) ⋆
        cell (t := i16) (scrPtr + 640#64) gol ⋆ region (scrPtr + 642#64) 6 ⋆
        cell (t := i8) (scrPtr + 648#64) tu8 ⋆ region (scrPtr + 649#64) 7 ⋆
        cell (t := i32) (scrPtr + 656#64) tu32 ⋆ region (scrPtr + 660#64) 4 ⋆
        Eq (u32c.At (scrPtr + 664#64)) ⋆ region (scrPtr + 680#64) 8 ⋆ R) m) :
    ∃ (outTail : List UInt8), outTail.length = 688 - expected.length ∧
      (Eq ((expected ++ outTail).At scrPtr) ⋆ R) m := by
  have hmReg : (region (scrPtr + 520#64) 24 ⋆ (region (scrPtr + 544#64) 8 ⋆
      (region (scrPtr + 552#64) 8 ⋆ (region (scrPtr + 560#64) 16 ⋆ (region (scrPtr + 576#64) 16 ⋆
      (region (scrPtr + 592#64) 16 ⋆ (region (scrPtr + 608#64) 16 ⋆ (region (scrPtr + 624#64) 16 ⋆
      (region (scrPtr + 640#64) 2 ⋆ (region (scrPtr + 642#64) 6 ⋆ (region (scrPtr + 648#64) 1 ⋆
      (region (scrPtr + 649#64) 7 ⋆ (region (scrPtr + 656#64) 4 ⋆ (region (scrPtr + 660#64) 4 ⋆
      (region (scrPtr + 664#64) 16 ⋆ (region (scrPtr + 680#64) 8 ⋆ (Eq (expected.At scrPtr) ⋆
        Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆ R))))))))))))))))) m := by
    framecalc
  have mrgStep : ∀ (n1 n2 n : Nat) {a p : BitVec 64} {R' : Mem 64 → Prop} {m' : Mem 64},
      p = a + BitVec.ofNat 64 n1 → n1 + n2 = n → n ≤ 2 ^ 64 →
      (region a n1 ⋆ (region p n2 ⋆ R')) m' → (region a n ⋆ R') m' := by
    intro n1 n2 n a p R' m' hp hs hf h
    have h' : ((region a n1 ⋆ region p n2) ⋆ R') m' := by framecalc using h
    rwa [region_merge_of_sum hp hs hf] at h'
  have h520 : ∀ k1 k2 : Nat, scrPtr + BitVec.ofNat 64 (520 + k1 + k2) =
      scrPtr + BitVec.ofNat 64 (520 + k1) + BitVec.ofNat 64 k2 :=
    fun k1 k2 => (ptr_add_ofNat_assoc scrPtr (520 + k1) k2).symm
  have hmReg := mrgStep 24 8 32 (h520 0 24) rfl (by decide) hmReg
  have hmReg := mrgStep 32 8 40 (h520 0 32) rfl (by decide) hmReg
  have hmReg := mrgStep 40 16 56 (h520 0 40) rfl (by decide) hmReg
  have hmReg := mrgStep 56 16 72 (h520 0 56) rfl (by decide) hmReg
  have hmReg := mrgStep 72 16 88 (h520 0 72) rfl (by decide) hmReg
  have hmReg := mrgStep 88 16 104 (h520 0 88) rfl (by decide) hmReg
  have hmReg := mrgStep 104 16 120 (h520 0 104) rfl (by decide) hmReg
  have hmReg := mrgStep 120 2 122 (h520 0 120) rfl (by decide) hmReg
  have hmReg := mrgStep 122 6 128 (h520 0 122) rfl (by decide) hmReg
  have hmReg := mrgStep 128 1 129 (h520 0 128) rfl (by decide) hmReg
  have hmReg := mrgStep 129 7 136 (h520 0 129) rfl (by decide) hmReg
  have hmReg := mrgStep 136 4 140 (h520 0 136) rfl (by decide) hmReg
  have hmReg := mrgStep 140 4 144 (h520 0 140) rfl (by decide) hmReg
  have hmReg := mrgStep 144 16 160 (h520 0 144) rfl (by decide) hmReg
  have hmReg := mrgStep 160 8 168 (h520 0 160) rfl (by decide) hmReg
  obtain ⟨tail168, htail168L, hm2⟩ := region_sep_elim hmReg
  refine ⟨slack520 ++ tail168, by simp [htail168L]; omega, ?_⟩
  have hp520 : scrPtr + 520#64 =
      scrPtr + BitVec.ofNat 64 expected.length + BitVec.ofNat 64 slack520.length := by
    rw [ptr_add_ofNat_assoc, hsl]
  rw [hp520] at hm2
  have hm3 : ((Eq (expected.At scrPtr) ⋆
    (Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
      Eq (tail168.At (scrPtr + BitVec.ofNat 64 expected.length +
        BitVec.ofNat 64 slack520.length)))) ⋆ R) m := by framecalc using hm2
  rwa [← eq_append_At (scrPtr + BitVec.ofNat 64 expected.length) slack520 tail168 (by omega),
    ← eq_append_At scrPtr expected (slack520 ++ tail168)
      (by simp [List.length_append, htail168L]; omega)] at hm3

private theorem merge_take_succ_At (p : BitVec 64) (bs : List UInt8) (i : Nat)
    (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    (Eq ((bs.take i).At p) ⋆ Eq ([bs[i]].At (p + BitVec.ofNat 64 i))) =
      Eq ((bs.take (i + 1)).At p) := by
  have hlen : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  rw [show p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (bs.take i).length by rw [hlen],
    ← eq_append_At p (bs.take i) [bs[i]] (by rw [hlen, List.length_singleton]; omega),
    List.take_succ_eq_append_getElem hi]

private def cbsGetU8DropSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 8) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧ 1 ≤ bs.length ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i8) outPtr out0 ⋆ R) m ∧
      ∀ m', (Eq (({ data := cbs.data + 1#64, len := cbs.len - 1#64 } : CBS).At cbsPtr) ⋆
        Eq ((bs.take 1).At cbs.data) ⋆ Eq ((bs.drop 1).At (cbs.data + 1#64)) ⋆
        cell (t := i8) outPtr (bs.getD 0 0).toBitVec ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbsGetU8Drop {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u8" cbsGetU8DropSpec := by
  have hbase := h.has (e := ⟨"CBS_get_u8", [i64, i64], [i32], cbsGetU8Spec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, h1, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, bs, out0, R, hlen, hm, ?_⟩
  simp only [h1, ↓reduceDIte]; intro m' hm'; apply hQ
  have hsplit : Eq (bs.At cbs.data) =
      (Eq ((bs.take 1).At cbs.data) ⋆ Eq ((bs.drop 1).At (cbs.data + 1#64))) := by
    have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
    have ht1 : (bs.take 1).length = 1 := List.length_take_of_le h1
    conv => lhs; rw [← List.take_append_drop 1 bs]
    rw [eq_append_At cbs.data _ _
      (by simp only [List.length_take_of_le h1, List.length_drop]; omega), ht1]
  have hgd : bs.getD 0 0 = bs[0]'(by omega) := getD_eq_getElem bs 0 0 (by omega)
  rw [hsplit] at hm'; rw [hgd]; framecalc using hm'

private def cbsGetU16AdvSpec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 16) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧ 2 ≤ bs.length ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i16) outPtr out0 ⋆ R) m ∧
    let v := decodeU16BE (bs.getD 0 0) (bs.getD 1 0)
    ∀ m', (Eq (({ data := cbs.data + 2#64, len := cbs.len - 2#64 } : CBS).At cbsPtr) ⋆
      Eq ((bs.take 2).At cbs.data) ⋆ Eq ((bs.drop 2).At (cbs.data + 2#64)) ⋆
      cell (t := i16) outPtr (BitVec.ofNat 16 v) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbsGetU16Adv {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u16" cbsGetU16AdvSpec := by
  have hbase := h.has (e := ⟨"CBS_get_u16", [i64, i64], [i32], cbsGetU16Spec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, h2, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, bs, out0, R, hlen, hm, ?_⟩
  simp only [h2, ↓reduceDIte]; intro m' hm'; apply hQ
  have hsplit : Eq (bs.At cbs.data) =
      (Eq ((bs.take 2).At cbs.data) ⋆ Eq ((bs.drop 2).At (cbs.data + 2#64))) := by
    have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
    have ht2 : (bs.take 2).length = 2 := List.length_take_of_le h2
    conv => lhs; rw [← List.take_append_drop 2 bs]
    rw [eq_append_At cbs.data _ _
      (by simp only [List.length_take_of_le h2, List.length_drop]; omega), ht2]
  have hg0 : bs.getD 0 0 = bs[0]'(by omega) := getD_eq_getElem bs 0 0 (by omega)
  have hg1 : bs.getD 1 0 = bs[1]'(by omega) := getD_eq_getElem bs 0 1 (by omega)
  dsimp only at hQ ⊢; rw [hsplit] at hm'; rw [hg0, hg1]; framecalc using hm'

private def cbsGetU24AdvSpec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 32) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧ 3 ≤ bs.length ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr out0 ⋆ R) m ∧
    let v := decodeU24BE (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0)
    ∀ m', (Eq (({ data := cbs.data + 3#64, len := cbs.len - 3#64 } : CBS).At cbsPtr) ⋆
      Eq ((bs.take 3).At cbs.data) ⋆ Eq ((bs.drop 3).At (cbs.data + 3#64)) ⋆
      cell (t := i32) outPtr (BitVec.ofNat 32 v) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbsGetU24Adv {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u24" cbsGetU24AdvSpec := by
  have hbase := h.has (e := ⟨"CBS_get_u24", [i64, i64], [i32], cbsGetU24Spec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, h3, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, bs, out0, R, hlen, hm, ?_⟩
  simp only [h3, ↓reduceDIte]; intro m' hm'; apply hQ
  have hsplit : Eq (bs.At cbs.data) =
      (Eq ((bs.take 3).At cbs.data) ⋆ Eq ((bs.drop 3).At (cbs.data + 3#64))) := by
    have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
    have ht3 : (bs.take 3).length = 3 := List.length_take_of_le h3
    conv => lhs; rw [← List.take_append_drop 3 bs]
    rw [eq_append_At cbs.data _ _
      (by simp only [List.length_take_of_le h3, List.length_drop]; omega), ht3]
  have hg0 : bs.getD 0 0 = bs[0]'(by omega) := getD_eq_getElem bs 0 0 (by omega)
  have hg1 : bs.getD 1 0 = bs[1]'(by omega) := getD_eq_getElem bs 0 1 (by omega)
  have hg2 : bs.getD 2 0 = bs[2]'(by omega) := getD_eq_getElem bs 0 2 (by omega)
  dsimp only at hQ ⊢; rw [hsplit] at hm'; rw [hg0, hg1, hg2]; framecalc using hm'

private def cbsGetU32OkSpec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 32) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧ 4 ≤ bs.length ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr out0 ⋆ R) m ∧
    let v := decodeU32BE (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
    ∀ m', (Eq (({ data := cbs.data + 4#64, len := cbs.len - 4#64 } : CBS).At cbsPtr) ⋆
      Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr (BitVec.ofNat 32 v) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbsGetU32Ok {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u32" cbsGetU32OkSpec := by
  have hbase := h.has (e := ⟨"CBS_get_u32", [i64, i64], [i32], cbsGetU32Spec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, h4, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, bs, out0, R, hlen, hm, ?_⟩
  simp only [h4, ↓reduceDIte]
  have hg0 : bs.getD 0 0 = bs[0]'(by omega) := getD_eq_getElem bs 0 0 (by omega)
  have hg1 : bs.getD 1 0 = bs[1]'(by omega) := getD_eq_getElem bs 0 1 (by omega)
  have hg2 : bs.getD 2 0 = bs[2]'(by omega) := getD_eq_getElem bs 0 2 (by omega)
  have hg3 : bs.getD 3 0 = bs[3]'(by omega) := getD_eq_getElem bs 0 3 (by omega)
  dsimp only at hQ ⊢; rw [← hg0, ← hg1, ← hg2, ← hg3]; exact hQ

private def cbsGetBytesAdvSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbsPtr, outPtr, len, ()) m Q _ =>
  ∃ (cbs out0 : CBS) (pfx rest : List UInt8) (R : Mem 64 → Prop),
    pfx.length = len.toNat ∧ pfx.length + rest.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ Eq ((pfx ++ rest).At cbs.data) ⋆ R) m ∧
    ∀ m', (Eq (({ data := cbs.data + len, len := cbs.len - len } : CBS).At cbsPtr) ⋆
      Eq (({ data := cbs.data, len := len } : CBS).At outPtr) ⋆
      Eq (pfx.At cbs.data) ⋆ Eq (rest.At (cbs.data + len)) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbsGetBytesAdv {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_bytes" cbsGetBytesAdvSpec := by
  have hbase := h.has (e := ⟨"CBS_get_bytes", [i64, i64, i64], [i32], cbsGetBytesSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, len, ⟨⟩⟩ m Q X ⟨cbs, out0, pfx, rest, R, hpfx, hlen, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, out0, pfx ++ rest, R, by simp [hlen], hm, ?_⟩
  rw [ite_eq_left (by simp; omega)]; intro m' hm'; apply hQ
  have hsplit : Eq ((pfx ++ rest).At cbs.data) = (Eq (pfx.At cbs.data) ⋆
    Eq (rest.At (cbs.data + len))) := by
    rw [eq_append_At cbs.data pfx rest (by have := cbs.len.isLt; omega), hpfx, BitVec.ofNat_toNat]
    simp
  rw [hsplit] at hm'; framecalc using hm'

private def cbsGetU8LenPrefixedAdvSpec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs out0 : CBS) (sub rest : List UInt8) (R : Mem 64 → Prop),
    sub.length < 256 ∧ 1 + sub.length + rest.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆
      Eq ((UInt8.ofNat sub.length :: (sub ++ rest)).At cbs.data) ⋆ R) m ∧
    ∀ m', (Eq (({ data := cbs.data + BitVec.ofNat 64 (1 + sub.length),
                  len := cbs.len - BitVec.ofNat 64 (1 + sub.length) } : CBS).At cbsPtr) ⋆
      Eq (({ data := cbs.data + 1#64, len := BitVec.ofNat 64 sub.length } : CBS).At outPtr) ⋆
      Eq ([UInt8.ofNat sub.length].At cbs.data) ⋆ Eq (sub.At (cbs.data + 1#64)) ⋆
      Eq (rest.At (cbs.data + BitVec.ofNat 64 (1 + sub.length))) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbsGetU8LenPrefixedAdv {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u8_length_prefixed" cbsGetU8LenPrefixedAdvSpec := by
  have hbase := h.has
    (e := ⟨"CBS_get_u8_length_prefixed", [i64, i64], [i32], cbsGetU8LenPrefixedSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, sub, rest, R, hlt, hlen, hm, hQ⟩
  refine hbase _ m Q X ⟨cbs, out0, UInt8.ofNat sub.length :: (sub ++ rest), R,
    by simp only [List.length_cons, List.length_append]; omega, hm, ?_⟩
  have hsub : (UInt8.ofNat sub.length).toNat = sub.length := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have hcond : 1 ≤ (UInt8.ofNat sub.length :: (sub ++ rest)).length ∧
      1 + ((UInt8.ofNat sub.length :: (sub ++ rest)).getD 0 0).toNat ≤
        (UInt8.ofNat sub.length :: (sub ++ rest)).length := by simp [List.getD, hsub]; omega
  rw [ite_eq_left hcond]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
  rw [hsub]; intro m' hm'; apply hQ
  have hsplit : Eq ((UInt8.ofNat sub.length :: (sub ++ rest)).At cbs.data) =
      (Eq ([UInt8.ofNat sub.length].At cbs.data) ⋆ Eq (sub.At (cbs.data + 1#64)) ⋆
        Eq (rest.At (cbs.data + BitVec.ofNat 64 (1 + sub.length)))) := by
    have hfit : 1 + sub.length + rest.length ≤ 2 ^ 64 := by have := cbs.len.isLt; omega
    rw [show UInt8.ofNat sub.length :: (sub ++ rest) = [UInt8.ofNat sub.length] ++ (sub ++ rest)
      from rfl,
      eq_append_At cbs.data _ (sub ++ rest) (by simp; omega), List.length_singleton,
      eq_append_At (cbs.data + 1#64) sub rest (by omega), ptr_add_ofNat_assoc]
    simp only [sep_assoc]
  rw [hsplit] at hm'; framecalc using hm'

private def cbsGetU16LenPrefixedAdvSpec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs out0 : CBS) (sub rest : List UInt8) (R : Mem 64 → Prop),
    sub.length < 65536 ∧ 2 + sub.length + rest.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆
      Eq ((encodeU16BE sub.length ++ sub ++ rest).At cbs.data) ⋆ R) m ∧
    ∀ m', (Eq (({ data := cbs.data + BitVec.ofNat 64 (2 + sub.length),
                  len := cbs.len - BitVec.ofNat 64 (2 + sub.length) } : CBS).At cbsPtr) ⋆
      Eq (({ data := cbs.data + 2#64, len := BitVec.ofNat 64 sub.length } : CBS).At outPtr) ⋆
      Eq ((encodeU16BE sub.length).At cbs.data) ⋆ Eq (sub.At (cbs.data + 2#64)) ⋆
      Eq (rest.At (cbs.data + BitVec.ofNat 64 (2 + sub.length))) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbsGetU16LenPrefixedAdv {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_get_u16_length_prefixed" cbsGetU16LenPrefixedAdvSpec := by
  have hbase := h.has
    (e := ⟨"CBS_get_u16_length_prefixed", [i64, i64], [i32], cbsGetU16LenPrefixedSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, sub, rest, R, hlt, hlen, hm, hQ⟩
  let bs := encodeU16BE sub.length ++ sub ++ rest
  have hbsLen : bs.length = cbs.len.toNat := by simp [bs, encodeU16BE, List.length_append]; omega
  have hdec : decodeU16BE (bs.getD 0 0) (bs.getD 1 0) = sub.length := by
    simp only [bs, encodeU16BE, List.cons_append, List.nil_append, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, decodeU16BE,
      UInt8.toNat_ofNat', Nat.mod_mod]; omega
  refine hbase _ m Q X ⟨cbs, out0, bs, R, hbsLen, hm, ?_⟩
  have hcond : 2 ≤ bs.length ∧ 2 + decodeU16BE (bs.getD 0 0) (bs.getD 1 0) ≤ bs.length := by
    rw [hdec]; simp [bs, encodeU16BE]; omega
  rw [ite_eq_left hcond]; dsimp only; rw [hdec]; intro m' hm'; apply hQ
  have hsplit : Eq (bs.At cbs.data) = (Eq ((encodeU16BE sub.length).At cbs.data) ⋆
      Eq (sub.At (cbs.data + 2#64)) ⋆
        Eq (rest.At (cbs.data + BitVec.ofNat 64 (2 + sub.length)))) := by
    have hfit : 2 + sub.length + rest.length ≤ 2 ^ 64 := by have := cbs.len.isLt; omega
    have hlenE : (encodeU16BE sub.length).length = 2 := by simp [encodeU16BE]
    rw [show bs = encodeU16BE sub.length ++ (sub ++ rest) from by simp only [bs, List.append_assoc],
      eq_append_At cbs.data _ (sub ++ rest) (by rw [hlenE, List.length_append]; omega), hlenE,
      eq_append_At (cbs.data + 2#64) sub rest (by omega), ptr_add_ofNat_assoc]
    simp only [sep_assoc]
  rw [hsplit] at hm'; framecalc using hm'

private def IsWrite (buf' buf pfx : List UInt8) (pos : Nat) : Prop :=
  buf' = buf.take pos ++ pfx ++ buf.drop (pos + pfx.length)

private def cbbAddU8OkSpec : Spec [i64, i8] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (bufBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbbCap.toNat ∧ cbbLen.toNat + 1 ≤ cbbCap.toNat ∧
    (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
      Eq (bufBs.At cbbBuf) ⋆ R) m ∧
    ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
      IsWrite bufBs' bufBs [UInt8.ofNat v.toNat] cbbLen.toNat →
      ∀ m', (Eq (({ buf := cbbBuf, len := cbbLen + 1#64, cap := cbbCap } : CBB).At cbbPtr) ⋆
        Eq (bufBs'.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbbAddU8Ok {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u8" cbbAddU8OkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u8", [i64, i8], [i32], cbbAddU8Spec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X ⟨cbbBuf, cbbLen, cbbCap, bufBs, R, hlen, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨⟨cbbBuf, cbbLen, cbbCap⟩, bufBs, R, hlen, hm, ?_⟩
  rw [ite_eq_left hok]; dsimp only; intro m' hm'
  exact hQ _ (hlen ▸ length_splice_eq bufBs _ cbbLen.toNat (by simp; omega)) rfl m' hm'

private def cbbAddU16OkSpec : Spec [i64, i16] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (bufBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbbCap.toNat ∧ cbbLen.toNat + 2 ≤ cbbCap.toNat ∧
    (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
      Eq (bufBs.At cbbBuf) ⋆ R) m ∧
    ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
      IsWrite bufBs' bufBs (encodeU16BE v.toNat) cbbLen.toNat →
      ∀ m', (Eq (({ buf := cbbBuf, len := cbbLen + 2#64, cap := cbbCap } : CBB).At cbbPtr) ⋆
        Eq (bufBs'.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbbAddU16Ok {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u16" cbbAddU16OkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u16", [i64, i16], [i32], cbbAddU16Spec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X ⟨cbbBuf, cbbLen, cbbCap, bufBs, R, hlen, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨⟨cbbBuf, cbbLen, cbbCap⟩, bufBs, R, hlen, hm, ?_⟩
  rw [ite_eq_left hok]; dsimp only; intro m' hm'
  exact hQ _ (hlen ▸ length_splice_eq bufBs _ cbbLen.toNat (by simp [encodeU16BE]; omega))
    rfl m' hm'

private def cbbAddU24OkSpec : Spec [i64, i32] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (bufBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbbCap.toNat ∧ v.toNat < 2 ^ 24 ∧ cbbLen.toNat + 3 ≤ cbbCap.toNat ∧
    (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
      Eq (bufBs.At cbbBuf) ⋆ R) m ∧
    ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
      IsWrite bufBs' bufBs (encodeU24BE v.toNat) cbbLen.toNat →
      ∀ m', (Eq (({ buf := cbbBuf, len := cbbLen + 3#64, cap := cbbCap } : CBB).At cbbPtr) ⋆
        Eq (bufBs'.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbbAddU24Ok {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u24" cbbAddU24OkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u24", [i64, i32], [i32], cbbAddU24Spec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X ⟨cbbBuf, cbbLen, cbbCap, bufBs, R, hlen, hv, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨⟨cbbBuf, cbbLen, cbbCap⟩, bufBs, R, hlen, hm, ?_⟩
  rw [ite_eq_left ⟨hv, hok⟩]; dsimp only; intro m' hm'
  exact hQ _ (hlen ▸ length_splice_eq bufBs _ cbbLen.toNat (by simp [encodeU24BE]; omega))
    rfl m' hm'

private def cbbAddBytesOkSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, dataPtr, len, ()) m Q _ =>
  ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (bufBs dataBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbbCap.toNat ∧ dataBs.length = len.toNat ∧
      cbbLen.toNat + len.toNat ≤ cbbCap.toNat ∧
    (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
      Eq (bufBs.At cbbBuf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m ∧
    ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
      IsWrite bufBs' bufBs dataBs cbbLen.toNat →
      ∀ m', (Eq (({ buf := cbbBuf, len := cbbLen + len, cap := cbbCap } : CBB).At cbbPtr) ⋆
        Eq (bufBs'.At cbbBuf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbbAddBytesOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_bytes" cbbAddBytesOkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_bytes", [i64, i64, i64], [i32], cbbAddBytesSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨cbbBuf, cbbLen, cbbCap, bufBs, dataBs, R, hbufL,
    hdataL, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨⟨cbbBuf, cbbLen, cbbCap⟩, bufBs, dataBs, R, hbufL, hdataL, hm, ?_⟩
  rw [ite_eq_left hok]; dsimp only; intro m' hm'
  exact hQ _ (hbufL ▸ length_splice_eq bufBs dataBs cbbLen.toNat (by omega)) rfl
    m' (by rw [hdataL]; exact hm')

private def cbbAddU8LPBytesOkSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, dataPtr, len, ()) m Q _ =>
  ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (bufBs dataBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbbCap.toNat ∧ dataBs.length = len.toNat ∧ len.toNat < 256 ∧
    cbbLen.toNat + 1 + len.toNat ≤ cbbCap.toNat ∧
    (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
      Eq (bufBs.At cbbBuf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m ∧
    ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
      IsWrite bufBs' bufBs ([UInt8.ofNat len.toNat] ++ dataBs) cbbLen.toNat →
      ∀ m', (Eq (({ buf := cbbBuf, len := cbbLen + 1#64 + len, cap := cbbCap } : CBB).At cbbPtr) ⋆
        Eq (bufBs'.At cbbBuf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbbAddU8LPBytesOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u8_length_prefixed_bytes" cbbAddU8LPBytesOkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u8_length_prefixed_bytes", [i64, i64, i64], [i32],
    cbbAddU8LenPrefixedBytesSpec, true⟩) (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, dataPtr, len, ⟨⟩⟩ m Q X
    ⟨cbbBuf, cbbLen, cbbCap, bufBs, dataBs, R, hbufL, hdataL, h256, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨⟨cbbBuf, cbbLen, cbbCap⟩, bufBs, dataBs, R, hbufL, hdataL, hm, ?_⟩
  rw [ite_eq_left ⟨h256, hok⟩]; dsimp only; intro m' hm'
  have hm'' : (Eq (({ buf := cbbBuf, len := cbbLen + 1#64 + len, cap := cbbCap } : CBB).At cbbPtr) ⋆
      Eq ((bufBs.take cbbLen.toNat ++ ([UInt8.ofNat len.toNat] ++ dataBs) ++
        bufBs.drop (cbbLen.toNat + ([UInt8.ofNat len.toNat] ++ dataBs).length)).At cbbBuf) ⋆
      Eq (dataBs.At dataPtr) ⋆ R) m' := by
    simpa only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, hdataL,
      Nat.add_assoc] using hm'
  exact hQ _ (hbufL ▸ length_splice_eq bufBs _ cbbLen.toNat (by simp [hdataL]; omega)) rfl m' hm''

private def cbbAddU8LPBeginOkSpec : Spec [i64, i64] [i32] := fun (cbbPtr, childPtr, ()) m Q _ =>
  ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (child0 : CBBChild) (bufBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbbCap.toNat ∧ cbbLen.toNat + 1 ≤ cbbCap.toNat ∧
    (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
      Eq (child0.At childPtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m ∧
    ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat → IsWrite bufBs' bufBs [0] cbbLen.toNat →
      ∀ m', (Eq (({ buf := cbbBuf, len := cbbLen + 1#64, cap := cbbCap } : CBB).At cbbPtr) ⋆
        Eq (({ len_off := cbbLen } : CBBChild).At childPtr) ⋆ Eq (bufBs'.At cbbBuf) ⋆ R) m' →
          Q (1#32, ()) m'

private theorem has_cbbAddU8LPBeginOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u8_length_prefixed_begin" cbbAddU8LPBeginOkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u8_length_prefixed_begin", [i64, i64], [i32],
    cbbAddU8LenPrefixedBeginSpec, true⟩) (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, childPtr, ⟨⟩⟩ m Q X ⟨cbbBuf, cbbLen, cbbCap, child0, bufBs, R, hlen, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨⟨cbbBuf, cbbLen, cbbCap⟩, child0, bufBs, R, hlen, hm, ?_⟩
  rw [ite_eq_left hok]; dsimp only; intro m' hm'
  exact hQ _ (hlen ▸ length_splice_eq bufBs [0] cbbLen.toNat (by simp; omega)) rfl m' hm'

private def cbbAddU8LPFinishOkSpec : Spec [i64, i64] [i32] := fun (cbbPtr, childPtr, ()) m Q _ =>
  ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (child : CBBChild) (bufBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbbCap.toNat ∧ child.len_off.toNat < cbbLen.toNat ∧ cbbLen.toNat ≤ cbbCap.toNat ∧
    cbbLen.toNat - child.len_off.toNat - 1 ≤ 255 ∧
    (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
      Eq (child.At childPtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m ∧
    ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
      IsWrite bufBs' bufBs [UInt8.ofNat (cbbLen.toNat - child.len_off.toNat - 1)]
        child.len_off.toNat →
      ∀ m', (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
        Eq (child.At childPtr) ⋆ Eq (bufBs'.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbbAddU8LPFinishOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u8_length_prefixed_finish" cbbAddU8LPFinishOkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u8_length_prefixed_finish", [i64, i64], [i32],
    cbbAddU8LenPrefixedFinishSpec, true⟩) (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, childPtr, ⟨⟩⟩ m Q X ⟨cbbBuf, cbbLen, cbbCap, child, bufBs, R, hlen, hlt, hcap,
    h255, hm, hQ⟩
  refine hbase _ m Q X ⟨⟨cbbBuf, cbbLen, cbbCap⟩, child, bufBs, R, hlen, hm, ?_⟩
  rw [ite_eq_left ⟨hlt, hcap, h255⟩]; dsimp only; intro m' hm'
  exact hQ _ (hlen ▸ length_splice_eq bufBs _ child.len_off.toNat (by simp; omega)) rfl m' hm'

private def cbbAddU16LPBeginOkSpec : Spec [i64, i64] [i32] := fun (cbbPtr, childPtr, ()) m Q _ =>
  ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (child0 : CBBChild) (bufBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbbCap.toNat ∧ cbbLen.toNat + 2 ≤ cbbCap.toNat ∧
    (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
      Eq (child0.At childPtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m ∧
    ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
      IsWrite bufBs' bufBs [0, 0] cbbLen.toNat →
      ∀ m', (Eq (({ buf := cbbBuf, len := cbbLen + 2#64, cap := cbbCap } : CBB).At cbbPtr) ⋆
        Eq (({ len_off := cbbLen } : CBBChild).At childPtr) ⋆ Eq (bufBs'.At cbbBuf) ⋆ R) m' →
          Q (1#32, ()) m'

private theorem has_cbbAddU16LPBeginOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u16_length_prefixed_begin" cbbAddU16LPBeginOkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u16_length_prefixed_begin", [i64, i64], [i32],
    cbbAddU16LenPrefixedBeginSpec, true⟩) (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, childPtr, ⟨⟩⟩ m Q X ⟨cbbBuf, cbbLen, cbbCap, child0, bufBs, R, hlen, hok, hm, hQ⟩
  refine hbase _ m Q X ⟨⟨cbbBuf, cbbLen, cbbCap⟩, child0, bufBs, R, hlen, hm, ?_⟩
  rw [ite_eq_left hok]; dsimp only; intro m' hm'
  exact hQ _ (hlen ▸ length_splice_eq bufBs [0, 0] cbbLen.toNat (by simp; omega)) rfl m' hm'

private def cbbAddU16LPFinishOkSpec : Spec [i64, i64] [i32] := fun (cbbPtr, childPtr, ()) m Q _ =>
  ∃ (cbbBuf cbbLen cbbCap : BitVec 64) (child : CBBChild) (bufBs : List UInt8) (R : Mem 64 → Prop),
    bufBs.length = cbbCap.toNat ∧ child.len_off.toNat + 2 ≤ cbbLen.toNat ∧
      cbbLen.toNat ≤ cbbCap.toNat ∧
    cbbLen.toNat - child.len_off.toNat - 2 ≤ 65535 ∧
    (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
      Eq (child.At childPtr) ⋆ Eq (bufBs.At cbbBuf) ⋆ R) m ∧
    ∀ (bufBs' : List UInt8), bufBs'.length = cbbCap.toNat →
      IsWrite bufBs' bufBs (encodeU16BE (cbbLen.toNat - child.len_off.toNat - 2))
        child.len_off.toNat →
      ∀ m', (Eq (({ buf := cbbBuf, len := cbbLen, cap := cbbCap } : CBB).At cbbPtr) ⋆
        Eq (child.At childPtr) ⋆ Eq (bufBs'.At cbbBuf) ⋆ R) m' → Q (1#32, ()) m'

private theorem has_cbbAddU16LPFinishOk {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_add_u16_length_prefixed_finish" cbbAddU16LPFinishOkSpec := by
  have hbase := h.has (e := ⟨"CBB_add_u16_length_prefixed_finish", [i64, i64], [i32],
    cbbAddU16LenPrefixedFinishSpec, true⟩) (by simp [cbsCbbTable]) (by xfree)
  rintro ⟨cbbPtr, childPtr, ⟨⟩⟩ m Q X ⟨cbbBuf, cbbLen, cbbCap, child, bufBs, R, hlen, hle, hcap,
    h65, hm, hQ⟩
  refine hbase _ m Q X ⟨⟨cbbBuf, cbbLen, cbbCap⟩, child, bufBs, R, hlen, hm, ?_⟩
  rw [ite_eq_left ⟨hle, hcap, h65⟩]; dsimp only; intro m' hm'
  exact hQ _ (hlen ▸ length_splice_eq bufBs _ child.len_off.toNat (by simp [encodeU16BE]; omega))
    rfl m' hm'

private theorem has_cbbInitFixed {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_init_fixed" cbbInitFixedSpec :=
  h.has (e := ⟨"CBB_init_fixed", [i64, i64, i64], [i32], cbbInitFixedSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbbLen {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBB_len" cbbLenSpec :=
  h.has (e := ⟨"CBB_len", [i64], [i64], cbbLenSpec, true⟩) (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbsInit {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_init" cbsInitSpec :=
  h.has (e := ⟨"CBS_init", [i64, i64, i64], [], cbsInitSpec, true⟩)
    (by simp [cbsCbbTable]) (by xfree)

private theorem has_cbsLen {Γ : Env} (h : Γ.Sat cbsCbbTable) :
    Γ.Has "CBS_len" cbsLenSpec :=
  h.has (e := ⟨"CBS_len", [i64], [i64], cbsLenSpec, true⟩) (by simp [cbsCbbTable]) (by xfree)

/-! ## 7. End-to-End `cbs_cbb_roundtrip_entry_wp` & `ModuleOk` -/

private theorem drop_pfx_app_drop (pfx buf : List UInt8) (k1 k2 : Nat)
    (hk : pfx.length = k1) (hle : k1 ≤ k2) :
    (pfx ++ buf.drop k1).drop k2 = buf.drop k2 := by
  rw [List.drop_append, List.drop_of_length_le (by omega : pfx.length ≤ k2),
    List.nil_append, hk, List.drop_drop, show k1 + (k2 - k1) = k2 by omega]

private theorem roundtrip_wire_shape (labelBs ctxBs buf0 : List UInt8)
    (_hbuf0 : buf0.length = 520) (hlab : labelBs.length ≤ 249) (hctx : ctxBs.length ≤ 255) :
    let hkdf := encodeHkdfLabel 32 labelBs ctxBs
    let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
    let L := labelBs.length
    let C := ctxBs.length
    let b0 := buf0.take 0 ++ [0, 0] ++ buf0.drop 2
    let b1 := b0.take 2 ++ encodeU16BE 32 ++ b0.drop 4
    let b2 := b1.take 4 ++ [0] ++ b1.drop 5
    let b3 := b2.take 5 ++ [0x74] ++ b2.drop 6
    let b4 := b3.take 6 ++ [0x6c] ++ b3.drop 7
    let b5 := b4.take 7 ++ [0x73] ++ b4.drop 8
    let b6 := b5.take 8 ++ [0x31] ++ b5.drop 9
    let b7 := b6.take 9 ++ [0x33] ++ b6.drop 10
    let b8 := b7.take 10 ++ [0x20] ++ b7.drop 11
    let b9 := b8.take 11 ++ labelBs ++ b8.drop (11 + L)
    let b10 := b9.take 4 ++ [UInt8.ofNat (6 + L)] ++ b9.drop 5
    let b11 := b10.take (11 + L) ++ ([UInt8.ofNat C] ++ ctxBs) ++ b10.drop (11 + L + 1 + C)
    let b12 := b11.take (12 + L + C) ++ encodeU24BE 0x010203 ++ b11.drop (12 + L + C + 3)
    let b13 := b12.take (15 + L + C) ++ [0x04] ++ b12.drop (15 + L + C + 1)
    let b14 := b13.take 0 ++ encodeU16BE (14 + L + C) ++ b13.drop 2
    b14 = expected ++ buf0.drop (16 + L + C) ∧
      expected.length = 16 + L + C ∧
      expected.length ≤ 520 ∧
      hkdf.length = 10 + L + C := by
  intro hkdf expected L C b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  have hhkdfL : hkdf.length = 10 + L + C := by
    simp [hkdf, encodeHkdfLabel, encodeU16BE, asciiBytes, L, C]; omega
  have hexpL : expected.length = 16 + L + C := by simp [expected, hhkdfL, encodeU16BE]; omega
  have hexp520 : expected.length ≤ 520 := by omega
  have hb0 : b0 = [0, 0] ++ buf0.drop 2 := by simp [b0]
  have hb1 : b1 = [0, 0] ++ encodeU16BE 32 ++ buf0.drop 4 := by simp [b1, hb0, encodeU16BE]
  have hb2 : b2 = [0, 0] ++ encodeU16BE 32 ++ [0] ++ buf0.drop 5 := by simp [b2, hb1, encodeU16BE]
  have hb8 : b8 = [0, 0] ++ encodeU16BE 32 ++ [0] ++ asciiBytes "tls13 " ++ buf0.drop 11 := by
    have htls : asciiBytes "tls13 " = [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] := by decide
    rw [htls]; simp only [b8, b7, b6, b5, b4, b3, hb2, encodeU16BE, List.cons_append,
      List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_drop]
  have hb9len : ([0, 0] ++ encodeU16BE 32 ++ [0] ++ asciiBytes "tls13 ").length = 11 := by decide
  have hb9 : b9 = [0, 0] ++ encodeU16BE 32 ++ [0] ++ asciiBytes "tls13 " ++ labelBs ++
      buf0.drop (11 + L) := by
    let pfx9 := [0, 0] ++ encodeU16BE 32 ++ [0] ++ asciiBytes "tls13 "
    have hpfx9 : pfx9.length = 11 := hb9len
    have h1 : b8 = pfx9 ++ buf0.drop 11 := by simpa only [pfx9, List.append_assoc] using hb8
    dsimp only [b9]; rw [h1, List.take_left' hpfx9, drop_pfx_app_drop pfx9 buf0 11 (11 + L) hpfx9
      (by omega)]
  have hb10 : b10 = [0, 0] ++ encodeU16BE 32 ++ [UInt8.ofNat (6 + L)] ++
      asciiBytes "tls13 " ++ labelBs ++ buf0.drop (11 + L) := by
    have hpre : ([0, 0] ++ encodeU16BE 32).length = 4 := by decide
    have h1 : b9 = ([0, 0] ++ encodeU16BE 32) ++ ([0] ++ (asciiBytes "tls13 " ++ labelBs ++
        buf0.drop (11 + L))) := by simpa only [List.append_assoc] using hb9
    dsimp only [b10]; rw [h1, List.take_left' hpre, show (5 : Nat) = 4 + 1 by decide,
      ← List.drop_drop, List.drop_left' hpre]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.append_assoc]
  have hb11 : b11 = [0, 0] ++ encodeU16BE 32 ++ [UInt8.ofNat (6 + L)] ++
      asciiBytes "tls13 " ++ labelBs ++ [UInt8.ofNat C] ++ ctxBs ++ buf0.drop (12 + L + C) := by
    let pfx11 := [0, 0] ++ encodeU16BE 32 ++ [UInt8.ofNat (6 + L)] ++
      asciiBytes "tls13 " ++ labelBs
    have hpfx11 : pfx11.length = 11 + L := by simp [pfx11, encodeU16BE, asciiBytes, L]; omega
    have h1 : b10 = pfx11 ++ buf0.drop (11 + L) := by
      simpa only [pfx11, List.append_assoc] using hb10
    dsimp only [b11]; rw [h1, List.take_left' hpfx11, drop_pfx_app_drop pfx11 buf0 (11 + L)
      (11 + L + 1 + C) hpfx11 (by omega), show 11 + L + 1 + C = 12 + L + C by omega]
    simp only [pfx11, List.append_assoc, List.cons_append, List.nil_append]
  have hb12 : b12 = [0, 0] ++ encodeU16BE 32 ++ [UInt8.ofNat (6 + L)] ++ asciiBytes "tls13 " ++
      labelBs ++ [UInt8.ofNat C] ++ ctxBs ++ [0x01, 0x02, 0x03] ++ buf0.drop (15 + L + C) := by
    let pfx12 := [0, 0] ++ encodeU16BE 32 ++ [UInt8.ofNat (6 + L)] ++
      asciiBytes "tls13 " ++ labelBs ++ [UInt8.ofNat C] ++ ctxBs
    have hpfx12 : pfx12.length = 12 + L + C := by simp [pfx12, encodeU16BE, asciiBytes, L, C]; omega
    have h1 : b11 = pfx12 ++ buf0.drop (12 + L + C) := by
      simpa only [pfx12, List.append_assoc] using hb11
    dsimp only [b12]; rw [h1, List.take_left' hpfx12, drop_pfx_app_drop pfx12 buf0 (12 + L + C)
      (12 + L + C + 3) hpfx12 (by omega), show 12 + L + C + 3 = 15 + L + C by omega]
    have he24 : encodeU24BE 0x010203 = [0x01, 0x02, 0x03] := (by decide); rw [he24]
  have hb13 : b13 = [0, 0] ++ hkdf ++ [0x01, 0x02, 0x03, 0x04] ++ buf0.drop (16 + L + C) := by
    let pfx13 := [0, 0] ++ encodeU16BE 32 ++ [UInt8.ofNat (6 + L)] ++
      asciiBytes "tls13 " ++ labelBs ++ [UInt8.ofNat C] ++ ctxBs ++ [0x01, 0x02, 0x03]
    have hpfx13 : pfx13.length = 15 + L + C := by simp [pfx13, encodeU16BE, asciiBytes, L, C]; omega
    have h1 : b12 = pfx13 ++ buf0.drop (15 + L + C) := by
      simpa only [pfx13, List.append_assoc] using hb12
    dsimp only [b13]; rw [h1, List.take_left' hpfx13, drop_pfx_app_drop pfx13 buf0 (15 + L + C)
      (15 + L + C + 1) hpfx13 (by omega), show 15 + L + C + 1 = 16 + L + C by omega]
    simp only [pfx13, hkdf, encodeHkdfLabel, List.append_assoc, List.cons_append, List.nil_append,
      L, C]
  have hb14 : b14 = expected ++ buf0.drop (16 + L + C) := by
    dsimp only [b14]; rw [hb13]; simp only [List.take_zero, List.nil_append, List.cons_append,
      List.drop_succ_cons, List.drop_zero, expected, show hkdf.length + 4 = 14 + L + C by omega,
      List.append_assoc]
  exact ⟨hb14, hexpL, hexp520, hhkdfL⟩

private theorem roundtrip_wire_of_isWrite (labelBs ctxBs buf0
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : List UInt8)
    (hbuf0 : buf0.length = 520) (hlab : labelBs.length ≤ 249) (hctx : ctxBs.length ≤ 255)
    (hw0 : IsWrite b0 buf0 [0, 0] 0) (hw1 : IsWrite b1 b0 (encodeU16BE 32) 2)
    (hw2 : IsWrite b2 b1 [0] 4) (hw3 : IsWrite b3 b2 [0x74] 5) (hw4 : IsWrite b4 b3 [0x6c] 6)
    (hw5 : IsWrite b5 b4 [0x73] 7) (hw6 : IsWrite b6 b5 [0x31] 8) (hw7 : IsWrite b7 b6 [0x33] 9)
    (hw8 : IsWrite b8 b7 [0x20] 10) (hw9 : IsWrite b9 b8 labelBs 11)
    (hw10 : IsWrite b10 b9 [UInt8.ofNat (6 + labelBs.length)] 4)
    (hw11 : IsWrite b11 b10 ([UInt8.ofNat ctxBs.length] ++ ctxBs) (11 + labelBs.length))
    (hw12 : IsWrite b12 b11 (encodeU24BE 0x010203) (12 + labelBs.length + ctxBs.length))
    (hw13 : IsWrite b13 b12 [0x04] (15 + labelBs.length + ctxBs.length))
    (hw14 : IsWrite b14 b13 (encodeU16BE (14 + labelBs.length + ctxBs.length)) 0) :
    let hkdf := encodeHkdfLabel 32 labelBs ctxBs
    let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
    b14 = expected ++ buf0.drop (16 + labelBs.length + ctxBs.length) := by
  dsimp only [IsWrite] at hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10 hw11 hw12 hw13 hw14
  have hl2 : ∀ n, (encodeU16BE n).length = 2 := fun _ => rfl
  have hl3 : ∀ n, (encodeU24BE n).length = 3 := fun _ => rfl
  simp only [List.length_cons, List.length_nil, List.length_append, hl2, hl3, Nat.zero_add,
    Nat.add_assoc] at *
  subst b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0
  simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc] using
    (roundtrip_wire_shape labelBs ctxBs buf0 hbuf0 hlab hctx).1

@[reducible] private def cbbGuard (fn : String) (as : List Ty) (args : Tup (Arg Val) as)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call fn (bs := [i32]) args fun p =>
    Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm 0)) fun p =>
    Expr.jnz (Arg.var p.fst) k (Expr.ret (Arg.imm 0, ()))

@[reducible] private def addU8Call (cbbPtr : Val i64) (imm : BitVec 32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op1 (.trunc 32 8) (Arg.imm imm)) fun p =>
    cbbGuard "CBB_add_u8" [i64, i8] (Arg.var cbbPtr, Arg.var p.fst, ()) k

private def roundtripCbbRest (scrPtr labelPtr labelLen ctxPtr ctxLen : Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let cbb := scrPtr + 520#64
  let fc := scrPtr + 544#64
  let lc := scrPtr + 552#64
  cbbGuard "CBB_init_fixed" [i64, i64, i64] (Arg.var cbb, Arg.var scrPtr, Arg.imm 520, ()) <|
  cbbGuard "CBB_add_u16_length_prefixed_begin" [i64, i64] (Arg.var cbb, Arg.var fc, ()) <|
  Expr.let_ (op1 (.trunc 32 16) (Arg.imm 32)) fun p =>
  cbbGuard "CBB_add_u16" [i64, i16] (Arg.var cbb, Arg.var p.fst, ()) <|
  cbbGuard "CBB_add_u8_length_prefixed_begin" [i64, i64] (Arg.var cbb, Arg.var lc, ()) <|
  addU8Call cbb 0x74#32 <| addU8Call cbb 0x6c#32 <| addU8Call cbb 0x73#32 <|
  addU8Call cbb 0x31#32 <| addU8Call cbb 0x33#32 <| addU8Call cbb 0x20#32 <|
  cbbGuard "CBB_add_bytes" [i64, i64, i64] (Arg.var cbb, Arg.var labelPtr, Arg.var labelLen, ()) <|
  cbbGuard "CBB_add_u8_length_prefixed_finish" [i64, i64] (Arg.var cbb, Arg.var lc, ()) <|
  cbbGuard "CBB_add_u8_length_prefixed_bytes" [i64, i64, i64]
    (Arg.var cbb, Arg.var ctxPtr, Arg.var ctxLen, ()) <|
  cbbGuard "CBB_add_u24" [i64, i32] (Arg.var cbb, Arg.imm 0x010203#32, ()) <|
  addU8Call cbb 0x04#32 <|
  cbbGuard "CBB_add_u16_length_prefixed_finish" [i64, i64] (Arg.var cbb, Arg.var fc, ()) <|
  Expr.call "CBB_len" (as := [i64]) (bs := [i64]) (Arg.var cbb, ()) k

private theorem roundtrip_cbb_phase_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable)
    (scrPtr labelPtr labelLen ctxPtr ctxLen : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (k : Tup Val [i64] → Expr Val Cont [i64]) (buf0 labelBs ctxBs : List UInt8)
    (cbb0 : CBB) (fc0 lc0 : CBBChild) (padCbb : Mem 64 → Prop) (hbuf0L : buf0.length = 520)
    (hlabL : labelBs.length = labelLen.toNat) (hctxL : ctxBs.length = ctxLen.toNat)
    (hlab249 : labelBs.length ≤ 249) (hctx255 : ctxBs.length ≤ 255)
    (hm : (Eq (buf0.At scrPtr) ⋆ Eq (cbb0.At (scrPtr + 520#64)) ⋆ Eq (fc0.At (scrPtr + 544#64)) ⋆
      Eq (lc0.At (scrPtr + 552#64)) ⋆ Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ padCbb) m)
    (hk : let hkdf := encodeHkdfLabel 32 labelBs ctxBs
      let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
      let slack520 := buf0.drop (16 + labelBs.length + ctxBs.length)
      ∀ m', (Eq ((expected ++ slack520).At scrPtr) ⋆
        Eq (({ buf := scrPtr, len := BitVec.ofNat 64 expected.length, cap := 520#64 } : CBB).At
          (scrPtr + 520#64)) ⋆
        Eq (({ len_off := 0#64 } : CBBChild).At (scrPtr + 544#64)) ⋆
        Eq (({ len_off := 4#64 } : CBBChild).At (scrPtr + 552#64)) ⋆
        Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ padCbb) m' →
        wp Γ Q X (k (BitVec.ofNat 64 expected.length, ())) m') :
    wp Γ Q X (roundtripCbbRest scrPtr labelPtr labelLen ctxPtr ctxLen k) m := by
  simp only [roundtripCbbRest, cbbGuard, addU8Call]
  sym =>
    fsteps; fcall (has_cbbInitFixed hSat)
    fsteps; fcall (has_cbbAddU16LPBeginOk hSat); ftactic => rename_i b0 _ hw0 _
    fsteps; fcall (has_cbbAddU16Ok hSat); ftactic => rename_i b1 _ hw1 _
    fsteps; fcall (has_cbbAddU8LPBeginOk hSat); ftactic => rename_i b2 _ hw2 _
    fsteps; fcall (has_cbbAddU8Ok hSat); ftactic => rename_i b3 _ hw3 _
    fsteps; fcall (has_cbbAddU8Ok hSat); ftactic => rename_i b4 _ hw4 _
    fsteps; fcall (has_cbbAddU8Ok hSat); ftactic => rename_i b5 _ hw5 _
    fsteps; fcall (has_cbbAddU8Ok hSat); ftactic => rename_i b6 _ hw6 _
    fsteps; fcall (has_cbbAddU8Ok hSat); ftactic => rename_i b7 _ hw7 _
    fsteps; fcall (has_cbbAddU8Ok hSat); ftactic => rename_i b8 _ hw8 _
    fsteps; fcall (has_cbbAddBytesOk hSat); ftactic => rename_i b9 _ hw9 _
    fsteps; fcall (has_cbbAddU8LPFinishOk hSat); ftactic => rename_i b10 _ hw10 _
    fsteps; fcall (has_cbbAddU8LPBytesOk hSat); ftactic => rename_i b11 _ hw11 _
    fsteps; fcall (has_cbbAddU24Ok hSat); ftactic => rename_i b12 _ hw12 _
    fsteps; fcall (has_cbbAddU8Ok hSat); ftactic => rename_i b13 _ hw13 _
    fsteps; fcall (has_cbbAddU16LPFinishOk hSat); ftactic => rename_i b14 _ hw14 m14
    fsteps; fcall (has_cbbLen hSat)
    tactic =>
      let hkdf := encodeHkdfLabel 32 labelBs ctxBs
      let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
      let slack520 := buf0.drop (16 + labelBs.length + ctxBs.length)
      have hhkdfL : hkdf.length = 10 + labelBs.length + ctxBs.length := by
        simp [hkdf, encodeHkdfLabel, encodeU16BE, asciiBytes]; omega
      have hexpL : expected.length = 16 + labelBs.length + ctxBs.length := by
        simp [expected, hhkdfL, encodeU16BE]; omega
      have h11 : (0#64 + 2#64 + 2#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 +
          1#64 + 1#64 : BitVec 64) = 11#64 := rfl
      have h4 : (0#64 + 2#64 + 2#64 : BitVec 64) = 4#64 := rfl
      have h11L : (11#64 + labelLen).toNat = 11 + labelBs.length := by bv_omega
      have h12LC : (11#64 + labelLen + 1#64 + ctxLen).toNat = 12 + labelBs.length + ctxBs.length :=
        by bv_omega
      have h15LC : (11#64 + labelLen + 1#64 + ctxLen + 3#64).toNat =
          15 + labelBs.length + ctxBs.length := by bv_omega
      have h16LC : (11#64 + labelLen + 1#64 + ctxLen + 3#64 + 1#64).toNat =
          16 + labelBs.length + ctxBs.length := by bv_omega
      have hw10' : IsWrite b10 b9 [UInt8.ofNat (6 + labelBs.length)] 4 := by
        rw [h11, h4, h11L] at hw10; rwa [show (4#64 : BitVec 64).toNat = 4 from rfl,
          show 11 + labelBs.length - 4 - 1 = 6 + labelBs.length by omega] at hw10
      have hw11' : IsWrite b11 b10 ([UInt8.ofNat ctxBs.length] ++ ctxBs) (11 + labelBs.length) := by
        rw [h11, h11L, ← hctxL] at hw11; exact hw11
      have hw12' : IsWrite b12 b11 (encodeU24BE 0x010203) (12 + labelBs.length + ctxBs.length) := by
        rw [h11, h12LC] at hw12; exact hw12
      have hw13' : IsWrite b13 b12 [0x04] (15 + labelBs.length + ctxBs.length) := by
        rw [h11, h15LC] at hw13; exact hw13
      have hw14' : IsWrite b14 b13 (encodeU16BE (14 + labelBs.length + ctxBs.length)) 0 := by
        dsimp only at hw14; rw [h11, h16LC] at hw14
        rwa [show (0#64 : BitVec 64).toNat = 0 from rfl,
          show 16 + labelBs.length + ctxBs.length - 0 - 2 = 14 + labelBs.length + ctxBs.length by
            omega] at hw14
      have hwireEq : b14 = expected ++ slack520 :=
        roundtrip_wire_of_isWrite labelBs ctxBs buf0 b0 b1
        b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 hbuf0L hlab249 hctx255 hw0 hw1 hw2 hw3 hw4 hw5
        hw6 hw7 hw8 hw9 hw10' hw11' hw12' hw13' hw14'
      have htotL : (0#64 + 2#64 + 2#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 +
          labelLen + 1#64 + ctxLen + 3#64 + 1#64) = BitVec.ofNat 64 expected.length := by
        apply BitVec.eq_of_toNat_eq
        rw [h11, h16LC, hexpL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      dsimp only; rw [htotL]; rw [htotL, hwireEq, h4] at hm; dsimp only at hk hm
      exact hk m14 (by framecalc using hm)

@[reducible] private def cbsExpectByte (pfxCbs tmpU8 : Val i64) (imm : BitVec 32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cbbGuard "CBS_get_u8" [i64, i64] (Arg.var pfxCbs, Arg.var tmpU8, ()) <|
  Expr.load i8 (Arg.var tmpU8) fun ld =>
  Expr.let_ (op1 (.zext 8 32) (Arg.var ld)) fun p =>
  Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm imm)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) k

private def roundtripCbsHdr (scrPtr labelLen totalLen : Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let cbs := scrPtr + 560#64; let frame := scrPtr + 576#64; let fullLbl := scrPtr + 592#64
  let pfxCbs := scrPtr + 608#64; let gotOutLen := scrPtr + 640#64; let tmpU8 := scrPtr + 648#64
  Expr.call "CBS_init" (as := [i64, i64, i64]) (bs := [])
    (Arg.var cbs, Arg.var scrPtr, Arg.var totalLen, ()) fun _ =>
  cbbGuard "CBS_get_u16_length_prefixed" [i64, i64] (Arg.var cbs, Arg.var frame, ()) <|
  Expr.call "CBS_len" (as := [i64]) (bs := [i64]) (Arg.var cbs, ()) fun p =>
  Expr.let_ (op2 (.ne i64) (Arg.var p.fst) (Arg.imm 0#64)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <|
  cbbGuard "CBS_get_u16" [i64, i64] (Arg.var frame, Arg.var gotOutLen, ()) <|
  Expr.load i16 (Arg.var gotOutLen) fun ld =>
  Expr.let_ (op1 (.zext 16 32) (Arg.var ld)) fun p =>
  Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm 32#32)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <|
  cbbGuard "CBS_get_u8_length_prefixed" [i64, i64] (Arg.var frame, Arg.var fullLbl, ()) <|
  cbbGuard "CBS_get_bytes" [i64, i64, i64] (Arg.var fullLbl, Arg.var pfxCbs, Arg.imm 6#64, ()) <|
  cbsExpectByte pfxCbs tmpU8 0x74#32 <| cbsExpectByte pfxCbs tmpU8 0x6c#32 <|
  cbsExpectByte pfxCbs tmpU8 0x73#32 <| cbsExpectByte pfxCbs tmpU8 0x31#32 <|
  cbsExpectByte pfxCbs tmpU8 0x33#32 <| cbsExpectByte pfxCbs tmpU8 0x20#32 <|
  Expr.call "CBS_len" (as := [i64]) (bs := [i64]) (Arg.var fullLbl, ()) fun p =>
  Expr.let_ (op2 (.ne i64) (Arg.var p.fst) (Arg.var labelLen)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) k

private theorem roundtrip_cbs_hdr_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable)
    (scrPtr labelLen totalLen : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (k : Expr Val Cont [i64]) (labelBs ctxBs : List UInt8) (cbs0 frame0 fl0 pfx0 : CBS)
    (gol0 : BitVec 16) (tu80 : BitVec 8) (hdrRest : Mem 64 → Prop)
    (hlabL : labelBs.length = labelLen.toNat) (hlab249 : labelBs.length ≤ 249)
    (hctx255 : ctxBs.length ≤ 255)
    (htotLen : totalLen = BitVec.ofNat 64 (16 + labelBs.length + ctxBs.length))
    (hm : (Eq ((encodeU16BE (14 + labelBs.length + ctxBs.length) ++
        (encodeHkdfLabel 32 labelBs ctxBs ++ [0x01, 0x02, 0x03, 0x04])).At scrPtr) ⋆
      Eq (cbs0.At (scrPtr + 560#64)) ⋆ Eq (frame0.At (scrPtr + 576#64)) ⋆
      Eq (fl0.At (scrPtr + 592#64)) ⋆ Eq (pfx0.At (scrPtr + 608#64)) ⋆
      cell (t := i16) (scrPtr + 640#64) gol0 ⋆ cell (t := i8) (scrPtr + 648#64) tu80 ⋆
      hdrRest) m)
    (hk : let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
      let lblBase := scrPtr + 2#64 + 2#64 + 1#64 + 6#64
      let tailBase := scrPtr + 2#64 + 2#64 + BitVec.ofNat 64 (1 + (6 + labelBs.length))
      ∀ (cbs1 pfx1 : CBS) (m' : Mem 64),
        (Eq (labelBs.At lblBase) ⋆
          Eq (({ data := lblBase, len := labelLen } : CBS).At (scrPtr + 592#64)) ⋆
          cell (t := i8) (scrPtr + 648#64) 0x20#8 ⋆ Eq (cbs1.At (scrPtr + 560#64)) ⋆
          Eq (({ data := tailBase, len := BitVec.ofNat 64 ctxTail.length } : CBS).At
            (scrPtr + 576#64)) ⋆ Eq (pfx1.At (scrPtr + 608#64)) ⋆
          Eq ((encodeU16BE (14 + labelBs.length + ctxBs.length)).At scrPtr) ⋆
          Eq ((encodeU16BE 32).At (scrPtr + 2#64)) ⋆
          Eq ([UInt8.ofNat (6 + labelBs.length)].At (scrPtr + 2#64 + 2#64)) ⋆
          Eq ((asciiBytes "tls13 ").At (scrPtr + 2#64 + 2#64 + 1#64)) ⋆
          Eq (ctxTail.At tailBase) ⋆ cell (t := i16) (scrPtr + 640#64) 32#16 ⋆ hdrRest) m' →
        wp Γ Q X k m') :
    wp Γ Q X (roundtripCbsHdr scrPtr labelLen totalLen k) m := by
  let hkdf := encodeHkdfLabel 32 labelBs ctxBs; let body := hkdf ++ [0x01, 0x02, 0x03, 0x04]
  let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
  have hhkdfL : hkdf.length = 10 + labelBs.length + ctxBs.length := by
    simp [hkdf, encodeHkdfLabel, encodeU16BE, asciiBytes]; omega
  have hbodyL : body.length = 14 + labelBs.length + ctxBs.length := by
    simp only [body, List.length_append, List.length_cons, List.length_nil, hhkdfL]; omega
  have h6 : (asciiBytes "tls13 ").length = 6 := by decide
  have htls : asciiBytes "tls13 " = [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] := by decide
  have hlabLenEq : labelLen = BitVec.ofNat 64 labelBs.length :=
    BitVec.eq_of_toNat_eq (by simp [hlabL])
  have hm0 : (Eq ((encodeU16BE body.length ++ body ++ []).At scrPtr) ⋆
      Eq (cbs0.At (scrPtr + 560#64)) ⋆ Eq (frame0.At (scrPtr + 576#64)) ⋆
      Eq (fl0.At (scrPtr + 592#64)) ⋆ Eq (pfx0.At (scrPtr + 608#64)) ⋆
      cell (t := i16) (scrPtr + 640#64) gol0 ⋆ cell (t := i8) (scrPtr + 648#64) tu80 ⋆
      hdrRest) m := by rwa [hbodyL, List.append_nil]
  clear hm; simp only [roundtripCbsHdr, cbbGuard, cbsExpectByte]
  sym =>
    fsteps; fcall (has_cbsInit hSat) using hm0; fsteps; fcall (has_cbsGetU16LenPrefixedAdv hSat)
    ftactic =>
      have hzero : totalLen - BitVec.ofNat 64 (2 + body.length) = 0#64 := by
        rw [htotLen, hbodyL]; bv_omega
      rw [hzero] at hm
    fsteps; fcall (has_cbsLen hSat) using hm; fsteps
    ftactic =>
      have hbody01 : body.getD 0 0 = 0 ∧ body.getD 1 0 = 32 := by
        simp [body, hkdf, encodeHkdfLabel, encodeU16BE, List.getD]
      have hbodyDrop2 : body.drop 2 = UInt8.ofNat (asciiBytes "tls13 " ++ labelBs).length ::
          ((asciiBytes "tls13 " ++ labelBs) ++ ctxTail) := by
        simp only [body, hkdf, encodeHkdfLabel, encodeU16BE, ctxTail, List.length_append, h6,
          List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
      have hbodyTake2 : body.take 2 = encodeU16BE 32 := by
        simp [body, hkdf, encodeHkdfLabel, encodeU16BE]
      have hdec32 : decodeU16BE (body.getD 0 0) (body.getD 1 0) = 32 := by
        rw [hbody01.1, hbody01.2]; decide
    fcall (has_cbsGetU16Adv hSat); ftactic => rw [hdec32] at hm
    fsteps
    ftactic => rw [hbodyDrop2] at hm
    fcall (has_cbsGetU8LenPrefixedAdv hSat); fsteps
    ftactic =>
      have htlsL : (asciiBytes "tls13 " ++ labelBs) =
          [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] ++ labelBs := by rw [htls]
      rw [htlsL] at hm
    fcall (has_cbsGetBytesAdv hSat)
    fsteps; fcall (has_cbsGetU8Drop hSat); fsteps; fcall (has_cbsGetU8Drop hSat)
    fsteps; fcall (has_cbsGetU8Drop hSat); fsteps; fcall (has_cbsGetU8Drop hSat)
    fsteps; fcall (has_cbsGetU8Drop hSat); fsteps; fcall (has_cbsGetU8Drop hSat)
    fsteps; fcall (has_cbsLen hSat)
    ftactic =>
      dsimp only; rw [← htls] at hm
      have hflLen : BitVec.ofNat 64 ([0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] ++
          labelBs).length - 6#64 = labelLen := by
        rw [List.length_append, hlabLenEq]
        have h6' : ([0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] : List UInt8).length = 6 := rfl
        rw [h6']; apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hflLen]
    fsteps
    tactic =>
      dsimp only at hk hm
      have hf1 : BitVec.ofNat 64 (6 + labelBs.length) - 6#64 = labelLen := by
        rw [hlabLenEq]; apply BitVec.eq_of_toNat_eq; bv_omega
      have hf2 : BitVec.ofNat 64 body.length - 2#64 -
          BitVec.ofNat 64 (1 + (6 + labelBs.length)) = BitVec.ofNat 64 ctxTail.length := by
        have hct : ctxTail.length = 5 + ctxBs.length := by
          simp [ctxTail, List.length_append, List.length_cons, List.length_nil]; omega
        rw [hbodyL, hct]; apply BitVec.eq_of_toNat_eq; bv_omega
      have htlByte : ((List.drop 1 (List.drop 1 (List.drop 1 (List.drop 1 (List.drop 1
          (asciiBytes "tls13 ")))))).getD 0 0).toBitVec = 32#8 := by rw [htls]; decide
      have htlsAt : ∀ b : BitVec 64, Eq ((asciiBytes "tls13 ").At b) =
          (Eq ([0x74].At b) ⋆ Eq ([0x6c].At (b + 1#64)) ⋆ Eq ([0x73].At (b + 1#64 + 1#64)) ⋆
            Eq ([0x31].At (b + 1#64 + 1#64 + 1#64)) ⋆
            Eq ([0x33].At (b + 1#64 + 1#64 + 1#64 + 1#64)) ⋆
            Eq ([0x20].At (b + 1#64 + 1#64 + 1#64 + 1#64 + 1#64))) := by
        intro b; rw [htls]
        rw [show ([0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] : List UInt8) = [0x74] ++
              [0x6c, 0x73, 0x31, 0x33, 0x20] from rfl, eq_append_At b [0x74] _ (by decide),
          List.length_singleton,
          show ([0x6c, 0x73, 0x31, 0x33, 0x20] : List UInt8) = [0x6c] ++
              [0x73, 0x31, 0x33, 0x20] from rfl, eq_append_At (b + 1#64) [0x6c] _ (by decide),
          List.length_singleton,
          show ([0x73, 0x31, 0x33, 0x20] : List UInt8) = [0x73] ++ [0x31, 0x33, 0x20] from rfl,
          eq_append_At (b + 1#64 + 1#64) [0x73] _ (by decide), List.length_singleton,
          show ([0x31, 0x33, 0x20] : List UInt8) = [0x31] ++ [0x33, 0x20] from rfl,
          eq_append_At (b + 1#64 + 1#64 + 1#64) [0x31] _ (by decide), List.length_singleton,
          show ([0x33, 0x20] : List UInt8) = [0x33] ++ [0x20] from rfl,
          eq_append_At (b + 1#64 + 1#64 + 1#64 + 1#64) [0x33] _ (by decide), List.length_singleton]
        simp only [sep_assoc]
      rw [hbodyTake2, List.length_append, h6, hf1, hf2, hbodyL, htlByte] at hm; rw [htls] at hm
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hm
      refine hk ⟨scrPtr + BitVec.ofNat 64 (2 + (14 + labelBs.length + ctxBs.length)), 0#64⟩
        ⟨scrPtr + 2#64 + 2#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64,
          6#64 - 1#64 - 1#64 - 1#64 - 1#64 - 1#64 - 1#64⟩ _ ?_
      rw [htlsAt (scrPtr + 2#64 + 2#64 + 1#64)]; framecalc using hm

private def roundtripCbsTail (scrPtr : Val i64) : Expr Val Cont [i64] :=
  let frame := scrPtr + 576#64; let tmpU8 := scrPtr + 648#64
  let tmpU32 := scrPtr + 656#64; let u32Cbs := scrPtr + 664#64
  Expr.load i64 (Arg.var frame) fun ld =>
  Expr.let_ (op2 (.add i64) (Arg.var frame) (Arg.imm 8#64)) fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld1 =>
  Expr.call "CBS_init" (as := [i64, i64, i64]) (bs := [])
    (Arg.var u32Cbs, Arg.var ld, Arg.var ld1, ()) fun _ =>
  cbbGuard "CBS_get_u32" [i64, i64] (Arg.var u32Cbs, Arg.var tmpU32, ()) <|
  Expr.load i32 (Arg.var tmpU32) fun ld =>
  Expr.let_ (op2 (.ne i32) (Arg.var ld) (Arg.imm 0x01020304#32)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <|
  cbbGuard "CBS_get_u24" [i64, i64] (Arg.var frame, Arg.var tmpU32, ()) <|
  Expr.load i32 (Arg.var tmpU32) fun ld =>
  Expr.let_ (op2 (.ne i32) (Arg.var ld) (Arg.imm 0x010203#32)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <|
  cbsExpectByte frame tmpU8 0x04#32 <|
  Expr.call "CBS_len" (as := [i64]) (bs := [i64]) (Arg.var frame, ()) fun p =>
  Expr.let_ (op2 (.ne i64) (Arg.var p.fst) (Arg.imm 0#64)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <| Expr.ret (Arg.imm 1, ())

private theorem roundtrip_cbs_tail_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable)
    (scrPtr tailBase : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost) (u32c0 : CBS)
    (tu320 : BitVec 32) (tmp0 : BitVec 8) (tailRest : Mem 64 → Prop)
    (hm : (Eq (({ data := tailBase, len := 4#64 } : CBS).At (scrPtr + 576#64)) ⋆
      Eq (([0x01, 0x02, 0x03, 0x04] : List UInt8).At tailBase) ⋆ Eq (u32c0.At (scrPtr + 664#64)) ⋆
      cell (t := i32) (scrPtr + 656#64) tu320 ⋆ cell (t := i8) (scrPtr + 648#64) tmp0 ⋆ tailRest) m)
    (hk : ∀ (frame1 u32c1 : CBS) (m' : Mem 64), (Eq ([0x01, 0x02, 0x03].At tailBase) ⋆
      Eq ([0x04].At (tailBase + 3#64)) ⋆ Eq (frame1.At (scrPtr + 576#64)) ⋆
      Eq (u32c1.At (scrPtr + 664#64)) ⋆ cell (t := i32) (scrPtr + 656#64) 0x010203#32 ⋆
      cell (t := i8) (scrPtr + 648#64) 0x04#8 ⋆ tailRest) m' → Q (1#64, ()) m') :
    wp Γ Q X (roundtripCbsTail scrPtr) m := by
  simp only [roundtripCbsTail, cbbGuard, cbsExpectByte]
  have hu32 : BitVec.ofNat 32 (decodeU32BE (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 0 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 1 0) (([0x01, 0x02, 0x03, 0x04] :
      List UInt8).getD 2 0) (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 3 0)) =
      0x01020304#32 := by decide
  have hu24 : BitVec.ofNat 32 (decodeU24BE (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 0 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 1 0)
      (([0x01, 0x02, 0x03, 0x04] : List UInt8).getD 2 0)) = 0x010203#32 := by decide
  have h04 : ([0x01, 0x02, 0x03, 0x04] : List UInt8).drop 3 = [0x04] := rfl
  sym =>
    fsteps; fcall (has_cbsInit hSat) using hm; fsteps; fcall (has_cbsGetU32Ok hSat)
    ftactic => rw [hu32] at hm
    fsteps; fcall (has_cbsGetU24Adv hSat)
    ftactic => rw [hu24, h04] at hm
    fsteps; fcall (has_cbsGetU8Drop hSat); fsteps; fcall (has_cbsLen hSat); fsteps
    tactic =>
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hm
      exact hk _ _ _ (by framecalc using hm)

private def roundtripCbsCtxTail (scrPtr ctxPtr ctxLen : Val i64) : Expr Val Cont [i64] :=
  let frame := scrPtr + 576#64; let gotCtx := scrPtr + 624#64; let tmpU8 := scrPtr + 648#64
  cbbGuard "CBS_get_u8_length_prefixed" [i64, i64] (Arg.var frame, Arg.var gotCtx, ()) <|
  Expr.call "CBS_len" (as := [i64]) (bs := [i64]) (Arg.var gotCtx, ()) fun p =>
  Expr.let_ (op2 (.ne i64) (Arg.var p.fst) (Arg.var ctxLen)) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) <|
  Expr.group (fun Js => Blocks.cons (fun (p : Tup Val [i64]) =>
    Expr.let_ (op2 (.ult i64) (Arg.var p.fst) (Arg.var ctxLen)) fun p1 =>
    Expr.jnz (Arg.var p1.fst)
      (cbbGuard "CBS_get_u8" [i64, i64] (Arg.var gotCtx, Arg.var tmpU8, ()) <|
        Expr.load i8 (Arg.var tmpU8) fun ld =>
        Expr.let_ (op2 (.add i64) (Arg.var ctxPtr) (Arg.var p.fst)) fun p5 =>
        Expr.load i8 (Arg.var p5.fst) fun ld1 =>
        Expr.let_ (op1 (.zext 8 32) (Arg.var ld)) fun p6 =>
        Expr.let_ (op1 (.zext 8 32) (Arg.var ld1)) fun p7 =>
        Expr.let_ (op2 (.ne i32) (Arg.var p6.fst) (Arg.var p7.fst)) fun p8 =>
        Expr.jnz (Arg.var p8.fst) (Expr.ret (Arg.imm 0, ())) <|
        Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 1)) fun p9 =>
        Expr.jump Js.fst (Arg.var p9.fst, ()))
      (roundtripCbsTail scrPtr)) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem roundtrip_cbs_ctx_tail_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable)
    (scrPtr ctxPtr ctxLen tailBase0 : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (ctxBs : List UInt8) (gctx0 u32c0 : CBS) (tu320 : BitVec 32) (tmp0 : BitVec 8)
    (ctxPadRest : Mem 64 → Prop) (hctxL : ctxBs.length = ctxLen.toNat)
    (hctx255 : ctxBs.length ≤ 255)
    (hm : let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
      (Eq (({ data := tailBase0, len := BitVec.ofNat 64 ctxTail.length } : CBS).At
          (scrPtr + 576#64)) ⋆ Eq (ctxTail.At tailBase0) ⋆ Eq (gctx0.At (scrPtr + 624#64)) ⋆
        Eq (u32c0.At (scrPtr + 664#64)) ⋆ cell (t := i32) (scrPtr + 656#64) tu320 ⋆
        cell (t := i8) (scrPtr + 648#64) tmp0 ⋆ Eq (ctxBs.At ctxPtr) ⋆ ctxPadRest) m)
    (hk : ∀ (frame1 u32c1 gctx1 : CBS) (m' : Mem 64),
      (Eq ([0x01, 0x02, 0x03].At (tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length))) ⋆
        Eq ([0x04].At (tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length) + 3#64)) ⋆
        Eq ([UInt8.ofNat ctxBs.length].At tailBase0) ⋆ Eq (ctxBs.At (tailBase0 + 1#64)) ⋆
        Eq (frame1.At (scrPtr + 576#64)) ⋆ Eq (gctx1.At (scrPtr + 624#64)) ⋆
        Eq (u32c1.At (scrPtr + 664#64)) ⋆ cell (t := i32) (scrPtr + 656#64) 0x010203#32 ⋆
        cell (t := i8) (scrPtr + 648#64) 0x04#8 ⋆ Eq (ctxBs.At ctxPtr) ⋆ ctxPadRest) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (roundtripCbsCtxTail scrPtr ctxPtr ctxLen) m := by
  let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
  let ctxBase := tailBase0 + 1#64; let tailBase := tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length)
  have hfitCtx : ctxBs.length ≤ 2 ^ 64 := by omega
  have hctxLenEq : ctxLen = BitVec.ofNat 64 ctxBs.length := BitVec.eq_of_toNat_eq (by simp [hctxL])
  have hctxLenSub : BitVec.ofNat 64 ctxTail.length - BitVec.ofNat 64 (1 + ctxBs.length) =
      4#64 := by simp [ctxTail, List.length_append]; apply BitVec.eq_of_toNat_eq; bv_omega
  dsimp only at hm; simp only [roundtripCbsCtxTail, cbbGuard]
  sym =>
    fsteps; fcall (has_cbsGetU8LenPrefixedAdv hSat) using hm
    · fsteps; fcall (has_cbsLen hSat); ftactic => rw [← hctxLenEq] at hm
      fsteps
      ftactic =>
        obtain ⟨ctxRest, hctxRestEq⟩ : ∃ ctxRest : Mem 64 → Prop, ctxRest =
            (Eq (({ data := tailBase, len := 4#64 } : CBS).At (scrPtr + 576#64)) ⋆
              Eq (u32c0.At (scrPtr + 664#64)) ⋆ Eq ([UInt8.ofNat ctxBs.length].At tailBase0) ⋆
              Eq ([0x01, 0x02, 0x03, 0x04].At tailBase) ⋆
              cell (t := i32) (scrPtr + 656#64) tu320 ⋆ ctxPadRest) := ⟨_, rfl⟩
        let InvCtx : Tup Val [i64] → Mem 64 → Prop := fun (j, ()) m' => j.toNat ≤ ctxBs.length ∧
          ∃ (tmp : BitVec 8), (Eq ((ctxBs.take j.toNat).At ctxBase) ⋆
            Eq ((ctxBs.drop j.toNat).At (ctxBase + j)) ⋆
            Eq (({ data := ctxBase + j, len := ctxLen - j } : CBS).At (scrPtr + 624#64)) ⋆
            cell (t := i8) (scrPtr + 648#64) tmp ⋆ Eq (ctxBs.At ctxPtr) ⋆ ctxRest) m'
        refine wp_loop_inv InvCtx (fun (j, ()) _ => ctxBs.length - j.toNat)
          (fun J hJ => ?_) (fun J (j, ()) m' hj ih => ?_)
      · fsteps
        tactic =>
          refine ⟨Nat.zero_le _, tmp0, ?_⟩
          simp [← eq_nil_At, emp_sep]; rw [hctxRestEq, hctxLenSub] at *; framecalc using hm
      · ftactic => rename_i tmpJ hInvJ
        fsteps
        · fcall (has_cbsGetU8Drop hSat); fsteps
          · tactic => bv_omega
          · tactic =>
              have hjLt : j.toNat < ctxBs.length := by bv_omega
              refine ⟨by bv_omega, ((ctxBs.drop j.toNat).getD 0 0).toBitVec, ?_⟩
              have hmerge := merge_take_succ_At ctxBase ctxBs j.toNat hjLt hfitCtx
              have hadd : ctxBase + (j + 1) = ctxBase + j + 1#64 := by bv_omega
              have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
              have hsub : ctxLen - (j + 1) = ctxLen - j - 1#64 := by bv_omega
              rw [hadd, hj1, hsub]
              have hd1 : (ctxBs.drop j.toNat).take 1 = [ctxBs[j.toNat]'hjLt] :=
                drop_take_1_getElem ctxBs j.toNat hjLt
              have hd2 : (ctxBs.drop j.toNat).drop 1 = ctxBs.drop (j.toNat + 1) := by
                simp [List.drop_drop, Nat.add_comm]
              have hofn : BitVec.ofNat 64 j.toNat = j := BitVec.eq_of_toNat_eq (by simp)
              rw [← hmerge, hofn, ← hd1, ← hd2]; framecalc
        · ftactic =>
            have hjEq : j.toNat = ctxBs.length := by bv_omega
            rw [hjEq, List.take_length, List.drop_length, ← eq_nil_At, sep_emp, hctxRestEq] at hInvJ
            obtain ⟨tailRest, htailRestEq⟩ : ∃ tailRest : Mem 64 → Prop, tailRest =
                (Eq (({ data := ctxBase + j, len := ctxLen - j } : CBS).At (scrPtr + 624#64)) ⋆
                  Eq ([UInt8.ofNat ctxBs.length].At tailBase0) ⋆ Eq (ctxBs.At ctxBase) ⋆
                  Eq (ctxBs.At ctxPtr) ⋆ ctxPadRest) := ⟨_, rfl⟩
            refine roundtrip_cbs_tail_wp Γ hSat scrPtr tailBase _ Q X u32c0 tu320 tmpJ tailRest ?_
              ?_
            · rw [htailRestEq]; framecalc using hInvJ
            intro frame1 u32c1 m' hm'
            rw [htailRestEq] at hm'; exact hk frame1 u32c1 _ m' (by framecalc using hm')

public section

theorem cbs_cbb_roundtrip_entry_wp (Γ : Env) (hSat : Γ.Sat cbsCbbTable) :
    ∀ a m Q X, cbsRoundtripEntrySpec a m Q X →
      Func.wp Γ cbs_cbb_roundtrip_entry_body a m Q X := by
  rintro ⟨scrPtr, labelPtr, labelLen, ctxPtr, ctxLen, ⟨⟩⟩ m Q X
    ⟨scrBs, labelBs, ctxBs, R, hscrL, hlabL, hctxL, hm, hpost⟩
  unfold Func.wp cbs_cbb_roundtrip_entry_body
  by_cases hbounds : labelBs.length ≤ 249 ∧ ctxBs.length ≤ 255
  · rw [ite_eq_left hbounds] at hpost
    obtain ⟨hlab249, hctx255⟩ := hbounds
    have hnotGt : ¬ (249#64 < labelLen ∨ 255#64 < ctxLen) := by bv_omega
    have hnotGtL : ¬ (249#64 < labelLen) := fun h => hnotGt (Or.inl h)
    have hnotGtC : ¬ (255#64 < ctxLen) := fun h => hnotGt (Or.inr h)
    obtain ⟨buf0, cbb0, fc0, lc0, cbs0, frame0, fl0, pfx0, gctx0, u32c0, gol0, tu80, tu320,
        hbuf0L, hmSplit⟩ := split_scr_688 scrPtr scrBs hscrL
      (Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R) (m := m) (by framecalc using hm)
    obtain ⟨padScr, hpadScrEq⟩ : ∃ padScr : Mem 64 → Prop, padScr =
        (region (scrPtr + 642#64) 6 ⋆ region (scrPtr + 649#64) 7 ⋆
          region (scrPtr + 660#64) 4 ⋆ region (scrPtr + 680#64) 8 ⋆ R) := ⟨_, rfl⟩
    obtain ⟨padCbb, hpadCbbEq⟩ : ∃ padCbb : Mem 64 → Prop, padCbb =
        (Eq (cbs0.At (scrPtr + 560#64)) ⋆ Eq (frame0.At (scrPtr + 576#64)) ⋆
          Eq (fl0.At (scrPtr + 592#64)) ⋆ Eq (pfx0.At (scrPtr + 608#64)) ⋆
          Eq (gctx0.At (scrPtr + 624#64)) ⋆ cell (t := i16) (scrPtr + 640#64) gol0 ⋆
          cell (t := i8) (scrPtr + 648#64) tu80 ⋆ cell (t := i32) (scrPtr + 656#64) tu320 ⋆
          Eq (u32c0.At (scrPtr + 664#64)) ⋆ padScr) := ⟨_, rfl⟩
    have hmSplit' : (Eq (buf0.At scrPtr) ⋆ Eq (cbb0.At (scrPtr + 520#64)) ⋆
        Eq (fc0.At (scrPtr + 544#64)) ⋆ Eq (lc0.At (scrPtr + 552#64)) ⋆
        Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ padCbb) m := by
      rw [hpadCbbEq, hpadScrEq]; framecalc using hmSplit
    clear hmSplit hm
    sym =>
      fsteps
      ftactic =>
        refine roundtrip_cbb_phase_wp Γ hSat scrPtr labelPtr labelLen ctxPtr ctxLen m Q X
          _ buf0 labelBs ctxBs cbb0 fc0 lc0 padCbb hbuf0L hlabL hctxL hlab249 hctx255 hmSplit' ?_
      ftactic => dsimp only; intro m14 hm14
      ftactic =>
        let hkdf := encodeHkdfLabel 32 labelBs ctxBs
        let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
        let slack520 := buf0.drop (16 + labelBs.length + ctxBs.length)
        have hhkdfL : hkdf.length = 10 + labelBs.length + ctxBs.length := by
          simp [hkdf, encodeHkdfLabel, encodeU16BE, asciiBytes]; omega
        have hexpL : expected.length = 16 + labelBs.length + ctxBs.length := by
          simp [expected, hhkdfL, encodeU16BE]; omega
        have hexp520 : expected.length ≤ 520 := by omega
        have hslackL : slack520.length = 520 - expected.length := by
          dsimp [slack520]; rw [List.length_drop, hbuf0L, hexpL]
        have hfit520 : expected.length + slack520.length ≤ 2 ^ 64 := by rw [hslackL]; omega
        have hfitLab : labelBs.length ≤ 2 ^ 64 := by omega
        have hfitCtx : ctxBs.length ≤ 2 ^ 64 := by omega
        have hlabLenEq : labelLen = BitVec.ofNat 64 labelBs.length := by
          apply BitVec.eq_of_toNat_eq; simp [hlabL]
        have hctxLenEq : ctxLen = BitVec.ofNat 64 ctxBs.length := by
          apply BitVec.eq_of_toNat_eq; simp [hctxL]
        let body := hkdf ++ [0x01, 0x02, 0x03, 0x04]
        have hbodyL : body.length = 14 + labelBs.length + ctxBs.length := by
          simp only [body, List.length_append, List.length_cons, List.length_nil, hhkdfL]; omega
        let lblBase := scrPtr + 2#64 + 2#64 + 1#64 + 6#64
        let ctxBase := scrPtr + 2#64 + 2#64 + BitVec.ofNat 64 (1 + (6 + labelBs.length)) + 1#64
        let tailBase := scrPtr + 2#64 + 2#64 + BitVec.ofNat 64 (1 + (6 + labelBs.length)) +
          BitVec.ofNat 64 (1 + ctxBs.length)
        obtain ⟨padCbs, hpadCbsEq⟩ : ∃ padCbs : Mem 64 → Prop, padCbs =
            (Eq (({ buf := scrPtr, len := BitVec.ofNat 64 expected.length, cap := 520#64 } :
              CBB).At (scrPtr + 520#64)) ⋆
              Eq (({ len_off := 0#64 } : CBBChild).At (scrPtr + 544#64)) ⋆
              Eq (({ len_off := 4#64 } : CBBChild).At (scrPtr + 552#64)) ⋆ padScr) := ⟨_, rfl⟩
        obtain ⟨hdrRest, hhdrRestEq⟩ : ∃ hdrRest : Mem 64 → Prop, hdrRest =
            (Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
              Eq (gctx0.At (scrPtr + 624#64)) ⋆ cell (t := i32) (scrPtr + 656#64) tu320 ⋆
              Eq (u32c0.At (scrPtr + 664#64)) ⋆ Eq (ctxBs.At ctxPtr) ⋆ padCbs) := ⟨_, rfl⟩
        have hmHdr : (Eq ((encodeU16BE (14 + labelBs.length + ctxBs.length) ++
            (encodeHkdfLabel 32 labelBs ctxBs ++ [0x01, 0x02, 0x03, 0x04])).At scrPtr) ⋆
            Eq (cbs0.At (scrPtr + 560#64)) ⋆ Eq (frame0.At (scrPtr + 576#64)) ⋆
            Eq (fl0.At (scrPtr + 592#64)) ⋆ Eq (pfx0.At (scrPtr + 608#64)) ⋆
            cell (t := i16) (scrPtr + 640#64) gol0 ⋆
            cell (t := i8) (scrPtr + 648#64) tu80 ⋆
            (Eq (labelBs.At labelPtr) ⋆ hdrRest)) m14 := by
          rw [eq_append_At scrPtr expected slack520 hfit520] at hm14; dsimp only [expected] at hm14
          rw [hhkdfL, List.append_assoc, hpadCbbEq] at hm14; rw [hhdrRestEq, hpadCbsEq]
          framecalc using hm14
        clear hm14 hmSplit' hpadCbbEq
        refine roundtrip_cbs_hdr_wp Γ hSat scrPtr labelLen (BitVec.ofNat 64 expected.length)
          m14 Q X _ labelBs ctxBs cbs0 frame0 fl0 pfx0 gol0 tu80
          (Eq (labelBs.At labelPtr) ⋆ hdrRest) hlabL hlab249 hctx255 (by rw [hexpL]) hmHdr ?_
      ftactic =>
        dsimp only
        intro cbs1 pfx1 mHdr hmHdr'
        let ctxTail := UInt8.ofNat ctxBs.length :: (ctxBs ++ [0x01, 0x02, 0x03, 0x04])
        let tailBase0 := scrPtr + 2#64 + 2#64 + BitVec.ofNat 64 (1 + (6 + labelBs.length))
        obtain ⟨lblRest, hlblRestEq⟩ : ∃ lblRest : Mem 64 → Prop, lblRest =
            (Eq (cbs1.At (scrPtr + 560#64)) ⋆
              Eq (({ data := tailBase0, len := BitVec.ofNat 64 ctxTail.length } : CBS).At
                (scrPtr + 576#64)) ⋆ Eq (pfx1.At (scrPtr + 608#64)) ⋆
              Eq ((encodeU16BE (14 + labelBs.length + ctxBs.length)).At scrPtr) ⋆
              Eq ((encodeU16BE 32).At (scrPtr + 2#64)) ⋆
              Eq ([UInt8.ofNat (6 + labelBs.length)].At (scrPtr + 2#64 + 2#64)) ⋆
              Eq ((asciiBytes "tls13 ").At (scrPtr + 2#64 + 2#64 + 1#64)) ⋆
              Eq (ctxTail.At tailBase0) ⋆ cell (t := i16) (scrPtr + 640#64) 32#16 ⋆ hdrRest) :=
          ⟨_, rfl⟩
        have hmLbl0 : (Eq (labelBs.At lblBase) ⋆
            Eq (({ data := lblBase, len := labelLen } : CBS).At (scrPtr + 592#64)) ⋆
            cell (t := i8) (scrPtr + 648#64) 0x20#8 ⋆ Eq (labelBs.At labelPtr) ⋆ lblRest) mHdr := by
          rw [hlblRestEq]; framecalc using hmHdr'
        clear hmHdr'
        let InvLbl : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' => i.toNat ≤ labelBs.length ∧
          ∃ (tmp : BitVec 8), (Eq ((labelBs.take i.toNat).At lblBase) ⋆
            Eq ((labelBs.drop i.toNat).At (lblBase + i)) ⋆
            Eq (({ data := lblBase + i, len := labelLen - i } : CBS).At (scrPtr + 592#64)) ⋆
            cell (t := i8) (scrPtr + 648#64) tmp ⋆ Eq (labelBs.At labelPtr) ⋆ lblRest) m'
        refine wp_loop_inv InvLbl (fun (i, ()) _ => labelBs.length - i.toNat)
          (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
      · fsteps
        tactic =>
          refine ⟨Nat.zero_le _, 0x20#8, ?_⟩
          simp [← eq_nil_At, emp_sep]; exact hmLbl0
      · ftactic => rename_i tmp hInv
        fsteps
        · fcall (has_cbsGetU8Drop hSat)
          fsteps
          · tactic => bv_omega
          · tactic =>
              have hiLt : i.toNat < labelBs.length := by bv_omega
              refine ⟨by bv_omega, ((labelBs.drop i.toNat).getD 0 0).toBitVec, ?_⟩
              have hmerge := merge_take_succ_At lblBase labelBs i.toNat hiLt hfitLab
              have hadd : lblBase + (i + 1) = lblBase + i + 1#64 := by bv_omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              have hsub : labelLen - (i + 1) = labelLen - i - 1#64 := by bv_omega
              rw [hadd, hi1, hsub]
              have hd1 : (labelBs.drop i.toNat).take 1 = [labelBs[i.toNat]'hiLt] :=
                drop_take_1_getElem labelBs i.toNat hiLt
              have hd2 : (labelBs.drop i.toNat).drop 1 = labelBs.drop (i.toNat + 1) := by
                simp [List.drop_drop, Nat.add_comm]
              have hofn : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
              rw [← hmerge, hofn, ← hd1, ← hd2]; framecalc
        · ftactic =>
            have hiEq : i.toNat = labelBs.length := by bv_omega
            rw [hiEq, List.take_length, List.drop_length, ← eq_nil_At, sep_emp,
              hlblRestEq, hhdrRestEq] at hInv
            obtain ⟨ctxPadRest, hctxPadRestEq⟩ : ∃ ctxPadRest : Mem 64 → Prop, ctxPadRest =
                (Eq (cbs1.At (scrPtr + 560#64)) ⋆
                  Eq (({ data := lblBase + i, len := labelLen - i } : CBS).At (scrPtr + 592#64)) ⋆
                  Eq (pfx1.At (scrPtr + 608#64)) ⋆ Eq ((encodeU16BE body.length).At scrPtr) ⋆
                  Eq ((encodeU16BE 32).At (scrPtr + 2#64)) ⋆
                  Eq ([UInt8.ofNat (6 + labelBs.length)].At (scrPtr + 2#64 + 2#64)) ⋆
                  Eq ((asciiBytes "tls13 ").At (scrPtr + 2#64 + 2#64 + 1#64)) ⋆
                  Eq (labelBs.At lblBase) ⋆
                  Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
                  cell (t := i16) (scrPtr + 640#64) 32#16 ⋆ Eq (labelBs.At labelPtr) ⋆ padCbs) :=
              ⟨_, rfl⟩
            refine roundtrip_cbs_ctx_tail_wp Γ hSat scrPtr ctxPtr ctxLen tailBase0 _ Q X ctxBs
              gctx0 u32c0 tu320 tmp ctxPadRest hctxL hctx255 ?_ ?_
            · dsimp only; rw [hctxPadRestEq]
              rw [show (14 + labelBs.length + ctxBs.length) = body.length from hbodyL.symm] at hInv
              framecalc using hInv
            intro frame1 u32c1 gctx1 m' hm'
            have hExpAt : Eq (expected.At scrPtr) = (Eq ((encodeU16BE body.length).At scrPtr) ⋆
                Eq ((encodeU16BE 32).At (scrPtr + 2#64)) ⋆
                Eq ([UInt8.ofNat (6 + labelBs.length)].At (scrPtr + 2#64 + 2#64)) ⋆
                Eq ((asciiBytes "tls13 ").At (scrPtr + 2#64 + 2#64 + 1#64)) ⋆
                Eq (labelBs.At lblBase) ⋆ Eq ([UInt8.ofNat ctxBs.length].At tailBase0) ⋆
                Eq (ctxBs.At (tailBase0 + 1#64)) ⋆
                Eq ([0x01, 0x02, 0x03].At (tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length))) ⋆
                Eq ([0x04].At (tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length) + 3#64))) := by
              have hp0 : scrPtr + 2#64 + 2#64 = scrPtr + BitVec.ofNat 64 4 := by bv_omega
              have hp1 : scrPtr + 2#64 + 2#64 + 1#64 = scrPtr + BitVec.ofNat 64 5 := by bv_omega
              have hp2 : lblBase = scrPtr + BitVec.ofNat 64 11 := by dsimp [lblBase]; bv_omega
              have hp3 : tailBase0 = scrPtr + BitVec.ofNat 64 (11 + labelBs.length) := by
                dsimp [tailBase0]; bv_omega
              have hp4 : tailBase0 + 1#64 = scrPtr + BitVec.ofNat 64 (12 + labelBs.length) := by
                dsimp [tailBase0]; bv_omega
              have hp5 : tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length) =
                  scrPtr + BitVec.ofNat 64 (12 + labelBs.length + ctxBs.length) := by
                dsimp [tailBase0]; bv_omega
              have hp6 : tailBase0 + BitVec.ofNat 64 (1 + ctxBs.length) + 3#64 =
                  scrPtr + BitVec.ofNat 64 (15 + labelBs.length + ctxBs.length) := by
                dsimp [tailBase0]; bv_omega
              rw [hp6, hp5, hp4, hp3, hp2, hp1, hp0]; dsimp only [expected]
              rw [show hkdf.length + 4 = body.length from by
                simp only [hkdf, body, hhkdfL, hbodyL]; omega]
              dsimp only [hkdf, encodeHkdfLabel]; simp only [List.append_assoc]
              have hl6 : (asciiBytes "tls13 ").length = 6 := by decide
              have hl2 : ∀ n, (encodeU16BE n).length = 2 := fun _ => rfl
              have hsz : ∀ (xs ys : List UInt8), xs.length ≤ 256 → ys.length ≤ 600 →
                  xs.length + ys.length ≤ 2 ^ 64 := fun xs ys hx hy => by omega
              rw [eq_append_At scrPtr (encodeU16BE body.length) _ (hsz _ _ (by rw [hl2]; omega)
                  (by simp only [List.length_append, List.length_cons, List.length_nil, hl2, hl6]
                      omega)),
                hl2, eq_append_At (scrPtr + 2#64) (encodeU16BE 32) _ (hsz _ _ (by rw [hl2]; omega)
                  (by simp only [List.length_append, List.length_cons, List.length_nil, hl6]
                      omega)),
                hl2, ptr_add_ofNat_assoc,
                eq_append_At (scrPtr + BitVec.ofNat 64 4) [UInt8.ofNat (6 + labelBs.length)] _
                  (hsz _ _ (by simp) (by simp only [List.length_append, List.length_cons,
                    List.length_nil, hl6]; omega)),
                List.length_singleton, ptr_add_ofNat_assoc,
                eq_append_At (scrPtr + BitVec.ofNat 64 5) (asciiBytes "tls13 ") _
                  (hsz _ _ (by rw [hl6]; omega) (by simp; omega)), hl6, ptr_add_ofNat_assoc,
                eq_append_At (scrPtr + BitVec.ofNat 64 11) labelBs _ (by simp; omega),
                ptr_add_ofNat_assoc, eq_append_At (scrPtr + BitVec.ofNat 64 (11 + labelBs.length))
                  [UInt8.ofNat ctxBs.length] _ (by simp; omega), List.length_singleton,
                ptr_add_ofNat_assoc, show 11 + labelBs.length + 1 = 12 + labelBs.length from by
                  omega, eq_append_At (scrPtr + BitVec.ofNat 64 (12 + labelBs.length)) ctxBs _
                  (by simp; omega), ptr_add_ofNat_assoc,
                show ([0x01, 0x02, 0x03, 0x04] : List UInt8) = [0x01, 0x02, 0x03] ++ [0x04] from
                  rfl, eq_append_At (scrPtr + BitVec.ofNat 64 (12 + labelBs.length + ctxBs.length))
                  [0x01, 0x02, 0x03] [0x04] (by decide),
                show ([0x01, 0x02, 0x03] : List UInt8).length = 3 from rfl, ptr_add_ofNat_assoc,
                show 12 + labelBs.length + ctxBs.length + 3 = 15 + labelBs.length + ctxBs.length
                  from by omega]
              simp only [sep_assoc]
            have hmExp : (Eq (expected.At scrPtr) ⋆
                Eq (slack520.At (scrPtr + BitVec.ofNat 64 expected.length)) ⋆
                Eq (({ buf := scrPtr, len := BitVec.ofNat 64 expected.length, cap := 520#64 } :
                  CBB).At (scrPtr + 520#64)) ⋆
                Eq (({ len_off := 0#64 } : CBBChild).At (scrPtr + 544#64)) ⋆
                Eq (({ len_off := 4#64 } : CBBChild).At (scrPtr + 552#64)) ⋆
                Eq (cbs1.At (scrPtr + 560#64)) ⋆ Eq (frame1.At (scrPtr + 576#64)) ⋆
                Eq (({ data := lblBase + i, len := labelLen - i } : CBS).At (scrPtr + 592#64)) ⋆
                Eq (pfx1.At (scrPtr + 608#64)) ⋆ Eq (gctx1.At (scrPtr + 624#64)) ⋆
                cell (t := i16) (scrPtr + 640#64) 32#16 ⋆ region (scrPtr + 642#64) 6 ⋆
                cell (t := i8) (scrPtr + 648#64) 0x04#8 ⋆ region (scrPtr + 649#64) 7 ⋆
                cell (t := i32) (scrPtr + 656#64) 0x010203#32 ⋆ region (scrPtr + 660#64) 4 ⋆
                Eq (u32c1.At (scrPtr + 664#64)) ⋆ region (scrPtr + 680#64) 8 ⋆
                (Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R)) m' := by
              rw [hctxPadRestEq, hpadCbsEq, hpadScrEq] at hm'; rw [hExpAt]; framecalc using hm'
            obtain ⟨outTail, houtTailL, hmFinal⟩ := merge_scr_688 scrPtr expected slack520
              (by omega) { buf := scrPtr, len := BitVec.ofNat 64 expected.length, cap := 520#64 }
              ({ len_off := 0#64 } : CBBChild) ({ len_off := 4#64 } : CBBChild) cbs1 frame1
              { data := lblBase + i, len := labelLen - i } pfx1 gctx1 u32c1 32#16 0x04#8
              0x010203#32 (Eq (labelBs.At labelPtr) ⋆ Eq (ctxBs.At ctxPtr) ⋆ R) hmExp
            exact hpost outTail _ houtTailL (by framecalc using hmFinal)
  · rw [ite_eq_right hbounds] at hpost
    have hbv : 249#64 < labelLen ∨ 255#64 < ctxLen := by bv_omega
    rcases hbv with h1 | h2
    · sym => fsteps
    · by_cases h1 : 249#64 < labelLen
      · sym => fsteps
      · sym => fsteps

theorem cbsCbbMod_acyclic : cbsCbb_module.checkAcyclic = true := by t_kernel_rfl

theorem cbsCbbMod_ok : ModuleOk cbsCbbEnv cbsCbb_module :=
  Env.ofTable_moduleOk cbsCbbMod_acyclic
    ⟨ CBS_init_wf, CBS_len_wf, CBS_get_u8_wf, CBS_get_u16_wf, CBS_get_u24_wf, CBS_get_u32_wf,
      CBS_get_bytes_wf, CBS_get_u8_length_prefixed_wf, CBS_get_u16_length_prefixed_wf,
      CBB_init_fixed_wf, CBB_len_wf, CBB_add_u8_wf, CBB_add_u16_wf, CBB_add_u24_wf,
      CBB_add_bytes_wf, CBB_add_u8_length_prefixed_bytes_wf, CBB_add_u16_length_prefixed_bytes_wf,
      CBB_add_u8_length_prefixed_begin_wf, CBB_add_u8_length_prefixed_finish_wf,
      CBB_add_u16_length_prefixed_begin_wf, CBB_add_u16_length_prefixed_finish_wf,
      cbs_cbb_roundtrip_entry_wf, trivial ⟩
    ⟨ .of (CBS_init_wp _), .of (CBS_len_wp _), .of (CBS_get_u8_wp _), .of (CBS_get_u16_wp _),
      .of (CBS_get_u24_wp _), .of (CBS_get_u32_wp _), .of (CBS_get_bytes_wp _),
      .of (CBS_get_u8_length_prefixed_wp _), .of (CBS_get_u16_length_prefixed_wp _),
      .of (CBB_init_fixed_wp _), .of (CBB_len_wp _), .of (CBB_add_u8_wp _),
      .of (CBB_add_u16_wp _), .of (CBB_add_u24_wp _), .of (CBB_add_bytes_wp _),
      .of (CBB_add_u8_length_prefixed_bytes_wp _), .of (CBB_add_u16_length_prefixed_bytes_wp _),
      .of (CBB_add_u8_length_prefixed_begin_wp _), .of (CBB_add_u8_length_prefixed_finish_wp _),
      .of (CBB_add_u16_length_prefixed_begin_wp _), .of (CBB_add_u16_length_prefixed_finish_wp _),
      .of (cbs_cbb_roundtrip_entry_wp _ cbsCbbEnv_sat), trivial ⟩

#assert_std3 cbsCbbMod_ok

end

end LeanQbe.T.Examples.Crypto.CbsCbb
