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
# FrameCalc `wp` Proofs for BoringSSL `CBS` (`CbsCbb.ProofsCbs`)

Architecture-free (`0` ISA imports, `<= std3`, `framecalc.check true`) shared pure byte-slice
helpers plus separation-logic contracts and `Func.wp` proofs for all `15` `CBS` functions of
`cbsCbb_module` (`CBS_init`, `CBS_data`, `CBS_len`, `CBS_skip`, `CBS_get_u{8,16,24,32,64}`,
`CBS_get_bytes`, `CBS_copy_bytes`, `CBS_get_u{8,16,24}_length_prefixed`, and constant-time
`CBS_mem_equal`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Crypto.CbsCbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open scoped LeanQbe.T.FC

/-! ## 1. Shared Pure BitVec & Byte-Slice Helpers (`<= std3`) -/


public theorem toBytes_1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofNat v.toNat] := by
  have hv : (UInt8.ofNat v.toNat).toBitVec = v := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.isLt]
  have h := FC.toBytes_ofInt_ofBytes_eq 1 [UInt8.ofNat v.toNat] rfl
  rwa [show (8 * 1 : Nat) = 8 from rfl, FC.ofInt_ofBytes_singleton, hv] at h

public theorem sep_eq_target {A : Mem 64 → Prop} {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (A ⋆ Eq (bs₂.At p) ⋆ R) m := heq ▸ hm

private theorem sep_eq_target2 {A B : Mem 64 → Prop} {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ B ⋆ Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (A ⋆ B ⋆ Eq (bs₂.At p) ⋆ R) m := heq ▸ hm

private theorem nat_shl_or_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

private theorem horner_lt {a b k m : Nat} (ha : a < k) (hb : b < 256) (hk : k * 256 ≤ m) :
    a * 256 + b < m :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
    (Nat.succ_mul a 256 ▸ Nat.mul_le_mul_right 256 ha)) hk
private theorem u8_h2_lt (b0 b1 : UInt8) : b0.toNat * 256 + b1.toNat < 2 ^ 16 :=
  horner_lt b0.toNat_lt b1.toNat_lt (Nat.le_refl _)
private theorem u8_h3_lt (b0 b1 b2 : UInt8) :
    (b0.toNat * 256 + b1.toNat) * 256 + b2.toNat < 2 ^ 24 :=
  horner_lt (u8_h2_lt b0 b1) b2.toNat_lt (Nat.le_refl _)
private theorem u8_h4_lt (b0 b1 b2 b3 : UInt8) :
    ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat < 2 ^ 32 :=
  horner_lt (u8_h3_lt b0 b1 b2) b3.toNat_lt (Nat.le_refl _)
private theorem u8_h8_lt (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((((((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat) *
      256 + b5.toNat) * 256 + b6.toNat) * 256 + b7.toNat < 2 ^ 64 :=
  horner_lt (horner_lt (horner_lt (horner_lt (u8_h4_lt b0 b1 b2 b3) b4.toNat_lt (Nat.le_refl _))
    b5.toNat_lt (Nat.le_refl _)) b6.toNat_lt (Nat.le_refl _)) b7.toNat_lt (Nat.le_refl _)

private theorem bv_u8_shl_toNat (w : Nat) (b : UInt8) (k : Nat) (hk : 256 * 2 ^ k ≤ 2 ^ w) :
    (b.toBitVec.setWidth w <<< k).toNat = b.toNat * 2 ^ k := by
  have hpos := Nat.two_pow_pos k
  have hmul : b.toNat * 2 ^ k < 2 ^ w :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b.toNat_lt hpos) hk
  have hbw : b.toNat < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right b.toNat hpos) hmul
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt hbw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul]

private theorem bv_or_u8_shl {w : Nat} {a : BitVec w} (b : UInt8) (k na : Nat)
    (ha : a.toNat = na * 2 ^ (k + 8)) (hk : 256 * 2 ^ k ≤ 2 ^ w) :
    (a ||| (b.toBitVec.setWidth w <<< k)).toNat = (na * 256 + b.toNat) * 2 ^ k := by
  have hlt : b.toNat * 2 ^ k < 2 ^ (k + 8) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_right b.toNat_lt (Nat.two_pow_pos k)
  rw [BitVec.toNat_or, ha, bv_u8_shl_toNat w b k hk, nat_shl_or_lt hlt,
    Nat.pow_add, Nat.mul_comm (2 ^ k) (2 ^ 8), ← Nat.mul_assoc, ← Nat.add_mul]

private theorem bv_or_u8_low {w : Nat} {a : BitVec w} (b : UInt8) (na : Nat)
    (ha : a.toNat = na * 2 ^ 8) (hk : 256 ≤ 2 ^ w) :
    (a ||| b.toBitVec.setWidth w).toNat = na * 256 + b.toNat := by
  simpa [BitVec.shiftLeft_zero] using bv_or_u8_shl b 0 na ha (by simpa using hk)

private theorem decodeU16BE_bv16 (b0 b1 : UInt8) :
    ((b0.toBitVec.setWidth 32 <<< 8) ||| b1.toBitVec.setWidth 32).setWidth 16 =
      BitVec.ofNat 16 (decodeU16BE b0 b1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, bv_or_u8_low b1 _ (bv_u8_shl_toNat 32 b0 8 (by decide)) (by decide),
    BitVec.toNat_ofNat]; rfl

private theorem decodeU16BE_bv64 (b0 b1 : UInt8) :
    (b0.toBitVec.setWidth 64 <<< 8) ||| b1.toBitVec.setWidth 64 =
      BitVec.ofNat 64 (decodeU16BE b0 b1) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_or_u8_low b1 _ (bv_u8_shl_toNat 64 b0 8 (by decide)) (by decide), BitVec.toNat_ofNat]
  dsimp only [decodeU16BE]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (u8_h2_lt b0 b1) (by decide))]

private theorem decodeU24BE_eq_horner (b0 b1 b2 : UInt8) :
    (b0.toNat * 256 + b1.toNat) * 256 + b2.toNat = decodeU24BE b0 b1 b2 := by
  dsimp only [decodeU24BE]; rw [Nat.add_mul, Nat.mul_assoc]

private theorem decodeU24BE_lt24 (b0 b1 b2 : UInt8) : decodeU24BE b0 b1 b2 < 2 ^ 24 :=
  decodeU24BE_eq_horner b0 b1 b2 ▸ u8_h3_lt b0 b1 b2

private theorem decodeU24BE_bv32 (b0 b1 b2 : UInt8) :
    ((b0.toBitVec.setWidth 32 <<< 16) ||| (b1.toBitVec.setWidth 32 <<< 8)) |||
        b2.toBitVec.setWidth 32 = BitVec.ofNat 32 (decodeU24BE b0 b1 b2) := by
  apply BitVec.eq_of_toNat_eq
  have s1 := bv_or_u8_shl b1 8 b0.toNat (bv_u8_shl_toNat 32 b0 16 (by decide)) (by decide)
  rw [bv_or_u8_low b2 _ s1 (by decide), BitVec.toNat_ofNat, decodeU24BE_eq_horner,
    Nat.mod_eq_of_lt (Nat.lt_trans (decodeU24BE_lt24 b0 b1 b2) (by decide))]

private theorem decodeU24BE_bv64 (b0 b1 b2 : UInt8) :
    ((b0.toBitVec.setWidth 64 <<< 16) ||| (b1.toBitVec.setWidth 64 <<< 8)) |||
        b2.toBitVec.setWidth 64 = BitVec.ofNat 64 (decodeU24BE b0 b1 b2) := by
  apply BitVec.eq_of_toNat_eq
  have s1 := bv_or_u8_shl b1 8 b0.toNat (bv_u8_shl_toNat 64 b0 16 (by decide)) (by decide)
  rw [bv_or_u8_low b2 _ s1 (by decide), BitVec.toNat_ofNat, decodeU24BE_eq_horner,
    Nat.mod_eq_of_lt (Nat.lt_trans (decodeU24BE_lt24 b0 b1 b2) (by decide))]

private theorem decodeU32BE_bv32 (b0 b1 b2 b3 : UInt8) :
    (((b0.toBitVec.setWidth 32 <<< 24) ||| (b1.toBitVec.setWidth 32 <<< 16)) |||
        (b2.toBitVec.setWidth 32 <<< 8)) ||| b3.toBitVec.setWidth 32 =
      BitVec.ofNat 32 (decodeU32BE b0 b1 b2 b3) := by
  apply BitVec.eq_of_toNat_eq
  have s1 := bv_or_u8_shl b1 16 b0.toNat (bv_u8_shl_toNat 32 b0 24 (by decide)) (by decide)
  have s2 := bv_or_u8_shl b2 8 _ s1 (by decide)
  have heq : ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat =
      decodeU32BE b0 b1 b2 b3 := by
    dsimp only [decodeU32BE]; simp only [Nat.add_mul, Nat.mul_assoc]
  rw [bv_or_u8_low b3 _ s2 (by decide), BitVec.toNat_ofNat, heq,
    Nat.mod_eq_of_lt (heq ▸ u8_h4_lt b0 b1 b2 b3)]

private theorem decodeU64BE_bv64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (((((((b0.toBitVec.setWidth 64 <<< 56) ||| (b1.toBitVec.setWidth 64 <<< 48)) |||
        (b2.toBitVec.setWidth 64 <<< 40)) ||| (b3.toBitVec.setWidth 64 <<< 32)) |||
        (b4.toBitVec.setWidth 64 <<< 24)) ||| (b5.toBitVec.setWidth 64 <<< 16)) |||
        (b6.toBitVec.setWidth 64 <<< 8)) ||| b7.toBitVec.setWidth 64 =
      BitVec.ofNat 64 (decodeU64BE b0 b1 b2 b3 b4 b5 b6 b7) := by
  apply BitVec.eq_of_toNat_eq
  have s1 := bv_or_u8_shl b1 48 b0.toNat (bv_u8_shl_toNat 64 b0 56 (by decide)) (by decide)
  have s2 := bv_or_u8_shl b2 40 _ s1 (by decide)
  have s3 := bv_or_u8_shl b3 32 _ s2 (by decide)
  have s4 := bv_or_u8_shl b4 24 _ s3 (by decide)
  have s5 := bv_or_u8_shl b5 16 _ s4 (by decide)
  have s6 := bv_or_u8_shl b6 8 _ s5 (by decide)
  have heq : ((((((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) * 256 +
      b4.toNat) * 256 + b5.toNat) * 256 + b6.toNat) * 256 + b7.toNat =
      decodeU64BE b0 b1 b2 b3 b4 b5 b6 b7 := by
    dsimp only [decodeU64BE]; simp only [Nat.add_mul, Nat.mul_assoc]
  rw [bv_or_u8_low b7 _ s6 (by decide), BitVec.toNat_ofNat, heq,
    Nat.mod_eq_of_lt (heq ▸ u8_h8_lt b0 b1 b2 b3 b4 b5 b6 b7)]

public theorem bv_byte_shr_and {w : Nat} (v : BitVec w) (s : Nat) (hw : 8 ≤ w) :
    (((v >>> s) &&& BitVec.ofNat w 0xff).setWidth 8).toNat = (v.toNat / 2 ^ s) % 256 := by
  have hlt : 255 < 2 ^ w :=
    Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hw)
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

private theorem bv_low_byte {w : Nat} (v : BitVec w) (hw : 8 ≤ w) :
    ((v &&& BitVec.ofNat w 0xff).setWidth 8).toNat = v.toNat % 256 := by
  simpa [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one] using bv_byte_shr_and v 0 hw

public theorem encodeU16BE_bv16_bytes (v : BitVec 16) :
    [UInt8.ofNat (((v.setWidth 32 >>> 8) &&& 0xff#32).setWidth 8).toNat,
     UInt8.ofNat ((v.setWidth 32 &&& 0xff#32).setWidth 8).toNat] = encodeU16BE v.toNat := by
  have hv : (v.setWidth 32).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
  rw [bv_byte_shr_and _ 8 (by decide), bv_low_byte _ (by decide)]; simp only [hv, encodeU16BE]

public theorem encodeU24BE_bv32_bytes (v : BitVec 32) :
    [UInt8.ofNat (((v >>> 16) &&& 0xff#32).setWidth 8).toNat,
     UInt8.ofNat (((v >>> 8) &&& 0xff#32).setWidth 8).toNat,
     UInt8.ofNat ((v &&& 0xff#32).setWidth 8).toNat] = encodeU24BE v.toNat := by
  rw [bv_byte_shr_and v 16 (by decide), bv_byte_shr_and v 8 (by decide), bv_low_byte v (by decide)]
  rfl

public theorem encodeU32BE_bv32_bytes (v : BitVec 32) :
    [UInt8.ofNat (((v >>> 24) &&& 0xff#32).setWidth 8).toNat,
     UInt8.ofNat (((v >>> 16) &&& 0xff#32).setWidth 8).toNat,
     UInt8.ofNat (((v >>> 8) &&& 0xff#32).setWidth 8).toNat,
     UInt8.ofNat ((v &&& 0xff#32).setWidth 8).toNat] = encodeU32BE v.toNat := by
  rw [bv_byte_shr_and v 24 (by decide), bv_byte_shr_and v 16 (by decide),
    bv_byte_shr_and v 8 (by decide), bv_low_byte v (by decide)]; rfl

public theorem encodeU64BE_bv64_bytes (v : BitVec 64) :
    [UInt8.ofNat (((v >>> 56) &&& 0xff#64).setWidth 8).toNat,
     UInt8.ofNat (((v >>> 48) &&& 0xff#64).setWidth 8).toNat,
     UInt8.ofNat (((v >>> 40) &&& 0xff#64).setWidth 8).toNat,
     UInt8.ofNat (((v >>> 32) &&& 0xff#64).setWidth 8).toNat,
     UInt8.ofNat (((v >>> 24) &&& 0xff#64).setWidth 8).toNat,
     UInt8.ofNat (((v >>> 16) &&& 0xff#64).setWidth 8).toNat,
     UInt8.ofNat (((v >>> 8) &&& 0xff#64).setWidth 8).toNat,
     UInt8.ofNat ((v &&& 0xff#64).setWidth 8).toNat] = encodeU64BE v.toNat := by
  rw [bv_byte_shr_and v 56 (by decide), bv_byte_shr_and v 48 (by decide),
    bv_byte_shr_and v 40 (by decide), bv_byte_shr_and v 32 (by decide),
    bv_byte_shr_and v 24 (by decide), bv_byte_shr_and v 16 (by decide),
    bv_byte_shr_and v 8 (by decide), bv_low_byte v (by decide)]; rfl

public theorem write_step_append (buf pfx : List UInt8) (pos : Nat) (b : BitVec 8)
    (h : pos + pfx.length + 1 ≤ buf.length) :
    let cur := buf.take pos ++ pfx ++ buf.drop (pos + pfx.length)
    cur.take (pos + pfx.length) ++ Int.toBytes 1 b.toInt ++ cur.drop (pos + pfx.length + 1) =
      buf.take pos ++ (pfx ++ [UInt8.ofNat b.toNat]) ++ buf.drop (pos + pfx.length + 1) := by
  intro cur
  have hlen : (buf.take pos ++ pfx).length = pos + pfx.length := by
    rw [List.length_append, List.length_take_of_le
      (Nat.le_trans (Nat.le_add_right pos _) (Nat.le_of_add_right_le h))]
  have htk : cur.take (pos + pfx.length) = buf.take pos ++ pfx := List.take_left' hlen
  have hdp : cur.drop (pos + pfx.length + 1) = buf.drop (pos + pfx.length + 1) := by
    dsimp only [cur]; rw [← List.drop_drop, List.drop_left' hlen, List.drop_drop]
  rw [htk, toBytes_1_bv8, hdp]; simp only [List.append_assoc]

private theorem write_next {buf cur pfx : List UInt8} {pos k : Nat} (b : BitVec 8)
    (hcur : cur = buf.take pos ++ pfx ++ buf.drop (pos + k))
    (hp : pfx.length = k) (hfit : pos + k + 1 ≤ buf.length) :
    cur.take (pos + k) ++ Int.toBytes 1 b.toInt ++ cur.drop (pos + (k + 1)) =
      buf.take pos ++ (pfx ++ [UInt8.ofNat b.toNat]) ++ buf.drop (pos + (k + 1)) := by
  subst hcur hp; exact write_step_append buf pfx pos b hfit

public theorem write_2_eq (buf : List UInt8) (pos : Nat) (b0 b1 : BitVec 8)
    (h : pos + 2 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] ++ buf.drop (pos + 2) := by
  intro pk1
  exact write_next (pfx := [UInt8.ofNat b0.toNat]) b1
    (by change _ ++ Int.toBytes 1 b0.toInt ++ _ = _; rw [toBytes_1_bv8]) rfl h

public theorem write_3_eq (buf : List UInt8) (pos : Nat) (b0 b1 b2 : BitVec 8)
    (h : pos + 3 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    let pk2 := pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2)
    pk2.take (pos + 2) ++ Int.toBytes 1 b2.toInt ++ pk2.drop (pos + 3) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat] ++
        buf.drop (pos + 3) := by
  intro pk1 pk2; exact write_next b2 (write_2_eq buf pos b0 b1 (Nat.le_of_succ_le h)) rfl h

public theorem write_4_eq (buf : List UInt8) (pos : Nat) (b0 b1 b2 b3 : BitVec 8)
    (h : pos + 4 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    let pk2 := pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2)
    let pk3 := pk2.take (pos + 2) ++ Int.toBytes 1 b2.toInt ++ pk2.drop (pos + 3)
    pk3.take (pos + 3) ++ Int.toBytes 1 b3.toInt ++ pk3.drop (pos + 4) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat,
        UInt8.ofNat b2.toNat, UInt8.ofNat b3.toNat] ++ buf.drop (pos + 4) := by
  intro pk1 pk2 pk3; exact write_next b3 (write_3_eq buf pos b0 b1 b2 (Nat.le_of_succ_le h)) rfl h

public theorem write_8_eq (buf : List UInt8) (pos : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8)
    (h : pos + 8 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    let pk2 := pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2)
    let pk3 := pk2.take (pos + 2) ++ Int.toBytes 1 b2.toInt ++ pk2.drop (pos + 3)
    let pk4 := pk3.take (pos + 3) ++ Int.toBytes 1 b3.toInt ++ pk3.drop (pos + 4)
    let pk5 := pk4.take (pos + 4) ++ Int.toBytes 1 b4.toInt ++ pk4.drop (pos + 5)
    let pk6 := pk5.take (pos + 5) ++ Int.toBytes 1 b5.toInt ++ pk5.drop (pos + 6)
    let pk7 := pk6.take (pos + 6) ++ Int.toBytes 1 b6.toInt ++ pk6.drop (pos + 7)
    pk7.take (pos + 7) ++ Int.toBytes 1 b7.toInt ++ pk7.drop (pos + 8) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat,
        UInt8.ofNat b3.toNat, UInt8.ofNat b4.toNat, UInt8.ofNat b5.toNat,
        UInt8.ofNat b6.toNat, UInt8.ofNat b7.toNat] ++ buf.drop (pos + 8) := by
  intro pk1 pk2 pk3 pk4 pk5 pk6 pk7
  have h7 := Nat.le_of_succ_le h; have h6 := Nat.le_of_succ_le h7
  have h5 := Nat.le_of_succ_le h6; have h4 := Nat.le_of_succ_le h5
  exact write_next b7 (write_next b6 (write_next b5
    (write_next b4 (write_4_eq buf pos b0 b1 b2 b3 h4) rfl h5) rfl h6) rfl h7) rfl h

public theorem list_write_step (buf pfx data : List UInt8) (pos i : Nat)
    (hi : i < data.length) (hfit : pos + pfx.length + data.length ≤ buf.length) :
    let cur := buf.take pos ++ (pfx ++ data.take i) ++ buf.drop (pos + pfx.length + i)
    cur.take (pos + pfx.length + i) ++ [data[i]] ++ cur.drop (pos + pfx.length + i + 1) =
      buf.take pos ++ (pfx ++ data.take (i + 1)) ++ buf.drop (pos + pfx.length + (i + 1)) := by
  intro cur
  have hlen : (buf.take pos ++ (pfx ++ data.take i)).length = pos + pfx.length + i := by
    rw [List.length_append, List.length_append,
      List.length_take_of_le (Nat.le_trans (Nat.le_add_right pos _) (Nat.le_of_add_right_le hfit)),
      List.length_take_of_le (Nat.le_of_lt hi), Nat.add_assoc]
  have htk : cur.take (pos + pfx.length + i) = buf.take pos ++ (pfx ++ data.take i) :=
    List.take_left' hlen
  have hdp : cur.drop (pos + pfx.length + i + 1) = buf.drop (pos + pfx.length + (i + 1)) := by
    dsimp only [cur]; rw [← List.drop_drop, List.drop_left' hlen, List.drop_drop]; congr 1
  rw [htk, hdp, List.take_succ_eq_append_getElem hi]; simp only [List.append_assoc]

public theorem getD_eq_getElem {α : Type} (xs : List α) (d : α) (i : Nat) (h : i < xs.length) :
    xs.getD i d = xs[i] := by simp [List.getD, List.getElem?_eq_getElem h]

public theorem drop_take_1_getElem {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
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
  have h0 := split_1_byte_At p b0 (b1 :: rest)
    (by simp only [List.length_cons]; rw [Nat.add_comm 1, Nat.add_assoc, Nat.add_comm rest.length 2]
        exact h)
  have h1 := split_1_byte_At (p + 1#64) b1 rest
    (Nat.le_trans (Nat.add_le_add_right (by decide) _) h)
  rwa [h1, ptr_add_ofNat_assoc, ← sep_assoc] at h0

private theorem split_3_bytes_At (p : BitVec 64) (b0 b1 b2 : UInt8) (rest : List UInt8)
    (h : 3 + rest.length ≤ 2 ^ 64) :
    Eq ((b0 :: b1 :: b2 :: rest).At p) =
      (Eq ((Int.toBytes 1 b0.toBitVec.toInt).At p) ⋆
        Eq ((Int.toBytes 1 b1.toBitVec.toInt).At (p + 1#64)) ⋆
        Eq ((Int.toBytes 1 b2.toBitVec.toInt).At (p + 2#64)) ⋆ Eq (rest.At (p + 3#64))) := by
  have h0 := split_1_byte_At p b0 (b1 :: b2 :: rest)
    (by simp only [List.length_cons]; rw [Nat.add_comm 1, Nat.add_assoc, Nat.add_assoc,
      Nat.add_comm rest.length 3]; exact h)
  have h1 := split_2_bytes_At (p + 1#64) b1 b2 rest
    (Nat.le_trans (Nat.add_le_add_right (by decide) _) h)
  rw [h1] at h0; simp only [ptr_add_ofNat_assoc, ← sep_assoc] at h0; exact h0

public theorem length_splice_eq {α : Type} (xs mid : List α) (pos : Nat)
    (h : pos + mid.length ≤ xs.length) :
    (xs.take pos ++ mid ++ xs.drop (pos + mid.length)).length = xs.length := by
  rw [List.length_append, List.length_append,
    List.length_take_of_le (Nat.le_of_add_right_le h), List.length_drop, Nat.add_sub_of_le h]

private theorem bv32_or_xor_eq_zero_iff (diff : BitVec 32) (a b : UInt8) :
    (diff ||| (a.toBitVec.setWidth 32 ^^^ b.toBitVec.setWidth 32)) = 0#32 ↔
      diff = 0#32 ∧ a = b := by
  constructor
  · intro h
    have h0 : diff = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have := congrArg (fun x => x.getLsbD k) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      simp only [BitVec.getLsbD_zero]; exact this.1
    have h1 : a.toBitVec.setWidth 32 ^^^ b.toBitVec.setWidth 32 = 0#32 := by
      rw [h0, BitVec.zero_or] at h; exact h
    have hab : a.toBitVec = b.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have := congrArg (fun x => x.getLsbD k) h1
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        Nat.lt_trans hk (by decide : 8 < 32), decide_true, Bool.true_and] at this
      cases ha : a.toBitVec.getLsbD k <;> cases hb : b.toBitVec.getLsbD k <;>
        simp [ha, hb] at this ⊢
    exact ⟨h0, UInt8.toBitVec_inj.mp hab⟩
  · rintro ⟨rfl, rfl⟩; simp

/-! ## 2. FrameCalc Contracts (`Spec`) for All 15 `CBS` Functions -/

@[expose] public def cbsInitSpec : Spec [i64, i64, i64] [] :=
  fun (cbsPtr, dataPtr, len, ()) m Q _ =>
  ∃ (cbs0 : CBS) (R : Mem 64 → Prop), (Eq (cbs0.At cbsPtr) ⋆ R) m ∧
    ∀ m', (Eq (({ data := dataPtr, len := len } : CBS).At cbsPtr) ⋆ R) m' → Q () m'

@[expose] public def cbsDataSpec : Spec [i64] [i64] := fun (cbsPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (R : Mem 64 → Prop), (Eq (cbs.At cbsPtr) ⋆ R) m ∧ Q (cbs.data, ()) m

@[expose] public def cbsLenSpec : Spec [i64] [i64] := fun (cbsPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (R : Mem 64 → Prop), (Eq (cbs.At cbsPtr) ⋆ R) m ∧ Q (cbs.len, ()) m

@[expose] public def cbsSkipSpec : Spec [i64, i64] [i32] := fun (cbsPtr, len, ()) m Q _ =>
  ∃ (cbs : CBS) (R : Mem 64 → Prop), (Eq (cbs.At cbsPtr) ⋆ R) m ∧
    if len.toNat ≤ cbs.len.toNat then
      ∀ m', (Eq (({ data := cbs.data + len, len := cbs.len - len } : CBS).At cbsPtr) ⋆ R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] public def cbsGetU8Spec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 8) (R : Mem 64 → Prop), bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i8) outPtr out0 ⋆ R) m ∧
    if h : 1 ≤ bs.length then
      ∀ m', (Eq (({ data := cbs.data + 1#64, len := cbs.len - 1#64 } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbs.data) ⋆ cell (t := i8) outPtr (bs[0]'(by omega)).toBitVec ⋆ R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] public def cbsGetU16Spec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 16) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i16) outPtr out0 ⋆ R) m ∧
    if h : 2 ≤ bs.length then
      let v := decodeU16BE (bs[0]'(by omega)) (bs[1]'(by omega))
      ∀ m', (Eq (({ data := cbs.data + 2#64, len := cbs.len - 2#64 } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbs.data) ⋆ cell (t := i16) outPtr (BitVec.ofNat 16 v) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] public def cbsGetU24Spec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 32) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr out0 ⋆ R) m ∧
    if h : 3 ≤ bs.length then
      let v := decodeU24BE (bs[0]'(by omega)) (bs[1]'(by omega)) (bs[2]'(by omega))
      ∀ m', (Eq (({ data := cbs.data + 3#64, len := cbs.len - 3#64 } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr (BitVec.ofNat 32 v) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] public def cbsGetU32Spec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 32) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr out0 ⋆ R) m ∧
    if h : 4 ≤ bs.length then
      let v := decodeU32BE (bs[0]'(by omega)) (bs[1]'(by omega))
        (bs[2]'(by omega)) (bs[3]'(by omega))
      ∀ m', (Eq (({ data := cbs.data + 4#64, len := cbs.len - 4#64 } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr (BitVec.ofNat 32 v) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] public def cbsGetU64Spec : Spec [i64, i64] [i32] := fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 64) (R : Mem 64 → Prop),
    bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell64 outPtr out0 ⋆ R) m ∧
    if h : 8 ≤ bs.length then
      let v := decodeU64BE (bs[0]'(by omega)) (bs[1]'(by omega))
        (bs[2]'(by omega)) (bs[3]'(by omega)) (bs[4]'(by omega))
        (bs[5]'(by omega)) (bs[6]'(by omega)) (bs[7]'(by omega))
      ∀ m', (Eq (({ data := cbs.data + 8#64, len := cbs.len - 8#64 } : CBS).At cbsPtr) ⋆
        Eq (bs.At cbs.data) ⋆ cell64 outPtr (BitVec.ofNat 64 v) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] public def cbsGetBytesSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbsPtr, outPtr, len, ()) m Q _ =>
  ∃ (cbs out0 : CBS) (bs : List UInt8) (R : Mem 64 → Prop), bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m ∧
    if len.toNat ≤ bs.length then
      ∀ m', (Eq (({ data := cbs.data + len, len := cbs.len - len } : CBS).At cbsPtr) ⋆
        Eq (({ data := cbs.data, len := len } : CBS).At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m' →
        Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] public def cbsCopyBytesSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbsPtr, outPtr, len, ()) m Q _ =>
    ∃ (cbs : CBS) (bs outBs : List UInt8) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧ outBs.length = len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ Eq (outBs.At outPtr) ⋆ R) m ∧
      if len.toNat ≤ bs.length then
        ∀ m', (Eq (({ data := cbs.data + len, len := cbs.len - len } : CBS).At cbsPtr) ⋆
          Eq (bs.At cbs.data) ⋆ Eq ((bs.take len.toNat).At outPtr) ⋆ R) m' →
          Q (1#32, ()) m'
      else Q (0#32, ()) m

@[expose] public def cbsGetU8LenPrefixedSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs out0 : CBS) (bs : List UInt8) (R : Mem 64 → Prop), bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m ∧
    if 1 ≤ bs.length ∧ 1 + (bs.getD 0 0).toNat ≤ bs.length then
      let n := (bs.getD 0 0).toNat
      ∀ m', (Eq (({ data := cbs.data + BitVec.ofNat 64 (1 + n),
                    len := cbs.len - BitVec.ofNat 64 (1 + n) } : CBS).At cbsPtr) ⋆
        Eq (({ data := cbs.data + 1#64, len := BitVec.ofNat 64 n } : CBS).At outPtr) ⋆
        Eq (bs.At cbs.data) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] public def cbsGetU16LenPrefixedSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs out0 : CBS) (bs : List UInt8) (R : Mem 64 → Prop), bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m ∧
    if 2 ≤ bs.length ∧ 2 + decodeU16BE (bs.getD 0 0) (bs.getD 1 0) ≤ bs.length then
      let n := decodeU16BE (bs.getD 0 0) (bs.getD 1 0)
      ∀ m', (Eq (({ data := cbs.data + BitVec.ofNat 64 (2 + n),
                    len := cbs.len - BitVec.ofNat 64 (2 + n) } : CBS).At cbsPtr) ⋆
        Eq (({ data := cbs.data + 2#64, len := BitVec.ofNat 64 n } : CBS).At outPtr) ⋆
        Eq (bs.At cbs.data) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] public def cbsGetU24LenPrefixedSpec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
  ∃ (cbs out0 : CBS) (bs : List UInt8) (R : Mem 64 → Prop), bs.length = cbs.len.toNat ∧
    (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m ∧
    if 3 ≤ bs.length ∧
        3 + decodeU24BE (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) ≤ bs.length then
      let n := decodeU24BE (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0)
      ∀ m', (Eq (({ data := cbs.data + BitVec.ofNat 64 (3 + n),
                    len := cbs.len - BitVec.ofNat 64 (3 + n) } : CBS).At cbsPtr) ⋆
        Eq (({ data := cbs.data + 3#64, len := BitVec.ofNat 64 n } : CBS).At outPtr) ⋆
        Eq (bs.At cbs.data) ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

@[expose] public def cbsMemEqualSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbsPtr, dataPtr, len, ()) m Q _ =>
    ∃ (cbs : CBS) (bs dataBs : List UInt8) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧ dataBs.length = len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m ∧
      Q (if bs = dataBs then 1#32 else 0#32, ()) m

/-! ## 3. `CBS` `Func.wp` Proofs -/

private theorem cbs_not_lt {a b : BitVec 64} (h : b.toNat ≤ a.toNat) : ¬ (a < b) :=
  fun hlt => Nat.not_lt.mpr h (BitVec.lt_def.mp hlt)
private theorem cbs_lt {a b : BitVec 64} (h : ¬ (b.toNat ≤ a.toNat)) : a < b :=
  BitVec.lt_def.mpr (Nat.lt_of_not_le h)
private theorem cbs_lt_const {a : BitVec 64} {k : Nat} (hk : k < 2 ^ 64) (h : a.toNat < k) :
    a < BitVec.ofNat 64 k := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact h
private theorem cbs_not_lt_const {a : BitVec 64} {k : Nat} (hk : k < 2 ^ 64) (h : k ≤ a.toNat) :
    ¬ (a < BitVec.ofNat 64 k) := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact Nat.not_lt.mpr h
private theorem cbs_sub_not_lt {a d : BitVec 64} {k : Nat} (hk : k < 2 ^ 64)
    (hka : k ≤ a.toNat) (hd : d.toNat ≤ a.toNat - k) : ¬ (a - BitVec.ofNat 64 k < d) := by
  have hle : BitVec.ofNat 64 k ≤ a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact hka
  rw [BitVec.lt_def, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  exact Nat.not_lt.mpr hd
private theorem cbs_sub_lt {a d : BitVec 64} {k : Nat} (hk : k < 2 ^ 64)
    (hka : k ≤ a.toNat) (hd : ¬ (d.toNat ≤ a.toNat - k)) : a - BitVec.ofNat 64 k < d := by
  have hle : BitVec.ofNat 64 k ≤ a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact hka
  rw [BitVec.lt_def, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  exact Nat.lt_of_not_le hd

public theorem cbs_step_lt {i lim : BitVec 64} (hlt : i < lim) :
    i.toNat < lim.toNat ∧ (i + 1).toNat = i.toNat + 1 ∧ (i + 1).toNat ≤ lim.toNat ∧
    lim.toNat - (i + 1).toNat < lim.toNat - i.toNat := by
  rw [BitVec.lt_def] at hlt
  have hi1 : (i + 1).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt lim.isLt)]
  exact ⟨hlt, hi1, hi1 ▸ hlt, hi1 ▸ Nat.sub_succ_lt_self lim.toNat i.toNat hlt⟩

public theorem cbs_eq_of_le_not_lt {i lim : BitVec 64} (hle : i.toNat ≤ lim.toNat)
    (hnlt : ¬ (i < lim)) : i.toNat = lim.toNat :=
  Nat.le_antisymm hle (Nat.le_of_not_lt (fun hlt => hnlt (BitVec.lt_def.mpr hlt)))

public theorem CBS_init_wp (Γ : Env) :
    ∀ a m Q X, cbsInitSpec a m Q X → Func.wp Γ CBS_init_body a m Q X := by
  rintro ⟨cbsPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨cbs0, R, hm, hQ⟩
  unfold Func.wp CBS_init_body; sym => fsteps; fperm!

public theorem CBS_data_wp (Γ : Env) :
    ∀ a m Q X, cbsDataSpec a m Q X → Func.wp Γ CBS_data_body a m Q X := by
  rintro ⟨cbsPtr, ⟨⟩⟩ m Q X ⟨cbs, R, hm, hQ⟩
  unfold Func.wp CBS_data_body; sym => fsteps

public theorem CBS_len_wp (Γ : Env) :
    ∀ a m Q X, cbsLenSpec a m Q X → Func.wp Γ CBS_len_body a m Q X := by
  rintro ⟨cbsPtr, ⟨⟩⟩ m Q X ⟨cbs, R, hm, hQ⟩
  unfold Func.wp CBS_len_body; sym => fsteps

public theorem CBS_skip_wp (Γ : Env) :
    ∀ a m Q X, cbsSkipSpec a m Q X → Func.wp Γ CBS_skip_body a m Q X := by
  rintro ⟨cbsPtr, len, ⟨⟩⟩ m Q X ⟨cbs, R, hm, hpost⟩
  unfold Func.wp CBS_skip_body
  by_cases hle : len.toNat ≤ cbs.len.toNat
  · rw [ite_eq_left hle] at hpost
    have hbv : ¬ (cbs.len < len) := cbs_not_lt hle
    by_cases hz : len = 0#64
    · subst hz; sym => fsteps; tactic => simp only [BitVec.add_zero]; fperm!
    · sym => fsteps; fperm!
  · rw [ite_eq_right hle] at hpost
    have hbv : cbs.len < len := cbs_lt hle; sym => fsteps

public theorem CBS_get_u8_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU8Spec a m Q X → Func.wp Γ CBS_get_u8_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u8_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  cases bs with
  | nil =>
    simp only [List.length_nil] at hlen hpost
    simp only [show ¬ (1 ≤ 0) by decide, ↓reduceDIte] at hpost
    have hlt : cbs.len < 1#64 := cbs_lt_const (by decide) (hlen ▸ Nat.zero_lt_one)
    sym => fsteps
  | cons b0 rest =>
    simp only [List.length_cons] at hlen
    simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte, List.getElem_cons_zero] at hpost
    have hge : ¬ (cbs.len < 1#64) := cbs_not_lt_const (by decide) (hlen ▸ Nat.le_add_left 1 _)
    sym => fsteps; tactic =>
      simp (config := { zetaDelta := true }) only
        [List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
      fperm!

public theorem CBS_get_u16_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU16Spec a m Q X → Func.wp Γ CBS_get_u16_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u16_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt : bs.length < 2
  · simp only [Nat.not_le.mpr hlt, ↓reduceDIte] at hpost
    have hbv : cbs.len < 2#64 := cbs_lt_const (by decide) (hlen ▸ hlt); sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩ <;>
      first | (simp only [List.length_cons, List.length_nil] at hlt; exact absurd (by decide) hlt)
            | skip
    simp only [List.length_cons] at hlen
    simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte,
      List.getElem_cons_zero, List.getElem_cons_succ] at hpost
    have hbv : ¬ (cbs.len < 2#64) := cbs_not_lt_const (by decide) (hlen ▸ Nat.le_add_left 2 _)
    sym => fsteps; tactic =>
      simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
        List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
      rw [← decodeU16BE_bv16]; fperm!

public theorem CBS_get_u24_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU24Spec a m Q X → Func.wp Γ CBS_get_u24_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u24_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt : bs.length < 3
  · simp only [Nat.not_le.mpr hlt, ↓reduceDIte] at hpost
    have hbv : cbs.len < 3#64 := cbs_lt_const (by decide) (hlen ▸ hlt); sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩ <;>
      first | (simp only [List.length_cons, List.length_nil] at hlt; exact absurd (by decide) hlt)
            | skip
    simp only [List.length_cons] at hlen
    simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte,
      List.getElem_cons_zero, List.getElem_cons_succ] at hpost
    have hbv : ¬ (cbs.len < 3#64) := cbs_not_lt_const (by decide) (hlen ▸ Nat.le_add_left 3 _)
    sym => fsteps; tactic =>
      simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
        List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
      rw [← decodeU24BE_bv32]; fperm!

public theorem CBS_get_u32_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU32Spec a m Q X → Func.wp Γ CBS_get_u32_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u32_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt : bs.length < 4
  · simp only [Nat.not_le.mpr hlt, ↓reduceDIte] at hpost
    have hbv : cbs.len < 4#64 := cbs_lt_const (by decide) (hlen ▸ hlt); sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;>
      first | (simp only [List.length_cons, List.length_nil] at hlt; exact absurd (by decide) hlt)
            | skip
    simp only [List.length_cons] at hlen
    simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte,
      List.getElem_cons_zero, List.getElem_cons_succ] at hpost
    have hbv : ¬ (cbs.len < 4#64) := cbs_not_lt_const (by decide) (hlen ▸ Nat.le_add_left 4 _)
    sym => fsteps; tactic =>
      simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
        List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
      rw [← decodeU32BE_bv32]; fperm!

public theorem CBS_get_u64_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU64Spec a m Q X → Func.wp Γ CBS_get_u64_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u64_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt : bs.length < 8
  · simp only [Nat.not_le.mpr hlt, ↓reduceDIte] at hpost
    have hbv : cbs.len < 8#64 := cbs_lt_const (by decide) (hlen ▸ hlt); sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6,
      _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      first | (simp only [List.length_cons, List.length_nil] at hlt; exact absurd (by decide) hlt)
            | skip
    simp only [List.length_cons] at hlen
    simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte,
      List.getElem_cons_zero, List.getElem_cons_succ] at hpost
    have hbv : ¬ (cbs.len < 8#64) := cbs_not_lt_const (by decide) (hlen ▸ Nat.le_add_left 8 _)
    sym => fsteps; tactic =>
      simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
        List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
      rw [← decodeU64BE_bv64]; fperm!

public theorem CBS_get_bytes_wp (Γ : Env) :
    ∀ a m Q X, cbsGetBytesSpec a m Q X → Func.wp Γ CBS_get_bytes_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, len, ⟨⟩⟩ m Q X ⟨cbs, out0, bs, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_bytes_body
  by_cases hle : len.toNat ≤ bs.length
  · rw [ite_eq_left hle] at hpost
    have hbv : ¬ (cbs.len < len) := cbs_not_lt (hlen ▸ hle)
    by_cases hz : len = 0#64
    · subst hz; sym => fsteps; tactic => simp only [BitVec.add_zero]; fperm!
    · sym => fsteps; fperm!
  · rw [ite_eq_right hle] at hpost
    have hbv : cbs.len < len := cbs_lt (hlen ▸ hle); sym => fsteps

public theorem CBS_copy_bytes_wp (Γ : Env) :
    ∀ a m Q X, cbsCopyBytesSpec a m Q X → Func.wp Γ CBS_copy_bytes_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, len, ⟨⟩⟩ m Q X ⟨cbs, bs, outBs, R, hlenBs, hlenOut, hm, hpost⟩
  unfold Func.wp CBS_copy_bytes_body
  have hfitBs : bs.length ≤ 2 ^ 64 := hlenBs ▸ Nat.le_of_lt cbs.len.isLt
  have hfitOut : outBs.length ≤ 2 ^ 64 := hlenOut ▸ Nat.le_of_lt len.isLt
  by_cases hle : len.toNat ≤ bs.length
  · rw [ite_eq_left hle] at hpost
    have hbv : ¬ (cbs.len < len) := cbs_not_lt (hlenBs ▸ hle)
    by_cases hz : len = 0#64
    · subst hz
      have houtNil : outBs = [] := List.eq_nil_of_length_eq_zero hlenOut
      sym => fsteps; tactic =>
        simp only [BitVec.add_zero, show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero]
        rw [houtNil] at *; fperm!
    · let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
        i.toNat ≤ len.toNat ∧
        (bs.take i.toNat ++ outBs.drop i.toNat).length = len.toNat ∧
        (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆
          Eq ((bs.take i.toNat ++ outBs.drop i.toNat).At outPtr) ⋆ R) m'
      sym =>
        fsteps
        ftactic =>
          refine wp_loop_inv Inv (fun (i, ()) _ => len.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
        · fsteps; tactic =>
            refine ⟨Nat.zero_le _, by simp [hlenOut], ?_⟩
            rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.drop_zero,
              List.nil_append]
            fperm!
        · fsteps
          · tactic => exact (cbs_step_lt ‹i < len›).2.2.2
          · tactic =>
              obtain ⟨hiLtLen, hi1Eq, hi1Le, _⟩ := cbs_step_lt ‹i < len›
              refine ⟨hi1Le, ?_, ?_⟩
              · rw [List.length_append, List.length_take_of_le (Nat.le_trans hi1Le hle),
                  List.length_drop, hlenOut, Nat.add_sub_of_le hi1Le]
              · refine sep_eq_target2 (by fperm!) ?_
                fold_pk
                have hiLt : i.toNat < bs.length := Nat.lt_of_lt_of_le hiLtLen hle
                have h0 := FC.ofInt_ofBytes_singleton (bs[i.toNat]'hiLt)
                have hd1 : (bs.drop i.toNat).take 1 = [bs[i.toNat]'hiLt] :=
                  drop_take_1_getElem bs i.toNat hiLt
                simp (config := { zetaDelta := true }) only [hd1, h0, toBytes_1_bv8]
                simp only [UInt8.ofNat_toNat, UInt8.toNat_toBitVec]
                have hst := list_write_step outBs [] (bs.take len.toNat) 0 i.toNat
                  (by rw [List.length_take_of_le hle]; exact hiLtLen)
                  (by rw [List.length_nil, List.length_take_of_le hle, hlenOut, Nat.zero_add]
                      exact Nat.le_refl _)
                simp only [List.take_zero, List.nil_append, List.length_nil, Nat.zero_add,
                  Nat.add_zero, List.take_take] at hst
                have hm1 : min i.toNat len.toNat = i.toNat := Nat.min_eq_left (Nat.le_of_lt hiLtLen)
                have hm2 : min (i.toNat + 1) len.toNat = i.toNat + 1 :=
                  Nat.min_eq_left (hi1Eq ▸ hi1Le)
                have hge : (bs.take len.toNat)[i.toNat]'(by
                    rw [List.length_take_of_le hle]; exact hiLtLen) = bs[i.toNat]'hiLt :=
                  List.getElem_take
                rw [hm1, hm2, hge] at hst; rw [hi1Eq]; exact hst
          · tactic =>
              have hiEq : i.toNat = len.toNat :=
                cbs_eq_of_le_not_lt ‹i.toNat ≤ len.toNat› ‹¬ (i < len)›
              have hd0 : outBs.drop i.toNat = [] :=
                List.drop_eq_nil_of_le (hlenOut.symm ▸ hiEq ▸ Nat.le_refl _)
              refine sep_eq_target2 (by fperm!) ?_
              fold_pk; rw [hd0, hiEq, List.append_nil]
  · rw [ite_eq_right hle] at hpost
    have hbv : cbs.len < len := cbs_lt (hlenBs ▸ hle); sym => fsteps

private theorem lp_pos {k n r : Nat} (h : n ≤ r) : k ≤ r + k ∧ k + n ≤ r + k :=
  ⟨Nat.le_add_left k r, Nat.add_comm r k ▸ Nat.add_le_add_left h k⟩
private theorem lp_neg {k n r : Nat} (h : ¬ n ≤ r) : ¬ (k ≤ r + k ∧ k + n ≤ r + k) :=
  fun hc => h (Nat.le_of_add_le_add_left (Nat.add_comm r k ▸ hc.2))

public theorem CBS_get_u8_length_prefixed_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU8LenPrefixedSpec a m Q X →
      Func.wp Γ CBS_get_u8_length_prefixed_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, bs, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u8_length_prefixed_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  cases bs with
  | nil =>
    simp only [List.length_nil] at hlen; rw [ite_eq_right (by simp)] at hpost
    have hbv : cbs.len < 1#64 := cbs_lt_const (by decide) (hlen ▸ Nat.zero_lt_one); sym => fsteps
  | cons b0 rest =>
    simp only [List.length_cons] at hlen hfit
    have hbv1 : ¬ (cbs.len < 1#64) := cbs_not_lt_const (by decide) (hlen ▸ Nat.le_add_left 1 _)
    have hsplit := split_1_byte_At cbs.data b0 rest (Nat.add_comm 1 rest.length ▸ hfit)
    have hb0 : (b0.toBitVec.setWidth 64).toNat = b0.toNat := by
      rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
        Nat.mod_eq_of_lt (Nat.lt_trans b0.toNat_lt (by decide : 2 ^ 8 < 2 ^ 64))]
    have hsubEq : cbs.len.toNat - 1 = rest.length := hlen ▸ Nat.add_sub_cancel rest.length 1
    by_cases hsub : b0.toNat ≤ rest.length
    · rw [ite_eq_left (show 1 ≤ (b0 :: rest).length ∧
          1 + ((b0 :: rest).getD 0 0).toNat ≤ (b0 :: rest).length from lp_pos (k := 1) hsub)]
        at hpost
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hpost
      have hbv2 : ¬ (cbs.len - 1#64 < b0.toBitVec.setWidth 64) :=
        cbs_sub_not_lt (by decide) (hlen ▸ Nat.le_add_left 1 _) (hb0.symm ▸ hsubEq.symm ▸ hsub)
      have hset : b0.toBitVec.setWidth 64 = BitVec.ofNat 64 b0.toNat :=
        BitVec.eq_of_toNat_eq (by simp [hb0])
      rw [hsplit] at hm hpost
      sym =>
        fsteps; tactic => rw [hset, show (1#64 + BitVec.ofNat 64 b0.toNat) =
          BitVec.ofNat 64 (1 + b0.toNat) from (BitVec.ofNat_add 1 b0.toNat).symm] at *; fperm!
    · rw [ite_eq_right (show ¬ (1 ≤ (b0 :: rest).length ∧
          1 + ((b0 :: rest).getD 0 0).toNat ≤ (b0 :: rest).length) from lp_neg (k := 1) hsub)]
        at hpost
      have hbv2 : cbs.len - 1#64 < b0.toBitVec.setWidth 64 :=
        cbs_sub_lt (by decide) (hlen ▸ Nat.le_add_left 1 _) (hb0.symm ▸ hsubEq.symm ▸ hsub)
      rw [hsplit] at hm; sym => fsteps

public theorem CBS_get_u16_length_prefixed_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU16LenPrefixedSpec a m Q X →
      Func.wp Γ CBS_get_u16_length_prefixed_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, bs, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u16_length_prefixed_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt2 : bs.length < 2
  · rw [ite_eq_right (fun h => Nat.not_le.mpr hlt2 h.1)] at hpost
    have hbv : cbs.len < 2#64 := cbs_lt_const (by decide) (hlen ▸ hlt2); sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩ <;>
      first | (simp only [List.length_cons, List.length_nil] at hlt2; exact absurd (by decide) hlt2)
            | skip
    simp only [List.length_cons] at hlen hfit
    have hbv1 : ¬ (cbs.len < 2#64) := cbs_not_lt_const (by decide) (hlen ▸ Nat.le_add_left 2 _)
    have hdec := decodeU16BE_bv64 b0 b1
    have hsplit := split_2_bytes_At cbs.data b0 b1 rest (Nat.add_comm 2 rest.length ▸ hfit)
    have hdecNat : (BitVec.ofNat 64 (decodeU16BE b0 b1)).toNat = decodeU16BE b0 b1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt
        (Nat.lt_trans (u8_h2_lt b0 b1) (by decide : 2 ^ 16 < 2 ^ 64))
    have hsubEq : cbs.len.toNat - 2 = rest.length := hlen ▸ Nat.add_sub_cancel rest.length 2
    by_cases hsub : decodeU16BE b0 b1 ≤ rest.length
    · rw [ite_eq_left (show 2 ≤ (b0 :: b1 :: rest).length ∧
          2 + decodeU16BE ((b0 :: b1 :: rest).getD 0 0) ((b0 :: b1 :: rest).getD 1 0) ≤
            (b0 :: b1 :: rest).length from lp_pos (k := 2) hsub)] at hpost
      dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hpost
      have hbv2 : ¬ (cbs.len - 2#64 < (b0.toBitVec.setWidth 64 <<< (8 : Nat) |||
          b1.toBitVec.setWidth 64)) := by
        rw [hdec]; exact cbs_sub_not_lt (by decide) (hlen ▸ Nat.le_add_left 2 _)
          (hdecNat.symm ▸ hsubEq.symm ▸ hsub)
      rw [hsplit] at hm hpost
      sym =>
        fsteps; tactic => rw [hdec, show (2#64 + BitVec.ofNat 64 (decodeU16BE b0 b1)) =
          BitVec.ofNat 64 (2 + decodeU16BE b0 b1) from
          (BitVec.ofNat_add 2 (decodeU16BE b0 b1)).symm] at *; fperm!
    · rw [ite_eq_right (show ¬ (2 ≤ (b0 :: b1 :: rest).length ∧
          2 + decodeU16BE ((b0 :: b1 :: rest).getD 0 0) ((b0 :: b1 :: rest).getD 1 0) ≤
            (b0 :: b1 :: rest).length) from lp_neg (k := 2) hsub)] at hpost
      have hbv2 : cbs.len - 2#64 < (b0.toBitVec.setWidth 64 <<< (8 : Nat) |||
          b1.toBitVec.setWidth 64) := by
        rw [hdec]; exact cbs_sub_lt (by decide) (hlen ▸ Nat.le_add_left 2 _)
          (hdecNat.symm ▸ hsubEq.symm ▸ hsub)
      rw [hsplit] at hm; sym => fsteps

public theorem CBS_get_u24_length_prefixed_wp (Γ : Env) :
    ∀ a m Q X, cbsGetU24LenPrefixedSpec a m Q X →
      Func.wp Γ CBS_get_u24_length_prefixed_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, out0, bs, R, hlen, hm, hpost⟩
  unfold Func.wp CBS_get_u24_length_prefixed_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt3 : bs.length < 3
  · rw [ite_eq_right (fun h => Nat.not_le.mpr hlt3 h.1)] at hpost
    have hbv : cbs.len < 3#64 := cbs_lt_const (by decide) (hlen ▸ hlt3); sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩ <;>
      first | (simp only [List.length_cons, List.length_nil] at hlt3; exact absurd (by decide) hlt3)
            | skip
    simp only [List.length_cons] at hlen hfit
    have hbv1 : ¬ (cbs.len < 3#64) := cbs_not_lt_const (by decide) (hlen ▸ Nat.le_add_left 3 _)
    have hdec := decodeU24BE_bv64 b0 b1 b2
    have hsplit := split_3_bytes_At cbs.data b0 b1 b2 rest (Nat.add_comm 3 rest.length ▸ hfit)
    have hdecNat : (BitVec.ofNat 64 (decodeU24BE b0 b1 b2)).toNat = decodeU24BE b0 b1 b2 := by
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (decodeU24BE_lt24 b0 b1 b2) (by decide : 2^24 < 2^64))]
    have hsubEq : cbs.len.toNat - 3 = rest.length := hlen ▸ Nat.add_sub_cancel rest.length 3
    by_cases hsub : decodeU24BE b0 b1 b2 ≤ rest.length
    · rw [ite_eq_left (show 3 ≤ (b0 :: b1 :: b2 :: rest).length ∧
          3 + decodeU24BE ((b0 :: b1 :: b2 :: rest).getD 0 0) ((b0 :: b1 :: b2 :: rest).getD 1 0)
            ((b0 :: b1 :: b2 :: rest).getD 2 0) ≤ (b0 :: b1 :: b2 :: rest).length from
          lp_pos (k := 3) hsub)] at hpost
      dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hpost
      have hbv2 : ¬ (cbs.len - 3#64 < (((b0.toBitVec.setWidth 64 <<< (16 : Nat)) |||
          (b1.toBitVec.setWidth 64 <<< (8 : Nat))) ||| b2.toBitVec.setWidth 64)) := by
        rw [hdec]; exact cbs_sub_not_lt (by decide) (hlen ▸ Nat.le_add_left 3 _)
          (hdecNat.symm ▸ hsubEq.symm ▸ hsub)
      rw [hsplit] at hm hpost
      sym =>
        fsteps; tactic => rw [hdec, show (3#64 + BitVec.ofNat 64 (decodeU24BE b0 b1 b2)) =
          BitVec.ofNat 64 (3 + decodeU24BE b0 b1 b2) from
          (BitVec.ofNat_add 3 (decodeU24BE b0 b1 b2)).symm] at *; fperm!
    · rw [ite_eq_right (show ¬ (3 ≤ (b0 :: b1 :: b2 :: rest).length ∧
          3 + decodeU24BE ((b0 :: b1 :: b2 :: rest).getD 0 0) ((b0 :: b1 :: b2 :: rest).getD 1 0)
            ((b0 :: b1 :: b2 :: rest).getD 2 0) ≤ (b0 :: b1 :: b2 :: rest).length) from
          lp_neg (k := 3) hsub)] at hpost
      have hbv2 : cbs.len - 3#64 < (((b0.toBitVec.setWidth 64 <<< (16 : Nat)) |||
          (b1.toBitVec.setWidth 64 <<< (8 : Nat))) ||| b2.toBitVec.setWidth 64) := by
        rw [hdec]; exact cbs_sub_lt (by decide) (hlen ▸ Nat.le_add_left 3 _)
          (hdecNat.symm ▸ hsubEq.symm ▸ hsub)
      rw [hsplit] at hm; sym => fsteps

public theorem CBS_mem_equal_wp (Γ : Env) :
    ∀ a m Q X, cbsMemEqualSpec a m Q X → Func.wp Γ CBS_mem_equal_body a m Q X := by
  rintro ⟨cbsPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨cbs, bs, dataBs, R, hlenBs, hlenData, hm, hpost⟩
  unfold Func.wp CBS_mem_equal_body
  have hfitBs : bs.length ≤ 2 ^ 64 := hlenBs ▸ Nat.le_of_lt cbs.len.isLt
  have hfitData : dataBs.length ≤ 2 ^ 64 := hlenData ▸ Nat.le_of_lt len.isLt
  by_cases hlenEq : cbs.len = len
  · have hlenBsEq : bs.length = len.toNat := by rw [hlenBs, hlenEq]
    let Inv : Tup Val [i32, i64] → Mem 64 → Prop := fun (diff, i, ()) m' =>
      m' = m ∧ i.toNat ≤ len.toNat ∧
      (diff = 0#32 ↔ bs.take i.toNat = dataBs.take i.toNat) ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m'
    sym =>
      fsteps
      ftactic =>
        refine wp_loop_inv Inv (fun (_, i, ()) _ => len.toNat - i.toNat)
          (fun J hJ => ?_) (fun J (diff, i, ()) m' hInv ih => ?_)
      · fsteps; tactic => exact ⟨rfl, Nat.zero_le _, by simp, by fperm!⟩
      · ftactic => rename_i hmEq hiLe hdiffIff hmInv
        fsteps
        · tactic => exact (cbs_step_lt ‹i < len›).2.2.2
        · tactic =>
            obtain ⟨hiLtLen, hi1Eq, hi1Le, _⟩ := cbs_step_lt ‹i < len›
            have hiLtBs : i.toNat < bs.length := hlenBsEq.symm ▸ hiLtLen
            have hiLtData : i.toNat < dataBs.length := hlenData.symm ▸ hiLtLen
            have hdBs := drop_take_1_getElem bs i.toNat hiLtBs
            have hdData := drop_take_1_getElem dataBs i.toNat hiLtData
            have h0Bs := FC.ofInt_ofBytes_singleton (bs[i.toNat]'hiLtBs)
            have h0Data := FC.ofInt_ofBytes_singleton (dataBs[i.toNat]'hiLtData)
            refine ⟨hmEq, hi1Le, ?_, by fperm!⟩
            simp (config := { zetaDelta := true }) only [hdBs, hdData, h0Bs, h0Data]
            rw [hi1Eq,
              List.take_succ_eq_append_getElem hiLtBs, List.take_succ_eq_append_getElem hiLtData,
              bv32_or_xor_eq_zero_iff, hdiffIff]
            constructor
            · rintro ⟨h1, h2⟩; rw [h1, h2]
            · intro h
              have hlen1 : (bs.take i.toNat).length = (dataBs.take i.toNat).length := by
                rw [List.length_take_of_le (Nat.le_of_lt hiLtBs),
                  List.length_take_of_le (Nat.le_of_lt hiLtData)]
              have := List.append_inj h hlen1
              exact ⟨this.1, (List.cons.inj this.2).1⟩
        · tactic =>
            have hiEq : i.toNat = len.toNat := cbs_eq_of_le_not_lt hiLe ‹¬ (i < len)›
            have hdz : diff = 0#32 := ‹diff = 0#32›
            have heq : bs = dataBs := by
              rw [hiEq, ← hlenBsEq, List.take_length, hlenBsEq, ← hlenData,
                List.take_length] at hdiffIff
              exact hdiffIff.mp hdz
            rw [ite_eq_left heq] at hpost; exact hmEq ▸ hpost
        · tactic =>
            have hiEq : i.toNat = len.toNat := cbs_eq_of_le_not_lt hiLe ‹¬ (i < len)›
            have hdz : diff ≠ 0#32 := ‹diff ≠ 0#32›
            have hne : bs ≠ dataBs := by
              rw [hiEq, ← hlenBsEq, List.take_length, hlenBsEq, ← hlenData,
                List.take_length] at hdiffIff
              intro h; exact hdz (hdiffIff.mpr h)
            rw [ite_eq_right hne] at hpost; exact hmEq ▸ hpost
  · have hne : bs ≠ dataBs := by
      intro heq; apply hlenEq; apply BitVec.eq_of_toNat_eq; rw [← hlenBs, ← hlenData, heq]
    rw [ite_eq_right hne] at hpost; sym => fsteps

end LeanQbe.T.Examples.Crypto.CbsCbb
