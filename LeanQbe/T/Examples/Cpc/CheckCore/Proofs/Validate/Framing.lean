/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

/-!
# Header & Step-Stream Framing WP Proofs (`Cpc.Proofs.Validate.Framing`)

Proves `<= std3` (`set_option framecalc.check true`, `0` `maxHeartbeats` bumps) WP soundness for:
- `cpc_prob_hdr_ok`
- `cpc_check_step_framing`
- `cpc_cert_hdr_ok`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. `BitVec` Offset, Odd-Padding Alignment, & `O(1)` Header-Slice Load Helpers -/

private theorem wp_load_u32_zero {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base)
    (hlen : 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : bs.take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hm1 := hm
  rw [bytes_prefix_rw base bs (Int.toBytes 4 v.toInt) 4 hlen hfit hslice, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (by decide)

private theorem wp_load_u32_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hlen : off + 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hm1 : (bytes (base + BitVec.ofNat 64 off) (Int.toBytes 4 v.toInt) ⋆
      (bytes base (bs.take off) ⋆
       bytes (base + BitVec.ofNat 64 (off + 4)) (bs.drop (off + 4)) ⋆ R)) m := by
    rw [bytes_slice_rw base bs (Int.toBytes 4 v.toInt) off 4 hlen hfit hslice] at hm
    framecalc using hm
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (by decide)

private theorem wp_load_probHdr_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (hk : wp Γ Q X (k ph.magic) m)
    (ha : a.val = base := by rfl) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_zero hm ha (by rw [ph.toBytes_length]; decide)
    (by rw [ph.toBytes_length]; decide) ph.slice_magic hk

private theorem wp_load_probHdr_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} (off : Nat) {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m)
    (hslice : (ph.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m)
    (ha : a.val = base + BitVec.ofNat 64 off := by rfl) (hb : off + 4 ≤ 64 := by decide) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_off hm ha (by rw [ph.toBytes_length]; exact hb)
    (by rw [ph.toBytes_length]; decide) hslice hk

private theorem wp_load_certHdr_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (hk : wp Γ Q X (k ch.magic) m)
    (ha : a.val = base := by rfl) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_zero hm ha (by rw [ch.toBytes_length]; decide)
    (by rw [ch.toBytes_length]; decide) ch.slice_magic hk

private theorem wp_load_certHdr_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} (off : Nat) {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m)
    (hslice : (ch.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m)
    (ha : a.val = base + BitVec.ofNat 64 off := by rfl) (hb : off + 4 ≤ 64 := by decide) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_off hm ha (by rw [ch.toBytes_length]; exact hb)
    (by rw [ch.toBytes_length]; decide) hslice hk

private theorem wp_load_stepHdr_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base sh.toBytes ⋆ R) m) (ha : a.val = base)
    (hk : wp Γ Q X (k sh.opc_flags) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_zero hm ha (by rw [sh.toBytes_length]; decide)
    (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags hk

private theorem wp_load_stepHdr_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} (off : Nat) {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base sh.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hb : off + 4 ≤ 16) (hslice : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_off hm ha (by rw [sh.toBytes_length]; exact hb)
    (by rw [sh.toBytes_length]; decide) hslice hk


private theorem align8_odd_u32_pad {off n : Nat} (hmod8 : off % 8 = 0) (hodd : n % 2 = 1) :
    off + 4 * n + 4 = Wire.align8 (off + 4 * n) := by
  unfold Wire.align8
  omega

private theorem align8_add_mul16 {a : Nat} (ha : a % 8 = 0) (n : Nat) :
    Wire.align8 (a + n * 16) = a + 16 * n := by
  simp only [Wire.align8]; omega

private theorem align8_add_mul8 {a : Nat} (ha : a % 8 = 0) (n : Nat) :
    Wire.align8 (a + n * 8) = a + 8 * n := by
  simp only [Wire.align8]; omega

private theorem bv32_and1_ne0_of_odd {x : BitVec 32} (hodd : x.toNat % 2 = 1) :
    x &&& 1#32 ≠ 0#32 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
    show (0#32 : BitVec 32).toNat = 0 from rfl] at h1
  have hmod : x.toNat &&& 1 = x.toNat % 2 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  omega

private theorem bv32_odd_of_and1_ne0 {x : BitVec 32} (hne : ¬ (x &&& (1 : Val i32) = 0)) :
    x.toNat % 2 = 1 := by
  have hmod : (x &&& 1#32).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  by_cases h0 : x.toNat % 2 = 0
  · exfalso
    apply hne
    change x &&& 1#32 = 0#32
    apply BitVec.eq_of_toNat_eq
    rw [hmod, h0]; rfl
  · omega

private theorem ptr_align8_u32_idx {base : BitVec 64} {off : Nat} (hmod8 : off % 8 = 0) :
    base + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (4 * (off / 4)) := by
  rw [show 4 * (off / 4) = off by omega]

private theorem pad_u32_word_lt {off len : Nat} {n : BitVec 32}
    (hmod8 : off % 8 = 0) (hle : Wire.align8 (off + 4 * n.toNat) ≤ len) (hodd : n.toNat % 2 = 1) :
    4 * (off / 4 + n.toNat) + 4 ≤ len := by
  have := align8_odd_u32_pad hmod8 hodd
  omega

private theorem u32AtBytes_eq_zero_of_bv32 {bs : List UInt8} {idx : Nat}
    (hw : BitVec.ofNat 32 (u32AtBytes bs idx) = 0#32) :
    u32AtBytes bs idx = 0 := by
  have h1 := congrArg BitVec.toNat hw
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt bs idx)] at h1
  exact h1

private theorem nat_lt_u32max_of_not_ge {n : Nat}
    (h : ¬ (OfNat.ofNat 4294967295 : Val (Ty.bits 32)).toNat ≤ n) :
    n < 4294967295 :=
  Nat.lt_of_not_ge h

private theorem bv32_mod8_eq0_of_and7 {x : BitVec 32} (h : x &&& 7#32 = 0#32) :
    x.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (7#32 : BitVec 32).toNat = 7 from rfl,
    show (0#32 : BitVec 32).toNat = 0 from rfl,
    Nat.and_two_pow_sub_one_eq_mod x.toNat 3] at h1
  exact h1

private theorem bv64_shl2_of_u32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    x <<< 2#64 = BitVec.ofNat 64 (4 * x.toNat) :=
  bv64_shl2_eq (by omega)

private theorem step_hdr_off_le {stepOff pos stepWords len : Nat}
    (hpos4 : pos + 4 ≤ stepWords) (hswFit : stepOff + 4 * stepWords ≤ len) :
    stepOff + 4 * pos + 16 ≤ len := by
  omega

private theorem nat_sub_add1_lt {n s : Nat} (h : s < n) : n - (s + 1) < n - s := by omega

private theorem nat_sub_eq_sub_add1 {n s : Nat} (h : s < n) : n - s = (n - (s + 1)) + 1 := by omega

private theorem bv32_add1_toNat_of_lt {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + (1 : BitVec 32)).toNat = x.toNat + 1 := by
  change (x + 1#32).toNat = x.toNat + 1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32)]; exact h)]

private theorem bv64_add4_le_sw32 {pos : BitVec 64} {sw : BitVec 32}
    (hpos : pos.toNat ≤ sw.toNat)
    (hnot : ¬ sw.toNat % 2 ^ 64 < (pos.toNat + (4 : BitVec 64).toNat) % 2 ^ 64) :
    pos.toNat + 4 ≤ sw.toNat := by
  have hsw := sw.isLt
  rw [show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : sw.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : pos.toNat + 4 < 2 ^ 64)] at hnot
  exact Nat.le_of_not_lt hnot

private theorem bv64_add4_sw32_sw32_toNat {pos : BitVec 64} {a b : BitVec 32}
    (hpos : pos.toNat < 2 ^ 33) :
    (pos + (4 : BitVec 64) + BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat =
      pos.toNat + 4 + a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  change (pos + 4#64 + BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = _
  have ha1 : (pos + 4#64).toNat = pos.toNat + 4 :=
    bv64_add_toNat (by rw [show (4#64 : BitVec 64).toNat = 4 from rfl]; omega)
  have ha2 : (pos + 4#64 + BitVec.setWidth 64 a).toNat = pos.toNat + 4 + a.toNat := by
    rw [bv64_add_toNat (by rw [ha1, bv32_setWidth64_toNat]; omega), ha1, bv32_setWidth64_toNat]
  rw [bv64_add_toNat (by rw [ha2, bv32_setWidth64_toNat]; omega), ha2, bv32_setWidth64_toNat]

private theorem step_next_le_of_not_ult {pos : BitVec 64} {sw a b : BitVec 32}
    (hpos : pos.toNat < 2 ^ 33)
    (hnot : ¬ sw.toNat % 2 ^ 64 <
      (pos.toNat + (4 : BitVec 64).toNat + a.toNat + b.toNat) % 2 ^ 64) :
    pos.toNat + 4 + a.toNat + b.toNat ≤ sw.toNat := by
  have hsw := sw.isLt; have ha := a.isLt; have hb := b.isLt
  rw [show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : sw.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : pos.toNat + 4 + a.toNat + b.toNat < 2 ^ 64)] at hnot
  exact Nat.le_of_not_lt hnot

private theorem u16_opc_ne0_of_and_ffff_ne0 {sh : CpcStepHdr}
    (hne : ¬ (sh.opc_flags &&& (65535 : BitVec 32) = 0)) :
    sh.toWire.opc ≠ 0 := by
  intro h0
  apply hne
  have h16 : sh.opc_flags.toNat % 65536 = 0 := congrArg UInt16.toNat h0
  have hand : (sh.opc_flags &&& 0xFFFF#32).toNat = sh.opc_flags.toNat % 65536 := by
    rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 65535 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod sh.opc_flags.toNat 16
  change sh.opc_flags &&& 0xFFFF#32 = 0#32
  apply BitVec.eq_of_toNat_eq
  rw [hand, h16]; rfl

private theorem bv64_ofNat_toNat_42 {k : Nat} (hk : k < 2 ^ 42) :
    (BitVec.ofNat 64 k).toNat = k :=
  bv64_ofNat_toNat_of_lt (Nat.lt_trans hk (by decide))

private theorem bv64_ofNat_add_sw32_toNat {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 40) :
    (BitVec.ofNat 64 off + BitVec.setWidth 64 n).toNat = off + n.toNat := by
  have hn := n.isLt
  have ho := bv64_ofNat_toNat_42 (by omega : off < 2 ^ 42)
  rw [bv64_add_toNat (by rw [ho, bv32_setWidth64_toNat]; omega), ho, bv32_setWidth64_toNat]

private theorem bv64_ofNat_add_sw32_shl2_toNat {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 40) :
    (BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)).toNat = off + 4 * n.toNat := by
  have hn := n.isLt
  have ho := bv64_ofNat_toNat_42 (by omega : off < 2 ^ 42)
  have h4 := bv64_ofNat_toNat_42 (by omega : 4 * n.toNat < 2 ^ 42)
  rw [bv32_sw64_shl2_eq, bv64_add_toNat (by rw [ho, h4]; omega), ho, h4]

private theorem bv64_ofNat_add_sw32_shl3 {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 40) :
    BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 3#64) =
      BitVec.ofNat 64 (off + 8 * n.toNat) := by
  have hn := n.isLt
  have ho := bv64_ofNat_toNat_42 (by omega : off < 2 ^ 42)
  have h8 := bv64_ofNat_toNat_42 (by omega : 8 * n.toNat < 2 ^ 42)
  have hsum := bv64_ofNat_toNat_42 (by omega : off + 8 * n.toNat < 2 ^ 42)
  rw [bv32_sw64_shl3_eq]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_add_toNat (by rw [ho, h8]; omega), ho, h8, hsum]

private theorem bv64_ofNat_add_sw32_shl4 {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 40) :
    BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 4#64) =
      BitVec.ofNat 64 (off + 16 * n.toNat) := by
  have hn := n.isLt
  have ho := bv64_ofNat_toNat_42 (by omega : off < 2 ^ 42)
  have h16 := bv64_ofNat_toNat_42 (by omega : 16 * n.toNat < 2 ^ 42)
  have hsum := bv64_ofNat_toNat_42 (by omega : off + 16 * n.toNat < 2 ^ 42)
  rw [bv32_sw64_shl4_eq]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_add_toNat (by rw [ho, h16]; omega), ho, h16, hsum]

private theorem bv64_align8_add_shl2 {off : Nat} {n : BitVec 32} (hoff : off < 2 ^ 40) :
    ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< (2 : Val i64))) + (7 : Val i64)) &&&
      (0xFFFFFFFFFFFFFFF8 : Val i64) =
    BitVec.ofNat 64 (Wire.align8 (off + 4 * n.toNat)) := by
  change ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = _
  have hn := n.isLt
  have hsum := bv64_ofNat_add_sw32_shl2_toNat n hoff
  have h7 : (BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)).toNat + 7 < 2 ^ 64 := by
    rw [hsum]; omega
  rw [bv64_align8_eq h7, hsum]

private theorem bv64_align8_add_u32 {off : Nat} {n : BitVec 32} (hoff : off < 2 ^ 40) :
    ((BitVec.ofNat 64 off + BitVec.setWidth 64 n) + (7 : Val i64)) &&&
      (0xFFFFFFFFFFFFFFF8 : Val i64) =
    BitVec.ofNat 64 (Wire.align8 (off + n.toNat)) := by
  change ((BitVec.ofNat 64 off + BitVec.setWidth 64 n) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = _
  have hn := n.isLt
  have hsum := bv64_ofNat_add_sw32_toNat n hoff
  have h7 : (BitVec.ofNat 64 off + BitVec.setWidth 64 n).toNat + 7 < 2 ^ 64 := by
    rw [hsum]; omega
  rw [bv64_align8_eq h7, hsum]

private theorem hdr5_section_exprs (nS nY nN nP nL : BitVec 32) :
    let symOff := 64 + 16 * nS.toNat
    let nodeOff := 64 + 16 * (nS.toNat + nY.toNat)
    let poolOff := 64 + 16 * (nS.toNat + nY.toNat + nN.toNat)
    let litOff := Wire.align8 (poolOff + nP.toNat * 4)
    let nextOff := litOff + 8 * nL.toNat
    let sortE : BitVec 64 := 64#64
    let symE : BitVec 64 := sortE + (BitVec.setWidth 64 nS <<< 4#64)
    let nodeE : BitVec 64 := BitVec.ofNat 64 symOff + (BitVec.setWidth 64 nY <<< 4#64)
    let poolE : BitVec 64 := BitVec.ofNat 64 nodeOff + (BitVec.setWidth 64 nN <<< 4#64)
    let litE : BitVec 64 :=
      ((BitVec.ofNat 64 poolOff + (BitVec.setWidth 64 nP <<< 2#64)) + 7#64) &&&
        0xFFFFFFFFFFFFFFF8#64
    let nextE : BitVec 64 := BitVec.ofNat 64 litOff + (BitVec.setWidth 64 nL <<< 3#64)
    Wire.align8 (64 + nS.toNat * 16) = symOff ∧
    Wire.align8 (symOff + nY.toNat * 16) = nodeOff ∧
    Wire.align8 (nodeOff + nN.toNat * 16) = poolOff ∧
    Wire.align8 (litOff + nL.toNat * 8) = nextOff ∧
    symE = BitVec.ofNat 64 symOff ∧
    nodeE = BitVec.ofNat 64 nodeOff ∧
    poolE = BitVec.ofNat 64 poolOff ∧
    litE = BitVec.ofNat 64 litOff ∧
    nextE = BitVec.ofNat 64 nextOff ∧
    poolOff % 8 = 0 ∧
    litOff % 8 = 0 ∧
    nextOff % 8 = 0 ∧
    nextOff < 2 ^ 39 := by
  dsimp only
  have b1 := nS.isLt; have b2 := nY.isLt; have b3 := nN.isLt
  have b4 := nP.isLt; have b5 := nL.isLt
  have hs : Wire.align8 (64 + nS.toNat * 16) = 64 + 16 * nS.toNat :=
    align8_add_mul16 (by decide) nS.toNat
  have hy : Wire.align8 (64 + 16 * nS.toNat + nY.toNat * 16) =
      64 + 16 * (nS.toNat + nY.toNat) := by
    rw [align8_add_mul16 (by omega), Nat.add_assoc, ← Nat.mul_add]
  have hn : Wire.align8 (64 + 16 * (nS.toNat + nY.toNat) + nN.toNat * 16) =
      64 + 16 * (nS.toNat + nY.toNat + nN.toNat) := by
    rw [align8_add_mul16 (by omega), Nat.add_assoc, ← Nat.mul_add]
  have hp8 : (64 + 16 * (nS.toNat + nY.toNat + nN.toNat)) % 8 = 0 := by omega
  have hpLt : 64 + 16 * (nS.toNat + nY.toNat + nN.toNat) < 2 ^ 38 := by omega
  have hsymE : (64#64 : BitVec 64) + (BitVec.setWidth 64 nS <<< 4#64) =
      BitVec.ofNat 64 (64 + 16 * nS.toNat) := bv64_ofNat_add_sw32_shl4 nS (by decide)
  have hnodeE : BitVec.ofNat 64 (64 + 16 * nS.toNat) + (BitVec.setWidth 64 nY <<< 4#64) =
      BitVec.ofNat 64 (64 + 16 * (nS.toNat + nY.toNat)) := by
    rw [bv64_ofNat_add_sw32_shl4 nY (by omega), Nat.add_assoc, ← Nat.mul_add]
  have hpoolE : BitVec.ofNat 64 (64 + 16 * (nS.toNat + nY.toNat)) +
      (BitVec.setWidth 64 nN <<< 4#64) =
      BitVec.ofNat 64 (64 + 16 * (nS.toNat + nY.toNat + nN.toNat)) := by
    rw [bv64_ofNat_add_sw32_shl4 nN (by omega), Nat.add_assoc, ← Nat.mul_add]
  have hlitE :
      ((BitVec.ofNat 64 (64 + 16 * (nS.toNat + nY.toNat + nN.toNat)) +
        (BitVec.setWidth 64 nP <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 =
      BitVec.ofNat 64
        (Wire.align8 (64 + 16 * (nS.toNat + nY.toNat + nN.toNat) + nP.toNat * 4)) := by
    have h := bv64_align8_add_shl2 (off := 64 + 16 * (nS.toNat + nY.toNat + nN.toNat))
      (n := nP) (Nat.lt_trans hpLt (by decide))
    rwa [Nat.mul_comm 4 nP.toNat] at h
  have hlMod := Wire.align8_mod (64 + 16 * (nS.toNat + nY.toNat + nN.toNat) + nP.toNat * 4)
  have hlLt : Wire.align8 (64 + 16 * (nS.toNat + nY.toNat + nN.toNat) + nP.toNat * 4) <
      2 ^ 38 + 2 ^ 35 := by
    have := Wire.align8_lt (64 + 16 * (nS.toNat + nY.toNat + nN.toNat) + nP.toNat * 4)
    omega
  have hl8 : Wire.align8 (Wire.align8 (64 + 16 * (nS.toNat + nY.toNat + nN.toNat) +
      nP.toNat * 4) + nL.toNat * 8) =
      Wire.align8 (64 + 16 * (nS.toNat + nY.toNat + nN.toNat) + nP.toNat * 4) + 8 * nL.toNat :=
    align8_add_mul8 hlMod nL.toNat
  have hnextE :
      BitVec.ofNat 64
          (Wire.align8 (64 + 16 * (nS.toNat + nY.toNat + nN.toNat) + nP.toNat * 4)) +
        (BitVec.setWidth 64 nL <<< 3#64) =
      BitVec.ofNat 64
        (Wire.align8 (64 + 16 * (nS.toNat + nY.toNat + nN.toNat) + nP.toNat * 4) +
          8 * nL.toNat) :=
    bv64_ofNat_add_sw32_shl3 nL (Nat.lt_trans hlLt (by decide))
  exact ⟨hs, hy, hn, hl8, hsymE, hnodeE, hpoolE, hlitE, hnextE, hp8, hlMod, by omega, by omega⟩

private theorem probHdr_section_exprs (ph : CpcProbHdr) (hdt0 : ph.toWire.nDt = 0) :
    let w := ph.toWire
    let lay := w.layout
    let sortE : BitVec 64 := 64#64
    let symE : BitVec 64 := sortE + (BitVec.setWidth 64 ph.n_sorts <<< 4#64)
    let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 ph.n_syms <<< 4#64)
    let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 ph.n_nodes <<< 4#64)
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ph.n_pool <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let assertE : BitVec 64 := litE + (BitVec.setWidth 64 ph.n_lit <<< 3#64)
    let lemmaE : BitVec 64 :=
      ((assertE + (BitVec.setWidth 64 ph.n_asserts <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let totE : BitVec 64 :=
      ((lemmaE + (BitVec.setWidth 64 ph.n_lemmas <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    sortE = BitVec.ofNat 64 lay.sortOff ∧
    symE = BitVec.ofNat 64 lay.symOff ∧
    nodeE = BitVec.ofNat 64 lay.nodeOff ∧
    poolE = BitVec.ofNat 64 lay.poolOff ∧
    litE = BitVec.ofNat 64 lay.litOff ∧
    assertE = BitVec.ofNat 64 lay.assertOff ∧
    lemmaE = BitVec.ofNat 64 lay.lemmaOff ∧
    totE = BitVec.ofNat 64 lay.totalBytes ∧
    lay.totalBytes < 2 ^ 40 := by
  dsimp only
  have hdt : ph.toWire.nDt.toNat = 0 := by rw [hdt0]; rfl
  rcases hdr5_section_exprs ph.n_sorts ph.n_syms ph.n_nodes ph.n_pool ph.n_lit with
    ⟨hs, hy, hn, ha, hsymE, hnodeE, hpoolE, hlitE, hassertE, _, _, _, haLt⟩
  dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  have h1 : ph.toWire.nSorts.toNat = ph.n_sorts.toNat := rfl
  have h2 : ph.toWire.nSyms.toNat = ph.n_syms.toNat := rfl
  have h3 : ph.toWire.nNodes.toNat = ph.n_nodes.toNat := rfl
  have h4 : ph.toWire.nPool.toNat = ph.n_pool.toNat := rfl
  have h5 : ph.toWire.nLit.toNat = ph.n_lit.toNat := rfl
  have h6 : ph.toWire.nAsserts.toNat = ph.n_asserts.toNat := rfl
  have h7 : ph.toWire.nLemmas.toNat = ph.n_lemmas.toNat := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, hdt, Nat.zero_mul, Nat.add_zero, Wire.align8_idemp]
  rw [hs, hy, hn, ha, hsymE, hnodeE, hpoolE, hlitE, hassertE]
  have b6 := ph.n_asserts.isLt; have b7 := ph.n_lemmas.isLt
  let aOff := Wire.align8 (64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat) +
    ph.n_pool.toNat * 4) + 8 * ph.n_lit.toNat
  have hlemmaE := bv64_align8_add_shl2 (n := ph.n_asserts) (Nat.lt_trans haLt (by decide))
  change ((BitVec.ofNat 64 aOff + (BitVec.setWidth 64 ph.n_asserts <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 (aOff + 4 * ph.n_asserts.toNat)) at hlemmaE
  rw [Nat.mul_comm 4 ph.n_asserts.toNat] at hlemmaE
  rw [hlemmaE]
  let mOff := Wire.align8 (aOff + ph.n_asserts.toNat * 4)
  have hmLt : mOff < 2 ^ 39 + 2 ^ 35 := by
    have := Wire.align8_lt (aOff + ph.n_asserts.toNat * 4); omega
  have htotE := bv64_align8_add_shl2 (n := ph.n_lemmas) (Nat.lt_trans hmLt (by decide))
  change ((BitVec.ofNat 64 mOff + (BitVec.setWidth 64 ph.n_lemmas <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 (mOff + 4 * ph.n_lemmas.toNat)) at htotE
  rw [Nat.mul_comm 4 ph.n_lemmas.toNat] at htotE
  rw [htotE]
  have htotLt : Wire.align8 (mOff + ph.n_lemmas.toNat * 4) < 2 ^ 40 := by
    have := Wire.align8_lt (mOff + ph.n_lemmas.toNat * 4); omega
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, htotLt⟩

private theorem certHdr_section_exprs (ch : CpcCertHdr) :
    let w := ch.toWire
    let lay := w.layout
    let sortE : BitVec 64 := 64#64
    let symE : BitVec 64 := sortE + (BitVec.setWidth 64 ch.n_sorts_x <<< 4#64)
    let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 ch.n_syms_x <<< 4#64)
    let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 ch.n_nodes_x <<< 4#64)
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ch.n_pool_x <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let stepE : BitVec 64 := litE + (BitVec.setWidth 64 ch.n_lit_x <<< 3#64)
    let auxE : BitVec 64 :=
      ((stepE + (BitVec.setWidth 64 ch.step_words <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let totE : BitVec 64 :=
      ((auxE + BitVec.setWidth 64 ch.aux_bytes) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    sortE = BitVec.ofNat 64 lay.sortXOff ∧
    symE = BitVec.ofNat 64 lay.symXOff ∧
    nodeE = BitVec.ofNat 64 lay.nodeXOff ∧
    poolE = BitVec.ofNat 64 lay.poolXOff ∧
    litE = BitVec.ofNat 64 lay.litXOff ∧
    stepE = BitVec.ofNat 64 lay.stepOff ∧
    auxE = BitVec.ofNat 64 lay.auxOff ∧
    totE = BitVec.ofNat 64 lay.totalBytes ∧
    lay.totalBytes < 2 ^ 40 := by
  dsimp only
  rcases hdr5_section_exprs ch.n_sorts_x ch.n_syms_x ch.n_nodes_x ch.n_pool_x ch.n_lit_x with
    ⟨hs, hy, hn, hst, hsymE, hnodeE, hpoolE, hlitE, hstepE, _, _, _, hsLt⟩
  dsimp only [CertHeader.layout, certHeaderBytes, recordBytes]
  have hns : ch.toWire.nSortsX.toNat = ch.n_sorts_x.toNat := rfl
  have hny : ch.toWire.nSymsX.toNat = ch.n_syms_x.toNat := rfl
  have hnn : ch.toWire.nNodesX.toNat = ch.n_nodes_x.toNat := rfl
  have hnp : ch.toWire.nPoolX.toNat = ch.n_pool_x.toNat := rfl
  have hnl : ch.toWire.nLitX.toNat = ch.n_lit_x.toNat := rfl
  have hsw : ch.toWire.stepWords.toNat = ch.step_words.toNat := rfl
  have hab : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl
  rw [hns, hny, hnn, hnp, hnl, hsw, hab, hs, hy, hn, hst, hsymE, hnodeE, hpoolE, hlitE, hstepE]
  have b6 := ch.step_words.isLt; have b7 := ch.aux_bytes.isLt
  let sOff := Wire.align8 (64 + 16 * (ch.n_sorts_x.toNat + ch.n_syms_x.toNat + ch.n_nodes_x.toNat) +
    ch.n_pool_x.toNat * 4) + 8 * ch.n_lit_x.toNat
  have hauxE := bv64_align8_add_shl2 (n := ch.step_words) (Nat.lt_trans hsLt (by decide))
  change ((BitVec.ofNat 64 sOff + (BitVec.setWidth 64 ch.step_words <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 (sOff + 4 * ch.step_words.toNat)) at hauxE
  rw [Nat.mul_comm 4 ch.step_words.toNat] at hauxE
  rw [hauxE]
  let xOff := Wire.align8 (sOff + ch.step_words.toNat * 4)
  have hxLt : xOff < 2 ^ 39 + 2 ^ 35 := by
    have := Wire.align8_lt (sOff + ch.step_words.toNat * 4); omega
  have htotE := bv64_align8_add_u32 (n := ch.aux_bytes) (Nat.lt_trans hxLt (by decide))
  change ((BitVec.ofNat 64 xOff + BitVec.setWidth 64 ch.aux_bytes) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 (xOff + ch.aux_bytes.toNat)) at htotE
  rw [htotE]
  have htotLt : Wire.align8 (xOff + ch.aux_bytes.toNat) < 2 ^ 40 := by
    have := Wire.align8_lt (xOff + ch.aux_bytes.toNat); omega
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, htotLt⟩

private theorem prob_layout_mod8 (w : ProbHeader) (hdt0 : w.nDt = 0) :
    w.layout.poolOff % 8 = 0 ∧
    w.layout.litOff = Wire.align8 (w.layout.poolOff + 4 * w.nPool.toNat) ∧
    w.layout.assertOff % 8 = 0 ∧
    w.layout.lemmaOff = Wire.align8 (w.layout.assertOff + 4 * w.nAsserts.toNat) ∧
    w.layout.lemmaOff % 8 = 0 ∧
    w.layout.totalBytes = Wire.align8 (w.layout.lemmaOff + 4 * w.nLemmas.toNat) ∧
    w.layout.litOff ≤ w.layout.lemmaOff ∧
    w.layout.lemmaOff ≤ w.layout.totalBytes := by
  dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  have hdt : w.nDt.toNat = 0 := by rw [hdt0]; rfl
  rw [hdt, Nat.zero_mul, Nat.add_zero, Wire.align8_idemp]
  have hmP := Wire.align8_mod
    (Wire.align8 (Wire.align8 (64 + w.nSorts.toNat * 16) + w.nSyms.toNat * 16) +
      w.nNodes.toNat * 16)
  generalize
    Wire.align8 (Wire.align8 (64 + w.nSorts.toNat * 16) + w.nSyms.toNat * 16) +
      w.nNodes.toNat * 16 = pPre at hmP ⊢
  have hmL := Wire.align8_mod (Wire.align8 pPre + w.nPool.toNat * 4)
  have h8 :
      Wire.align8 (Wire.align8 (Wire.align8 pPre + w.nPool.toNat * 4) + w.nLit.toNat * 8) =
        Wire.align8 (Wire.align8 pPre + w.nPool.toNat * 4) + 8 * w.nLit.toNat := by
    unfold Wire.align8 at hmL ⊢; omega
  rw [h8, Nat.mul_comm 4 w.nPool.toNat]
  generalize Wire.align8 (Wire.align8 pPre + w.nPool.toNat * 4) = lOff at hmL ⊢
  have hmA : (lOff + 8 * w.nLit.toNat) % 8 = 0 := by omega
  have hmM := Wire.align8_mod (lOff + 8 * w.nLit.toNat + w.nAsserts.toNat * 4)
  have hge1 := Wire.align8_ge (lOff + 8 * w.nLit.toNat + w.nAsserts.toNat * 4)
  have hge2 := Wire.align8_ge
    (Wire.align8 (lOff + 8 * w.nLit.toNat + w.nAsserts.toNat * 4) + w.nLemmas.toNat * 4)
  refine ⟨hmP, rfl, hmA,
    by rw [Nat.mul_comm w.nAsserts.toNat 4],
    hmM, by rw [Nat.mul_comm w.nLemmas.toNat 4], by omega, by omega⟩

private theorem cert_layout_mod8 (w : CertHeader) :
    w.layout.poolXOff % 8 = 0 ∧
    w.layout.litXOff = Wire.align8 (w.layout.poolXOff + 4 * w.nPoolX.toNat) ∧
    w.layout.stepOff % 8 = 0 ∧
    w.layout.auxOff = Wire.align8 (w.layout.stepOff + 4 * w.stepWords.toNat) ∧
    w.layout.litXOff ≤ w.layout.auxOff ∧
    w.layout.stepOff + 4 * w.stepWords.toNat ≤ w.layout.auxOff ∧
    w.layout.auxOff + w.auxBytes.toNat ≤ w.layout.totalBytes := by
  dsimp only [CertHeader.layout, certHeaderBytes, recordBytes]
  have hmP := Wire.align8_mod
    (Wire.align8 (Wire.align8 (64 + w.nSortsX.toNat * 16) + w.nSymsX.toNat * 16) +
      w.nNodesX.toNat * 16)
  generalize
    Wire.align8 (Wire.align8 (64 + w.nSortsX.toNat * 16) + w.nSymsX.toNat * 16) +
      w.nNodesX.toNat * 16 = pPre at hmP ⊢
  have hmL := Wire.align8_mod (Wire.align8 pPre + w.nPoolX.toNat * 4)
  have h8 :
      Wire.align8 (Wire.align8 (Wire.align8 pPre + w.nPoolX.toNat * 4) + w.nLitX.toNat * 8) =
        Wire.align8 (Wire.align8 pPre + w.nPoolX.toNat * 4) + 8 * w.nLitX.toNat := by
    unfold Wire.align8 at hmL ⊢; omega
  rw [h8, Nat.mul_comm 4 w.nPoolX.toNat]
  generalize Wire.align8 (Wire.align8 pPre + w.nPoolX.toNat * 4) = lOff at hmL ⊢
  have hmS : (lOff + 8 * w.nLitX.toNat) % 8 = 0 := by omega
  have hge1 := Wire.align8_ge (lOff + 8 * w.nLitX.toNat + w.stepWords.toNat * 4)
  have hge2 := Wire.align8_ge
    (Wire.align8 (lOff + 8 * w.nLitX.toNat + w.stepWords.toNat * 4) + w.auxBytes.toNat)
  refine ⟨hmP, rfl, hmS,
    by rw [Nat.mul_comm w.stepWords.toNat 4],
    by omega, by rw [Nat.mul_comm 4]; exact hge1, hge2⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {e1 e2 : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X e1 m)
    (hf : c.val = false → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz c e1 e2) m := by
  rw [wp_jnz]
  exact ⟨ht, hf⟩

private theorem ge64_and_fit_of_hdr_guard {ptr len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n)
    (h1 : len.ult 64#64 = false)
    (h2 : (0xFFFFFFFFFFFFFFFF#64 - ptr).ult len = false) :
    64 ≤ n ∧ ptr.toNat + n < 2 ^ 64 ∧ n ≤ 2 ^ 64 := by
  have hge : 64 ≤ n := by
    rw [← hlen]
    rw [BitVec.ult] at h1
    rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at h1
    exact Nat.le_of_not_lt (decide_eq_false_iff_not.mp h1)
  have hfit : ptr.toNat + n < 2 ^ 64 := by
    rw [← hlen]
    exact ult_sub_max_false_toNat h2
  exact ⟨hge, hfit, Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)⟩

private theorem exists_probHdr_focus {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : 64 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    ∃ ph : CpcProbHdr, probHdrAt bs = ph ∧
      (bytes base ph.toBytes ⋆ (bytes (base + 64#64) (bs.drop 64) ⋆ R)) m :=
  ⟨probHdrAt bs, rfl, bytes_focus_probHdr hlen hfit hm⟩

private theorem exists_certHdr_focus {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : 64 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    ∃ ch : CpcCertHdr, certHdrAt bs = ch ∧
      (bytes base ch.toBytes ⋆ (bytes (base + 64#64) (bs.drop 64) ⋆ R)) m :=
  ⟨certHdrAt bs, rfl, bytes_focus_certHdr hlen hfit hm⟩

private theorem exists_probLayout (ph : CpcProbHdr) (hdt0 : ph.toWire.nDt = 0) :
    ∃ lay : ProbSectionLayout,
      ph.toWire.layout = lay ∧
      let sortE : BitVec 64 := 64#64
      let symE : BitVec 64 := sortE + (BitVec.setWidth 64 ph.n_sorts <<< 4#64)
      let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 ph.n_syms <<< 4#64)
      let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 ph.n_nodes <<< 4#64)
      let litE : BitVec 64 :=
        ((poolE + (BitVec.setWidth 64 ph.n_pool <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      let assertE : BitVec 64 := litE + (BitVec.setWidth 64 ph.n_lit <<< 3#64)
      let lemmaE : BitVec 64 :=
        ((assertE + (BitVec.setWidth 64 ph.n_asserts <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      let totE : BitVec 64 :=
        ((lemmaE + (BitVec.setWidth 64 ph.n_lemmas <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      (sortE = BitVec.ofNat 64 lay.sortOff ∧ symE = BitVec.ofNat 64 lay.symOff ∧
       nodeE = BitVec.ofNat 64 lay.nodeOff ∧ poolE = BitVec.ofNat 64 lay.poolOff ∧
       litE = BitVec.ofNat 64 lay.litOff ∧ assertE = BitVec.ofNat 64 lay.assertOff ∧
       lemmaE = BitVec.ofNat 64 lay.lemmaOff ∧ totE = BitVec.ofNat 64 lay.totalBytes ∧
       lay.totalBytes < 2 ^ 40) ∧
      (lay.poolOff % 8 = 0 ∧ lay.litOff = Wire.align8 (lay.poolOff + 4 * ph.n_pool.toNat) ∧
       lay.assertOff % 8 = 0 ∧ lay.lemmaOff = Wire.align8 (lay.assertOff + 4 * ph.n_asserts.toNat) ∧
       lay.lemmaOff % 8 = 0 ∧ lay.totalBytes = Wire.align8 (lay.lemmaOff + 4 * ph.n_lemmas.toNat) ∧
       lay.litOff ≤ lay.lemmaOff ∧ lay.lemmaOff ≤ lay.totalBytes) :=
  ⟨ph.toWire.layout, rfl, probHdr_section_exprs ph hdt0, prob_layout_mod8 ph.toWire hdt0⟩

private theorem exists_certLayout (ch : CpcCertHdr) :
    ∃ lay : CertSectionLayout,
      ch.toWire.layout = lay ∧
      let sortE : BitVec 64 := 64#64
      let symE : BitVec 64 := sortE + (BitVec.setWidth 64 ch.n_sorts_x <<< 4#64)
      let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 ch.n_syms_x <<< 4#64)
      let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 ch.n_nodes_x <<< 4#64)
      let litE : BitVec 64 :=
        ((poolE + (BitVec.setWidth 64 ch.n_pool_x <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      let stepE : BitVec 64 := litE + (BitVec.setWidth 64 ch.n_lit_x <<< 3#64)
      let auxE : BitVec 64 :=
        ((stepE + (BitVec.setWidth 64 ch.step_words <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      let totE : BitVec 64 :=
        ((auxE + BitVec.setWidth 64 ch.aux_bytes) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      (sortE = BitVec.ofNat 64 lay.sortXOff ∧ symE = BitVec.ofNat 64 lay.symXOff ∧
       nodeE = BitVec.ofNat 64 lay.nodeXOff ∧ poolE = BitVec.ofNat 64 lay.poolXOff ∧
       litE = BitVec.ofNat 64 lay.litXOff ∧ stepE = BitVec.ofNat 64 lay.stepOff ∧
       auxE = BitVec.ofNat 64 lay.auxOff ∧ totE = BitVec.ofNat 64 lay.totalBytes ∧
       lay.totalBytes < 2 ^ 40) ∧
      (lay.poolXOff % 8 = 0 ∧ lay.litXOff = Wire.align8 (lay.poolXOff + 4 * ch.n_pool_x.toNat) ∧
       lay.stepOff % 8 = 0 ∧ lay.auxOff = Wire.align8 (lay.stepOff + 4 * ch.step_words.toNat) ∧
       lay.litXOff ≤ lay.auxOff ∧ lay.stepOff + 4 * ch.step_words.toNat ≤ lay.auxOff ∧
       lay.auxOff + ch.aux_bytes.toNat ≤ lay.totalBytes) :=
  ⟨ch.toWire.layout, rfl, certHdr_section_exprs ch, cert_layout_mod8 ch.toWire⟩

private theorem rawProbFramed_of_hdr {in0 : List UInt8} {ph : CpcProbHdr}
    {lay : ProbSectionLayout} (hph : probHdrAt in0 = ph) (hlay : ph.toWire.layout = lay)
    (hge : 64 ≤ in0.length) (hhv : ph.toWire.headerValid = true)
    (hdt0 : ph.toWire.nDt = 0)
    (hns : ph.n_sorts.toNat < 4294967295)
    (hny : ph.n_syms.toNat < 4294967295)
    (hnn : ph.n_nodes.toNat < 4294967295)
    (hpb : ph.prob_bytes.toNat = lay.totalBytes)
    (htot : lay.totalBytes + ph.rom_bytes.toNat = in0.length)
    (hp1 : ph.n_pool.toNat % 2 = 1 → u32AtBytes in0 (lay.poolOff / 4 + ph.n_pool.toNat) = 0)
    (hp2 : ph.n_asserts.toNat % 2 = 1 →
      u32AtBytes in0 (lay.assertOff / 4 + ph.n_asserts.toNat) = 0)
    (hp3 : ph.n_lemmas.toNat % 2 = 1 →
      u32AtBytes in0 (lay.lemmaOff / 4 + ph.n_lemmas.toNat) = 0) :
    RawProbFramed in0 ∧ (probHdrAt in0).toWire.nDt = 0 := by
  unfold RawProbFramed
  dsimp only
  rw [hph, hlay]
  exact ⟨⟨hge, hhv, fun hodd => by rw [hdt0] at hodd; exact absurd hodd (by decide),
    hns, hny, hnn, hpb, htot, hp1, hp2, hp3⟩, hdt0⟩

private theorem rawCertFramed_of_hdr {cert : List UInt8} {ch : CpcCertHdr}
    {lay : CertSectionLayout} (hch : certHdrAt cert = ch) (hlay : ch.toWire.layout = lay)
    (hge : 64 ≤ cert.length) (hhv : ch.toWire.headerValid = true)
    (hscr : ch.scratch_bytes.toNat % 8 = 0)
    (hns : ch.n_steps.toNat < 4294967295)
    (htot : lay.totalBytes = cert.length)
    (hp1 : ch.n_pool_x.toNat % 2 = 1 →
      u32AtBytes cert (lay.poolXOff / 4 + ch.n_pool_x.toNat) = 0)
    (hp2 : ch.step_words.toNat % 2 = 1 →
      u32AtBytes cert (lay.stepOff / 4 + ch.step_words.toNat) = 0)
    (haux : ∀ k, lay.auxOff + ch.aux_bytes.toNat ≤ k → k < lay.totalBytes → cert.getD k 0 = 0)
    (hwalk : RawStepsWalk cert lay.stepOff 0 ch.n_steps.toNat ch.step_words.toNat) :
    RawCertFramed cert := by
  unfold RawCertFramed
  dsimp only
  rw [hch, hlay]
  exact ⟨hge, hhv, hscr, hns, htot, hp1, hp2, haux, hwalk⟩

/-! ## 2. Header & Step-Stream Framing WP Proofs -/

public theorem cpc_prob_hdr_ok_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcProbHdrOkSpec xs m Q X → Func.wp Γ cpc_prob_hdr_ok_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, ⟨⟩⟩ m Q X ⟨in0, R, hlenEq, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_prob_hdr_ok_body
  c0_hstraight
  refine wp_jnz_split (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc1 => ?_)
  c0_hstraight
  refine wp_jnz_split (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc2 => ?_)
  rcases ge64_and_fit_of_hdr_guard hlenEq hc1 hc2 with ⟨hge64N, hfit, hfitLe⟩
  clear hc1 hc2
  rcases exists_probHdr_focus hge64N hfitLe hm with ⟨ph, hphEq, hmHdr⟩
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → in0Ptr.toNat + in0.length < 2 ^ 64 ∧ RawProbFramed in0 ∧
      (probHdrAt in0).toWire.nDt = 0) → Q (r, ()) m) := hQ
  clear hm hQ
  iterate 10 (
    (first
      | refine wp_load_probHdr_0 hmHdr ?_ | refine wp_load_probHdr_off 4 hmHdr ph.slice_version ?_
      | refine wp_load_probHdr_off 8 hmHdr ph.slice_n_sorts ?_
      | refine wp_load_probHdr_off 12 hmHdr ph.slice_n_syms ?_
      | refine wp_load_probHdr_off 16 hmHdr ph.slice_n_nodes ?_
      | refine wp_load_probHdr_off 20 hmHdr ph.slice_n_pool ?_
      | refine wp_load_probHdr_off 24 hmHdr ph.slice_n_lit ?_
      | refine wp_load_probHdr_off 28 hmHdr ph.slice_n_asserts ?_
      | refine wp_load_probHdr_off 32 hmHdr ph.slice_n_lemmas ?_
      | refine wp_load_probHdr_off 36 hmHdr ph.slice_n_dt ?_
      | refine wp_load_probHdr_off 40 hmHdr ph.slice_prob_bytes ?_
      | refine wp_load_probHdr_off 44 hmHdr ph.slice_rom_bytes ?_
      | refine wp_load_probHdr_off 48 hmHdr ph.slice_reserved0 ?_
      | refine wp_load_probHdr_off 52 hmHdr ph.slice_reserved1 ?_
      | refine wp_load_probHdr_off 56 hmHdr ph.slice_reserved2 ?_
      | refine wp_load_probHdr_off 60 hmHdr ph.slice_reserved3 ?_)
    (try c0_hfast_nogrp_nobound); all_goals try exact herr0)
  iterate 8 (
    (try c0_hstraight)
    (first
      | refine wp_load_probHdr_0 hmHdr ?_ | refine wp_load_probHdr_off 4 hmHdr ph.slice_version ?_
      | refine wp_load_probHdr_off 8 hmHdr ph.slice_n_sorts ?_
      | refine wp_load_probHdr_off 12 hmHdr ph.slice_n_syms ?_
      | refine wp_load_probHdr_off 16 hmHdr ph.slice_n_nodes ?_
      | refine wp_load_probHdr_off 20 hmHdr ph.slice_n_pool ?_
      | refine wp_load_probHdr_off 24 hmHdr ph.slice_n_lit ?_
      | refine wp_load_probHdr_off 28 hmHdr ph.slice_n_asserts ?_
      | refine wp_load_probHdr_off 32 hmHdr ph.slice_n_lemmas ?_
      | refine wp_load_probHdr_off 36 hmHdr ph.slice_n_dt ?_
      | refine wp_load_probHdr_off 40 hmHdr ph.slice_prob_bytes ?_
      | refine wp_load_probHdr_off 44 hmHdr ph.slice_rom_bytes ?_
      | refine wp_load_probHdr_off 48 hmHdr ph.slice_reserved0 ?_
      | refine wp_load_probHdr_off 52 hmHdr ph.slice_reserved1 ?_
      | refine wp_load_probHdr_off 56 hmHdr ph.slice_reserved2 ?_
      | refine wp_load_probHdr_off 60 hmHdr ph.slice_reserved3 ?_))
  try c0_hstraight
  have hdt0 : ph.toWire.nDt = 0 :=
    congrArg UInt32.ofBitVec (show ph.n_dt = 0#32 by assumption)
  rcases exists_probLayout ph hdt0 with
    ⟨lay, hlayEq,
     ⟨hsortE, hsymE, hnodeE, hpoolE, hlitE, hassertE, hlemmaE, htotE, htotLt⟩,
     ⟨hpm8, hlitAl, ham8, hlemAl, hmm8, htotAl, hlitLeLem, hlemLeTot⟩⟩
  simp only [BitVec.shiftLeft_eq',
    show (2#64 : BitVec 64).toNat = 2 from rfl,
    show (3#64 : BitVec 64).toNat = 3 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl]
    at hpoolE hlitE hassertE hlemmaE htotE
  simp only [
    show (OfNat.ofNat 7 : Val (Ty.bits 64)) = 7#64 from rfl,
    show (OfNat.ofNat 64 : Val (Ty.bits 64)) = 64#64 from rfl,
    show (~~~(7#64 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 from rfl]
  simp only [htotE]
  simp only [hlemmaE]
  simp only [hassertE]
  simp only [hpoolE]
  clear hsortE hsymE hnodeE hpoolE hlitE hassertE hlemmaE htotE
  c0_hfast_nogrp_nobound; all_goals try exact herr0
  refine wp_load_probHdr_off 44 hmHdr ph.slice_rom_bytes ?_
  c0_hfast_nogrp_nobound; all_goals try exact herr0
  have hpbEq : BitVec.ofNat 64 lay.totalBytes = BitVec.setWidth 64 ph.prob_bytes := by
    assumption
  have htotEq :
      BitVec.ofNat 64 lay.totalBytes + BitVec.setWidth 64 ph.rom_bytes = in0Len := by
    assumption
  have hpbNat : ph.prob_bytes.toNat = lay.totalBytes := by
    have h1 := congrArg BitVec.toNat hpbEq
    rw [bv64_ofNat_toNat_42 (Nat.lt_trans htotLt (by decide)), bv32_setWidth64_toNat] at h1
    exact h1.symm
  have htotIn0 : lay.totalBytes + ph.rom_bytes.toNat = in0.length := by
    have h1 := congrArg BitVec.toNat htotEq
    rw [hlenEq, bv64_ofNat_add_sw32_toNat ph.rom_bytes htotLt] at h1
    exact h1
  have hhv : ph.toWire.headerValid = true := by
    unfold ProbHeader.headerValid CpcProbHdr.toWire probMagic formatVersion
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨congrArg UInt32.ofBitVec (show ph.magic = 0x31435043#32 by assumption),
      congrArg UInt32.ofBitVec (show ph.version = 1#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ph.reserved0 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ph.reserved1 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ph.reserved2 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ph.reserved3 = 0#32 by assumption)⟩
  have hnsLt : ph.n_sorts.toNat < 4294967295 := nat_lt_u32max_of_not_ge (by assumption)
  have hnyLt : ph.n_syms.toNat < 4294967295 := nat_lt_u32max_of_not_ge (by assumption)
  have hnnLt : ph.n_nodes.toNat < 4294967295 := nat_lt_u32max_of_not_ge (by assumption)
  refine wp_join0_same
    (ph.n_pool.toNat % 2 = 1 → u32AtBytes in0 (lay.poolOff / 4 + ph.n_pool.toNat) = 0)
    (fun _j1 hpad1 => ?_) (fun _j1 _hJ1 => ?_)
  · refine wp_join0_same
      (ph.n_asserts.toNat % 2 = 1 →
        u32AtBytes in0 (lay.assertOff / 4 + ph.n_asserts.toNat) = 0)
      (fun _j2 hpad2 => ?_) (fun _j2 _hJ2 => ?_)
    · refine wp_join0_same
        (ph.n_lemmas.toNat % 2 = 1 →
          u32AtBytes in0 (lay.lemmaOff / 4 + ph.n_lemmas.toNat) = 0)
        (fun _j3 hpad3 => ?_) (fun _j3 _hJ3 => ?_)
      · c0_hfast_nogrp_nobound
        exact hhQ.elim 1#64 (Or.inr rfl) (fun _ =>
          ⟨hfit, rawProbFramed_of_hdr hphEq hlayEq hge64N hhv hdt0
            hnsLt hnyLt hnnLt hpbNat htotIn0 hpad1 hpad2 hpad3⟩)
      · c0_hfast_nogrp_nobound
        (first
          | refine wp_load_probHdr_off 20 hmHdr ph.slice_n_pool ?_
          | refine wp_load_probHdr_off 24 hmHdr ph.slice_n_lit ?_
          | refine wp_load_probHdr_off 28 hmHdr ph.slice_n_asserts ?_
          | refine wp_load_probHdr_off 32 hmHdr ph.slice_n_lemmas ?_)
        c0_hfast_nogrp_nobound
        · try c0_hstraight
          (first
            | refine wp_load_probHdr_off 20 hmHdr ph.slice_n_pool ?_
            | refine wp_load_probHdr_off 24 hmHdr ph.slice_n_lit ?_
            | refine wp_load_probHdr_off 28 hmHdr ph.slice_n_asserts ?_
            | refine wp_load_probHdr_off 32 hmHdr ph.slice_n_lemmas ?_)
          try c0_hstraight
          have hodd : ph.n_lemmas.toNat % 2 = 1 := bv32_odd_of_and1_ne0 (by assumption)
          apply wp_call_of_spec
          dsimp only [vals, Arg.val]
          apply hRd32
          refine ⟨in0Ptr, in0, lay.lemmaOff / 4, R, ptr_align8_u32_idx hmm8, hfit, ?_,
            hhm.elim, ?_⟩
          · rw [bv32_setWidth64_toNat]
            exact pad_u32_word_lt hmm8
              (by rw [← htotAl, ← htotIn0]; exact Nat.le_add_right _ _) hodd
          · rw [bv32_setWidth64_toNat]
            c0_hfast_nogrp_nobound
            · exact herr0
            · exact _hJ3 fun _ => u32AtBytes_eq_zero_of_bv32 (by assumption)
        · exact _hJ3 fun hodd =>
            absurd (show ph.n_lemmas &&& 1#32 = 0#32 by assumption) (bv32_and1_ne0_of_odd hodd)
    · c0_hfast_nogrp_nobound
      (first
        | refine wp_load_probHdr_off 20 hmHdr ph.slice_n_pool ?_
        | refine wp_load_probHdr_off 24 hmHdr ph.slice_n_lit ?_
        | refine wp_load_probHdr_off 28 hmHdr ph.slice_n_asserts ?_
        | refine wp_load_probHdr_off 32 hmHdr ph.slice_n_lemmas ?_)
      c0_hfast_nogrp_nobound
      · try c0_hstraight
        (first
          | refine wp_load_probHdr_off 20 hmHdr ph.slice_n_pool ?_
          | refine wp_load_probHdr_off 24 hmHdr ph.slice_n_lit ?_
          | refine wp_load_probHdr_off 28 hmHdr ph.slice_n_asserts ?_
          | refine wp_load_probHdr_off 32 hmHdr ph.slice_n_lemmas ?_)
        try c0_hstraight
        have hodd : ph.n_asserts.toNat % 2 = 1 := bv32_odd_of_and1_ne0 (by assumption)
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
        apply hRd32
        refine ⟨in0Ptr, in0, lay.assertOff / 4, R, ptr_align8_u32_idx ham8, hfit, ?_,
          hhm.elim, ?_⟩
        · rw [bv32_setWidth64_toNat]
          exact pad_u32_word_lt ham8
            (by rw [← hlemAl]
                exact Nat.le_trans hlemLeTot (by rw [← htotIn0]; exact Nat.le_add_right _ _)) hodd
        · rw [bv32_setWidth64_toNat]
          c0_hfast_nogrp_nobound
          · exact herr0
          · exact _hJ2 fun _ => u32AtBytes_eq_zero_of_bv32 (by assumption)
      · exact _hJ2 fun hodd =>
          absurd (show ph.n_asserts &&& 1#32 = 0#32 by assumption) (bv32_and1_ne0_of_odd hodd)
  · c0_hfast_nogrp_nobound
    (first
      | refine wp_load_probHdr_off 20 hmHdr ph.slice_n_pool ?_
      | refine wp_load_probHdr_off 24 hmHdr ph.slice_n_lit ?_
      | refine wp_load_probHdr_off 28 hmHdr ph.slice_n_asserts ?_
      | refine wp_load_probHdr_off 32 hmHdr ph.slice_n_lemmas ?_)
    c0_hfast_nogrp_nobound
    · try c0_hstraight
      (first
        | refine wp_load_probHdr_off 20 hmHdr ph.slice_n_pool ?_
        | refine wp_load_probHdr_off 24 hmHdr ph.slice_n_lit ?_
        | refine wp_load_probHdr_off 28 hmHdr ph.slice_n_asserts ?_
        | refine wp_load_probHdr_off 32 hmHdr ph.slice_n_lemmas ?_)
      try c0_hstraight
      have hodd : ph.n_pool.toNat % 2 = 1 := bv32_odd_of_and1_ne0 (by assumption)
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hRd32
      refine ⟨in0Ptr, in0, lay.poolOff / 4, R, ptr_align8_u32_idx hpm8, hfit, ?_,
        hhm.elim, ?_⟩
      · rw [bv32_setWidth64_toNat]
        exact pad_u32_word_lt hpm8
          (by rw [← hlitAl]
              exact Nat.le_trans hlitLeLem (Nat.le_trans hlemLeTot
                (by rw [← htotIn0]; exact Nat.le_add_right _ _))) hodd
      · rw [bv32_setWidth64_toNat]
        c0_hfast_nogrp_nobound
        · exact herr0
        · exact _hJ1 fun _ => u32AtBytes_eq_zero_of_bv32 (by assumption)
    · exact _hJ1 fun hodd =>
        absurd (show ph.n_pool &&& 1#32 = 0#32 by assumption) (bv32_and1_ne0_of_odd hodd)

public theorem cpc_check_step_framing_wp (Γ : Env) :
    ∀ xs m Q X, cpcCheckStepFramingSpec xs m Q X →
      Func.wp Γ cpc_check_step_framing_body xs m Q X := by
  rintro ⟨stepBase, nSteps, stepWords, ⟨⟩⟩ m Q X
    ⟨base, bs, stepOff, R, hsb, hfit, hnsLt, hswFit, hm, hQ⟩
  subst hsb
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hnsMax : nSteps.toNat < 4294967295 := hnsLt
  have hswMax : stepWords.toNat < 2 ^ 32 := stepWords.isLt
  have hbsFit : bs.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have hhm : CtxBox ((bytes base bs ⋆ R) m) := hm
  clear hm
  unfold Func.wp cpc_check_step_framing_body
  c0_hstraight
  refine wp_loop_inv_same (ts := [i64, i32])
    (fun (pos, s, ()) =>
      s.toNat ≤ nSteps.toNat ∧
      pos.toNat ≤ stepWords.toNat ∧
      (RawStepsWalk bs stepOff pos.toNat (nSteps.toNat - s.toNat) stepWords.toNat →
        RawStepsWalk bs stepOff 0 nSteps.toNat stepWords.toNat))
    (fun (_, s, ()) => nSteps.toNat - s.toNat)
    (fun _j0 _hJ => ?_) (fun _jL (pos, s, ()) hinv _ih => ?_)
  · c0_hstraight
    apply _hJ
    change 0 ≤ nSteps.toNat ∧ 0 ≤ stepWords.toNat ∧
      (RawStepsWalk bs stepOff 0 (nSteps.toNat - 0) stepWords.toNat → _)
    rw [Nat.sub_zero]
    exact ⟨Nat.zero_le _, Nat.zero_le _, id⟩
  · rcases hinv with ⟨hs_le, hpos_le, hwalkK⟩
    c0_hfast_nogrp_nobound
    · exact herr0
    · have hs_ltN : s.toNat < nSteps.toNat := by assumption
      have hpos4_le : pos.toNat + 4 ≤ stepWords.toNat := bv64_add4_le_sw32 hpos_le (by assumption)
      have hshEq : stepOff + 4 * pos.toNat + 16 ≤ bs.length := step_hdr_off_le hpos4_le hswFit
      let sh := stepHdrAt bs (stepOff + 4 * pos.toNat)
      have hmSh : (bytes (base + BitVec.ofNat 64 (stepOff + 4 * pos.toNat)) sh.toBytes ⋆
          (bytes base (bs.take (stepOff + 4 * pos.toNat)) ⋆
           bytes (base + BitVec.ofNat 64 (stepOff + 4 * pos.toNat + 16))
             (bs.drop (stepOff + 4 * pos.toNat + 16)) ⋆ R)) m :=
        bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) hshEq hbsFit hhm.elim
      have hpos32 : pos.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hpos_le hswMax
      have hptrSh :
          base + BitVec.ofNat 64 stepOff + (pos <<< (2 : Val i64)) =
            base + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
        change base + BitVec.ofNat 64 stepOff + (pos <<< 2#64) = _
        rw [bv64_shl2_of_u32 hpos32, ptr_add_ofNat_assoc]
      rw [← hptrSh] at hmSh
      refine wp_load_stepHdr_0 hmSh rfl ?_
      c0_hfast_nogrp_nobound; all_goals try exact herr0
      try c0_hstraight
      refine wp_load_stepHdr_off 8 hmSh rfl (by decide) (CpcStepHdr.slice_n_prem sh) ?_
      try c0_hstraight
      refine wp_load_stepHdr_off 12 hmSh rfl (by decide) (CpcStepHdr.slice_n_arg sh) ?_
      c0_hfast_nogrp_nobound; all_goals try exact herr0
      apply _ih
      · have hs1 : (s + (1 : Val i32)).toNat = s.toNat + 1 :=
          bv32_add1_toNat_of_lt (Nat.lt_of_le_of_lt hs_ltN (Nat.lt_trans hnsMax (by decide)))
        dsimp only
        rw [hs1]
        exact nat_sub_add1_lt hs_ltN
      · have hs1 : (s + (1 : BitVec 32)).toNat = s.toNat + 1 :=
          bv32_add1_toNat_of_lt (Nat.lt_of_le_of_lt hs_ltN (Nat.lt_trans hnsMax (by decide)))
        have hpos33 : pos.toNat < 2 ^ 33 := Nat.lt_trans hpos32 (by decide)
        have hnextToNat := bv64_add4_sw32_sw32_toNat (a := sh.n_prem) (b := sh.n_arg) hpos33
        have hnext_le :
            pos.toNat + 4 + sh.toWire.nPrem.toNat + sh.toWire.nArg.toNat ≤ stepWords.toNat :=
          step_next_le_of_not_ult hpos33 (by assumption)
        have hopcW : sh.toWire.opc ≠ 0 := u16_opc_ne0_of_and_ffff_ne0 (by assumption)
        change (s + (1 : BitVec 32)).toNat ≤ nSteps.toNat ∧
          (pos + (4 : BitVec 64) + BitVec.setWidth 64 sh.n_prem +
            BitVec.setWidth 64 sh.n_arg).toNat ≤ stepWords.toNat ∧ _
        rw [hs1, hnextToNat]
        exact ⟨hs_ltN, hnext_le, fun hrem => hwalkK
          (by rw [nat_sub_eq_sub_add1 hs_ltN]; exact ⟨hpos4_le, hopcW, hnext_le, hrem⟩)⟩
    · have hs_eq : s.toNat = nSteps.toNat :=
        Nat.le_antisymm hs_le (Nat.le_of_not_lt (by assumption))
      refine wp_join_same (ts := [i64])
        (fun (r, ()) =>
          (r = 0#64 ∨ r = 1#64) ∧
          (r = 1#64 → RawStepsWalk bs stepOff 0 nSteps.toNat stepWords.toNat))
        (fun _jr (r, ()) ⟨hr01, hr1⟩ => ?_) (fun _jr _hJr => ?_)
      · c0_hstraight
        exact hQ r hr01 hr1
      · c0_hfast_nogrp_nobound
        · apply _hJr
          have hposEq : pos = BitVec.setWidth 64 stepWords := by assumption
          have hpN : pos.toNat = stepWords.toNat := by
            have h1 := congrArg BitVec.toNat hposEq
            rwa [bv32_setWidth64_toNat] at h1
          refine ⟨Or.inr rfl, fun _ => hwalkK ?_⟩
          rw [hs_eq, Nat.sub_self]
          exact hpN
        · apply _hJr
          exact ⟨Or.inl rfl, fun h => absurd h (by decide)⟩

public theorem cpc_cert_hdr_ok_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hZero : Γ.Has "cpc_check_zero_bytes" cpcCheckZeroBytesSpec)
    (hStepF : Γ.Has "cpc_check_step_framing" cpcCheckStepFramingSpec) :
    ∀ xs m Q X, cpcCertHdrOkSpec xs m Q X → Func.wp Γ cpc_cert_hdr_ok_body xs m Q X := by
  rintro ⟨certPtr, certLen, ⟨⟩⟩ m Q X ⟨cert, R, hlenEq, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_cert_hdr_ok_body
  c0_hstraight
  refine wp_jnz_split (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc1 => ?_)
  c0_hstraight
  refine wp_jnz_split (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc2 => ?_)
  rcases ge64_and_fit_of_hdr_guard hlenEq hc1 hc2 with ⟨hge64N, hfit, hfitLe⟩
  clear hc1 hc2
  rcases exists_certHdr_focus hge64N hfitLe hm with ⟨ch, hchEq, hmHdr⟩
  have hhm : CtxBox ((bytes certPtr cert ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → certPtr.toNat + cert.length < 2 ^ 64 ∧ RawCertFramed cert) →
      Q (r, ()) m) := hQ
  clear hm hQ
  iterate 8 (
    (first
      | refine wp_load_certHdr_0 hmHdr ?_ | refine wp_load_certHdr_off 4 hmHdr ch.slice_version ?_
      | refine wp_load_certHdr_off 8 hmHdr ch.slice_n_sorts_x ?_
      | refine wp_load_certHdr_off 12 hmHdr ch.slice_n_syms_x ?_
      | refine wp_load_certHdr_off 16 hmHdr ch.slice_n_nodes_x ?_
      | refine wp_load_certHdr_off 20 hmHdr ch.slice_n_pool_x ?_
      | refine wp_load_certHdr_off 24 hmHdr ch.slice_n_lit_x ?_
      | refine wp_load_certHdr_off 28 hmHdr ch.slice_n_steps ?_
      | refine wp_load_certHdr_off 32 hmHdr ch.slice_step_words ?_
      | refine wp_load_certHdr_off 36 hmHdr ch.slice_max_depth ?_
      | refine wp_load_certHdr_off 40 hmHdr ch.slice_scratch_bytes ?_
      | refine wp_load_certHdr_off 44 hmHdr ch.slice_aux_bytes ?_
      | refine wp_load_certHdr_off 48 hmHdr ch.slice_reserved0 ?_
      | refine wp_load_certHdr_off 52 hmHdr ch.slice_reserved1 ?_
      | refine wp_load_certHdr_off 56 hmHdr ch.slice_reserved2 ?_
      | refine wp_load_certHdr_off 60 hmHdr ch.slice_reserved3 ?_)
    (try c0_hfast_nogrp_nobound); all_goals try exact herr0)
  iterate 7 (
    (try c0_hstraight)
    (first
      | refine wp_load_certHdr_0 hmHdr ?_ | refine wp_load_certHdr_off 4 hmHdr ch.slice_version ?_
      | refine wp_load_certHdr_off 8 hmHdr ch.slice_n_sorts_x ?_
      | refine wp_load_certHdr_off 12 hmHdr ch.slice_n_syms_x ?_
      | refine wp_load_certHdr_off 16 hmHdr ch.slice_n_nodes_x ?_
      | refine wp_load_certHdr_off 20 hmHdr ch.slice_n_pool_x ?_
      | refine wp_load_certHdr_off 24 hmHdr ch.slice_n_lit_x ?_
      | refine wp_load_certHdr_off 28 hmHdr ch.slice_n_steps ?_
      | refine wp_load_certHdr_off 32 hmHdr ch.slice_step_words ?_
      | refine wp_load_certHdr_off 36 hmHdr ch.slice_max_depth ?_
      | refine wp_load_certHdr_off 40 hmHdr ch.slice_scratch_bytes ?_
      | refine wp_load_certHdr_off 44 hmHdr ch.slice_aux_bytes ?_
      | refine wp_load_certHdr_off 48 hmHdr ch.slice_reserved0 ?_
      | refine wp_load_certHdr_off 52 hmHdr ch.slice_reserved1 ?_
      | refine wp_load_certHdr_off 56 hmHdr ch.slice_reserved2 ?_
      | refine wp_load_certHdr_off 60 hmHdr ch.slice_reserved3 ?_))
  try c0_hstraight
  rcases exists_certLayout ch with
    ⟨lay, hlayEq,
     ⟨hsortE, hsymE, hnodeE, hpoolE, hlitE, hstepE, hauxE, htotE, htotLt⟩,
     ⟨hpm8, hlitAl, hsm8, hauxAl, hlitLeAux, hstepBound, hauxBound⟩⟩
  simp only [BitVec.shiftLeft_eq',
    show (2#64 : BitVec 64).toNat = 2 from rfl,
    show (3#64 : BitVec 64).toNat = 3 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl]
    at hpoolE hlitE hstepE hauxE htotE
  simp only [
    show (OfNat.ofNat 7 : Val (Ty.bits 64)) = 7#64 from rfl,
    show (OfNat.ofNat 64 : Val (Ty.bits 64)) = 64#64 from rfl,
    show (~~~(7#64 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 from rfl]
  simp only [htotE]
  simp only [hauxE]
  simp only [hstepE]
  simp only [hpoolE]
  clear hsortE hsymE hnodeE hpoolE hlitE hstepE hauxE htotE
  c0_hfast_nogrp_nobound; all_goals try exact herr0
  have htotEq : BitVec.ofNat 64 lay.totalBytes = certLen := by assumption
  have htotLen : lay.totalBytes = cert.length := by
    have h2 := congrArg BitVec.toNat htotEq
    rw [bv64_ofNat_toNat_42 (Nat.lt_trans htotLt (by decide)), hlenEq] at h2
    exact h2
  have hhv : ch.toWire.headerValid = true := by
    unfold CertHeader.headerValid CpcCertHdr.toWire certMagic formatVersion
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨congrArg UInt32.ofBitVec (show ch.magic = 0x50435043#32 by assumption),
      congrArg UInt32.ofBitVec (show ch.version = 1#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ch.reserved0 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ch.reserved1 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ch.reserved2 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ch.reserved3 = 0#32 by assumption)⟩
  have hscr8 : ch.scratch_bytes.toNat % 8 = 0 := bv32_mod8_eq0_of_and7 (by assumption)
  have hnsLt : ch.n_steps.toNat < 4294967295 := nat_lt_u32max_of_not_ge (by assumption)
  have hnsLtNone : ch.n_steps.toNat < noneId.toNat := hnsLt
  refine wp_join0_same
    (ch.n_pool_x.toNat % 2 = 1 →
      u32AtBytes cert (lay.poolXOff / 4 + ch.n_pool_x.toNat) = 0)
    (fun _j1 hpad1 => ?_) (fun _j1 _hJ1 => ?_)
  · refine wp_join0_same
      (ch.step_words.toNat % 2 = 1 →
        u32AtBytes cert (lay.stepOff / 4 + ch.step_words.toNat) = 0)
      (fun _j2 hpad2 => ?_) (fun _j2 _hJ2 => ?_)
    · try c0_hstraight
      (first
        | refine wp_load_certHdr_off 16 hmHdr ch.slice_n_nodes_x ?_
        | refine wp_load_certHdr_off 20 hmHdr ch.slice_n_pool_x ?_
        | refine wp_load_certHdr_off 24 hmHdr ch.slice_n_lit_x ?_
        | refine wp_load_certHdr_off 28 hmHdr ch.slice_n_steps ?_
        | refine wp_load_certHdr_off 32 hmHdr ch.slice_step_words ?_
        | refine wp_load_certHdr_off 36 hmHdr ch.slice_max_depth ?_
        | refine wp_load_certHdr_off 40 hmHdr ch.slice_scratch_bytes ?_
        | refine wp_load_certHdr_off 44 hmHdr ch.slice_aux_bytes ?_)
      try c0_hstraight
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hZero
      have hauxLt : lay.auxOff < 2 ^ 40 := Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_right _ _) hauxBound) htotLt
      have hloEq :
          (BitVec.ofNat 64 lay.auxOff + BitVec.setWidth 64 ch.aux_bytes).toNat =
            lay.auxOff + ch.aux_bytes.toNat :=
        bv64_ofNat_add_sw32_toNat ch.aux_bytes hauxLt
      have hhiEq : (BitVec.ofNat 64 lay.totalBytes).toNat = lay.totalBytes :=
        bv64_ofNat_toNat_42 (Nat.lt_trans htotLt (by decide))
      refine ⟨cert, R, hfit, by rw [hloEq, hhiEq]; exact hauxBound,
        by rw [hhiEq]; exact Nat.le_of_eq htotLen, hhm.elim, fun rz hrz01 hrz1 => ?_⟩
      c0_hfast_nogrp_nobound
      · exact herr0
      · try c0_hstraight
        (first
          | refine wp_load_certHdr_off 16 hmHdr ch.slice_n_nodes_x ?_
          | refine wp_load_certHdr_off 20 hmHdr ch.slice_n_pool_x ?_
          | refine wp_load_certHdr_off 24 hmHdr ch.slice_n_lit_x ?_
          | refine wp_load_certHdr_off 28 hmHdr ch.slice_n_steps ?_
          | refine wp_load_certHdr_off 32 hmHdr ch.slice_step_words ?_
          | refine wp_load_certHdr_off 36 hmHdr ch.slice_max_depth ?_
          | refine wp_load_certHdr_off 40 hmHdr ch.slice_scratch_bytes ?_
          | refine wp_load_certHdr_off 44 hmHdr ch.slice_aux_bytes ?_)
        try c0_hstraight
        (first
          | refine wp_load_certHdr_off 16 hmHdr ch.slice_n_nodes_x ?_
          | refine wp_load_certHdr_off 20 hmHdr ch.slice_n_pool_x ?_
          | refine wp_load_certHdr_off 24 hmHdr ch.slice_n_lit_x ?_
          | refine wp_load_certHdr_off 28 hmHdr ch.slice_n_steps ?_
          | refine wp_load_certHdr_off 32 hmHdr ch.slice_step_words ?_
          | refine wp_load_certHdr_off 36 hmHdr ch.slice_max_depth ?_
          | refine wp_load_certHdr_off 40 hmHdr ch.slice_scratch_bytes ?_
          | refine wp_load_certHdr_off 44 hmHdr ch.slice_aux_bytes ?_)
        try c0_hstraight
        have hrzEq1 : rz = 1#64 := hrz01.resolve_left (by assumption)
        have hauxZeros : ∀ k,
            lay.auxOff + ch.aux_bytes.toNat ≤ k → k < lay.totalBytes → cert.getD k 0 = 0 := by
          have hz := hrz1 hrzEq1
          rwa [hloEq, hhiEq] at hz
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
        apply hStepF
        have hswBound : lay.stepOff + 4 * ch.step_words.toNat ≤ cert.length :=
          Nat.le_trans hstepBound (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans hauxBound (Nat.le_of_eq htotLen)))
        refine ⟨certPtr, cert, lay.stepOff, R,
          rfl, hfit, hnsLtNone, hswBound, hhm.elim, fun rs hrs01 hrs1 => ?_⟩
        c0_hfast_nogrp_nobound
        exact hhQ.elim rs hrs01 fun h1 =>
          ⟨hfit, rawCertFramed_of_hdr hchEq hlayEq hge64N hhv hscr8 hnsLt htotLen
            hpad1 hpad2 hauxZeros (hrs1 h1)⟩
    · c0_hfast_nogrp_nobound
      (first
        | refine wp_load_certHdr_off 16 hmHdr ch.slice_n_nodes_x ?_
        | refine wp_load_certHdr_off 20 hmHdr ch.slice_n_pool_x ?_
        | refine wp_load_certHdr_off 24 hmHdr ch.slice_n_lit_x ?_
        | refine wp_load_certHdr_off 28 hmHdr ch.slice_n_steps ?_
        | refine wp_load_certHdr_off 32 hmHdr ch.slice_step_words ?_
        | refine wp_load_certHdr_off 36 hmHdr ch.slice_max_depth ?_
        | refine wp_load_certHdr_off 40 hmHdr ch.slice_scratch_bytes ?_
        | refine wp_load_certHdr_off 44 hmHdr ch.slice_aux_bytes ?_)
      c0_hfast_nogrp_nobound
      · try c0_hstraight
        (first
          | refine wp_load_certHdr_off 16 hmHdr ch.slice_n_nodes_x ?_
          | refine wp_load_certHdr_off 20 hmHdr ch.slice_n_pool_x ?_
          | refine wp_load_certHdr_off 24 hmHdr ch.slice_n_lit_x ?_
          | refine wp_load_certHdr_off 28 hmHdr ch.slice_n_steps ?_
          | refine wp_load_certHdr_off 32 hmHdr ch.slice_step_words ?_
          | refine wp_load_certHdr_off 36 hmHdr ch.slice_max_depth ?_
          | refine wp_load_certHdr_off 40 hmHdr ch.slice_scratch_bytes ?_
          | refine wp_load_certHdr_off 44 hmHdr ch.slice_aux_bytes ?_)
        try c0_hstraight
        have hodd : ch.step_words.toNat % 2 = 1 := bv32_odd_of_and1_ne0 (by assumption)
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
        apply hRd32
        refine ⟨certPtr, cert, lay.stepOff / 4, R, ptr_align8_u32_idx hsm8, hfit, ?_,
          hhm.elim, ?_⟩
        · rw [bv32_setWidth64_toNat]
          exact pad_u32_word_lt hsm8
            (by rw [← hauxAl]
                exact Nat.le_trans (Nat.le_add_right _ _)
                  (Nat.le_trans hauxBound (Nat.le_of_eq htotLen))) hodd
        · rw [bv32_setWidth64_toNat]
          c0_hfast_nogrp_nobound
          · exact herr0
          · exact _hJ2 fun _ => u32AtBytes_eq_zero_of_bv32 (by assumption)
      · exact _hJ2 fun hodd =>
          absurd (show ch.step_words &&& 1#32 = 0#32 by assumption) (bv32_and1_ne0_of_odd hodd)
  · c0_hfast_nogrp_nobound
    (first
      | refine wp_load_certHdr_off 16 hmHdr ch.slice_n_nodes_x ?_
      | refine wp_load_certHdr_off 20 hmHdr ch.slice_n_pool_x ?_
      | refine wp_load_certHdr_off 24 hmHdr ch.slice_n_lit_x ?_
      | refine wp_load_certHdr_off 28 hmHdr ch.slice_n_steps ?_
      | refine wp_load_certHdr_off 32 hmHdr ch.slice_step_words ?_
      | refine wp_load_certHdr_off 36 hmHdr ch.slice_max_depth ?_
      | refine wp_load_certHdr_off 40 hmHdr ch.slice_scratch_bytes ?_
      | refine wp_load_certHdr_off 44 hmHdr ch.slice_aux_bytes ?_)
    c0_hfast_nogrp_nobound
    · try c0_hstraight
      (first
        | refine wp_load_certHdr_off 16 hmHdr ch.slice_n_nodes_x ?_
        | refine wp_load_certHdr_off 20 hmHdr ch.slice_n_pool_x ?_
        | refine wp_load_certHdr_off 24 hmHdr ch.slice_n_lit_x ?_
        | refine wp_load_certHdr_off 28 hmHdr ch.slice_n_steps ?_
        | refine wp_load_certHdr_off 32 hmHdr ch.slice_step_words ?_
        | refine wp_load_certHdr_off 36 hmHdr ch.slice_max_depth ?_
        | refine wp_load_certHdr_off 40 hmHdr ch.slice_scratch_bytes ?_
        | refine wp_load_certHdr_off 44 hmHdr ch.slice_aux_bytes ?_)
      try c0_hstraight
      have hodd : ch.n_pool_x.toNat % 2 = 1 := bv32_odd_of_and1_ne0 (by assumption)
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hRd32
      refine ⟨certPtr, cert, lay.poolXOff / 4, R, ptr_align8_u32_idx hpm8, hfit, ?_,
        hhm.elim, ?_⟩
      · rw [bv32_setWidth64_toNat]
        exact pad_u32_word_lt hpm8
          (by rw [← hlitAl]
              exact Nat.le_trans hlitLeAux (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans hauxBound (Nat.le_of_eq htotLen)))) hodd
      · rw [bv32_setWidth64_toNat]
        c0_hfast_nogrp_nobound
        · exact herr0
        · exact _hJ1 fun _ => u32AtBytes_eq_zero_of_bv32 (by assumption)
    · exact _hJ1 fun hodd =>
        absurd (show ch.n_pool_x &&& 1#32 = 0#32 by assumption) (bv32_and1_ne0_of_odd hodd)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
