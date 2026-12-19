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
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Header & Step-Stream Framing WP Proofs (`Cpc.Proofs.Validate.Framing`)

Proves `<= std3` (`set_option framecalc.check true`) WP soundness for:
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

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl

private theorem mod8_add_mul8 {a : Nat} (ha : a % 8 = 0) (k : Nat) : (a + 8 * k) % 8 = 0 := by
  rw [Nat.add_mul_mod_self_left, ha]

private theorem mod8_add_mul16 {a : Nat} (ha : a % 8 = 0) (k : Nat) : (a + 16 * k) % 8 = 0 := by
  rw [show (16 : Nat) * k = 8 * (2 * k) by rw [← Nat.mul_assoc]]
  exact mod8_add_mul8 ha (2 * k)

private theorem align8_of_mod8 {a : Nat} (ha : a % 8 = 0) : Wire.align8 a = a := by
  have hq : a = 8 * (a / 8) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)).symm
  unfold Wire.align8
  conv => lhs; rw [hq, Nat.mul_add_div (d_true rfl), show 7 / 8 = 0 from rfl, Nat.add_zero,
    Nat.mul_comm]
  exact hq.symm

private theorem align8_odd_u32_pad {off n : Nat} (hmod8 : off % 8 = 0) (hodd : n % 2 = 1) :
    off + 4 * n + 4 = Wire.align8 (off + 4 * n) := by
  have hq : off = 8 * (off / 8) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod8)).symm
  have hn : n = 2 * (n / 2) + 1 := by
    have h := Nat.div_add_mod n 2; rw [hodd] at h; exact h.symm
  unfold Wire.align8
  rw [hq, hn]
  have h1 : 8 * (off / 8) + 4 * (2 * (n / 2) + 1) + 4 = 8 * (off / 8 + n / 2 + 1) := by
    simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  have h2 : 8 * (off / 8) + 4 * (2 * (n / 2) + 1) + 7 = 8 * (off / 8 + n / 2 + 1) + 3 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  rw [h1, h2, Nat.mul_add_div (d_true rfl), show 3 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_comm]

private theorem align8_add_mul16 {a : Nat} (ha : a % 8 = 0) (n : Nat) :
    Wire.align8 (a + n * 16) = a + 16 * n := by
  rw [Nat.mul_comm n 16]; exact align8_of_mod8 (mod8_add_mul16 ha n)

private theorem align8_add_mul8 {a : Nat} (ha : a % 8 = 0) (n : Nat) :
    Wire.align8 (a + n * 8) = a + 8 * n := by
  rw [Nat.mul_comm n 8]; exact align8_of_mod8 (mod8_add_mul8 ha n)

private theorem bv32_and1_ne0_of_odd {x : BitVec 32} (hodd : x.toNat % 2 = 1) :
    x &&& 1#32 ≠ 0#32 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
    show (0#32 : BitVec 32).toNat = 0 from rfl,
    Nat.and_two_pow_sub_one_eq_mod x.toNat 1, hodd] at h1
  exact absurd h1 (d_true rfl)

private theorem mod2_eq1_of_ne0 {k : Nat} (h : k % 2 ≠ 0) : k % 2 = 1 :=
  match hm : k % 2, Nat.mod_lt k (d_true rfl : 0 < 2) with
  | 0, _ => absurd hm h
  | 1, _ => rfl
  | _ + 2, hlt => absurd hlt (d_true rfl)

private theorem bv32_odd_of_and1_ne0 {x : BitVec 32} (hne : ¬ (x &&& (1 : Val i32) = 0)) :
    x.toNat % 2 = 1 := by
  have hmod : (x &&& 1#32).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  exact mod2_eq1_of_ne0 fun h0 => hne (BitVec.eq_of_toNat_eq (hmod.trans h0))

private theorem div4_mul4_of_mod8 {off : Nat} (hmod8 : off % 8 = 0) : 4 * (off / 4) = off :=
  Nat.mul_div_cancel' (Nat.dvd_trans (d_true rfl : 4 ∣ 8) (Nat.dvd_of_mod_eq_zero hmod8))

private theorem ptr_align8_u32_idx {base : BitVec 64} {off : Nat} (hmod8 : off % 8 = 0) :
    base + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (4 * (off / 4)) := by
  rw [div4_mul4_of_mod8 hmod8]

private theorem pad_u32_word_lt {off len : Nat} {n : BitVec 32}
    (hmod8 : off % 8 = 0) (hle : Wire.align8 (off + 4 * n.toNat) ≤ len) (hodd : n.toNat % 2 = 1) :
    4 * (off / 4 + n.toNat) + 4 ≤ len := by
  rw [Nat.mul_add, div4_mul4_of_mod8 hmod8, align8_odd_u32_pad hmod8 hodd]
  exact hle

private theorem u32AtBytes_eq_zero_of_bv32 {bs : List UInt8} {idx : Nat}
    (hw : BitVec.ofNat 32 (u32AtBytes bs idx) = 0#32) :
    u32AtBytes bs idx = 0 := by
  have h1 := congrArg BitVec.toNat hw
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt bs idx)] at h1

private theorem bv32_mod8_eq0_of_and7 {x : BitVec 32} (h : x &&& 7#32 = 0#32) :
    x.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (7#32 : BitVec 32).toNat = 7 from rfl,
    show (0#32 : BitVec 32).toNat = 0 from rfl,
    Nat.and_two_pow_sub_one_eq_mod x.toNat 3] at h1
  exact h1

private theorem bv64_shl2_of_u32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    x <<< 2#64 = BitVec.ofNat 64 (4 * x.toNat) :=
  bv64_shl2_eq (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (d_true rfl)) (d_true rfl))

private theorem step_hdr_off_le {stepOff pos stepWords len : Nat}
    (hpos4 : pos + 4 ≤ stepWords) (hswFit : stepOff + 4 * stepWords ≤ len) :
    stepOff + 4 * pos + 16 ≤ len := by
  rw [Nat.add_assoc, show 4 * pos + 16 = 4 * (pos + 4) by rw [Nat.mul_add]]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hpos4) stepOff) hswFit

private theorem nat_sub_add1_lt {n s : Nat} (h : s < n) : n - (s + 1) < n - s :=
  Nat.sub_succ n s ▸ Nat.pred_lt (Nat.ne_of_gt (Nat.sub_pos_of_lt h))

private theorem nat_sub_eq_sub_add1 {n s : Nat} (h : s < n) : n - s = (n - (s + 1)) + 1 :=
  Nat.sub_succ n s ▸ (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt h)).symm

private theorem bv32_add1_toNat_of_lt {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + (1 : BitVec 32)).toNat = x.toNat + 1 := by
  change (x + 1#32).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv64_add4_le_sw32 {pos : BitVec 64} {sw : BitVec 32}
    (hpos : pos.toNat ≤ sw.toNat)
    (hnot : (pos + (4 : Val i64)).toNat ≤ (BitVec.setWidth 64 sw).toNat) :
    pos.toNat + 4 ≤ sw.toNat := by
  have hp4 : (pos + 4#64).toNat = pos.toNat + 4 :=
    bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hpos sw.isLt) 4)
      (d_true rfl))
  rwa [show (4 : Val i64) = 4#64 from rfl, hp4, bv32_setWidth64_toNat] at hnot

private theorem bv64_add4_sw32_sw32_toNat {pos : BitVec 64} {a b : BitVec 32}
    (hpos : pos.toNat < 2 ^ 33) :
    (pos + 4#64 + BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat =
      pos.toNat + 4 + a.toNat + b.toNat := by
  have h1 : pos.toNat + 4 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right hpos 4) (d_true rfl)
  have h2 : pos.toNat + 4 + a.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right hpos 4) a.isLt) (d_true rfl)
  have h3 : pos.toNat + 4 + a.toNat + b.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add_right hpos 4) a.isLt) b.isLt)
      (d_true rfl)
  have ha1 : (pos + 4#64).toNat = pos.toNat + 4 := bv64_add_toNat h1
  have ha2 : (pos + 4#64 + BitVec.setWidth 64 a).toNat = pos.toNat + 4 + a.toNat := by
    rw [bv64_add_toNat (by rw [ha1, bv32_setWidth64_toNat]; exact h2), ha1, bv32_setWidth64_toNat]
  rw [bv64_add_toNat (by rw [ha2, bv32_setWidth64_toNat]; exact h3), ha2, bv32_setWidth64_toNat]

private theorem u16_opc_ne0_of_and_ffff_ne0 {sh : CpcStepHdr}
    (hne : ¬ (sh.opc_flags &&& (65535 : BitVec 32) = 0)) :
    sh.toWire.opc ≠ 0 := by
  intro h0
  apply hne
  have h16 : sh.opc_flags.toNat % 65536 = 0 := congrArg UInt16.toNat h0
  have hand : (sh.opc_flags &&& 0xFFFF#32).toNat = sh.opc_flags.toNat % 65536 := by
    rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 65535 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod sh.opc_flags.toNat 16
  exact BitVec.eq_of_toNat_eq (hand.trans h16)

private theorem bv64_ofNat_toNat_42 {k : Nat} (hk : k < 2 ^ 42) :
    (BitVec.ofNat 64 k).toNat = k :=
  bv64_ofNat_toNat_of_lt (Nat.lt_trans hk (d_true rfl))

private theorem add_lt40_mul_lt42 {off c : Nat} (hoff : off < 2 ^ 40) (hc : c ≤ 16)
    (n : BitVec 32) : off + c * n.toNat < 2 ^ 42 :=
  Nat.lt_trans (Nat.add_lt_add hoff
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul hc (Nat.le_of_lt n.isLt))
      (d_true rfl : 16 * 2 ^ 32 < 2 ^ 40)))
    (d_true rfl)

private theorem bv64_ofNat_add_sw32_toNat {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 40) :
    (BitVec.ofNat 64 off + BitVec.setWidth 64 n).toNat = off + n.toNat := by
  have ho := bv64_ofNat_toNat_42 (Nat.lt_trans hoff (d_true rfl))
  rw [bv64_add_toNat (by
      rw [ho, bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add hoff n.isLt) (d_true rfl)),
    ho, bv32_setWidth64_toNat]

private theorem bv64_ofNat_add_sw32_shl2_toNat {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 40) :
    (BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2)).toNat = off + 4 * n.toNat := by
  have ho := bv64_ofNat_toNat_42 (Nat.lt_trans hoff (d_true rfl))
  have h4 := bv64_ofNat_toNat_42 (Nat.lt_trans
    (Nat.mul_lt_mul_of_pos_left n.isLt (d_true rfl : 0 < 4)) (d_true rfl))
  have hsh : BitVec.setWidth 64 n <<< (2 : Nat) = BitVec.ofNat 64 (4 * n.toNat) :=
    bv32_sw64_shl2_eq n
  rw [hsh, bv64_add_toNat (by
      rw [ho, h4]
      exact Nat.lt_trans (add_lt40_mul_lt42 hoff (d_true rfl : 4 ≤ 16) n) (d_true rfl)),
    ho, h4]

private theorem bv64_ofNat_add_sw32_shl3 {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 40) :
    BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 3) =
      BitVec.ofNat 64 (off + 8 * n.toNat) := by
  have ho := bv64_ofNat_toNat_42 (Nat.lt_trans hoff (d_true rfl))
  have h8 := bv64_ofNat_toNat_42 (Nat.lt_trans
    (Nat.mul_lt_mul_of_pos_left n.isLt (d_true rfl : 0 < 8)) (d_true rfl))
  have hsum := bv64_ofNat_toNat_42 (add_lt40_mul_lt42 hoff (d_true rfl : 8 ≤ 16) n)
  have hsh : BitVec.setWidth 64 n <<< (3 : Nat) = BitVec.ofNat 64 (8 * n.toNat) :=
    bv32_sw64_shl3_eq n
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_add_toNat (by
      rw [ho, h8]
      exact Nat.lt_trans (add_lt40_mul_lt42 hoff (d_true rfl : 8 ≤ 16) n) (d_true rfl)),
    ho, h8, hsum]

private theorem bv64_ofNat_add_sw32_shl4 {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 40) :
    BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 4) =
      BitVec.ofNat 64 (off + 16 * n.toNat) := by
  have ho := bv64_ofNat_toNat_42 (Nat.lt_trans hoff (d_true rfl))
  have h16 := bv64_ofNat_toNat_42 (Nat.lt_trans
    (Nat.mul_lt_mul_of_pos_left n.isLt (d_true rfl : 0 < 16)) (d_true rfl))
  have hsum := bv64_ofNat_toNat_42 (add_lt40_mul_lt42 hoff (d_true rfl : 16 ≤ 16) n)
  have hsh : BitVec.setWidth 64 n <<< (4 : Nat) = BitVec.ofNat 64 (16 * n.toNat) :=
    bv32_sw64_shl4_eq n
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_add_toNat (by
      rw [ho, h16]
      exact Nat.lt_trans (add_lt40_mul_lt42 hoff (d_true rfl : 16 ≤ 16) n) (d_true rfl)),
    ho, h16, hsum]

private theorem bv64_align8_add_shl2 {off : Nat} {n : BitVec 32} (hoff : off < 2 ^ 40) :
    ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2)) + 7#64) &&& ~~~7#64 =
    BitVec.ofNat 64 (Wire.align8 (off + 4 * n.toNat)) := by
  change ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = _
  have hsum := bv64_ofNat_add_sw32_shl2_toNat n hoff
  have h7 : (BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2)).toNat + 7 < 2 ^ 64 := by
    rw [hsum]; exact Nat.lt_trans (Nat.add_lt_add_right (add_lt40_mul_lt42 hoff (d_true rfl) n) 7)
      (d_true rfl)
  rw [bv64_align8_eq h7, hsum]

private theorem bv64_align8_add_u32 {off : Nat} {n : BitVec 32} (hoff : off < 2 ^ 40) :
    ((BitVec.ofNat 64 off + BitVec.setWidth 64 n) + 7#64) &&& ~~~7#64 =
    BitVec.ofNat 64 (Wire.align8 (off + n.toNat)) := by
  change ((BitVec.ofNat 64 off + BitVec.setWidth 64 n) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 = _
  have hsum := bv64_ofNat_add_sw32_toNat n hoff
  have h7 : (BitVec.ofNat 64 off + BitVec.setWidth 64 n).toNat + 7 < 2 ^ 64 := by
    rw [hsum]; exact Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add hoff n.isLt) 7) (d_true rfl)
  rw [bv64_align8_eq h7, hsum]

/-! ### Reusable `O(1)` Header-Load, Guard, Layout-Step, & Odd-Pad WP Combinators -/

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
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (d_true rfl)

private theorem wp_load_u32_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hlen : off + 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hm1 := hm
  rw [bytes_slice_rw base bs (Int.toBytes 4 v.toInt) off 4 hlen hfit hslice, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (d_true rfl)

private theorem wp_ld_hdr_add {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {hdr : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hhdr : hdr.length = 64) (hb : off + 4 ≤ 64)
    (hm : (bytes base hdr ⋆ R) m)
    (hslice : (hdr.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 off)))
      fun p => .load i32 (Arg.var p.fst) k) m := by
  fsteps_straight
  exact wp_load_u32_off hm rfl (hhdr.symm ▸ hb) (hhdr.symm ▸ d_true rfl) hslice hk

private theorem wp_ld_hdr_ne {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {hdr : List UInt8} {R : Mem 64 → Prop}
    {off : Nat} {v c : BitVec 32} {k : Expr Val Cont [i64]}
    (hhdr : hdr.length = 64) (hb : off + 4 ≤ 64)
    (hm : (bytes base hdr ⋆ R) m)
    (hslice : (hdr.drop off).take 4 = Int.toBytes 4 v.toInt)
    (herr0 : Q (0#64, ()) m) (hk : v = c → wp Γ Q X k m) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 off))) fun p =>
      .load i32 (Arg.var p.fst) fun ld =>
      .let_ (op2 (.cmp .ne i32 .bool rfl) (Arg.var ld) (Arg.imm c)) fun q =>
      .jnz (Arg.var q.fst) (.ret (Arg.imm 0#64, ())) k) m := by
  refine wp_ld_hdr_add hhdr hb hm hslice ?_
  fguard_ok herr0 => heq; exact hk heq

private theorem wp_ld_hdr_uge {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {hdr : List UInt8} {R : Mem 64 → Prop}
    {off : Nat} {v c : BitVec 32} {k : Expr Val Cont [i64]}
    (hhdr : hdr.length = 64) (hb : off + 4 ≤ 64)
    (hm : (bytes base hdr ⋆ R) m)
    (hslice : (hdr.drop off).take 4 = Int.toBytes 4 v.toInt)
    (herr0 : Q (0#64, ()) m) (hk : v.toNat < c.toNat → wp Γ Q X k m) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 off))) fun p =>
      .load i32 (Arg.var p.fst) fun ld =>
      .let_ (op2 (.cmp .uge i32 .bool rfl) (Arg.var ld) (Arg.imm c)) fun q =>
      .jnz (Arg.var q.fst) (.ret (Arg.imm 0#64, ())) k) m := by
  refine wp_ld_hdr_add hhdr hb hm hslice ?_
  fguard_ok herr0 => hlt; exact hk hlt

private theorem wp_ld_hdr_reserved4 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {hdr : List UInt8} {R : Mem 64 → Prop}
    {r0 r1 r2 r3 : BitVec 32} {k : Expr Val Cont [i64]}
    (hhdr : hdr.length = 64) (hm : (bytes base hdr ⋆ R) m)
    (hs0 : (hdr.drop 48).take 4 = Int.toBytes 4 r0.toInt)
    (hs1 : (hdr.drop 52).take 4 = Int.toBytes 4 r1.toInt)
    (hs2 : (hdr.drop 56).take 4 = Int.toBytes 4 r2.toInt)
    (hs3 : (hdr.drop 60).take 4 = Int.toBytes 4 r3.toInt)
    (herr0 : Q (0#64, ()) m)
    (hk : r0 = 0#32 → r1 = 0#32 → r2 = 0#32 → r3 = 0#32 → wp Γ Q X k m) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm 48#64)) fun p0 =>
      .load i32 (Arg.var p0.fst) fun l0 =>
      .let_ (op2 (.cmp .ne i32 .bool rfl) (Arg.var l0) (Arg.imm 0#32)) fun q0 =>
      .jnz (Arg.var q0.fst) (.ret (Arg.imm 0#64, ()))
      (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm 52#64)) fun p1 =>
      .load i32 (Arg.var p1.fst) fun l1 =>
      .let_ (op2 (.cmp .ne i32 .bool rfl) (Arg.var l1) (Arg.imm 0#32)) fun q1 =>
      .jnz (Arg.var q1.fst) (.ret (Arg.imm 0#64, ()))
      (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm 56#64)) fun p2 =>
      .load i32 (Arg.var p2.fst) fun l2 =>
      .let_ (op2 (.cmp .ne i32 .bool rfl) (Arg.var l2) (Arg.imm 0#32)) fun q2 =>
      .jnz (Arg.var q2.fst) (.ret (Arg.imm 0#64, ()))
      (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm 60#64)) fun p3 =>
      .load i32 (Arg.var p3.fst) fun l3 =>
      .let_ (op2 (.cmp .ne i32 .bool rfl) (Arg.var l3) (Arg.imm 0#32)) fun q3 =>
      .jnz (Arg.var q3.fst) (.ret (Arg.imm 0#64, ())) k)))) m :=
  wp_ld_hdr_ne hhdr (d_true rfl) hm hs0 herr0 fun h0 =>
  wp_ld_hdr_ne hhdr (d_true rfl) hm hs1 herr0 fun h1 =>
  wp_ld_hdr_ne hhdr (d_true rfl) hm hs2 herr0 fun h2 =>
  wp_ld_hdr_ne hhdr (d_true rfl) hm hs3 herr0 fun h3 => hk h0 h1 h2 h3

private theorem wp_ld_hdr_shl4_ofNat {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {hdr : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {off curOff nextOff : Nat} {acc : Arg Val i64} {v : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hhdr : hdr.length = 64) (hb : off + 4 ≤ 64) (hm : (bytes base hdr ⋆ R) m)
    (hslice : (hdr.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hacc : acc.val = BitVec.ofNat 64 curOff) (hcur : curOff < 2 ^ 40)
    (hnext : curOff + 16 * v.toNat = nextOff)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 nextOff, ())) m) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 off))) fun p =>
      .load i32 (Arg.var p.fst) fun ld =>
      .let_ (op1 (.zext 32 64) (Arg.var ld)) fun z =>
      .let_ (op2 (.shl i64) (Arg.var z.fst) (Arg.imm 4#64)) fun s =>
      .let_ (op2 (.add i64) acc (Arg.var s.fst)) k) m := by
  refine wp_ld_hdr_add hhdr hb hm hslice ?_
  fsteps_straight
  rw [hacc, bv64_ofNat_add_sw32_shl4 v hcur, hnext]; exact hk

private theorem wp_ld_hdr_shl3_ofNat {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {hdr : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {off curOff nextOff : Nat} {acc : Arg Val i64} {v : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hhdr : hdr.length = 64) (hb : off + 4 ≤ 64) (hm : (bytes base hdr ⋆ R) m)
    (hslice : (hdr.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hacc : acc.val = BitVec.ofNat 64 curOff) (hcur : curOff < 2 ^ 40)
    (hnext : curOff + 8 * v.toNat = nextOff)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 nextOff, ())) m) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 off))) fun p =>
      .load i32 (Arg.var p.fst) fun ld =>
      .let_ (op1 (.zext 32 64) (Arg.var ld)) fun z =>
      .let_ (op2 (.shl i64) (Arg.var z.fst) (Arg.imm 3#64)) fun s =>
      .let_ (op2 (.add i64) acc (Arg.var s.fst)) k) m := by
  refine wp_ld_hdr_add hhdr hb hm hslice ?_
  fsteps_straight
  rw [hacc, bv64_ofNat_add_sw32_shl3 v hcur, hnext]; exact hk

private theorem wp_ld_hdr_align8_shl2_ofNat {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {hdr : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {off curOff nextOff : Nat} {acc : Arg Val i64} {v : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hhdr : hdr.length = 64) (hb : off + 4 ≤ 64) (hm : (bytes base hdr ⋆ R) m)
    (hslice : (hdr.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hacc : acc.val = BitVec.ofNat 64 curOff) (hcur : curOff < 2 ^ 40)
    (hnext : Wire.align8 (curOff + 4 * v.toNat) = nextOff)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 nextOff, ())) m) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 off))) fun p =>
      .load i32 (Arg.var p.fst) fun ld =>
      .let_ (op1 (.zext 32 64) (Arg.var ld)) fun z =>
      .let_ (op2 (.shl i64) (Arg.var z.fst) (Arg.imm 2#64)) fun s =>
      .let_ (op2 (.add i64) acc (Arg.var s.fst)) fun a1 =>
      .let_ (op2 (.add i64) (Arg.var a1.fst) (Arg.imm 7#64)) fun a2 =>
      .let_ (op1 (.not i64) (Arg.imm 7#64)) fun m7 =>
      .let_ (op2 (.and i64) (Arg.var a2.fst) (Arg.var m7.fst)) k) m := by
  refine wp_ld_hdr_add hhdr hb hm hslice ?_
  fsteps_straight
  rw [hacc, bv64_align8_add_shl2 hcur, hnext]; exact hk

private theorem wp_ld_hdr_align8_u32_ofNat {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {hdr : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {off curOff nextOff : Nat} {acc : Arg Val i64} {v : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hhdr : hdr.length = 64) (hb : off + 4 ≤ 64) (hm : (bytes base hdr ⋆ R) m)
    (hslice : (hdr.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hacc : acc.val = BitVec.ofNat 64 curOff) (hcur : curOff < 2 ^ 40)
    (hnext : Wire.align8 (curOff + v.toNat) = nextOff)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 nextOff, ())) m) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 off))) fun p =>
      .load i32 (Arg.var p.fst) fun ld =>
      .let_ (op1 (.zext 32 64) (Arg.var ld)) fun z =>
      .let_ (op2 (.add i64) acc (Arg.var z.fst)) fun a1 =>
      .let_ (op2 (.add i64) (Arg.var a1.fst) (Arg.imm 7#64)) fun a2 =>
      .let_ (op1 (.not i64) (Arg.imm 7#64)) fun m7 =>
      .let_ (op2 (.and i64) (Arg.var a2.fst) (Arg.var m7.fst)) k) m := by
  refine wp_ld_hdr_add hhdr hb hm hslice ?_
  fsteps_straight
  rw [hacc, bv64_align8_add_u32 hcur, hnext]; exact hk

private theorem wp_odd_pad_check {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {bs hdr : List UInt8} {R R_hdr : Mem 64 → Prop}
    {offHdr secOff : Nat} {n : BitVec 32} {cont : Unit → Expr Val Cont [i64]}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hhdr : hdr.length = 64) (hb : offHdr + 4 ≤ 64)
    (hslice : (hdr.drop offHdr).take 4 = Int.toBytes 4 n.toInt)
    (hmod8 : secOff % 8 = 0) (hfit : base.toNat + bs.length < 2 ^ 64)
    (hle : Wire.align8 (secOff + 4 * n.toNat) ≤ bs.length)
    (hmHdr : (bytes base hdr ⋆ R_hdr) m) (hmBuf : (bytes base bs ⋆ R) m)
    (herr0 : Q (0#64, ()) m)
    (hcont : (n.toNat % 2 = 1 → u32AtBytes bs (secOff / 4 + n.toNat) = 0) →
      wp Γ Q X (cont ()) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons cont .nil) fun Js =>
      .let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 offHdr))) fun p =>
      .load i32 (Arg.var p.fst) fun ld =>
      .let_ (op2 (.and i32) (Arg.var ld) (Arg.imm 1#32)) fun p =>
      .let_ (op2 (.cmp .ne i32 .bool rfl) (Arg.var p.fst) (Arg.imm 0#32)) fun p =>
      .jnz (Arg.var p.fst)
        (.let_ (op2 (.add i64) (Arg.var base) (Arg.var (BitVec.ofNat 64 secOff))) fun p =>
         .let_ (op2 (.add i64) (Arg.var base) (Arg.imm (BitVec.ofNat 64 offHdr))) fun p_1 =>
         .load i32 (Arg.var p_1.fst) fun ld =>
         .let_ (op1 (.zext 32 64) (Arg.var ld)) fun p_2 =>
         .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
          (Arg.var p.fst, Arg.var p_2.fst, ()) fun r =>
         .let_ (op2 (.cmp .ne i32 .bool rfl) (Arg.var r.fst) (Arg.imm 0#32)) fun p_3 =>
         .jnz (Arg.var p_3.fst) (.ret (Arg.imm 0#64, ())) (.jump Js.fst ()))
        (.jump Js.fst ())) m := by
  refine wp_join0_same
    (n.toNat % 2 = 1 → u32AtBytes bs (secOff / 4 + n.toNat) = 0)
    (fun _ hpad => hcont hpad) (fun _ hJ => ?_)
  refine wp_ld_hdr_add hhdr hb hmHdr hslice ?_
  fguard_split hne heq
  · fsteps_straight
    refine wp_ld_hdr_add hhdr hb hmHdr hslice ?_
    fsteps_straight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨base, bs, secOff / 4, R, ptr_align8_u32_idx hmod8, hfit, ?_, hmBuf, ?_⟩
    · rw [bv32_setWidth64_toNat]
      exact pad_u32_word_lt hmod8 hle (bv32_odd_of_and1_ne0 hne)
    · rw [bv32_setWidth64_toNat]
      fguard_ok herr0 => hz
      fsteps_straight; exact hJ fun _ => u32AtBytes_eq_zero_of_bv32 hz
  · fsteps_straight
    exact hJ fun hodd => absurd heq (bv32_and1_ne0_of_odd hodd)

private theorem wp_load_stepHdr_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base sh.toBytes ⋆ R) m) (ha : a.val = base)
    (hk : wp Γ Q X (k sh.opc_flags) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_zero hm ha (sh.toBytes_length.symm ▸ d_true rfl)
    (sh.toBytes_length.symm ▸ d_true rfl) sh.slice_opc_flags hk

private theorem wp_load_stepHdr_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} (off : Nat) {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base sh.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hb : off + 4 ≤ 16) (hslice : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_off hm ha (sh.toBytes_length.symm ▸ hb)
    (sh.toBytes_length.symm ▸ d_true rfl) hslice hk

private theorem hdr5_layout_steps (nS nY nN nP nL : BitVec 32) :
    let symOff := 64 + 16 * nS.toNat
    let nodeOff := symOff + 16 * nY.toNat
    let poolOff := nodeOff + 16 * nN.toNat
    let litOff := Wire.align8 (poolOff + 4 * nP.toNat)
    let nextOff := litOff + 8 * nL.toNat
    Wire.align8 (64 + nS.toNat * 16) = symOff ∧
    Wire.align8 (symOff + nY.toNat * 16) = nodeOff ∧
    Wire.align8 (nodeOff + nN.toNat * 16) = poolOff ∧
    Wire.align8 (litOff + nL.toNat * 8) = nextOff ∧
    symOff < 2 ^ 38 ∧ nodeOff < 2 ^ 38 ∧ poolOff < 2 ^ 38 ∧
    litOff < 2 ^ 38 + 2 ^ 35 ∧ nextOff < 2 ^ 39 ∧
    poolOff % 8 = 0 ∧ litOff % 8 = 0 ∧ nextOff % 8 = 0 := by
  dsimp only
  have hsMod : (64 + 16 * nS.toNat) % 8 = 0 := mod8_add_mul16 (d_true rfl) nS.toNat
  have hyMod : (64 + 16 * nS.toNat + 16 * nY.toNat) % 8 = 0 := mod8_add_mul16 hsMod nY.toNat
  have hpMod : (64 + 16 * nS.toNat + 16 * nY.toNat + 16 * nN.toNat) % 8 = 0 :=
    mod8_add_mul16 hyMod nN.toNat
  have hS16 : 16 * nS.toNat < 2 ^ 36 :=
    Nat.mul_lt_mul_of_pos_left nS.isLt (d_true rfl : 0 < 16)
  have hY16 : 16 * nY.toNat < 2 ^ 36 :=
    Nat.mul_lt_mul_of_pos_left nY.isLt (d_true rfl : 0 < 16)
  have hN16 : 16 * nN.toNat < 2 ^ 36 :=
    Nat.mul_lt_mul_of_pos_left nN.isLt (d_true rfl : 0 < 16)
  have hsLt : 64 + 16 * nS.toNat < 2 ^ 38 :=
    Nat.lt_trans (Nat.add_lt_add_left hS16 64) (d_true rfl)
  have hyLt : 64 + 16 * nS.toNat + 16 * nY.toNat < 2 ^ 38 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_left hS16 64) hY16) (d_true rfl)
  have hpLt : 64 + 16 * nS.toNat + 16 * nY.toNat + 16 * nN.toNat < 2 ^ 38 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add_left hS16 64) hY16) hN16)
      (d_true rfl)
  have hlMod := Wire.align8_mod
    (64 + 16 * nS.toNat + 16 * nY.toNat + 16 * nN.toNat + 4 * nP.toNat)
  have hlLt : Wire.align8 (64 + 16 * nS.toNat + 16 * nY.toNat + 16 * nN.toNat + 4 * nP.toNat) <
      2 ^ 38 + 2 ^ 35 :=
    Nat.lt_trans (Wire.align8_lt _) (Nat.lt_trans (Nat.add_lt_add_right
      (Nat.add_lt_add hpLt (Nat.mul_lt_mul_of_pos_left nP.isLt (d_true rfl : 0 < 4))) 8)
      (d_true rfl))
  have hnextLt : Wire.align8 (64 + 16 * nS.toNat + 16 * nY.toNat + 16 * nN.toNat + 4 * nP.toNat) +
      8 * nL.toNat < 2 ^ 39 :=
    Nat.lt_trans (Nat.add_lt_add hlLt (Nat.mul_lt_mul_of_pos_left nL.isLt (d_true rfl : 0 < 8)))
      (d_true rfl)
  exact ⟨align8_add_mul16 (d_true rfl) nS.toNat, align8_add_mul16 hsMod nY.toNat,
    align8_add_mul16 hyMod nN.toNat, align8_add_mul8 hlMod nL.toNat,
    hsLt, hyLt, hpLt, hlLt, hnextLt, hpMod, hlMod, mod8_add_mul8 hlMod nL.toNat⟩

private theorem probHdr_layout_steps (ph : CpcProbHdr) (hdt0 : ph.toWire.nDt = 0) :
    ∃ lay : ProbSectionLayout,
      ph.toWire.layout = lay ∧
      64 + 16 * ph.n_sorts.toNat = lay.symOff ∧
      lay.symOff + 16 * ph.n_syms.toNat = lay.nodeOff ∧
      lay.nodeOff + 16 * ph.n_nodes.toNat = lay.poolOff ∧
      Wire.align8 (lay.poolOff + 4 * ph.n_pool.toNat) = lay.litOff ∧
      lay.litOff + 8 * ph.n_lit.toNat = lay.assertOff ∧
      Wire.align8 (lay.assertOff + 4 * ph.n_asserts.toNat) = lay.lemmaOff ∧
      Wire.align8 (lay.lemmaOff + 4 * ph.n_lemmas.toNat) = lay.totalBytes ∧
      (lay.symOff < 2 ^ 40 ∧ lay.nodeOff < 2 ^ 40 ∧ lay.poolOff < 2 ^ 40 ∧
       lay.litOff < 2 ^ 40 ∧ lay.assertOff < 2 ^ 40 ∧ lay.lemmaOff < 2 ^ 40 ∧
       lay.totalBytes < 2 ^ 40) ∧
      (lay.poolOff % 8 = 0 ∧ lay.assertOff % 8 = 0 ∧ lay.lemmaOff % 8 = 0 ∧
       lay.litOff ≤ lay.lemmaOff ∧ lay.lemmaOff ≤ lay.totalBytes) := by
  refine ⟨ph.toWire.layout, rfl, ?_⟩
  have hdt : ph.toWire.nDt.toNat = 0 := by rw [hdt0]; rfl
  rcases hdr5_layout_steps ph.n_sorts ph.n_syms ph.n_nodes ph.n_pool ph.n_lit with
    ⟨hs, hy, hn, ha, hsLt, hyLt, hpLt, hlLt, haLt, hp8, _, ha8⟩
  dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  have h1 : ph.toWire.nSorts.toNat = ph.n_sorts.toNat := rfl
  have h2 : ph.toWire.nSyms.toNat = ph.n_syms.toNat := rfl
  have h3 : ph.toWire.nNodes.toNat = ph.n_nodes.toNat := rfl
  have h4 : ph.toWire.nPool.toNat = ph.n_pool.toNat := rfl
  have h5 : ph.toWire.nLit.toNat = ph.n_lit.toNat := rfl
  have h6 : ph.toWire.nAsserts.toNat = ph.n_asserts.toNat := rfl
  have h7 : ph.toWire.nLemmas.toNat = ph.n_lemmas.toNat := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, hdt, Nat.zero_mul, Nat.add_zero, Wire.align8_idemp]
  rw [hs, hy, hn, Nat.mul_comm ph.n_pool.toNat 4, ha,
    Nat.mul_comm ph.n_asserts.toNat 4, Nat.mul_comm ph.n_lemmas.toNat 4]
  have hmLt : Wire.align8
      (Wire.align8 (64 + 16 * ph.n_sorts.toNat + 16 * ph.n_syms.toNat + 16 * ph.n_nodes.toNat +
        4 * ph.n_pool.toNat) + 8 * ph.n_lit.toNat + 4 * ph.n_asserts.toNat) < 2 ^ 39 + 2 ^ 35 :=
    Nat.lt_trans (Wire.align8_lt _) (Nat.lt_trans (Nat.add_lt_add_right
      (Nat.add_lt_add haLt (Nat.mul_lt_mul_of_pos_left ph.n_asserts.isLt (d_true rfl : 0 < 4))) 8)
      (d_true rfl))
  have htotLt : Wire.align8 (Wire.align8
      (Wire.align8 (64 + 16 * ph.n_sorts.toNat + 16 * ph.n_syms.toNat + 16 * ph.n_nodes.toNat +
        4 * ph.n_pool.toNat) + 8 * ph.n_lit.toNat + 4 * ph.n_asserts.toNat) +
        4 * ph.n_lemmas.toNat) < 2 ^ 40 :=
    Nat.lt_trans (Wire.align8_lt _) (Nat.lt_trans (Nat.add_lt_add_right
      (Nat.add_lt_add hmLt (Nat.mul_lt_mul_of_pos_left ph.n_lemmas.isLt (d_true rfl : 0 < 4))) 8)
      (d_true rfl))
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨Nat.lt_trans hsLt (d_true rfl), Nat.lt_trans hyLt (d_true rfl), Nat.lt_trans hpLt (d_true rfl),
     Nat.lt_trans hlLt (d_true rfl), Nat.lt_trans haLt (d_true rfl), Nat.lt_trans hmLt (d_true rfl),
     htotLt⟩,
    hp8, ha8, Wire.align8_mod _,
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Wire.align8_ge _)),
    Nat.le_trans (Nat.le_add_right _ _) (Wire.align8_ge _)⟩

private theorem certHdr_layout_steps (ch : CpcCertHdr) :
    ∃ lay : CertSectionLayout,
      ch.toWire.layout = lay ∧
      64 + 16 * ch.n_sorts_x.toNat = lay.symXOff ∧
      lay.symXOff + 16 * ch.n_syms_x.toNat = lay.nodeXOff ∧
      lay.nodeXOff + 16 * ch.n_nodes_x.toNat = lay.poolXOff ∧
      Wire.align8 (lay.poolXOff + 4 * ch.n_pool_x.toNat) = lay.litXOff ∧
      lay.litXOff + 8 * ch.n_lit_x.toNat = lay.stepOff ∧
      Wire.align8 (lay.stepOff + 4 * ch.step_words.toNat) = lay.auxOff ∧
      Wire.align8 (lay.auxOff + ch.aux_bytes.toNat) = lay.totalBytes ∧
      (lay.symXOff < 2 ^ 40 ∧ lay.nodeXOff < 2 ^ 40 ∧ lay.poolXOff < 2 ^ 40 ∧
       lay.litXOff < 2 ^ 40 ∧ lay.stepOff < 2 ^ 40 ∧ lay.auxOff < 2 ^ 40 ∧
       lay.totalBytes < 2 ^ 40) ∧
      (lay.poolXOff % 8 = 0 ∧ lay.stepOff % 8 = 0 ∧ lay.litXOff ≤ lay.auxOff ∧
       lay.stepOff + 4 * ch.step_words.toNat ≤ lay.auxOff ∧
       lay.auxOff + ch.aux_bytes.toNat ≤ lay.totalBytes) := by
  refine ⟨ch.toWire.layout, rfl, ?_⟩
  rcases hdr5_layout_steps ch.n_sorts_x ch.n_syms_x ch.n_nodes_x ch.n_pool_x ch.n_lit_x with
    ⟨hs, hy, hn, hst, hsLt, hyLt, hpLt, hlLt, hstLt, hp8, _, hs8⟩
  dsimp only [CertHeader.layout, certHeaderBytes, recordBytes]
  have h1 : ch.toWire.nSortsX.toNat = ch.n_sorts_x.toNat := rfl
  have h2 : ch.toWire.nSymsX.toNat = ch.n_syms_x.toNat := rfl
  have h3 : ch.toWire.nNodesX.toNat = ch.n_nodes_x.toNat := rfl
  have h4 : ch.toWire.nPoolX.toNat = ch.n_pool_x.toNat := rfl
  have h5 : ch.toWire.nLitX.toNat = ch.n_lit_x.toNat := rfl
  have h6 : ch.toWire.stepWords.toNat = ch.step_words.toNat := rfl
  have h7 : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, hs, hy, hn, Nat.mul_comm ch.n_pool_x.toNat 4, hst,
    Nat.mul_comm ch.step_words.toNat 4]
  have hxLt : Wire.align8
      (Wire.align8 (64 + 16 * ch.n_sorts_x.toNat + 16 * ch.n_syms_x.toNat +
        16 * ch.n_nodes_x.toNat + 4 * ch.n_pool_x.toNat) + 8 * ch.n_lit_x.toNat +
        4 * ch.step_words.toNat) < 2 ^ 39 + 2 ^ 35 :=
    Nat.lt_trans (Wire.align8_lt _) (Nat.lt_trans (Nat.add_lt_add_right
      (Nat.add_lt_add hstLt (Nat.mul_lt_mul_of_pos_left ch.step_words.isLt (d_true rfl : 0 < 4))) 8)
      (d_true rfl))
  have htotLt : Wire.align8 (Wire.align8
      (Wire.align8 (64 + 16 * ch.n_sorts_x.toNat + 16 * ch.n_syms_x.toNat +
        16 * ch.n_nodes_x.toNat + 4 * ch.n_pool_x.toNat) + 8 * ch.n_lit_x.toNat +
        4 * ch.step_words.toNat) + ch.aux_bytes.toNat) < 2 ^ 40 :=
    Nat.lt_trans (Wire.align8_lt _) (Nat.lt_trans (Nat.add_lt_add_right
      (Nat.add_lt_add hxLt ch.aux_bytes.isLt) 8) (d_true rfl))
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨Nat.lt_trans hsLt (d_true rfl), Nat.lt_trans hyLt (d_true rfl),
     Nat.lt_trans hpLt (d_true rfl), Nat.lt_trans hlLt (d_true rfl),
     Nat.lt_trans hstLt (d_true rfl), Nat.lt_trans hxLt (d_true rfl), htotLt⟩,
    hp8, hs8,
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Wire.align8_ge _)),
    Wire.align8_ge _, Wire.align8_ge _⟩

private theorem ge64_and_fit_of_hdr_guard {ptr len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n)
    (h1 : 64 ≤ len.toNat)
    (h2 : len.toNat ≤ (0xFFFFFFFFFFFFFFFF#64 - ptr).toNat) :
    64 ≤ n ∧ ptr.toNat + n < 2 ^ 64 ∧ n ≤ 2 ^ 64 := by
  have hle : ptr.toNat ≤ (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat :=
    Nat.le_sub_one_of_lt ptr.isLt
  have hsub : (0xFFFFFFFFFFFFFFFF#64 - ptr).toNat = 2 ^ 64 - 1 - ptr.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; rfl
  rw [hsub] at h2
  have hfit : ptr.toNat + n < 2 ^ 64 := by
    rw [← hlen, Nat.add_comm]
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_of_le_sub (c := 2 ^ 64 - 1) (Nat.le_sub_one_of_lt ptr.isLt) h2) (d_true rfl)
  exact ⟨hlen ▸ h1, hfit, Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)⟩

private theorem rawProbFramed_of_hdr {in0 : List UInt8} {ph : CpcProbHdr}
    {lay : ProbSectionLayout} (hph : probHdrAt in0 = ph) (hlay : ph.toWire.layout = lay)
    (hge : 64 ≤ in0.length)
    (hm : ph.magic = 0x31435043#32) (hv : ph.version = 1#32)
    (hr0 : ph.reserved0 = 0#32) (hr1 : ph.reserved1 = 0#32)
    (hr2 : ph.reserved2 = 0#32) (hr3 : ph.reserved3 = 0#32)
    (hdt : ph.n_dt = 0#32)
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
  have hdt0 : ph.toWire.nDt = 0 := congrArg UInt32.ofBitVec hdt
  have hhv : ph.toWire.headerValid = true := by
    unfold ProbHeader.headerValid CpcProbHdr.toWire probMagic formatVersion
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨congrArg UInt32.ofBitVec hm, congrArg UInt32.ofBitVec hv⟩,
      congrArg UInt32.ofBitVec hr0⟩, congrArg UInt32.ofBitVec hr1⟩,
      congrArg UInt32.ofBitVec hr2⟩, congrArg UInt32.ofBitVec hr3⟩
  unfold RawProbFramed; dsimp only; rw [hph, hlay]
  exact ⟨⟨hge, hhv, fun hodd => by rw [hdt0] at hodd; exact absurd hodd (d_true rfl),
    hns, hny, hnn, hpb, htot, hp1, hp2, hp3⟩, hdt0⟩

private theorem rawCertFramed_of_hdr {cert : List UInt8} {ch : CpcCertHdr}
    {lay : CertSectionLayout} (hch : certHdrAt cert = ch) (hlay : ch.toWire.layout = lay)
    (hge : 64 ≤ cert.length)
    (hm : ch.magic = 0x50435043#32) (hv : ch.version = 1#32)
    (hr0 : ch.reserved0 = 0#32) (hr1 : ch.reserved1 = 0#32)
    (hr2 : ch.reserved2 = 0#32) (hr3 : ch.reserved3 = 0#32)
    (hscr : ch.scratch_bytes &&& 7#32 = 0#32)
    (hns : ch.n_steps.toNat < 4294967295)
    (htot : lay.totalBytes = cert.length)
    (hp1 : ch.n_pool_x.toNat % 2 = 1 →
      u32AtBytes cert (lay.poolXOff / 4 + ch.n_pool_x.toNat) = 0)
    (hp2 : ch.step_words.toNat % 2 = 1 →
      u32AtBytes cert (lay.stepOff / 4 + ch.step_words.toNat) = 0)
    (haux : ∀ k, lay.auxOff + ch.aux_bytes.toNat ≤ k → k < lay.totalBytes → cert.getD k 0 = 0)
    (hwalk : RawStepsWalk cert lay.stepOff 0 ch.n_steps.toNat ch.step_words.toNat) :
    RawCertFramed cert := by
  have hhv : ch.toWire.headerValid = true := by
    unfold CertHeader.headerValid CpcCertHdr.toWire certMagic formatVersion
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨congrArg UInt32.ofBitVec hm, congrArg UInt32.ofBitVec hv⟩,
      congrArg UInt32.ofBitVec hr0⟩, congrArg UInt32.ofBitVec hr1⟩,
      congrArg UInt32.ofBitVec hr2⟩, congrArg UInt32.ofBitVec hr3⟩
  unfold RawCertFramed; dsimp only; rw [hch, hlay]
  exact ⟨hge, hhv, bv32_mod8_eq0_of_and7 hscr, hns, htot, hp1, hp2, haux, hwalk⟩

/-! ## 2. Header & Step-Stream Framing WP Proofs -/

private c0_subexpr_slice! probHdrSlice from cpc_prob_hdr_ok_body at []
  cut [kProbPads at [to_jnz 14, jnzF]]

public theorem cpc_prob_hdr_ok_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcProbHdrOkSpec xs m Q X → Func.wp Γ cpc_prob_hdr_ok_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, ⟨⟩⟩ m Q X ⟨in0, R, hlenEq, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (d_true rfl))
  fsplit_wp probHdrSlice_eq
  refine wp_let_tail fun kPads hkPads => ?_
  unfold probHdrSlice
  fguard_ok herr0 => hc1
  fguard_ok herr0 => hc2
  rcases ge64_and_fit_of_hdr_guard hlenEq hc1 hc2 with ⟨hge64N, hfit, hfitLe⟩
  clear hc1 hc2
  have hmHdr := bytes_focus_probHdr hge64N hfitLe hm
  generalize hphEq : probHdrAt in0 = ph at hmHdr
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → in0Ptr.toNat + in0.length < 2 ^ 64 ∧ RawProbFramed in0 ∧
      (probHdrAt in0).toWire.nDt = 0) → Q (r, ()) m) := hQ
  clear hm hQ
  refine wp_load_u32_zero hmHdr rfl (ph.toBytes_length.symm ▸ d_true rfl)
    (ph.toBytes_length.symm ▸ d_true rfl) ph.slice_magic ?_; fguard_ok herr0 => hmag
  refine wp_ld_hdr_ne ph.toBytes_length (d_true rfl) hmHdr ph.slice_version herr0 fun hver => ?_
  refine wp_ld_hdr_ne ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_dt herr0 fun hdt => ?_
  refine wp_ld_hdr_reserved4 ph.toBytes_length hmHdr ph.slice_reserved0 ph.slice_reserved1
    ph.slice_reserved2 ph.slice_reserved3 herr0 fun hr0 hr1 hr2 hr3 => ?_
  refine wp_ld_hdr_uge ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_sorts herr0 fun hns => ?_
  refine wp_ld_hdr_uge ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_syms herr0 fun hny => ?_
  refine wp_ld_hdr_uge ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_nodes herr0 fun hnn => ?_
  rcases probHdr_layout_steps ph (congrArg UInt32.ofBitVec hdt) with
    ⟨lay, hlayEq, hsymS, hnodeS, hpoolS, hlitS, hassertS, hlemmaS, htotS,
     ⟨hsymLt, hnodeLt, hpoolLt, hlitLt, hassertLt, hlemmaLt, htotLt⟩,
     ⟨hpm8, ham8, hmm8, hlitLeLem, hlemLeTot⟩⟩
  refine wp_ld_hdr_shl4_ofNat ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_sorts
    rfl (d_true rfl) hsymS ?_
  refine wp_ld_hdr_shl4_ofNat ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_syms
    rfl hsymLt hnodeS ?_
  refine wp_ld_hdr_shl4_ofNat ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_nodes
    rfl hnodeLt hpoolS ?_
  refine wp_ld_hdr_align8_shl2_ofNat ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_pool
    rfl hpoolLt hlitS ?_
  refine wp_ld_hdr_shl3_ofNat ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_lit
    rfl hlitLt hassertS ?_
  refine wp_ld_hdr_align8_shl2_ofNat ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_asserts
    rfl hassertLt hlemmaS ?_
  refine wp_ld_hdr_align8_shl2_ofNat ph.toBytes_length (d_true rfl) hmHdr ph.slice_n_lemmas
    rfl hlemmaLt htotS ?_
  refine wp_ld_hdr_add ph.toBytes_length (d_true rfl) hmHdr ph.slice_prob_bytes ?_
  fguard_ok herr0 => hpbEq
  refine wp_ld_hdr_add ph.toBytes_length (d_true rfl) hmHdr ph.slice_rom_bytes ?_
  fguard_ok herr0 => htotEq
  have hpbNat : ph.prob_bytes.toNat = lay.totalBytes := by
    have h1 := congrArg BitVec.toNat hpbEq
    rw [bv64_ofNat_toNat_42 (Nat.lt_trans htotLt (d_true rfl)), bv32_setWidth64_toNat] at h1
    exact h1.symm
  have htotIn0 : lay.totalBytes + ph.rom_bytes.toNat = in0.length := by
    have h1 := congrArg BitVec.toNat htotEq
    rwa [hlenEq, bv64_ofNat_add_sw32_toNat ph.rom_bytes htotLt] at h1
  clear hpbEq htotEq
  rw [← hkPads]; clear kPads hkPads
  refine wp_odd_pad_check hRd32 ph.toBytes_length (d_true rfl) ph.slice_n_pool hpm8 hfit
    (hlitS.symm ▸ Nat.le_trans hlitLeLem (Nat.le_trans hlemLeTot (htotIn0 ▸ Nat.le_add_right _ _)))
    hmHdr hhm.elim herr0 fun hpad1 => ?_
  refine wp_odd_pad_check hRd32 ph.toBytes_length (d_true rfl) ph.slice_n_asserts ham8 hfit
    (hlemmaS.symm ▸ Nat.le_trans hlemLeTot (htotIn0 ▸ Nat.le_add_right _ _))
    hmHdr hhm.elim herr0 fun hpad2 => ?_
  refine wp_odd_pad_check hRd32 ph.toBytes_length (d_true rfl) ph.slice_n_lemmas hmm8 hfit
    (htotS.symm ▸ htotIn0 ▸ Nat.le_add_right _ _)
    hmHdr hhm.elim herr0 fun hpad3 => ?_
  fsteps_straight
  exact hhQ.elim 1#64 (Or.inr rfl) fun _ =>
    ⟨hfit, rawProbFramed_of_hdr hphEq hlayEq hge64N hmag hver hr0 hr1 hr2 hr3 hdt
      hns hny hnn hpbNat htotIn0 hpad1 hpad2 hpad3⟩

public theorem cpc_check_step_framing_wp (Γ : Env) :
    ∀ xs m Q X, cpcCheckStepFramingSpec xs m Q X →
      Func.wp Γ cpc_check_step_framing_body xs m Q X := by
  rintro ⟨stepBase, nSteps, stepWords, ⟨⟩⟩ m Q X
    ⟨base, bs, stepOff, R, hsb, hfit, hnsLt, hswFit, hm, hQ⟩
  subst hsb
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (d_true rfl))
  have hnsMax : nSteps.toNat < 4294967295 := hnsLt
  have hswMax : stepWords.toNat < 2 ^ 32 := stepWords.isLt
  have hbsFit : bs.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have hhm : CtxBox ((bytes base bs ⋆ R) m) := hm
  clear hm
  dsimp only [Func.wp, cpc_check_step_framing_body]
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, i32])
    (fun (pos, s, ()) =>
      s.toNat ≤ nSteps.toNat ∧
      pos.toNat ≤ stepWords.toNat ∧
      (RawStepsWalk bs stepOff pos.toNat (nSteps.toNat - s.toNat) stepWords.toNat →
        RawStepsWalk bs stepOff 0 nSteps.toNat stepWords.toNat))
    (fun (_, s, ()) => nSteps.toNat - s.toNat)
    (fun _j0 hJ => ?_) (fun _jL (pos, s, ()) ⟨hs_le, hpos_le, hwalkK⟩ ih => ?_)
  · fsteps_straight
    apply hJ
    change 0 ≤ nSteps.toNat ∧ 0 ≤ stepWords.toNat ∧
      (RawStepsWalk bs stepOff 0 (nSteps.toNat - 0) stepWords.toNat → _)
    rw [Nat.sub_zero]
    exact ⟨Nat.zero_le _, Nat.zero_le _, id⟩
  · fguard_split hs_ltN hs_geN
    · fguard_ok herr0 => hpos4_not
      have hpos4_le : pos.toNat + 4 ≤ stepWords.toNat := bv64_add4_le_sw32 hpos_le hpos4_not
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
        rw [bv64_shl2_of_u32 hpos32, BitVec.add_assoc, BitVec.ofNat_add]
      rw [← hptrSh] at hmSh
      fsteps_straight
      refine wp_load_stepHdr_0 hmSh rfl ?_
      fguard_ok herr0 => hopcNe
      fsteps_straight
      refine wp_load_stepHdr_off 8 hmSh rfl (d_true rfl) (CpcStepHdr.slice_n_prem sh) ?_
      fsteps_straight
      refine wp_load_stepHdr_off 12 hmSh rfl (d_true rfl) (CpcStepHdr.slice_n_arg sh) ?_
      fguard_ok herr0 => hnext_not
      fsteps_straight
      have hs1 : (s + (1 : Val i32)).toNat = s.toNat + 1 :=
        bv32_add1_toNat_of_lt (Nat.lt_of_le_of_lt hs_ltN (Nat.lt_trans hnsMax (d_true rfl)))
      have hpos33 : pos.toNat < 2 ^ 33 := Nat.lt_trans hpos32 (d_true rfl)
      have hnextToNat := bv64_add4_sw32_sw32_toNat (a := sh.n_prem) (b := sh.n_arg) hpos33
      have hnext_le :
          pos.toNat + 4 + sh.toWire.nPrem.toNat + sh.toWire.nArg.toNat ≤ stepWords.toNat := by
        rwa [hnextToNat, bv32_setWidth64_toNat] at hnext_not
      have hopcW : sh.toWire.opc ≠ 0 := u16_opc_ne0_of_and_ffff_ne0 hopcNe
      apply ih
      · dsimp only; rw [hs1]; exact nat_sub_add1_lt hs_ltN
      · change (s + (1 : BitVec 32)).toNat ≤ nSteps.toNat ∧
          (pos + 4#64 + BitVec.setWidth 64 sh.n_prem +
            BitVec.setWidth 64 sh.n_arg).toNat ≤ stepWords.toNat ∧
          (RawStepsWalk bs stepOff (pos + 4#64 + BitVec.setWidth 64 sh.n_prem +
            BitVec.setWidth 64 sh.n_arg).toNat
            (nSteps.toNat - (s + (1 : BitVec 32)).toNat) stepWords.toNat → _)
        rw [hs1, hnextToNat]
        exact ⟨hs_ltN, hnext_le, fun hrem => hwalkK
          (by rw [nat_sub_eq_sub_add1 hs_ltN]; exact ⟨hpos4_le, hopcW, hnext_le, hrem⟩)⟩
    · have hs_eq : s.toNat = nSteps.toNat := Nat.le_antisymm hs_le hs_geN
      refine wp_join_same (ts := [i64])
        (fun (r, ()) =>
          (r = 0#64 ∨ r = 1#64) ∧
          (r = 1#64 → RawStepsWalk bs stepOff 0 nSteps.toNat stepWords.toNat))
        (fun _jr (r, ()) ⟨hr01, hr1⟩ => by fsteps_straight; exact hQ r hr01 hr1)
        (fun _jr hJr => ?_)
      fguard_split hposEq _
      · fsteps_straight; apply hJr
        have hpN : pos.toNat = stepWords.toNat := by
          have h1 := congrArg BitVec.toNat hposEq; rwa [bv32_setWidth64_toNat] at h1
        refine ⟨Or.inr rfl, fun _ => hwalkK ?_⟩
        rw [hs_eq, Nat.sub_self]; exact hpN
      · fsteps_straight; apply hJr
        exact ⟨Or.inl rfl, fun h => absurd h (d_true rfl)⟩

private c0_subexpr_slice! certHdrSlice from cpc_cert_hdr_ok_body at []
  cut [kCertPads at [to_jnz 11, jnzF]]

public theorem cpc_cert_hdr_ok_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hZero : Γ.Has "cpc_check_zero_bytes" cpcCheckZeroBytesSpec)
    (hStepF : Γ.Has "cpc_check_step_framing" cpcCheckStepFramingSpec) :
    ∀ xs m Q X, cpcCertHdrOkSpec xs m Q X → Func.wp Γ cpc_cert_hdr_ok_body xs m Q X := by
  rintro ⟨certPtr, certLen, ⟨⟩⟩ m Q X ⟨cert, R, hlenEq, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (d_true rfl))
  fsplit_wp certHdrSlice_eq
  refine wp_let_tail fun kPads hkPads => ?_
  unfold certHdrSlice
  fguard_ok herr0 => hc1
  fguard_ok herr0 => hc2
  rcases ge64_and_fit_of_hdr_guard hlenEq hc1 hc2 with ⟨hge64N, hfit, hfitLe⟩
  clear hc1 hc2
  have hmHdr := bytes_focus_certHdr hge64N hfitLe hm
  generalize hchEq : certHdrAt cert = ch at hmHdr
  have hhm : CtxBox ((bytes certPtr cert ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → certPtr.toNat + cert.length < 2 ^ 64 ∧ RawCertFramed cert) →
      Q (r, ()) m) := hQ
  clear hm hQ
  refine wp_load_u32_zero hmHdr rfl (ch.toBytes_length.symm ▸ d_true rfl)
    (ch.toBytes_length.symm ▸ d_true rfl) ch.slice_magic ?_; fguard_ok herr0 => hmag
  refine wp_ld_hdr_ne ch.toBytes_length (d_true rfl) hmHdr ch.slice_version herr0 fun hver => ?_
  refine wp_ld_hdr_add ch.toBytes_length (d_true rfl) hmHdr ch.slice_scratch_bytes ?_
  fguard_ok herr0 => hscr
  refine wp_ld_hdr_reserved4 ch.toBytes_length hmHdr ch.slice_reserved0 ch.slice_reserved1
    ch.slice_reserved2 ch.slice_reserved3 herr0 fun hr0 hr1 hr2 hr3 => ?_
  refine wp_ld_hdr_uge ch.toBytes_length (d_true rfl) hmHdr ch.slice_n_steps herr0 fun hns => ?_
  rcases certHdr_layout_steps ch with
    ⟨lay, hlayEq, hsymS, hnodeS, hpoolS, hlitS, hstepS, hauxS, htotS,
     ⟨hsymLt, hnodeLt, hpoolLt, hlitLt, hstepLt, hauxLt, htotLt⟩,
     ⟨hpm8, hsm8, hlitLeAux, hstepBound, hauxBound⟩⟩
  refine wp_ld_hdr_shl4_ofNat ch.toBytes_length (d_true rfl) hmHdr ch.slice_n_sorts_x
    rfl (d_true rfl) hsymS ?_
  refine wp_ld_hdr_shl4_ofNat ch.toBytes_length (d_true rfl) hmHdr ch.slice_n_syms_x
    rfl hsymLt hnodeS ?_
  refine wp_ld_hdr_shl4_ofNat ch.toBytes_length (d_true rfl) hmHdr ch.slice_n_nodes_x
    rfl hnodeLt hpoolS ?_
  refine wp_ld_hdr_align8_shl2_ofNat ch.toBytes_length (d_true rfl) hmHdr ch.slice_n_pool_x
    rfl hpoolLt hlitS ?_
  refine wp_ld_hdr_shl3_ofNat ch.toBytes_length (d_true rfl) hmHdr ch.slice_n_lit_x
    rfl hlitLt hstepS ?_
  refine wp_ld_hdr_align8_shl2_ofNat ch.toBytes_length (d_true rfl) hmHdr ch.slice_step_words
    rfl hstepLt hauxS ?_
  refine wp_ld_hdr_align8_u32_ofNat ch.toBytes_length (d_true rfl) hmHdr ch.slice_aux_bytes
    rfl hauxLt htotS ?_
  fguard_ok herr0 => htotEq
  have htotLen : lay.totalBytes = cert.length := by
    have h2 := congrArg BitVec.toNat htotEq
    rwa [bv64_ofNat_toNat_42 (Nat.lt_trans htotLt (d_true rfl)), hlenEq] at h2
  clear htotEq
  rw [← hkPads]; clear kPads hkPads
  refine wp_odd_pad_check hRd32 ch.toBytes_length (d_true rfl) ch.slice_n_pool_x hpm8 hfit
    (hlitS.symm ▸ Nat.le_trans hlitLeAux (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans hauxBound (Nat.le_of_eq htotLen))))
    hmHdr hhm.elim herr0 fun hpad1 => ?_
  refine wp_odd_pad_check hRd32 ch.toBytes_length (d_true rfl) ch.slice_step_words hsm8 hfit
    (hauxS.symm ▸ Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans hauxBound (Nat.le_of_eq htotLen)))
    hmHdr hhm.elim herr0 fun hpad2 => ?_
  refine wp_ld_hdr_add ch.toBytes_length (d_true rfl) hmHdr ch.slice_aux_bytes ?_
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hZero
  have hloEq :
      (BitVec.ofNat 64 lay.auxOff + BitVec.setWidth 64 ch.aux_bytes).toNat =
        lay.auxOff + ch.aux_bytes.toNat :=
    bv64_ofNat_add_sw32_toNat ch.aux_bytes hauxLt
  have hhiEq : (BitVec.ofNat 64 lay.totalBytes).toNat = lay.totalBytes :=
    bv64_ofNat_toNat_42 (Nat.lt_trans htotLt (d_true rfl))
  refine ⟨cert, R, hfit, by rw [hloEq, hhiEq]; exact hauxBound,
    by rw [hhiEq]; exact Nat.le_of_eq htotLen, hhm.elim, fun rz hrz01 hrz1 => ?_⟩
  fguard_ok herr0 => hrzNe
  refine wp_ld_hdr_add ch.toBytes_length (d_true rfl) hmHdr ch.slice_n_steps ?_
  fsteps_straight
  refine wp_ld_hdr_add ch.toBytes_length (d_true rfl) hmHdr ch.slice_step_words ?_
  fsteps_straight
  have hauxZeros : ∀ k,
      lay.auxOff + ch.aux_bytes.toNat ≤ k → k < lay.totalBytes → cert.getD k 0 = 0 := by
    have hz := hrz1 (hrz01.resolve_left hrzNe); rwa [hloEq, hhiEq] at hz
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hStepF
  have hswBound : lay.stepOff + 4 * ch.step_words.toNat ≤ cert.length :=
    Nat.le_trans hstepBound (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans hauxBound (Nat.le_of_eq htotLen)))
  refine ⟨certPtr, cert, lay.stepOff, R,
    rfl, hfit, hns, hswBound, hhm.elim, fun rs hrs01 hrs1 => ?_⟩
  fsteps_straight
  exact hhQ.elim rs hrs01 fun h1 =>
    ⟨hfit, rawCertFramed_of_hdr hchEq hlayEq hge64N hmag hver hr0 hr1 hr2 hr3 hscr hns htotLen
      hpad1 hpad2 hauxZeros (hrs1 h1)⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
