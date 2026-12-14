/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Arisca.Spec.Parse
public import LeanQbe.T.Examples.Arisca.Spec.Header
public import LeanQbe.T.Examples.Arisca.Src.Parse
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.BvBits
/-! # WP Soundness Proof for `ar_parse_art_header_and_tables` -/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true
namespace LeanQbe.T.Examples.Arisca.Proofs.Parse
open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Src.Parse
/-! ## 1. `O(1)` `ArCtx` Byte Steppers, Polymorphic `sep` Lemmas & Pure Arithmetic -/
private theorem wp_slice_k {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {α : Type} {f : α → Expr Val Cont rs} {e : Expr Val Cont rs} {k0 : α}
    (heq : e = f k0) (h : ∀ k : α, k = k0 → wp Γ Q X (f k) m) : wp Γ Q X e m :=
  FC.Ext.wp_congr_expr heq (h k0 rfl)
private theorem wp_ar_ld64 {rs : List Ty} {Γ : LeanQbe.T.Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {cx : BitVec 64} {r : ArCtx} {R : Mem 64 → Prop} {a : Arg Val i64} {v : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} (off : Nat) (hm : (bytes cx r.toBytes ⋆ R) m)
    (hslice : (r.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (ha : a.val = cx + BitVec.ofNat 64 off) (hk : wp Γ Q X (k v) m)
    (hb : off + 8 ≤ 776 := by decide) : wp Γ Q X (.load i64 a k) m := by
  have hm1 := hm; have hlen : off + 8 ≤ r.toBytes.length := r.toBytes_length ▸ hb
  have hfit : r.toBytes.length ≤ 2 ^ 64 := r.toBytes_length ▸ by decide
  rw [FC.bytes_slice cx r.toBytes off 8 hlen hfit, hslice, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X i64 a k m v ?_ hk
  rw [ha]; exact FC.C0Stepper.loadVal_toBytes_bv_of_sep hm1 (by decide)
private theorem wp_ar_ld32 {rs : List Ty} {Γ : LeanQbe.T.Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {cx : BitVec 64} {r : ArCtx} {R : Mem 64 → Prop} {a : Arg Val i64} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs} (off : Nat) (hm : (bytes cx r.toBytes ⋆ R) m)
    (hslice : (r.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (ha : a.val = cx + BitVec.ofNat 64 off) (hk : wp Γ Q X (k v) m)
    (hb : off + 4 ≤ 776 := by decide) : wp Γ Q X (.load i32 a k) m := by
  have hm1 := hm; have hlen : off + 4 ≤ r.toBytes.length := r.toBytes_length ▸ hb
  have hfit : r.toBytes.length ≤ 2 ^ 64 := r.toBytes_length ▸ by decide
  rw [FC.bytes_slice cx r.toBytes off 4 hlen hfit, hslice, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]; exact FC.C0Stepper.loadVal_toBytes_bv_of_sep hm1 (by decide)
private theorem wp_ar_st64 {rs : List Ty} {Γ : LeanQbe.T.Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {cx : BitVec 64} {r r' : ArCtx} {R : Mem 64 → Prop} {v a : Arg Val i64}
    {cont : Expr Val Cont rs} (off : Nat) (hm : (bytes cx r.toBytes ⋆ R) m)
    (hset : r.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++
      r.toBytes.drop (off + 8) = r'.toBytes)
    (ha : a.val = cx + BitVec.ofNat 64 off)
    (hcont : ∀ m', (bytes cx r'.toBytes ⋆ R) m' → wp Γ Q X cont m')
    (hb : off + 8 ≤ 776 := by decide) : wp Γ Q X (.store v a cont) m := by
  have hm1 := hm; have hlen : off + 8 ≤ r.toBytes.length := r.toBytes_length ▸ hb
  have hfit : r.toBytes.length ≤ 2 ^ 64 := r.toBytes_length ▸ by decide
  rw [FC.bytes_slice cx r.toBytes off 8 hlen hfit, sep_assoc] at hm1
  have hsliceLen : ((r.toBytes.drop off).take 8).length = 8 := List.length_take_of_le
    (by rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hlen))
  have hok : storeOk m i64 a.val := by
    rw [ha]; exact FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 64 8 v a cont m rfl hok ?_
  apply hcont
  rw [ha, ← hset, FC.bytes_slice_replace cx r.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]
  exact Mem.storeInt_sep (cx + BitVec.ofNat 64 off) 8 ((r.toBytes.drop off).take 8) _ m
    ⟨hm1, hsliceLen⟩ v.val.toInt
private theorem wp_ar_st32 {rs : List Ty} {Γ : LeanQbe.T.Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {cx : BitVec 64} {r r' : ArCtx} {R : Mem 64 → Prop} {v : Arg Val i32}
    {a : Arg Val i64} {cont : Expr Val Cont rs} (off : Nat) (hm : (bytes cx r.toBytes ⋆ R) m)
    (hset : r.toBytes.take off ++ Int.toBytes 4 v.val.toInt ++
      r.toBytes.drop (off + 4) = r'.toBytes)
    (ha : a.val = cx + BitVec.ofNat 64 off)
    (hcont : ∀ m', (bytes cx r'.toBytes ⋆ R) m' → wp Γ Q X cont m')
    (hb : off + 4 ≤ 776 := by decide) : wp Γ Q X (.store v a cont) m := by
  have hm1 := hm; have hlen : off + 4 ≤ r.toBytes.length := r.toBytes_length ▸ hb
  have hfit : r.toBytes.length ≤ 2 ^ 64 := r.toBytes_length ▸ by decide
  rw [FC.bytes_slice cx r.toBytes off 4 hlen hfit, sep_assoc] at hm1
  have hsliceLen : ((r.toBytes.drop off).take 4).length = 4 := List.length_take_of_le
    (by rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hlen))
  have hok : storeOk m i32 a.val := by
    rw [ha]; exact FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 32 4 v a cont m rfl hok ?_
  apply hcont
  rw [ha, ← hset, FC.bytes_slice_replace cx r.toBytes (Int.toBytes 4 v.val.toInt) off 4 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]
  exact Mem.storeInt_sep (cx + BitVec.ofNat 64 off) 4 ((r.toBytes.drop off).take 4) _ m
    ⟨hm1, hsliceLen⟩ v.val.toInt
private theorem wp_ar_null_chk {Γ : LeanQbe.T.Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {cx : BitVec 64} {r : ArCtx} {R : Mem 64 → Prop} {v : BitVec 64} {k : Expr Val Cont [.bool]}
    (off : Nat) (hm : (bytes cx r.toBytes ⋆ R) m)
    (hslice : (r.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hfail : Q (false, ()) m) (hk : v ≠ 0#64 → wp Γ Q X k m)
    (hb : off + 8 ≤ 776 := by decide) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var cx, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) fun ld =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld, .imm 0, ())) fun c =>
      .jnz (.var c.1) (.ret (.imm false, ())) k) m := by
  c0_hfast_nogrp; refine wp_ar_ld64 off hm hslice rfl ?_ hb; c0_hfast_nogrp
  · exact hfail
  · exact hk ‹_›
private theorem ar_addr_u32_4 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, FC.Ext.bv64_setWidth32_toNat, show (4 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm]
private theorem ar_addr_u32_1 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (1 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [FC.Ext.bv64_setWidth32_toNat, Nat.one_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
private theorem ar_addr_u32_shr1_4 (base : BitVec 64) (r : BitVec 32) :
    base + (r >>> (1 : BitVec 32).toNat).setWidth 64 * 4 =
      base + BitVec.ofNat 64 (4 * (r >>> 1#32).toNat) := ar_addr_u32_4 base (r >>> 1#32)

private theorem sep_b3_pull {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := by fperm h
private theorem sep_b4_pull {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m := by fperm h
private theorem sep_b4_back {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m := by fperm h
private theorem sep_b5_pull {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F))))) m := by fperm h
private theorem sep_b5_back {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F))))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m := by fperm h
private theorem sep_a5_pull {A B C1 C2 C3 C4 C5 F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ F))))))) m) :
    (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (A ⋆ (B ⋆ F))))))) m := by fperm h
private theorem sep_a5_back {A B C1 C2 C3 C4 C5 F : Mem 64 → Prop} {m : Mem 64}
    (h : (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (A ⋆ (B ⋆ F))))))) m) :
    (A ⋆ (B ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ F))))))) m := by fperm h
private theorem sep_a5_rot {C1 C2 C3 C4 C5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ R))))) m) :
    (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (C1 ⋆ R))))) m := by fperm h
private theorem sep7_r {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) m := by fperm h
private theorem sep_pop_in {B1 R1 R2 B2 A1 A2 R3 : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ (R1 ⋆ (R2 ⋆ (B2 ⋆ (A1 ⋆ (A2 ⋆ R3)))))) m) :
    (A1 ⋆ (A2 ⋆ (R1 ⋆ (B1 ⋆ R2 ⋆ B2 ⋆ R3)))) m := by fperm h
private theorem sep_pop_out {A1 A2 A3 B1 R1 B2 R2 : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ (B1 ⋆ R1 ⋆ B2 ⋆ R2)) m) :
    (B1 ⋆ (B2 ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ R1 ⋆ R2))) m := by fperm h
private theorem sep_unp_a {B1 B2 X1 X2 X3 X4 X5 X6 X7 X8 T : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ (B2 ⋆ (X1 ⋆ (X2 ⋆ X3 ⋆ X4 ⋆ X5) ⋆ X6 ⋆ X7 ⋆ X8 ⋆ T))) m) :
    (B1 ⋆ (B2 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ X7 ⋆ X8 ⋆ T)))))))) m := by fperm h
private theorem sep_pack_a {B1 B2 X1 X2 X3 X4 X5 X6 X7 X8 T : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ (B2 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ X7 ⋆ X8 ⋆ T)))))))) m) :
    (B1 ⋆ (B2 ⋆ (X1 ⋆ (X2 ⋆ X3 ⋆ X4 ⋆ X5) ⋆ X6 ⋆ X7 ⋆ X8 ⋆ T))) m := by fperm h
private theorem sep_a_to_b {B1 B2 X1 X2 X3 X4 X5 X6 X7 X8 T : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ (B2 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ X7 ⋆ X8 ⋆ T)))))))) m) :
    (B1 ⋆ (B2 ⋆ (X1 ⋆ (X6 ⋆ ((X2 ⋆ X3 ⋆ X4 ⋆ X5) ⋆ X7 ⋆ X8 ⋆ T))))) m := by fperm h
private theorem sep_b_fail {B1 B2 X1 X6 RG X7 X8 T : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ (B2 ⋆ (X1 ⋆ (X6 ⋆ (RG ⋆ X7 ⋆ X8 ⋆ T))))) m) :
    (B1 ⋆ (B2 ⋆ (X1 ⋆ RG ⋆ X6 ⋆ X7 ⋆ X8 ⋆ T))) m := by fperm h
private theorem sep_b_to_c {B1 B2 X1 X6 RG X7 X8 T : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ (B2 ⋆ (X1 ⋆ (X6 ⋆ (RG ⋆ X7 ⋆ X8 ⋆ T))))) m) :
    (B1 ⋆ (B2 ⋆ (X1 ⋆ (X8 ⋆ (X7 ⋆ (RG ⋆ X6 ⋆ T)))))) m := by fperm h
private theorem sep_c_fail {B1 B2 X1 X8 X7 RG X6 T : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ (B2 ⋆ (X1 ⋆ (X8 ⋆ (X7 ⋆ (RG ⋆ X6 ⋆ T)))))) m) :
    (B1 ⋆ (B2 ⋆ (X1 ⋆ RG ⋆ X6 ⋆ X7 ⋆ X8 ⋆ T))) m := by fperm h
private theorem sep_c_post {B1 B2 A1 A2 A3 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ (B2 ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ R1 ⋆ R2))) m) :
    (B1 ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ R1 ⋆ B2 ⋆ R2)) m := by fperm h
private theorem sep_fail_in {B1 B2 A1 A2 A3 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ (B2 ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ R1 ⋆ R2))) m) :
    (B1 ⋆ (B2 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ R1 ⋆ R2)) m := by fperm h
private theorem sep_pre_mid {B1 B2 A1 A2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ (B2 ⋆ (A1 ⋆ (A2 ⋆ (R1 ⋆ R2))))) m) :
    (B1 ⋆ (R1 ⋆ (B2 ⋆ (A1 ⋆ (A2 ⋆ R2))))) m := by fperm h

private theorem u64_and3_shr2 {x : BitVec 64} (h : (x &&& 3#64) = 0#64) :
    4 * (x >>> 2).toNat = x.toNat := by
  have hm := BvBits.bv_mask_low_bits_toNat x (k := 2) (by decide)
  rw [show BitVec.ofNat 64 (2 ^ 2 - 1) = 3#64 from rfl, h,
    show (0#64 : BitVec 64).toNat = 0 from rfl] at hm
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hd := Nat.div_add_mod x.toNat 4; rw [hm.symm, Nat.add_zero] at hd; exact hd
private theorem u32_and1_even {x : BitVec 32} (h : (x &&& 1#32) = 0#32) : x.toNat % 2 = 0 := by
  have hm := BvBits.bv_mask_low_bits_toNat x (k := 1) (by decide)
  rw [show BitVec.ofNat 32 (2 ^ 1 - 1) = 1#32 from rfl, h] at hm; exact hm.symm
private theorem bv64_mul4_setWidth32 (x : BitVec 32) :
    ((4 : BitVec 64) * x.setWidth 64).toNat = 4 * x.toNat := by
  have h1 := FC.Ext.bv64_setWidth32_toNat x
  have hlt : 4 * x.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) (by decide)
  rw [BitVec.toNat_mul, h1, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt]
private theorem u32_shr1_le128 {x : BitVec 32}
    (h : ¬ (128 : BitVec 32) < x >>> (1 : BitVec 32).toNat) : x.toNat / 2 ≤ 128 := by
  rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  exact Nat.le_of_not_lt h
private theorem art_pos_sum_le {nw : BitVec 64} {nNets nIn nOut : BitVec 32}
    (hnw10 : 10 ≤ nw.toNat) (hn : nNets.toNat ≤ 0x3FFFFFFF) (hi : nIn.toNat ≤ 0x3FFFFFFF)
    (ho : nOut.toNat ≤ 256) (hc : ¬ (2 ^ 64 - 10 + nw.toNat) % 2 ^ 64 <
      (nNets.toNat + nIn.toNat + nOut.toNat) % 2 ^ 64) :
    10 + nNets.toNat + nIn.toNat + nOut.toNat ≤ nw.toNat := by
  have hsub : 2 ^ 64 - 10 + nw.toNat = 2 ^ 64 + (nw.toNat - 10) := by
    conv => lhs; rw [← Nat.add_sub_of_le hnw10]
    rw [← Nat.add_assoc, Nat.sub_add_cancel (by decide : 10 ≤ 2 ^ 64)]
  have hlt1 : nw.toNat - 10 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) nw.isLt
  have hlt2 : nNets.toNat + nIn.toNat + nOut.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add hn hi) ho) (by decide)
  rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hc
  have hle' := Nat.add_le_add_left (Nat.le_of_not_lt hc) 10
  rw [Nat.add_sub_of_le hnw10, ← Nat.add_assoc, ← Nat.add_assoc] at hle'; exact hle'
private theorem bv64_shl_setWidth_lt64 {x : BitVec 32} (hx : x.toNat < 64) :
    ((1 : BitVec 64) <<< ((x.setWidth 64).toNat % 64)) = 1#64 <<< x.setWidth 64 := by
  have h2 := FC.Ext.bv64_setWidth32_toNat x
  rw [h2, Nat.mod_eq_of_lt hx]; exact congrArg (1#64 <<< ·) h2.symm
private theorem bv64_shl_sub64_lt128 {x : BitVec 32} (h1 : 64 ≤ x.toNat) (h2 : x.toNat ≤ 128)
    (hne : x ≠ 128#32) : ((1 : BitVec 64) <<< (((x - (64 : BitVec 32)).setWidth 64).toNat % 64)) =
      1#64 <<< (x - 64#32).setWidth 64 := by
  have hxlt : x.toNat < 128 := Nat.lt_of_le_of_ne h2 (fun h => hne (BitVec.eq_of_toNat_eq h))
  have hsub : (x - 64#32).toNat = x.toNat - 64 := by
    have hle : (64#32 : BitVec 32) ≤ x :=
      BitVec.le_def.mpr (show (64#32 : BitVec 32).toNat ≤ _ from h1)
    rw [BitVec.toNat_sub_of_le hle]; rfl
  have hs : ((x - 64#32).setWidth 64).toNat = x.toNat - 64 := by
    rw [FC.Ext.bv64_setWidth32_toNat, hsub]
  have hlt : x.toNat - 64 < 64 := Nat.sub_lt_left_of_lt_add h1 hxlt
  rw [show (64 : BitVec 32) = 64#32 from rfl, hs, Nat.mod_eq_of_lt hlt]
  exact congrArg (1#64 <<< ·) hs.symm
private theorem add_mod8_zero {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) : (a + b) % 8 = 0 := by
  rw [Nat.add_mod, ha, hb]
private abbrev align8_add_right := @align8_add_of_mod8
private abbrev bv32_add1_toNat := @bv32_add1_lt_toNat
private theorem bv32_spec_cases {h2 : BitVec 32} (h : ¬ (2 : BitVec 32).toNat < h2.toNat) :
    h2 = 0#32 ∨ h2 = 1#32 ∨ h2 = 2#32 := by
  have hle : h2.toNat ≤ 2 := Nat.le_of_not_lt h
  match hn : h2.toNat with
  | 0 => exact Or.inl (BitVec.eq_of_toNat_eq hn)
  | 1 => exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq hn))
  | 2 => exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq hn))
  | n + 3 =>
    rw [hn] at hle; exact absurd hle (Nat.not_le.mpr (Nat.lt_add_left n (by decide : 2 < 3)))
private theorem bv32_le_2M1 {b M : BitVec 32} (hM : M.toNat ≤ 0x3FFFFFF0)
    (h : ¬ ((2 : BitVec 32).toNat * M.toNat + (1 : BitVec 32).toNat) % 2 ^ 32 < b.toNat) :
    b.toNat ≤ 2 * M.toNat + 1 := by
  have hlt : 2 * M.toNat + 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hM) 1) (by decide)
  rw [show (2 : BitVec 32).toNat = 2 from rfl, show (1 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt hlt] at h
  exact Nat.le_of_not_lt h
private theorem bv32_mul2_add1_toNat {i lim : BitVec 32}
    (hi : i.toNat < lim.toNat) (hlim : lim.toNat ≤ 0x3FFFFFFF) :
    (2 * (i + 1) : BitVec 32).toNat = 2 * (i.toNat + 1) := by
  have hle : i.toNat + 1 ≤ 0x3FFFFFFF := Nat.le_trans hi hlim
  have h1 : i.toNat + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt hle (by decide)
  have h2 : 2 * (i.toNat + 1) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) (by decide)
  rw [BitVec.toNat_mul, BitVec.toNat_add, show (2 : BitVec 32).toNat = 2 from rfl,
    show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
private theorem kpos_add1_lt64 {k : Nat} {nw : BitVec 64} (hk : k < nw.toNat) : k + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt hk nw.isLt
private theorem loop_inv_step {P : Nat → Prop} {n : Nat}
    (hprev : ∀ k < n, P k) (hcur : P n) : ∀ k < n + 1, P k := fun k hk =>
  (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hprev k) (fun h => h ▸ hcur)
private theorem getD_set_self {α : Type} (d : α) (xs : List α) {i : Nat} (v : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  rw [getD_set_nat d xs i v hi]; exact ite_eq_left rfl
private theorem getD_set_other {α : Type} (d : α) (xs : List α) {i k : Nat} (v : α)
    (hi : i < xs.length) (hlt : k < i) : (xs.set i v).getD k d = xs.getD k d := by
  rw [getD_set_nat d xs i v hi]; exact ite_eq_right (Nat.ne_of_lt hlt)
private theorem getD_eq_getElem {α : Type} (d : α) (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
private theorem arCtx_set_pos_set_pos (r : ArCtx) (p1 p2 : BitVec 64) :
    (r.set_pos p1).set_pos p2 = r.set_pos p2 := by cases r; rfl
private theorem arCtx_set_pos_eq_self {r : ArCtx} {p : BitVec 64} (h : r.pos = p) :
    r.set_pos p = r := by cases r; dsimp only at h; subst h; rfl
private abbrev bytes_to_arCtxMem_frame := @bytes_to_arCtxMem_of_eq
private theorem bytes_to_arCtxMem_toState {cx : BitVec 64} {r : ArCtx}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bytes cx r.toBytes ⋆ R) m) :
    (arCtxMem cx (toArCtxState r) ⋆ R) m :=
  bytes_to_arCtxMem_frame hm (toArCtx_toArCtxState r).symm (arCtxLengthsOk_toArCtxState r)
private theorem arCtxMem_to_bytes_step {cx : BitVec 64} {s : ArCtxState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (arCtxMem cx s ⋆ R) m) : (bytes cx s.toArCtx.toBytes ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hd, hu, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hd, hu, (arCtxMem_to_bytes_rule cx s m1 h1).2, h2⟩
private noncomputable def arSetPos (s : ArCtxState) (p : BitVec 64) : ArCtxState :=
  { s with pos := p }
private theorem arCtxLengthsOk_arSetPos {s : ArCtxState} {p : BitVec 64}
    (h : ArCtxLengthsOk s) : ArCtxLengthsOk (arSetPos s p) := by
  dsimp only [arSetPos]; simpa only [arCtxLengthsOk_iff] using h
private noncomputable def arSetTop (s : ArCtxState) (t : BitVec 64) : ArCtxState :=
  { s with top := t }
/-- Direct `bytes cx r.toBytes` step for `ar_next_word` without dependent tuple matchers. -/
private theorem wp_ar_next_word_bytes {Γ : LeanQbe.T.Env}
    (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cx : BitVec 64} {r : ArCtx} {k : Nat} {artBytes : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]} {X : XPost}
    (hk_lt : k + 1 < 2 ^ 64) (hr_pos : r.pos = BitVec.ofNat 64 k)
    (hart : r.art.toNat + artBytes.length < 2 ^ 64) (hnw : 4 * r.nw.toNat ≤ artBytes.length)
    (hm : (bytes cx r.toBytes ⋆ (bytes r.art artBytes ⋆ R)) m)
    (hQ : ∀ (ok : Bool) (v : BitVec 32) (m' : Mem 64),
      (ok = true → k < r.nw.toNat ∧ v = BitVec.ofNat 32 (wordAt artBytes k) ∧
        (bytes cx (r.set_pos (BitVec.ofNat 64 (k + 1))).toBytes ⋆
          (bytes r.art artBytes ⋆ R)) m') →
      (ok = false → ¬ k < r.nw.toNat ∧
        (bytes cx r.toBytes ⋆ (bytes r.art artBytes ⋆ R)) m') →
      Q (ok, v, ⟨⟩) m') :
    Γ "ar_next_word" [i64] [.bool, i32] (cx, ⟨⟩) m Q X := by
  let s := toArCtxState r
  have hpos_nat : s.pos.toNat = k := by
    change r.pos.toNat = k
    rw [hr_pos, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hk_lt)]
  have hm_s : (arCtxMem cx s ⋆ bytes s.art artBytes ⋆ R) m :=
    (congrFun (sep_assoc _ _ _) m).mpr (bytes_to_arCtxMem_toState hm)
  refine hNW (cx, ⟨⟩) m Q X ⟨s, artBytes, R, hart, hnw, hm_s, fun ok v s' m' hif hm' => ?_⟩
  refine hQ ok v m' (fun hok => ?_) (fun hok => ?_)
  · by_cases hlt : s.pos.toNat < s.nw.toNat
    · rw [ite_eq_left hlt] at hif; rcases hif with ⟨_, hv, rfl⟩
      have hpos1 : s.pos + 1 = BitVec.ofNat 64 (k + 1) := BitVec.eq_of_toNat_eq (by
        change (r.pos + 1).toNat = _
        rw [hr_pos, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hk_lt), BitVec.toNat_ofNat])
      have hm_b : (bytes cx (arSetPos s (s.pos + 1)).toArCtx.toBytes ⋆
          (bytes r.art artBytes ⋆ R)) m' :=
        arCtxMem_to_bytes_step ((congrFun (sep_assoc _ _ _) m').mp hm')
      have hs1_to : (arSetPos s (s.pos + 1)).toArCtx = r.set_pos (BitVec.ofNat 64 (k + 1)) := by
        change ({ s with pos := s.pos + 1 }).toArCtx = _
        rw [← toArCtx_set_pos, hpos1, toArCtx_toArCtxState]
      rw [hs1_to] at hm_b; exact ⟨hpos_nat ▸ hlt, hpos_nat ▸ hv, hm_b⟩
    · rw [ite_eq_right hlt] at hif; exact absurd hok (by rw [hif.1]; decide)
  · by_cases hlt : s.pos.toNat < s.nw.toNat
    · rw [ite_eq_left hlt] at hif; exact absurd hok (by rw [hif.1]; decide)
    · rw [ite_eq_right hlt] at hif; rcases hif with ⟨_, _, rfl⟩
      have hm_b : (bytes cx s.toArCtx.toBytes ⋆ (bytes r.art artBytes ⋆ R)) m' :=
        arCtxMem_to_bytes_step ((congrFun (sep_assoc _ _ _) m').mp hm')
      rw [toArCtx_toArCtxState] at hm_b; exact ⟨hpos_nat ▸ hlt, hm_b⟩
private theorem wp_ar_next_word_known_bytes {Γ : LeanQbe.T.Env}
    (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cx art : BitVec 64} {rBase : ArCtx} {k : Nat} {artBytes : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]} {X : XPost}
    (hk_lt : k + 1 < 2 ^ 64) (hr_art : rBase.art = art)
    (hart : art.toNat + artBytes.length < 2 ^ 64) (hnw : 4 * rBase.nw.toNat ≤ artBytes.length)
    (hk : k < rBase.nw.toNat)
    (hm : (bytes cx (rBase.set_pos (BitVec.ofNat 64 k)).toBytes ⋆ (bytes art artBytes ⋆ R)) m)
    (hQ : ∀ (v : BitVec 32) (m' : Mem 64), v = BitVec.ofNat 32 (wordAt artBytes k) →
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (k + 1))).toBytes ⋆
        (bytes art artBytes ⋆ R)) m' → Q (true, v, ⟨⟩) m') :
    Γ "ar_next_word" [i64] [.bool, i32] (cx, ⟨⟩) m Q X := by
  have hm' : (bytes cx (rBase.set_pos (BitVec.ofNat 64 k)).toBytes ⋆
      (bytes (rBase.set_pos (BitVec.ofNat 64 k)).art artBytes ⋆ R)) m := by
    change (bytes cx _ ⋆ (bytes rBase.art _ ⋆ R)) m; rwa [hr_art]
  refine wp_ar_next_word_bytes (r := rBase.set_pos (BitVec.ofNat 64 k)) hNW hk_lt rfl
    (by change rBase.art.toNat + _ < _; rwa [hr_art]) hnw hm' fun ok v m' ht hf => ?_
  cases ok
  · exact absurd hk (hf rfl).1
  · obtain ⟨_, hv, hm1⟩ := ht rfl; rw [arCtx_set_pos_set_pos] at hm1
    change (bytes cx _ ⋆ (bytes rBase.art _ ⋆ R)) m' at hm1; rw [hr_art] at hm1
    exact hQ v m' hv hm1
private abbrev AllocStep (w prevTop pX nextTop : BitVec 64) (sz : Nat) : Prop :=
  (pX = 0#64 ∧ nextTop = prevTop) ∨
    (pX ≠ 0#64 ∧ pX = w + BitVec.ofNat 64 (align8 prevTop.toNat) ∧
      nextTop.toNat = align8 prevTop.toNat + sz)
private theorem allocStep_ok {w prevTop pX nextTop : BitVec 64} {sz : Nat}
    (h : AllocStep w prevTop pX nextTop sz) (hne : pX ≠ 0#64) :
    pX = w + BitVec.ofNat 64 (align8 prevTop.toNat) ∧
      nextTop.toNat = align8 prevTop.toNat + sz := by
  rcases h with ⟨rfl, _⟩ | ⟨_, hp, ht⟩; · exact absurd rfl hne
  · exact ⟨hp, ht⟩
private theorem ar_aalloc_bytes_step (Γ : LeanQbe.T.Env)
    (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    {cx nbytes w wlen top : BitVec 64} {r : ArCtx} {baseTop : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrw : r.w = w) (hrwl : r.wlen = wlen) (hrt : r.top = top)
    (hwpos : 0 < w.toNat) (hfit : w.toNat + wlen.toNat < 2 ^ 64)
    (hbase : baseTop ≤ top.toNat) (htop : top.toNat ≤ wlen.toNat)
    (hm : (bytes cx r.toBytes ⋆ (region (w + BitVec.ofNat 64 baseTop) (top.toNat - baseTop) ⋆
      (region (w + top) (wlen.toNat - top.toNat) ⋆ R))) m)
    (hk : ∀ (ret newTop : BitVec 64) (m' : Mem 64),
      baseTop ≤ newTop.toNat → newTop.toNat ≤ wlen.toNat →
      AllocStep w top ret newTop nbytes.toNat →
      (bytes cx (r.set_top newTop).toBytes ⋆
        (region (w + BitVec.ofNat 64 baseTop) (newTop.toNat - baseTop) ⋆
         (region (w + newTop) (wlen.toNat - newTop.toNat) ⋆ R))) m' →
      Q (ret, ⟨⟩) m') :
    Γ "ar_aalloc" [i64, i64] [i64] (cx, nbytes, ⟨⟩) m Q X := by
  let s := toArCtxState r; have hsw : s.w = w := hrw; have hswl : s.wlen = wlen := hrwl
  have hst : s.top = top := hrt
  have hm_s : (arCtxMem cx s ⋆ (region (s.w + BitVec.ofNat 64 baseTop) (s.top.toNat - baseTop) ⋆
      (region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R))) m := by
    rw [hsw, hswl, hst]; exact bytes_to_arCtxMem_toState hm
  refine ar_aalloc_seq_step Γ hAlloc (s := s) (baseTop := baseTop) (R := R)
    (hsw.symm ▸ hwpos) (hsw.symm ▸ hswl.symm ▸ hfit) (hst.symm ▸ hbase)
    (hst.symm ▸ hswl.symm ▸ htop) hm_s ?_
  intro ret newTop m' hb ht hstep hm'
  have hm_b0 : (bytes cx (arSetTop s newTop).toArCtx.toBytes ⋆
      (region (s.w + BitVec.ofNat 64 baseTop) (newTop.toNat - baseTop) ⋆
        (region (s.w + newTop) (s.wlen.toNat - newTop.toNat) ⋆ R))) m' :=
    arCtxMem_to_bytes_step hm'
  have hs1_to : (arSetTop s newTop).toArCtx = r.set_top newTop := by
    change ({ s with top := newTop }).toArCtx = _; rw [← toArCtx_set_top, toArCtx_toArCtxState]
  rw [hs1_to, hsw, hswl] at hm_b0
  exact hk ret newTop m' hb (hswl ▸ ht) (hsw ▸ hst ▸ hstep) hm_b0
private theorem wp_ar_aalloc_st (Γ : LeanQbe.T.Env) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    {cx w wlen top : BitVec 64} {baseTop off : Nat} {sz : Arg Val i64} {r : ArCtx}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m : Mem 64} {k : Expr Val Cont [.bool]}
    (hrw : r.w = w) (hrwl : r.wlen = wlen) (hrt : r.top = top)
    (hwpos : 0 < w.toNat) (hfit : w.toNat + wlen.toNat < 2 ^ 64)
    (hb : baseTop ≤ top.toNat) (ht : top.toNat ≤ wlen.toNat)
    (hm : (bytes cx r.toBytes ⋆ (region (w + BitVec.ofNat 64 baseTop) (top.toNat - baseTop) ⋆
      (region (w + top) (wlen.toNat - top.toNat) ⋆ R))) m)
    (setFld : ArCtx → BitVec 64 → ArCtx)
    (hset : ∀ (r0 : ArCtx) (v : BitVec 64),
      r0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ r0.toBytes.drop (off + 8) =
        (setFld r0 v).toBytes)
    (hk : ∀ (pX topX : BitVec 64) (m' : Mem 64),
      baseTop ≤ topX.toNat → topX.toNat ≤ wlen.toNat →
      AllocStep w top pX topX sz.val.toNat →
      (bytes cx (setFld (r.set_top topX) pX).toBytes ⋆
        (region (w + BitVec.ofNat 64 baseTop) (topX.toNat - baseTop) ⋆
         (region (w + topX) (wlen.toNat - topX.toNat) ⋆ R))) m' →
      wp Γ Q X k m') (hoff : off + 8 ≤ 776 := by decide) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "ar_aalloc" (.var cx, sz, ()) fun res =>
      .let_ (Op.mk (.add i64) (.var cx, .imm (BitVec.ofNat 64 off), ())) fun a =>
      .store (.var res.1) (.var a.1) k) m := by
  refine wp_call_of_spec _ _ (ar_aalloc_bytes_step Γ hAlloc hrw hrwl hrt hwpos hfit hb ht hm ?_)
  intro pX topX mTmp hb' ht' hstep hmTmp; c0_hfast_nogrp
  exact wp_ar_st64 off hmTmp (hset (r.set_top topX) pX) rfl
    (fun m' hm' => hk pX topX m' hb' ht' hstep hm') hoff
private theorem art_pre_collapse {cx art w top aigPtr olitPtr : BitVec 64}
    {s' : ArCtxState} {aig : List (BitVec 64)} {olit : List (BitVec 32)} {artBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hfit : w.toNat + wlen < 2 ^ 64)
    (htop : top.toNat = 776 + 8 * aig.length + 4 * olit.length)
    (hle : top.toNat ≤ wlen) (haig : aigPtr = w + 776#64)
    (hol : olitPtr = w + BitVec.ofNat 64 (776 + 8 * aig.length))
    (hm : (arCtxMem cx s' ⋆ (bytes art artBytes ⋆ (array64 aigPtr aig ⋆
      (array (t := i32) olitPtr olit ⋆ (region (w + top) (wlen - top.toNat) ⋆ R))))) m) :
    (arCtxMem cx s' ⋆ region (w + 776#64) (wlen - 776) ⋆ bytes art artBytes ⋆ R) m := by
  have hc := aigArraysPre_collapse hfit htop hle haig hol
    (m := m) (R := arCtxMem cx s' ⋆ bytes art artBytes ⋆ R) (by fperm hm)
  fperm hc
private theorem art_mid_collapse {cx art w top0 top' aigPtr olitPtr : BitVec 64}
    {s' : ArCtxState} {aig : List (BitVec 64)} {olit : List (BitVec 32)} {artBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hfit : w.toNat + wlen < 2 ^ 64)
    (htop : top0.toNat = 776 + 8 * aig.length + 4 * olit.length)
    (hbt : top0.toNat ≤ top'.toNat) (hle : top'.toNat ≤ wlen) (haig : aigPtr = w + 776#64)
    (hol : olitPtr = w + BitVec.ofNat 64 (776 + 8 * aig.length))
    (hm : (arCtxMem cx s' ⋆ (region (w + BitVec.ofNat 64 top0.toNat) (top'.toNat - top0.toNat) ⋆
      (region (w + top') (wlen - top'.toNat) ⋆ (bytes art artBytes ⋆ (array64 aigPtr aig ⋆
       (array (t := i32) olitPtr olit ⋆ R)))))) m) :
    (arCtxMem cx s' ⋆ region (w + 776#64) (wlen - 776) ⋆ bytes art artBytes ⋆ R) m := by
  have hmerg : (region (w + BitVec.ofNat 64 top0.toNat) (top'.toNat - top0.toNat) ⋆
      region (w + top') (wlen - top'.toNat)) = region (w + top0) (wlen - top0.toNat) := by
    rw [← addr_add_toNat w top', region_merge_offset w hbt hle hfit, addr_add_toNat]
  have hm1 : ((region (w + BitVec.ofNat 64 top0.toNat) (top'.toNat - top0.toNat) ⋆
      region (w + top') (wlen - top'.toNat)) ⋆ (arCtxMem cx s' ⋆ bytes art artBytes ⋆
        array64 aigPtr aig ⋆ array (t := i32) olitPtr olit ⋆ R)) m := by fperm hm
  rw [hmerg] at hm1
  exact art_pre_collapse hfit htop (Nat.le_trans hbt hle) haig hol (by fperm hm1)
private theorem art_build_geom {w t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : BitVec 64}
    {s : ArCtxState} {aigLen O nNets nIn nOut : Nat}
    (htop0 : t0.toNat = 776 + 8 * aigLen + 4 * O) (hs_w : s.w = w)
    (hsB : s.bind = w + BitVec.ofNat 64 (align8 t0.toNat))
    (htB : t1.toNat = align8 t0.toNat + 4 * nNets)
    (hsRo : s.rule_off = w + BitVec.ofNat 64 (align8 t1.toNat))
    (htRo : t2.toNat = align8 t1.toNat + 4 * nNets)
    (hsRn : s.rule_n = w + BitVec.ofNat 64 (align8 t2.toNat))
    (htRn : t3.toNat = align8 t2.toNat + 4 * nNets)
    (hsP : s.partner = w + BitVec.ofNat 64 (align8 t3.toNat))
    (htP : t4.toNat = align8 t3.toNat + 4 * nNets)
    (hsF : s.flipped = w + BitVec.ofNat 64 (align8 t4.toNat))
    (htF : t5.toNat = align8 t4.toNat + nNets)
    (hsIn : s.in_net = w + BitVec.ofNat 64 (align8 t5.toNat))
    (htIn : t6.toNat = align8 t5.toNat + 4 * nIn)
    (hsOu : s.out_ref = w + BitVec.ofNat 64 (align8 t6.toNat))
    (htOu : t7.toNat = align8 t6.toNat + 4 * nOut)
    (hsSn : s.stk_n = w + BitVec.ofNat 64 (align8 t7.toNat))
    (htSn : t8.toNat = align8 t7.toNat + 4 * arTTStk)
    (hsSp : s.stk_p = w + BitVec.ofNat 64 (align8 t8.toNat))
    (htSp : t9.toNat = align8 t8.toNat + 4 * arTTStk)
    (hsMn : s.memo_n = w + BitVec.ofNat 64 (align8 t9.toNat))
    (htMn : t10.toNat = align8 t9.toNat + 4 * arTTMaxAnd)
    (hsMv : s.memo_v = w + BitVec.ofNat 64 (align8 t10.toNat))
    (htMv : t11.toNat = align8 t10.toNat + 8 * arTTMaxAnd)
    (hsD : s.dense = w + BitVec.ofNat 64 (align8 t11.toNat))
    (htD : t12.toNat = align8 t11.toNat + 8 * 128)
    (hsGy : s.gsy = w + BitVec.ofNat 64 (align8 t12.toNat))
    (htGy : t13.toNat = align8 t12.toNat + 4 * 85)
    (hsCl : s.gcl = w + BitVec.ofNat 64 (align8 t13.toNat))
    (htCl : t14.toNat = align8 t13.toNat + 8 * 16)
    (hsCh : s.gch = w + BitVec.ofNat 64 (align8 t14.toNat))
    (htCh : t15.toNat = align8 t14.toNat + 8 * 16)
    (haig : s.aig = w + 776#64) (hol : s.olit = w + BitVec.ofNat 64 (776 + 8 * aigLen)) :
    TablesGeom s aigLen O nNets nIn nOut t15.toNat := by
  have h776 : (776 + 8 * aigLen) % 8 = 0 := by rw [Nat.add_mod, Nat.mul_mod_right]
  let b0 := 776 + 8 * aigLen + align8 (4 * O)
  have hm0 : b0 % 8 = 0 := add_mod8_zero h776 (align8_mod (4 * O))
  have ha0 : align8 t0.toNat = b0 := by rw [htop0, align8_add_right h776]
  have hstep : ∀ {p nxt sz off : Nat}, nxt = align8 p + sz → align8 p = off → off % 8 = 0 →
      align8 nxt = off + align8 sz ∧ (off + align8 sz) % 8 = 0 :=
    fun hnxt hp hoff => ⟨by rw [hnxt, hp, align8_add_right hoff], add_mod8_zero hoff (align8_mod _)⟩
  obtain ⟨ha1, hm1⟩ := hstep htB ha0 hm0; obtain ⟨ha2, hm2⟩ := hstep htRo ha1 hm1
  obtain ⟨ha3, hm3⟩ := hstep htRn ha2 hm2; obtain ⟨ha4, hm4⟩ := hstep htP ha3 hm3
  obtain ⟨ha5, hm5⟩ := hstep htF ha4 hm4; obtain ⟨ha6, hm6⟩ := hstep htIn ha5 hm5
  obtain ⟨ha7, _⟩ := hstep htOu ha6 hm6
  have hstk : align8 (4 * arTTStk) = 4 * arTTStk := by simp [arTTStk]; decide
  have ha8 : align8 t8.toNat = align8 t7.toNat + 4 * arTTStk := by
    rw [htSn, align8_add_right (align8_mod _), hstk]
  have ha9 : align8 t9.toNat = align8 t8.toNat + 4 * arTTStk := by
    rw [htSp, align8_add_right (align8_mod _), hstk]
  have ha10 : align8 t10.toNat = align8 t9.toNat + 4 * arTTMaxAnd := by
    rw [htMn, align8_add_right (align8_mod _)]; rfl
  have ha11 : align8 t11.toNat = align8 t10.toNat + 8 * arTTMaxAnd := by
    rw [htMv, align8_add_right (align8_mod _)]; rfl
  have ha12 : align8 t12.toNat = align8 t11.toNat + 8 * 128 := by
    rw [htD, align8_add_right (align8_mod _)]; rfl
  have ha13 : align8 t13.toNat = align8 t12.toNat + align8 (4 * 85) := by
    rw [htGy, align8_add_right (align8_mod _)]
  have ha14 : align8 t14.toNat = align8 t13.toNat + 8 * 16 := by
    rw [htCl, align8_add_right (align8_mod _)]; rfl
  refine ⟨?_, hs_w ▸ haig, hs_w ▸ hol, by rw [hs_w, hsB, ha0],
    by rw [hsRo, hsB, ha1, ha0, addr_add_ofNat],
    by rw [hsRn, hsRo, ha2, ha1, addr_add_ofNat, Nat.add_assoc],
    by rw [hsP, hsRn, ha3, ha2, addr_add_ofNat, Nat.add_assoc],
    by rw [hsF, hsP, ha4, ha3, addr_add_ofNat, Nat.add_assoc],
    by rw [hsIn, hsF, ha5, ha4, addr_add_ofNat, Nat.add_assoc],
    by rw [hsOu, hsIn, ha6, ha5, addr_add_ofNat, Nat.add_assoc],
    by rw [hsSn, hsOu, ha7, ha6, addr_add_ofNat, Nat.add_assoc],
    by rw [hsSp, hsSn, ha8, addr_add_ofNat], by rw [hsMn, hsSp, ha9, addr_add_ofNat],
    by rw [hsMv, hsMn, ha10, addr_add_ofNat], by rw [hsD, hsMv, ha11, addr_add_ofNat],
    by rw [hsGy, hsD, ha12, addr_add_ofNat], by rw [hsCl, hsGy, ha13, addr_add_ofNat],
    by rw [hsCh, hsCl, ha14, addr_add_ofNat]⟩
  rw [htCh, ha14, ha13, ha12, ha11, ha10, ha9, ha8, ha7, tablesEndTop]
/-! ## 2. `Prop`-Only Phase Contexts (Zero `Type` Inductives in `.olean`) -/
private abbrev ArtTruePost (cx art : BitVec 64) (s : ArCtxState) (g : Aig)
    (aig : List (BitVec 64)) (olit : List (BitVec 32)) (artBytes : List UInt8) (R : Mem 64 → Prop)
    (ok : Bool) (m' : Mem 64) : Prop :=
  ok = true ∧ ∃ (s' : ArCtxState)
    (bindArr ruleOff ruleN partnerArr : List (BitVec 32)) (flippedArr : List (BitVec 8))
    (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64)),
    s'.w = s.w ∧ s'.wlen = s.wlen ∧ s'.art = art ∧ 4 * s'.nw.toNat = artBytes.length ∧
    s'.pos.toNat = 10 + s'.n_nets.toNat + s'.n_in.toNat + s'.n_out.toNat ∧
    s'.pos.toNat ≤ s'.nw.toNat ∧ s'.M = s.M ∧ s'.I = s.I ∧ s'.A = s.A ∧ s'.O = s.O ∧
    s'.n_nets.toNat ≤ 0x3FFFFFFF ∧ s'.spec = BitVec.ofNat 32 (wordAt artBytes 2) ∧
    (s'.spec = 0#32 ∨ s'.spec = 1#32 ∨ s'.spec = 2#32) ∧
    s'.rs_n = 0#32 ∧ s'.rs_ptop = 0#64 ∧ s'.rs_cap = 0#32 ∧ s'.rs_pcap = 0#64 ∧
    s'.ptop = s.ptop ∧ s'.tn = s.tn ∧ s'.qn = s.qn ∧ s'.pc = s.pc ∧ s'.tc = s.tc ∧
    s'.cur_nr = s.cur_nr ∧ s'.top.toNat = tablesEndTop (g.I + 1 + g.ands.length) g.outs.length
      s'.n_nets.toNat s'.n_in.toNat s'.n_out.toNat ∧
    s'.top.toNat ≤ s'.wlen.toNat ∧ TablesGeom s' (g.I + 1 + g.ands.length) g.outs.length
      s'.n_nets.toNat s'.n_in.toNat s'.n_out.toNat s'.top.toNat ∧
    MasksOk s'.modW s'.mlo s'.mhi ∧ BindRep s' g bindArr inNetArr outRefArr ∧
    bindArr.length = s'.n_nets.toNat ∧ ruleOff.length = s'.n_nets.toNat ∧
    ruleN.length = s'.n_nets.toNat ∧ partnerArr.length = s'.n_nets.toNat ∧
    flippedArr.length = s'.n_nets.toNat ∧ inNetArr.length = s'.n_in.toNat ∧
    outRefArr.length = s'.n_out.toNat ∧ stkN.length = arTTStk ∧ stkP.length = arTTStk ∧
    memoN.length = arTTMaxAnd ∧ memoV.length = arTTMaxAnd ∧ dense.length = 128 ∧
    gsy.length = 85 ∧ gcl.length = 16 ∧ gch.length = 16 ∧
    (∀ i < s'.n_nets.toNat, flippedArr.getD i 0#8 = 0#8) ∧
    (∀ σ : Nat → Bool, PartnerRep σ s'.n_nets.toNat partnerArr ∧
      RulesRep s'.modW σ s' ruleOff ruleN [] [] [] []) ∧
    (arCtxMem cx s' ⋆ aigArraysMem s' aig olit ⋆
      netTablesMem s' bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem s' stkN stkP memoN memoV dense gsy gcl gch ⋆
      region (s'.w + s'.top) (s'.wlen.toNat - s'.top.toNat) ⋆ bytes art artBytes ⋆ R) m'
private abbrev ArtQSpec (cx art : BitVec 64) (s : ArCtxState) (g : Aig)
    (aig : List (BitVec 64)) (olit : List (BitVec 32)) (artBytes : List UInt8) (R : Mem 64 → Prop)
    (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (m' : Mem 64),
    ((ok = false ∧ ∃ s'' : ArCtxState, s''.w = s.w ∧ s''.wlen = s.wlen ∧
        (arCtxMem cx s'' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
          bytes art artBytes ⋆ R) m') ∨
      ArtTruePost cx art s g aig olit artBytes R ok m') → Q (ok, ⟨⟩) m'
private def ArtPreOk (cx art art_len : BitVec 64) (s : ArCtxState) (g : Aig)
    (aig : List (BitVec 64)) (olit : List (BitVec 32)) (artBytes : List UInt8)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ArtQSpec cx art s g aig olit artBytes R Q ∧
  (((ArCtxLengthsOk s ∧ 0 < s.w.toNat) ∧
    (s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
     s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length)) ∧
   ((s.top.toNat ≤ s.wlen.toNat ∧
     (s.aig = s.w + 776#64 ∧
      s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)))) ∧
    ((AigRep g aig olit ∧ g.M ≤ 0x3FFFFFF0) ∧
     ((s.M.toNat = g.M ∧ s.I.toNat = g.I ∧ s.A.toNat = g.ands.length ∧ s.O.toNat = g.outs.length) ∧
      (s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64) ∧
      art_len.toNat = artBytes.length ∧ art.toNat + artBytes.length < 2 ^ 64))))
private def ArtHdrOk (art_len : BitVec 64) (s : ArCtxState) (artBytes : List UInt8)
    (h2 h3 h4 h5 : BitVec 32) (mlo mhi : BitVec 64) : Prop :=
  ((4 * (art_len >>> 2).toNat = artBytes.length ∧
    10 + h5.toNat + h3.toNat + h4.toNat ≤ (art_len >>> 2).toNat) ∧
   (h2 = BitVec.ofNat 32 (wordAt artBytes 2) ∧ (h2 = 0#32 ∨ h2 = 1#32 ∨ h2 = 2#32))) ∧
  (((h2 ≠ 2#32 → h3.toNat % 2 = 0 ∧ 2 ≤ h3.toNat) ∧ (h3 = s.I ∧ h3.toNat ≤ 0x3FFFFFFF)) ∧
   (((if h2 = 2#32 then h4.toNat % 2 = 0 ∧ 2 ≤ h4.toNat ∧ h4.toNat / 2 ≤ 128
      else 1 ≤ h4.toNat ∧ h4.toNat ≤ 128) ∧ h4 = s.O) ∧
    (h5.toNat ≤ 0x3FFFFFFF ∧
     MasksOk (if h2 = 2#32 then h4.toNat / 2 else h4.toNat) mlo mhi)))
private def artFramePre (s : ArCtxState) (aig : List (BitVec 64)) (olit : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.aig aig ⋆ (array (t := i32) s.olit olit ⋆
    (region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R))
private def artFrameMid (art : BitVec 64) (s : ArCtxState) (aig : List (BitVec 64))
    (olit : List (BitVec 32)) (artBytes : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes art artBytes ⋆ (array64 s.aig aig ⋆ (array (t := i32) s.olit olit ⋆ R))
private noncomputable def artMkS0 (art art_len : BitVec 64) (s : ArCtxState) : ArCtxState :=
  { s with art := art, nw := art_len >>> 2, pos := 10#64 }
private noncomputable def artMkS1 (art art_len : BitVec 64) (s : ArCtxState)
    (h2 h3 h4 h5 h6 h7 h8 : BitVec 32) (mlo mhi : BitVec 64) : ArCtxState :=
  { s with
    art := art, nw := art_len >>> 2, pos := 10#64, spec := h2, n_in := h3, n_out := h4,
    n_nets := h5, n_gates := h6, n_cones := h7, n_main := h8, mlo := mlo, mhi := mhi }
private noncomputable def artMkS2 (art art_len : BitVec 64) (s : ArCtxState)
    (h2 h3 h4 h5 h6 h7 h8 : BitVec 32) (mlo mhi : BitVec 64)
    (top15 pBind pRoff pRn pPart pFlip pIn pOut
     pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch : BitVec 64) : ArCtxState :=
  { artMkS1 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi with
    top := top15, bind := pBind, rule_off := pRoff, rule_n := pRn, partner := pPart,
    flipped := pFlip, in_net := pIn, out_ref := pOut,
    stk_n := pStkN, stk_p := pStkP, memo_n := pMemN, memo_v := pMemV,
    dense := pDense, gsy := pGsy, gcl := pGcl, gch := pGch }
private theorem arCtxLengthsOk_artMkS2 {art art_len : BitVec 64} {s : ArCtxState}
    {h2 h3 h4 h5 h6 h7 h8 : BitVec 32} {mlo mhi top15 pBind pRoff pRn pPart pFlip pIn pOut
     pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch : BitVec 64} (h : ArCtxLengthsOk s) :
    ArCtxLengthsOk (artMkS2 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi top15 pBind pRoff pRn
      pPart pFlip pIn pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch) := by
  dsimp only [artMkS2, artMkS1]; simpa only [arCtxLengthsOk_iff] using h
private theorem art_pre_fail_bytes {cx art art_len : BitVec 64} {s : ArCtxState} {g : Aig}
    {aig : List (BitVec 64)} {olit : List (BitVec 32)} {artBytes : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [.bool]}
    (hP : ArtPreOk cx art art_len s g aig olit artBytes R Q) (r' : ArCtx)
    (hw' : r'.w = s.w) (hwl' : r'.wlen = s.wlen) (m' : Mem 64)
    (hm' : (bytes cx r'.toBytes ⋆ (bytes art artBytes ⋆ artFramePre s aig olit R)) m') :
    Q (false, ⟨⟩) m' :=
  hP.1 false m' (Or.inl ⟨rfl, toArCtxState r', hw', hwl', art_pre_collapse hP.2.1.2.1
    (by rw [hP.2.1.2.2, hP.2.2.2.1.1.aig_len, hP.2.2.2.1.1.olit_len])
    hP.2.2.1.1 hP.2.2.1.2.1 (by rw [hP.2.2.1.2.2, hP.2.2.2.1.1.aig_len])
    (bytes_to_arCtxMem_toState hm')⟩)
private theorem art_mid_fail_bytes {cx art art_len : BitVec 64} {s : ArCtxState} {g : Aig}
    {aig : List (BitVec 64)} {olit : List (BitVec 32)} {artBytes : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [.bool]}
    (hP : ArtPreOk cx art art_len s g aig olit artBytes R Q) (r' : ArCtx) (top' : BitVec 64)
    (m' : Mem 64) (hw' : r'.w = s.w) (hwl' : r'.wlen = s.wlen)
    (hbt : s.top.toNat ≤ top'.toNat) (hle : top'.toNat ≤ s.wlen.toNat)
    (hm' : (bytes cx r'.toBytes ⋆
      (region (s.w + BitVec.ofNat 64 s.top.toNat) (top'.toNat - s.top.toNat) ⋆
       (region (s.w + top') (s.wlen.toNat - top'.toNat) ⋆
        artFrameMid art s aig olit artBytes R))) m') : Q (false, ⟨⟩) m' :=
  hP.1 false m' (Or.inl ⟨rfl, toArCtxState r', hw', hwl', art_mid_collapse hP.2.1.2.1
    (by rw [hP.2.1.2.2, hP.2.2.2.1.1.aig_len, hP.2.2.2.1.1.olit_len]) hbt hle
    hP.2.2.1.2.1 (by rw [hP.2.2.1.2.2, hP.2.2.2.1.1.aig_len])
    (bytes_to_arCtxMem_toState hm')⟩)
/-! ## 3. Minimal Continuation Slices (5 Slices Only — Merged Alloc+Null) -/

private c0_subexpr! artHdrChkExpr from ar_parse_art_header_and_tables_body at [
  letSkip 2, jnzF, letSkip 1, storeSkip 1, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1,
  callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT,
  callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT]
private c0_subexpr! artAlloc1Expr from artHdrChkExpr at [
  letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF, group, body 0,
  letSkip 2, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF,
  letSkip 1, storeSkip 1, letSkip 1, storeSkip 1, letSkip 1, storeSkip 1,
  letSkip 1, storeSkip 1, letSkip 1, storeSkip 1, letSkip 1, storeSkip 1,
  letSkip 1, storeSkip 1, group, body 0]
private c0_subexpr! artLoopAExpr from artAlloc1Expr at [to_loop]
private c0_subexpr! artLoopBExpr from artLoopAExpr at [
  group, body 0, letSkip 1, loadSkip 1, letSkip 1, jnzF]
private c0_subexpr! artLoopCExpr from artLoopBExpr at [
  group, body 0, letSkip 1, loadSkip 1, letSkip 1, jnzF]

private c0_subexpr_slice! artEntrySlice from ar_parse_art_header_and_tables_body at [] cut [k at [
  letSkip 2, jnzF, letSkip 1, storeSkip 1, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1,
  callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT,
  callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT, callSkip 1, jnzT]]
private c0_subexpr_slice! artHdrChkSlice from artHdrChkExpr at [] cut [k at [
  letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF, group, body 0,
  letSkip 2, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF,
  letSkip 1, storeSkip 1, letSkip 1, storeSkip 1, letSkip 1, storeSkip 1,
  letSkip 1, storeSkip 1, letSkip 1, storeSkip 1, letSkip 1, storeSkip 1,
  letSkip 1, storeSkip 1, group, body 0]]
private c0_subexpr_slice! artAllocNullSlice from artAlloc1Expr at [] cut [k at [to_loop]]
private c0_subexpr_slice! artLoopASlice from artLoopAExpr at [] cut [k at [
  group, body 0, letSkip 1, loadSkip 1, letSkip 1, jnzF]]
private c0_subexpr_slice! artLoopBSlice from artLoopBExpr at [] cut [k at [
  group, body 0, letSkip 1, loadSkip 1, letSkip 1, jnzF]]

/-! ## 4. Modular Loop WP Theorems (`wp_loop_inv` + `O(1)` Byte/Array Steppers) -/

private theorem art_loopC_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cx art : BitVec 64} {rBase : ArCtx} {h2 h3 h4 h5 : BitVec 32} {g : Aig}
    {bC olit outRefArr : List (BitVec 32)} {artBytes : List UInt8}
    {RF : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m : Mem 64} (okB : Bool)
    (hr_art : rBase.art = art) (hr_spec : rBase.spec = h2) (hr_nout : rBase.n_out = h4)
    (hr_nnets : rBase.n_nets = h5) (hart_fit : art.toNat + artBytes.length < 2 ^ 64)
    (hnw_le : 4 * rBase.nw.toNat ≤ artBytes.length)
    (hpos_le : 10 + h5.toNat + h3.toNat + h4.toNat ≤ rBase.nw.toNat)
    (hO_eq : h4.toNat = g.outs.length) (hol_len : olit.length = g.outs.length)
    (hol_eq : ∀ k < g.outs.length, (olit.getD k 0#32).toNat = g.outs.getD k 0)
    (lb : bC.length = h5.toNat) (lou0 : outRefArr.length = h4.toNat)
    (hFail : ∀ (r' : ArCtx) (ouC : List (BitVec 32)) (m' : Mem 64),
      r'.w = rBase.w → r'.wlen = rBase.wlen → ouC.length = h4.toNat →
      (bytes cx r'.toBytes ⋆ (bytes art artBytes ⋆
        (array (t := i32) rBase.bind bC ⋆ (array (t := i32) rBase.olit olit ⋆
          (array (t := i32) rBase.out_ref ouC ⋆ RF))))) m' → Q (false, ⟨⟩) m')
    (hSucc : ∀ (ouC : List (BitVec 32)) (mC : Mem 64), ouC.length = h4.toNat →
      (∀ k < h4.toNat,
        (h2 = 2#32 ∧ ouC.getD k 0#32 = cNone32 ∧ g.outs.getD k 0 ≤ 1) ∨
        (((ouC.getD k 0#32) >>> 1).toNat < h5.toNat ∧
         let bk := bC.getD ((ouC.getD k 0#32) >>> 1).toNat 0#32
         bk ≠ cNone32 ∧ (bk ^^^ ((ouC.getD k 0#32) &&& 1#32)).toNat = g.outs.getD k 0)) →
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat + h3.toNat + h4.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.olit olit ⋆ (array (t := i32) rBase.out_ref ouC ⋆ RF))))) mC →
      Q (true, ⟨⟩) mC)
    (hm0 : (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat + h3.toNat))).toBytes ⋆
      (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
        (array (t := i32) rBase.olit olit ⋆ (array (t := i32) rBase.out_ref outRefArr ⋆ RF))))) m) :
    wp Γ Q X (artLoopCExpr cx okB) m := by
  unfold artLoopCExpr
  refine wp_loop_inv (ts := [.bool, i32])
    (fun s mC => ∃ ouC : List (BitVec 32), s.2.1.toNat ≤ h4.toNat ∧ ouC.length = h4.toNat ∧
      (bytes cx (rBase.set_pos
          (BitVec.ofNat 64 (10 + h5.toNat + h3.toNat + s.2.1.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.olit olit ⋆ (array (t := i32) rBase.out_ref ouC ⋆ RF))))) mC ∧
      (∀ k < s.2.1.toNat,
        (h2 = 2#32 ∧ ouC.getD k 0#32 = cNone32 ∧ g.outs.getD k 0 ≤ 1) ∨
        (((ouC.getD k 0#32) >>> 1).toNat < h5.toNat ∧
         let bk := bC.getD ((ouC.getD k 0#32) >>> 1).toNat 0#32
         bk ≠ cNone32 ∧ (bk ^^^ ((ouC.getD k 0#32) &&& 1#32)).toNat = g.outs.getD k 0)))
    (fun s _ => h4.toNat - s.2.1.toNat)
    (fun JC hJC => by
      c0_hfast_nogrp
      exact hJC (okB, 0#32, ()) m ⟨outRefArr, Nat.zero_le _, lou0,
        by simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] using hm0,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun JC s mC hInv hJC => by
      rcases s with ⟨okC, idxC, ⟨⟩⟩; clear hm0 outRefArr lou0
      rcases hInv with ⟨ouC, hI⟩
      have hjC := hI.1; have louC := hI.2.1; have hmC := hI.2.2.1; have hinvC := hI.2.2.2; clear hI
      let kPos := 10 + h5.toNat + h3.toNat + idxC.toNat
      dsimp only [Blocks.get_here]; c0_hfast_nogrp
      refine wp_ar_ld32 616 hmC (rBase.set_pos _).slice_n_out rfl ?_
      c0_hfast_nogrp
      · have hjC_lt : idxC.toNat < h4.toNat := hr_nout ▸ ‹idxC.toNat < rBase.n_out.toNat›
        have hk_nw : kPos < rBase.nw.toNat := Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left hjC_lt (10 + h5.toNat + h3.toNat)) hpos_le
        have hk_lt64 : kPos + 1 < 2 ^ 64 := kpos_add1_lt64 hk_nw
        have holj : idxC.toNat < olit.length := hol_len ▸ hO_eq ▸ hjC_lt
        have houj : idxC.toNat < ouC.length := louC ▸ hjC_lt
        have hjC1 : (idxC + 1#32).toNat = idxC.toNat + 1 := bv32_add1_toNat hjC_lt
        refine wp_call_of_spec _ _ (wp_ar_next_word_known_bytes hNW hk_lt64 hr_art
          hart_fit hnw_le hk_nw hmC ?_)
        intro r mC' _ hmC_ok; dsimp only [vals, Arg.val] at hmC_ok
        let rC' := rBase.set_pos (BitVec.ofNat 64 (kPos + 1))
        have hfailC : Q (false, ⟨⟩) mC' := hFail rC' ouC mC' rfl rfl louC hmC_ok
        c0_hfast
        · refine wp_ar_ld32 636 hmC_ok rC'.slice_spec rfl ?_; c0_hfast_nogrp
          · exact hfailC
          · have hspec2 : h2 = 2#32 := hr_spec ▸ ‹rBase.spec = 2›
            refine wp_ar_ld64 56 hmC_ok rC'.slice_olit rfl ?_; c0_hfast_nogrp
            refine wp_load_array (t := i32) (by decide) (ar_addr_u32_4 rBase.olit idxC) holj
              (sep_b4_pull hmC_ok) ?_; c0_hfast_nogrp
            · exact hfailC
            · have hol_le1 : g.outs.getD idxC.toNat 0 ≤ 1 := by
                have hle1 : (olit[idxC.toNat]'holj).toNat ≤ (1 : BitVec 32).toNat :=
                  Nat.le_of_not_lt ‹¬ BitVec.toNat 1 < (olit[idxC.toNat]'holj).toNat›
                rwa [← hol_eq idxC.toNat (hO_eq ▸ hjC_lt), getD_eq_getElem 0#32 olit holj]
              refine wp_ar_ld64 104 hmC_ok rC'.slice_out_ref rfl ?_; c0_hfast_nogrp
              refine wp_store_array (t := i32) (by decide) (ar_addr_u32_4 rBase.out_ref idxC)
                houj (sep_b5_pull hmC_ok) fun mN hmN => ?_; c0_hfast
              refine hJC (true, idxC + 1#32, ()) mN
                (by dsimp only; rw [hjC1]; exact Nat.sub_lt_sub_left hjC_lt (Nat.lt_succ_self _))
                ⟨ouC.set idxC.toNat cNone32, by dsimp only; rw [hjC1]; exact hjC_lt,
                 by rw [List.length_set, louC], ?_, ?_⟩
              · dsimp only; rw [hjC1, ← Nat.add_assoc]; exact sep_b5_back hmN
              · dsimp only; rw [hjC1]
                refine loop_inv_step (fun k hk => ?_) ?_
                · rw [getD_set_other 0#32 ouC cNone32 houj hk]; exact hinvC k hk
                · rw [getD_set_self 0#32 ouC cNone32 houj]; exact Or.inl ⟨hspec2, rfl, hol_le1⟩
        · refine wp_ar_ld32 644 hmC_ok rC'.slice_n_nets rfl ?_; c0_hfast_nogrp
          · exact hfailC
          · have hr_lt : (r >>> 1#32).toNat < h5.toNat :=
              hr_nnets ▸ Nat.lt_of_not_ge ‹¬ rBase.n_nets.toNat ≤ (r >>> OfNat.ofNat 1).toNat›
            have hbi : (r >>> 1#32).toNat < bC.length := lb ▸ hr_lt
            refine wp_ar_ld64 88 hmC_ok rC'.slice_bind rfl ?_; c0_hfast_nogrp
            refine wp_load_array (t := i32) (by decide) (ar_addr_u32_shr1_4 rBase.bind r) hbi
              (sep_b3_pull hmC_ok) ?_; c0_hfast_nogrp
            · exact hfailC
            · refine wp_ar_ld64 56 hmC_ok rC'.slice_olit rfl ?_; c0_hfast_nogrp
              refine wp_load_array (t := i32) (by decide) (ar_addr_u32_4 rBase.olit idxC) holj
                (sep_b4_pull hmC_ok) ?_; c0_hfast_nogrp
              · exact hfailC
              · have hget_b : bC.getD (r >>> 1#32).toNat 0#32 = bC[(r >>> 1#32).toNat]'hbi :=
                  getD_eq_getElem 0#32 bC hbi
                have hb_ne : bC.getD (r >>> 1#32).toNat 0#32 ≠ cNone32 := by
                  rw [hget_b]; exact ‹¬ bC[(r >>> 1#32).toNat]'hbi = 4294967295›
                have hxor_eq : (bC.getD (r >>> 1#32).toNat 0#32 ^^^ (r &&& 1#32)) =
                    olit.getD idxC.toNat 0#32 := by
                  rw [hget_b, getD_eq_getElem 0#32 olit holj]
                  exact ‹(bC[(r >>> 1#32).toNat]'hbi ^^^ (r &&& 1)) = olit[idxC.toNat]'holj›
                refine wp_ar_ld64 104 hmC_ok rC'.slice_out_ref rfl ?_; c0_hfast_nogrp
                refine wp_store_array (t := i32) (by decide) (ar_addr_u32_4 rBase.out_ref idxC)
                  houj (sep_b5_pull hmC_ok) fun mN hmN => ?_; c0_hfast
                refine hJC (true, idxC + 1#32, ()) mN
                  (by dsimp only; rw [hjC1]; exact Nat.sub_lt_sub_left hjC_lt (Nat.lt_succ_self _))
                  ⟨ouC.set idxC.toNat r, by dsimp only; rw [hjC1]; exact hjC_lt,
                   by rw [List.length_set, louC], ?_, ?_⟩
                · dsimp only; rw [hjC1, ← Nat.add_assoc]; exact sep_b5_back hmN
                · dsimp only; rw [hjC1]
                  refine loop_inv_step (fun k hk => ?_) ?_
                  · rw [getD_set_other 0#32 ouC r houj hk]; exact hinvC k hk
                  · rw [getD_set_self 0#32 ouC r houj]
                    refine Or.inr ⟨hr_lt, hb_ne, ?_⟩
                    rw [show (r >>> 1 : BitVec 32).toNat = (r >>> 1#32).toNat from rfl, hxor_eq]
                    exact hol_eq idxC.toNat (hO_eq ▸ hjC_lt)
        · exact hfailC
      · have hjC_eq : idxC.toNat = h4.toNat := Nat.le_antisymm hjC
          (Nat.le_of_not_lt (hr_nout ▸ ‹¬ idxC.toNat < rBase.n_out.toNat›))
        exact hSucc ouC mC louC (fun k hk => hinvC k (hjC_eq ▸ hk)) (hjC_eq ▸ hmC))

private theorem art_loopB_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cx art : BitVec 64} {rBase : ArCtx} {h2 h3 h4 h5 : BitVec 32}
    {bC inNetArr : List (BitVec 32)} {artBytes : List UInt8}
    {RF : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m : Mem 64} (okA : Bool)
    (kCont : Val .bool → Expr Val Cont [.bool])
    (hr_art : rBase.art = art) (hr_spec : rBase.spec = h2) (hr_nin : rBase.n_in = h3)
    (hr_nnets : rBase.n_nets = h5) (hh3_le : h3.toNat ≤ 0x3FFFFFFF)
    (hart_fit : art.toNat + artBytes.length < 2 ^ 64)
    (hnw_le : 4 * rBase.nw.toNat ≤ artBytes.length)
    (hpos_le : 10 + h5.toNat + h3.toNat + h4.toNat ≤ rBase.nw.toNat)
    (lb : bC.length = h5.toNat) (lin0 : inNetArr.length = h3.toNat)
    (hFail : ∀ (r' : ArCtx) (inC : List (BitVec 32)) (m' : Mem 64),
      r'.w = rBase.w → r'.wlen = rBase.wlen → inC.length = h3.toNat →
      (bytes cx r'.toBytes ⋆ (bytes art artBytes ⋆
        (array (t := i32) rBase.bind bC ⋆ (array (t := i32) rBase.in_net inC ⋆ RF)))) m' →
      Q (false, ⟨⟩) m')
    (hCont : ∀ (okB : Bool) (inC : List (BitVec 32)) (mB : Mem 64), inC.length = h3.toNat →
      (∀ k < h3.toNat, (h2 = 2#32 ∧ inC.getD k 0#32 = cNone32) ∨
        ((inC.getD k 0#32).toNat < h5.toNat ∧
         (bC.getD (inC.getD k 0#32).toNat 0#32).toNat = 2 * (k + 1))) →
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat + h3.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.in_net inC ⋆ RF)))) mB →
      wp Γ Q X (kCont okB) mB)
    (hm0 : (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat))).toBytes ⋆
      (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
        (array (t := i32) rBase.in_net inNetArr ⋆ RF)))) m) :
    wp Γ Q X (artLoopBSlice cx okA kCont) m := by
  unfold artLoopBSlice
  refine wp_loop_inv (ts := [.bool, i32])
    (fun s mB => ∃ inC : List (BitVec 32), s.2.1.toNat ≤ h3.toNat ∧ inC.length = h3.toNat ∧
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat + s.2.1.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.in_net inC ⋆ RF)))) mB ∧
      (∀ k < s.2.1.toNat, (h2 = 2#32 ∧ inC.getD k 0#32 = cNone32) ∨
        ((inC.getD k 0#32).toNat < h5.toNat ∧
         (bC.getD (inC.getD k 0#32).toNat 0#32).toNat = 2 * (k + 1))))
    (fun s _ => h3.toNat - s.2.1.toNat)
    (fun JB hJB => by
      c0_hfast_nogrp
      exact hJB (okA, 0#32, ()) m ⟨inNetArr, Nat.zero_le _, lin0,
        by simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] using hm0,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun JB s mB hInv hJB => by
      rcases s with ⟨okB, idxB, ⟨⟩⟩; clear hm0 inNetArr lin0
      rcases hInv with ⟨inC, hI⟩
      have hiB := hI.1; have linC := hI.2.1; have hmB := hI.2.2.1; have hinvB := hI.2.2.2; clear hI
      let kPos := 10 + h5.toNat + idxB.toNat
      dsimp only [Blocks.get_here]; c0_hfast_nogrp
      refine wp_ar_ld32 640 hmB (rBase.set_pos _).slice_n_in rfl ?_; c0_hfast_nogrp
      · have hiB_lt : idxB.toNat < h3.toNat := hr_nin ▸ ‹idxB.toNat < rBase.n_in.toNat›
        have hk_nw : kPos < rBase.nw.toNat := Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiB_lt (10 + h5.toNat))
            (Nat.le_add_right _ h4.toNat)) hpos_le
        have hk_lt64 : kPos + 1 < 2 ^ 64 := kpos_add1_lt64 hk_nw
        have hini : idxB.toNat < inC.length := linC ▸ hiB_lt
        have hiB1 : (idxB + 1#32).toNat = idxB.toNat + 1 := bv32_add1_toNat hiB_lt
        refine wp_call_of_spec _ _ (wp_ar_next_word_known_bytes hNW hk_lt64 hr_art
          hart_fit hnw_le hk_nw hmB ?_)
        intro v mB' _ hmB_ok; dsimp only [vals, Arg.val] at hmB_ok
        let rB' := rBase.set_pos (BitVec.ofNat 64 (kPos + 1))
        have hfailB : Q (false, ⟨⟩) mB' := hFail rB' inC mB' rfl rfl linC hmB_ok
        c0_hfast
        · refine wp_ar_ld32 636 hmB_ok rB'.slice_spec rfl ?_; c0_hfast_nogrp
          · exact hfailB
          · have hspec2 : h2 = 2#32 := hr_spec ▸ ‹rBase.spec = 2›
            refine wp_ar_ld64 96 hmB_ok rB'.slice_in_net rfl ?_; c0_hfast_nogrp
            refine wp_store_array (t := i32) (by decide) (ar_addr_u32_4 rBase.in_net idxB) hini
              (sep_b4_pull hmB_ok) fun mN hmN => ?_; c0_hfast
            refine hJB (true, idxB + 1#32, ()) mN
              (by dsimp only; rw [hiB1]; exact Nat.sub_lt_sub_left hiB_lt (Nat.lt_succ_self _))
              ⟨inC.set idxB.toNat cNone32, by dsimp only; rw [hiB1]; exact hiB_lt,
               by rw [List.length_set, linC], ?_, ?_⟩
            · dsimp only; rw [hiB1, ← Nat.add_assoc]; exact sep_b4_back hmN
            · dsimp only; rw [hiB1]
              refine loop_inv_step (fun k hk => ?_) ?_
              · rw [getD_set_other 0#32 inC cNone32 hini hk]; exact hinvB k hk
              · rw [getD_set_self 0#32 inC cNone32 hini]; exact Or.inl ⟨hspec2, rfl⟩
        · refine wp_ar_ld32 644 hmB_ok rB'.slice_n_nets rfl ?_; c0_hfast_nogrp
          · exact hfailB
          · have hv_lt : v.toNat < h5.toNat :=
              hr_nnets ▸ Nat.lt_of_not_ge ‹¬ rBase.n_nets.toNat ≤ v.toNat›
            refine wp_ar_ld64 88 hmB_ok rB'.slice_bind rfl ?_; c0_hfast_nogrp
            refine wp_load_array (t := i32) (by decide) (ar_addr_u32_4 rBase.bind v) (lb ▸ hv_lt)
              (sep_b3_pull hmB_ok) ?_; c0_hfast_nogrp
            · exact hfailB
            · have hbv_eq : (bC.getD v.toNat 0#32).toNat = 2 * (idxB.toNat + 1) := by
                have hb_get : bC.getD v.toNat 0#32 = 2 * (idxB + 1) := by
                  rw [getD_eq_getElem 0#32 bC (lb ▸ hv_lt)]
                  exact ‹bC[v.toNat]'(lb ▸ hv_lt) = 2 * (idxB + 1)›
                rw [hb_get, bv32_mul2_add1_toNat hiB_lt hh3_le]
              refine wp_ar_ld64 96 hmB_ok rB'.slice_in_net rfl ?_; c0_hfast_nogrp
              refine wp_store_array (t := i32) (by decide) (ar_addr_u32_4 rBase.in_net idxB)
                hini (sep_b4_pull hmB_ok) fun mN hmN => ?_; c0_hfast
              refine hJB (true, idxB + 1#32, ()) mN
                (by dsimp only; rw [hiB1]; exact Nat.sub_lt_sub_left hiB_lt (Nat.lt_succ_self _))
                ⟨inC.set idxB.toNat v, by dsimp only; rw [hiB1]; exact hiB_lt,
                 by rw [List.length_set, linC], ?_, ?_⟩
              · dsimp only; rw [hiB1, ← Nat.add_assoc]; exact sep_b4_back hmN
              · dsimp only; rw [hiB1]
                refine loop_inv_step (fun k hk => ?_) ?_
                · rw [getD_set_other 0#32 inC v hini hk]; exact hinvB k hk
                · rw [getD_set_self 0#32 inC v hini]; exact Or.inr ⟨hv_lt, hbv_eq⟩
        · exact hfailB
      · have hiB_eq : idxB.toNat = h3.toNat := Nat.le_antisymm hiB
          (Nat.le_of_not_lt (hr_nin ▸ ‹¬ idxB.toNat < rBase.n_in.toNat›))
        exact hCont okB inC mB linC (fun k hk => hinvB k (hiB_eq ▸ hk)) (hiB_eq ▸ hmB))

private theorem art_loopA_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cx art : BitVec 64} {rBase : ArCtx} {h3 h4 h5 : BitVec 32} {M_nat : Nat}
    {bindArr ruleOff ruleN partnerArr : List (BitVec 32)} {flippedArr : List (BitVec 8)}
    {artBytes : List UInt8} {RF : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    (ok9 : Bool) (kCont : Val .bool → Expr Val Cont [.bool])
    (hr_art : rBase.art = art) (hr_nnets : rBase.n_nets = h5)
    (hr_M : rBase.M.toNat = M_nat) (hM_le : M_nat ≤ 0x3FFFFFF0)
    (hart_fit : art.toNat + artBytes.length < 2 ^ 64)
    (hnw_le : 4 * rBase.nw.toNat ≤ artBytes.length)
    (hpos_le : 10 + h5.toNat + h3.toNat + h4.toNat ≤ rBase.nw.toNat)
    (hb0 : bindArr.length = h5.toNat) (hro0 : ruleOff.length = h5.toNat)
    (hrn0 : ruleN.length = h5.toNat) (hp0 : partnerArr.length = h5.toNat)
    (hf0 : flippedArr.length = h5.toNat)
    (hFail : ∀ (r' : ArCtx) (bC roC rnC pC : List (BitVec 32)) (fC : List (BitVec 8)) (m' : Mem 64),
      r'.w = rBase.w → r'.wlen = rBase.wlen →
      bC.length = h5.toNat → roC.length = h5.toNat → rnC.length = h5.toNat →
      pC.length = h5.toNat → fC.length = h5.toNat →
      (bytes cx r'.toBytes ⋆ (bytes art artBytes ⋆
        (array (t := i32) rBase.bind bC ⋆ (array (t := i32) rBase.rule_off roC ⋆
          (array (t := i32) rBase.rule_n rnC ⋆ (array (t := i32) rBase.partner pC ⋆
            (array (t := i8) rBase.flipped fC ⋆ RF))))))) m' → Q (false, ⟨⟩) m')
    (hCont : ∀ (okA : Bool) (bC roC rnC pC : List (BitVec 32)) (fC : List (BitVec 8)) (mA : Mem 64),
      bC.length = h5.toNat → roC.length = h5.toNat → rnC.length = h5.toNat →
      pC.length = h5.toNat → fC.length = h5.toNat →
      (∀ k < h5.toNat,
        (bC.getD k 0#32 ≠ cNone32 → (bC.getD k 0#32).toNat ≤ 2 * M_nat + 1) ∧
        rnC.getD k 0#32 = cNone32 ∧ pC.getD k 0#32 = cNone32 ∧ fC.getD k 0#8 = 0#8) →
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.rule_off roC ⋆ (array (t := i32) rBase.rule_n rnC ⋆
            (array (t := i32) rBase.partner pC ⋆ (array (t := i8) rBase.flipped fC ⋆ RF))))))) mA →
      wp Γ Q X (kCont okA) mA)
    (hm0 : (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + 0))).toBytes ⋆
      (bytes art artBytes ⋆ (array (t := i32) rBase.bind bindArr ⋆
        (array (t := i32) rBase.rule_off ruleOff ⋆ (array (t := i32) rBase.rule_n ruleN ⋆
          (array (t := i32) rBase.partner partnerArr ⋆
            (array (t := i8) rBase.flipped flippedArr ⋆ RF))))))) m) :
    wp Γ Q X (artLoopASlice cx ok9 kCont) m := by
  unfold artLoopASlice
  refine wp_loop_inv (ts := [.bool, i32])
    (fun s mA => ∃ (bC roC rnC pC : List (BitVec 32)) (fC : List (BitVec 8)),
      s.2.1.toNat ≤ h5.toNat ∧ bC.length = h5.toNat ∧ roC.length = h5.toNat ∧
      rnC.length = h5.toNat ∧ pC.length = h5.toNat ∧ fC.length = h5.toNat ∧
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + s.2.1.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.rule_off roC ⋆ (array (t := i32) rBase.rule_n rnC ⋆
            (array (t := i32) rBase.partner pC ⋆ (array (t := i8) rBase.flipped fC ⋆ RF))))))) mA ∧
      (∀ k < s.2.1.toNat,
        (bC.getD k 0#32 ≠ cNone32 → (bC.getD k 0#32).toNat ≤ 2 * M_nat + 1) ∧
        rnC.getD k 0#32 = cNone32 ∧ pC.getD k 0#32 = cNone32 ∧ fC.getD k 0#8 = 0#8))
    (fun s _ => h5.toNat - s.2.1.toNat)
    (fun JA hJA => by
      c0_hfast_nogrp
      exact hJA (ok9, 0#32, ()) m ⟨bindArr, ruleOff, ruleN, partnerArr, flippedArr,
        Nat.zero_le _, hb0, hro0, hrn0, hp0, hf0, hm0,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun JA s mA hInv hJA => by
      rcases s with ⟨okA, idxA, ⟨⟩⟩
      clear hm0 bindArr ruleOff ruleN partnerArr flippedArr hb0 hro0 hrn0 hp0 hf0
      rcases hInv with ⟨bC, roC, rnC, pC, fC, hI⟩
      have hiA := hI.1; have lb := hI.2.1; have lro := hI.2.2.1; have lrn := hI.2.2.2.1
      have lp := hI.2.2.2.2.1; have lf := hI.2.2.2.2.2.1; have hmA := hI.2.2.2.2.2.2.1
      have hinvA := hI.2.2.2.2.2.2.2; clear hI
      let kPos := 10 + idxA.toNat
      dsimp only [Blocks.get_here]; c0_hfast_nogrp
      refine wp_ar_ld32 644 hmA (rBase.set_pos _).slice_n_nets rfl ?_; c0_hfast_nogrp
      · have hiA_lt : idxA.toNat < h5.toNat := hr_nnets ▸ ‹idxA.toNat < rBase.n_nets.toNat›
        have hbi : idxA.toNat < bC.length := lb ▸ hiA_lt
        have hrni : idxA.toNat < rnC.length := lrn ▸ hiA_lt
        have hroi : idxA.toNat < roC.length := lro ▸ hiA_lt
        have hpi : idxA.toNat < pC.length := lp ▸ hiA_lt
        have hfi : idxA.toNat < fC.length := lf ▸ hiA_lt
        have hiA1 : (idxA + 1#32).toNat = idxA.toNat + 1 := bv32_add1_toNat hiA_lt
        have hk_nw : kPos < rBase.nw.toNat := Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiA_lt 10)
            (Nat.le_trans (Nat.le_add_right _ h3.toNat) (Nat.le_add_right _ h4.toNat))) hpos_le
        have hk_lt64 : kPos + 1 < 2 ^ 64 := kpos_add1_lt64 hk_nw
        refine wp_call_of_spec _ _ (wp_ar_next_word_known_bytes hNW hk_lt64 hr_art
          hart_fit hnw_le hk_nw hmA ?_)
        intro b mA' _ hmA_ok; dsimp only [vals, Arg.val] at hmA_ok
        let rA' := rBase.set_pos (BitVec.ofNat 64 (kPos + 1))
        have hfailA : Q (false, ⟨⟩) mA' :=
          hFail rA' bC roC rnC pC fC mA' rfl rfl lb lro lrn lp lf hmA_ok
        c0_hfast_nogrp
        · clear hmA
          refine wp_join_group (fun _ mJ1 =>
            (b ≠ cNone32 → b.toNat ≤ 2 * M_nat + 1) ∧ mJ1 = mA') ?_ ?_
          · intro J1 _ _ hJ1_in; have hb_ok := hJ1_in.1; have hmeq := hJ1_in.2; subst hmeq
            clear hfailA hJ1_in; c0_hfast_nogrp
            refine wp_ar_ld64 88 hmA_ok rA'.slice_bind rfl ?_; c0_hfast_nogrp
            refine wp_store_array (t := i32) (by decide) (ar_addr_u32_4 rBase.bind idxA) hbi
              (sep_a5_pull hmA_ok) fun m1 hm1 => ?_; c0_hfast_nogrp
            refine wp_ar_ld64 120 (sep_a5_back hm1) rA'.slice_rule_n rfl ?_; c0_hfast_nogrp
            refine wp_store_array (t := i32) (by decide) (ar_addr_u32_4 rBase.rule_n idxA) hrni
              (sep_a5_rot (sep_a5_rot hm1)) fun m2 hm2 => ?_; c0_hfast_nogrp
            refine wp_ar_ld64 112 (sep_a5_back (sep_a5_rot (sep_a5_rot (sep_a5_rot hm2))))
              rA'.slice_rule_off rfl ?_; c0_hfast_nogrp
            refine wp_store_array (t := i32) (by decide) (ar_addr_u32_4 rBase.rule_off idxA)
              hroi (sep_a5_rot (sep_a5_rot (sep_a5_rot (sep_a5_rot hm2)))) fun m3 hm3 => ?_
            c0_hfast_nogrp
            refine wp_ar_ld64 128
              (sep_a5_back (sep_a5_rot (sep_a5_rot (sep_a5_rot (sep_a5_rot hm3)))))
              rA'.slice_partner rfl ?_; c0_hfast_nogrp
            refine wp_store_array (t := i32) (by decide) (ar_addr_u32_4 rBase.partner idxA) hpi
              (sep_a5_rot (sep_a5_rot hm3)) fun m4 hm4 => ?_; c0_hfast_nogrp
            refine wp_ar_ld64 136 (sep_a5_back (sep_a5_rot (sep_a5_rot hm4)))
              rA'.slice_flipped rfl ?_; c0_hfast_nogrp
            refine wp_store_array (t := i8) (by decide) (ar_addr_u32_1 rBase.flipped idxA) hfi
              (sep_a5_rot hm4) fun m5 hm5 => ?_; c0_hfast_nogrp
            refine hJA (true, idxA + 1#32, ()) m5
              (by dsimp only; rw [hiA1]; exact Nat.sub_lt_sub_left hiA_lt (Nat.lt_succ_self _))
              ⟨bC.set idxA.toNat b, roC.set idxA.toNat 0#32, rnC.set idxA.toNat cNone32,
               pC.set idxA.toNat cNone32, fC.set idxA.toNat 0#8,
               by dsimp only; rw [hiA1]; exact hiA_lt,
               by rw [List.length_set, lb], by rw [List.length_set, lro],
               by rw [List.length_set, lrn], by rw [List.length_set, lp],
               by rw [List.length_set, lf], ?_, ?_⟩
            · dsimp only; rw [hiA1, ← Nat.add_assoc]; exact sep_a5_back (sep_a5_rot hm5)
            · dsimp only; rw [hiA1]
              refine loop_inv_step (fun k hk => ?_) ?_
              · rw [getD_set_other 0#32 bC b hbi hk, getD_set_other 0#32 rnC cNone32 hrni hk,
                  getD_set_other 0#32 pC cNone32 hpi hk, getD_set_other 0#8 fC 0#8 hfi hk]
                exact hinvA k hk
              · rw [getD_set_self 0#32 bC b hbi, getD_set_self 0#32 rnC cNone32 hrni,
                  getD_set_self 0#32 pC cNone32 hpi, getD_set_self 0#8 fC 0#8 hfi]
                exact ⟨hb_ok, rfl, rfl, rfl⟩
          · intro J1 hJ1; clear hJA hinvA; c0_hfast_nogrp
            · refine wp_ar_ld32 620 hmA_ok rA'.slice_M rfl ?_; c0_hfast_nogrp
              · exact hfailA
              · exact hJ1 () mA' ⟨fun _ => hr_M ▸ bv32_le_2M1 (hr_M.symm ▸ hM_le) ‹_›, rfl⟩
            · exact hJ1 () mA' ⟨fun h => absurd ‹b = 4294967295› h, rfl⟩
        · exact hfailA
      · have hiA_eq : idxA.toNat = h5.toNat := Nat.le_antisymm hiA
          (Nat.le_of_not_lt (hr_nnets ▸ ‹¬ idxA.toNat < rBase.n_nets.toNat›))
        exact hCont okA bC roC rnC pC fC mA lb lro lrn lp lf
          (fun k hk => hinvA k (hiA_eq ▸ hk)) (hiA_eq ▸ hmA))

/-! ## 5. Table Collapse, Final Postcondition & Loop Chaining -/

private theorem sep_pack_tables {A1 O1 O2 B1 B2 RO1 RO2 RN1 RN2 P1 P2 F1 F2 I1 I2 U1 U2 G1 R1 R2 :
    Mem 64 → Prop} :
    ((A1 ⋆ (O1 ⋆ O2)) ⋆ ((B1 ⋆ B2) ⋆ (RO1 ⋆ RO2) ⋆ (RN1 ⋆ RN2) ⋆ (P1 ⋆ P2) ⋆ (F1 ⋆ F2) ⋆
      (I1 ⋆ I2) ⋆ (U1 ⋆ U2)) ⋆ G1 ⋆ R1 ⋆ R2) =
    (B1 ⋆ (RO1 ⋆ RN1 ⋆ P1 ⋆ F1) ⋆ I1 ⋆ U1 ⋆ O1 ⋆
      (A1 ⋆ O2 ⋆ B2 ⋆ RO2 ⋆ RN2 ⋆ P2 ⋆ F2 ⋆ I2 ⋆ U2 ⋆ G1 ⋆ R1 ⋆ R2)) := by
  fperm

section Phases

variable {cx art art_len : BitVec 64} {s : ArCtxState} {g : Aig}
  {aig : List (BitVec 64)} {olit : List (BitVec 32)} {artBytes : List UInt8}
  {R : Mem 64 → Prop} {Q : Post [.bool]}

private theorem art_tables_fail (hP : ArtPreOk cx art art_len s g aig olit artBytes R Q)
    {h3 h4 h5 : BitVec 32} (s2 : ArCtxState)
    {top15 : BitVec 64} {bC roC rnC pC inC ouC stkN stkP memoN : List (BitVec 32)}
    {fC : List (BitVec 8)} {memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)}
    {gcl gch : List (BitVec 64)} {r' : ArCtx} {m' : Mem 64}
    (hs2_w : s2.w = s.w) (hs2_wl : s2.wlen = s.wlen)
    (hgeom : TablesGeom s2 (g.I + 1 + g.ands.length) g.outs.length
      h5.toNat h3.toNat h4.toNat top15.toNat)
    (h776 : 776 ≤ top15.toNat) (ht15 : top15.toNat ≤ s.wlen.toNat)
    (lb : bC.length = h5.toNat) (lro : roC.length = h5.toNat) (lrn : rnC.length = h5.toNat)
    (lp : pC.length = h5.toNat) (lf : fC.length = h5.toNat) (lin : inC.length = h3.toNat)
    (lou : ouC.length = h4.toNat) (hsn : stkN.length = arTTStk) (hsp : stkP.length = arTTStk)
    (hmn : memoN.length = arTTMaxAnd) (hmv : memoV.length = arTTMaxAnd) (hd : dense.length = 128)
    (hgy : gsy.length = 85) (hcl : gcl.length = 16) (hch : gch.length = 16)
    (hw' : r'.w = s.w) (hwl' : r'.wlen = s.wlen)
    (hm : (bytes cx r'.toBytes ⋆ (bytes art artBytes ⋆
      aigArraysMem s2 aig olit ⋆ netTablesMem s2 bC roC rnC pC fC inC ouC ⋆
      gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
      region (s2.w + BitVec.ofNat 64 top15.toNat) (s2.wlen.toNat - top15.toNat) ⋆ R)) m') :
    Q (false, ⟨⟩) m' := by
  have hm3 := tables_collapse_avail hgeom h776 (hs2_wl ▸ ht15)
    (hs2_w ▸ hs2_wl ▸ hP.2.1.2.1) hP.2.2.2.1.1.aig_len hP.2.2.2.1.1.olit_len
    lb lro lrn lp lf lin lou hsn hsp hmn hmv hd hgy hcl hch
    (R := arCtxMem cx (toArCtxState r') ⋆ bytes art artBytes ⋆ R) (m := m')
    (by fperm (bytes_to_arCtxMem_toState hm))
  rw [hs2_w, hs2_wl] at hm3
  exact hP.1 false m' (Or.inl ⟨rfl, toArCtxState r', hw', hwl', (by fperm hm3)⟩)
private theorem art_build_true_post (hP : ArtPreOk cx art art_len s g aig olit artBytes R Q)
    {h2 h3 h4 h5 h6 h7 h8 : BitVec 32} {mlo mhi top15 pBind pRoff pRn pPart pFlip pIn pOut
     pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch : BitVec 64}
    (hH : ArtHdrOk art_len s artBytes h2 h3 h4 h5 mlo mhi)
    {bC roC rnC pC inC ouC stkN stkP memoN : List (BitVec 32)} {fC : List (BitVec 8)}
    {memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {mC : Mem 64} (ht15 : top15.toNat ≤ s.wlen.toNat)
    (hgeom : TablesGeom (artMkS2 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi top15 pBind pRoff pRn
      pPart pFlip pIn pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch)
      (g.I + 1 + g.ands.length) g.outs.length h5.toNat h3.toNat h4.toNat top15.toNat)
    (lb : bC.length = h5.toNat) (lro : roC.length = h5.toNat) (lrn : rnC.length = h5.toNat)
    (lp : pC.length = h5.toNat) (lf : fC.length = h5.toNat) (linC : inC.length = h3.toNat)
    (louC : ouC.length = h4.toNat) (hsn : stkN.length = arTTStk) (hsp : stkP.length = arTTStk)
    (hmn : memoN.length = arTTMaxAnd) (hmv : memoV.length = arTTMaxAnd) (hd : dense.length = 128)
    (hgy : gsy.length = 85) (hcl : gcl.length = 16) (hch : gch.length = 16)
    (hinvA : ∀ k < h5.toNat,
      (bC.getD k 0#32 ≠ cNone32 → (bC.getD k 0#32).toNat ≤ 2 * g.M + 1) ∧
      rnC.getD k 0#32 = cNone32 ∧ pC.getD k 0#32 = cNone32 ∧ fC.getD k 0#8 = 0#8)
    (hinvB : ∀ k < h3.toNat, (h2 = 2#32 ∧ inC.getD k 0#32 = cNone32) ∨
      ((inC.getD k 0#32).toNat < h5.toNat ∧
       (bC.getD (inC.getD k 0#32).toNat 0#32).toNat = 2 * (k + 1)))
    (hinvC : ∀ k < h4.toNat,
      (h2 = 2#32 ∧ ouC.getD k 0#32 = cNone32 ∧ g.outs.getD k 0 ≤ 1) ∨
      (((ouC.getD k 0#32) >>> 1).toNat < h5.toNat ∧
       let bk := bC.getD ((ouC.getD k 0#32) >>> 1).toNat 0#32
       bk ≠ cNone32 ∧ (bk ^^^ ((ouC.getD k 0#32) &&& 1#32)).toNat = g.outs.getD k 0))
    (hmC :
      let s2 := artMkS2 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi top15 pBind pRoff pRn
        pPart pFlip pIn pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch
      (bytes cx (s2.toArCtx.set_pos
          (BitVec.ofNat 64 (10 + h5.toNat + h3.toNat + h4.toNat))).toBytes ⋆
        (aigArraysMem s2 aig olit ⋆ netTablesMem s2 bC roC rnC pC fC inC ouC ⋆
         gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
         region (s2.w + s2.top) (s2.wlen.toNat - s2.top.toNat) ⋆ bytes art artBytes ⋆ R)) mC) :
    Q (true, ⟨⟩) mC := by
  let s2 := artMkS2 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi top15 pBind pRoff pRn
    pPart pFlip pIn pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch
  let finPos := BitVec.ofNat 64 (10 + h5.toNat + h3.toNat + h4.toNat)
  let sFin := arSetPos s2 finPos
  have hm_fin : (arCtxMem cx sFin ⋆ aigArraysMem sFin aig olit ⋆
      netTablesMem sFin bC roC rnC pC fC inC ouC ⋆
      gateScratchMem sFin stkN stkP memoN memoV dense gsy gcl gch ⋆
      region (sFin.w + sFin.top) (sFin.wlen.toNat - sFin.top.toNat) ⋆
      bytes art artBytes ⋆ R) mC :=
    sep7_r (bytes_to_arCtxMem_frame (r := s2.toArCtx.set_pos finPos) (s := sFin) hmC
      (toArCtx_set_pos s2 finPos) (arCtxLengthsOk_arSetPos (arCtxLengthsOk_artMkS2 hP.2.1.1.1)))
  have h10_lt : 10 + h5.toNat + h3.toNat + h4.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hH.1.1.2 (art_len >>> 2).isLt
  have hsFin_pos :
      sFin.pos.toNat = 10 + sFin.n_nets.toNat + sFin.n_in.toNat + sFin.n_out.toNat := by
    change finPos.toNat = 10 + h5.toNat + h3.toNat + h4.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h10_lt]
  have hI3 : h3.toNat = g.I := by rw [← hP.2.2.2.2.1.2.1, hH.2.1.2.1]
  have hO4 : h4.toNat = g.outs.length := by rw [← hP.2.2.2.2.1.2.2.2, hH.2.2.1.2]
  have hmodW_bd : 1 ≤ sFin.modW ∧ sFin.modW ≤ 128 := by
    change 1 ≤ (if h2 = 2#32 then h4.toNat / 2 else h4.toNat) ∧
      (if h2 = 2#32 then h4.toNat / 2 else h4.toNat) ≤ 128
    have hbd := hH.2.2.1.1
    by_cases hc2 : h2 = 2#32
    · rw [ite_eq_left hc2] at hbd ⊢; exact ⟨Nat.div_le_div_right (c := 2) hbd.2.1, hbd.2.2⟩
    · rw [ite_eq_right hc2] at hbd ⊢; exact hbd
  have hbindRep : BindRep sFin g bC inC ouC :=
    ⟨hH.2.2.2.1, Nat.le_of_eq lb.symm, fun v hv hne => (hinvA v hv).1 hne, hH.1.2.2,
     Nat.le_of_eq linC.symm, hI3, fun hns => hI3 ▸ hH.2.1.1 hns, hinvB,
     Nat.le_of_eq louC.symm, hO4,
     fun hs2' => by
       change h2 = 2#32 at hs2'
       have hbd := hH.2.2.1.1; rw [ite_eq_left hs2'] at hbd; exact hO4 ▸ hbd.1,
     hmodW_bd, hinvC⟩
  have hgeomFin : TablesGeom sFin (g.I + 1 + g.ands.length) g.outs.length
      sFin.n_nets.toNat sFin.n_in.toNat sFin.n_out.toNat sFin.top.toNat :=
    ⟨hgeom.top_eq, hgeom.aig_eq, hgeom.olit_eq, hgeom.bind_eq, hgeom.rule_off_eq, hgeom.rule_n_eq,
     hgeom.partner_eq, hgeom.flipped_eq, hgeom.in_net_eq, hgeom.out_ref_eq, hgeom.stk_n_eq,
     hgeom.stk_p_eq, hgeom.memo_n_eq, hgeom.memo_v_eq, hgeom.dense_eq, hgeom.gsy_eq, hgeom.gcl_eq,
     hgeom.gch_eq⟩
  have hrs := hP.2.2.2.2.2.1
  refine hP.1 true mC (Or.inr ⟨rfl, sFin, bC, roC, rnC, pC, fC, inC, ouC,
    stkN, stkP, memoN, memoV, dense, gsy, gcl, gch,
    rfl, rfl, rfl, hH.1.1.1, hsFin_pos, hsFin_pos ▸ hH.1.1.2,
    rfl, rfl, rfl, rfl, hH.2.2.2.1, hH.1.2.1, hH.1.2.2,
    hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2, rfl, rfl, rfl, rfl, rfl, rfl, hgeom.top_eq,
    ht15, hgeomFin, hH.2.2.2.2, hbindRep,
    lb, lro, lrn, lp, lf, linC, louC, hsn, hsp, hmn, hmv, hd, hgy, hcl, hch,
    fun i hi => (hinvA i hi).2.2.2,
    fun _ => ⟨⟨Nat.le_of_eq lp.symm, fun v hv hne => absurd (hinvA v hv).2.2.1 hne⟩,
      ⟨Nat.le_of_eq lro.symm, Nat.le_of_eq lrn.symm,
       by change s.rs_n.toNat ≤ s.rs_cap.toNat; rw [hrs.1, hrs.2.2.1]; exact Nat.le_refl _,
       by change s.rs_ptop.toNat ≤ s.rs_pcap.toNat; rw [hrs.2.1, hrs.2.2.2]; exact Nat.le_refl _,
       by change s.rs_cap.toNat ≤ 0; rw [hrs.2.2.1]; exact Nat.le_refl _,
       by change s.rs_cap.toNat ≤ 0; rw [hrs.2.2.1]; exact Nat.le_refl _,
       by change s.rs_cap.toNat ≤ 0; rw [hrs.2.2.1]; exact Nat.le_refl _,
       by change s.rs_pcap.toNat ≤ 0; rw [hrs.2.2.2]; exact Nat.le_refl _,
       fun _ hi => absurd (hrs.1 ▸ hi) (Nat.not_lt_zero _),
       fun v hv hne => absurd (hinvA v hv).2.1 hne⟩⟩, hm_fin⟩)
private theorem art_loops_chain_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (hP : ArtPreOk cx art art_len s g aig olit artBytes R Q)
    {h2 h3 h4 h5 h6 h7 h8 : BitVec 32} {mlo mhi top15 pBind pRoff pRn pPart pFlip pIn pOut
     pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch : BitVec 64}
    (hH : ArtHdrOk art_len s artBytes h2 h3 h4 h5 mlo mhi) (ok9 : Bool)
    {X : XPost} {m_s2 : Mem 64}
    (hb15 : s.top.toNat ≤ top15.toNat) (ht15 : top15.toNat ≤ s.wlen.toNat)
    (hgeom : TablesGeom (artMkS2 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi top15 pBind pRoff pRn
      pPart pFlip pIn pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch)
      (g.I + 1 + g.ands.length) g.outs.length h5.toNat h3.toNat h4.toNat top15.toNat)
    (hm_s2 : (bytes cx (artMkS2 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi top15 pBind pRoff pRn
        pPart pFlip pIn pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch).toArCtx.toBytes ⋆
      (region (s.w + BitVec.ofNat 64 s.top.toNat) (top15.toNat - s.top.toNat) ⋆
       (region (s.w + top15) (s.wlen.toNat - top15.toNat) ⋆
        artFrameMid art s aig olit artBytes R))) m_s2) :
    wp Γ Q X (artLoopAExpr cx ok9) m_s2 := by
  let s2 := artMkS2 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi top15 pBind pRoff pRn
    pPart pFlip pIn pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch
  let r2 := s2.toArCtx
  have hm_for_pop : (array64 s.aig aig ⋆ (array (t := i32) s.olit olit ⋆
      (region (s.w + s.top) (top15.toNat - s.top.toNat) ⋆
        (bytes cx r2.toBytes ⋆ region (s.w + top15) (s.wlen.toNat - top15.toNat) ⋆
          bytes art artBytes ⋆ R)))) m_s2 := by
    dsimp only [artFrameMid] at hm_s2; rw [addr_add_toNat] at hm_s2; exact sep_pop_in hm_s2
  clear hm_s2
  rcases art_tables_pop_alloc (s0 := s) (s := s2) hgeom (Nat.le_of_lt top15.isLt) hP.2.1.2.2 rfl
    rfl rfl hP.2.2.1.2.2 hP.2.2.2.1.1.olit_len (aig := aig) (m := m_s2)
    (R := bytes cx r2.toBytes ⋆ region (s.w + top15) (s.wlen.toNat - top15.toNat) ⋆
      bytes art artBytes ⋆ R) hm_for_pop with
    ⟨bindArr, ruleOff, ruleN, partnerArr, flippedArr, inNetArr, outRefArr, stkN, stkP,
     memoN, memoV, dense, gsy, gcl, gch, hp⟩
  have hb_len := hp.1; let p1 := hp.2; have hro_len := p1.1; let p2 := p1.2
  have hrn_len := p2.1; let p3 := p2.2; have hp_len := p3.1; let p4 := p3.2
  have hf_len := p4.1; let p5 := p4.2; have hin_len := p5.1; let p6 := p5.2
  have hout_len := p6.1; let p7 := p6.2; have hsn_len := p7.1; let p8 := p7.2
  have hsp_len := p8.1; let p9 := p8.2; have hmn_len := p9.1; let p10 := p9.2
  have hmv_len := p10.1; let p11 := p10.2; have hd_len := p11.1; let p12 := p11.2
  have hgy_len := p12.1; let p13 := p12.2; have hcl_len := p13.1; let p14 := p13.2
  have hch_len := p14.1; have hm_pop := p14.2
  clear hm_for_pop hp p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
  let padTail : Mem 64 → Prop :=
    array64 s2.aig aig ⋆
    region (s2.olit + BitVec.ofNat 64 (4 * g.outs.length))
      (align8 (4 * g.outs.length) - 4 * g.outs.length) ⋆
    region (s2.bind + BitVec.ofNat 64 (4 * h5.toNat))
      (align8 (4 * h5.toNat) - 4 * h5.toNat) ⋆
    region (s2.rule_off + BitVec.ofNat 64 (4 * h5.toNat))
      (align8 (4 * h5.toNat) - 4 * h5.toNat) ⋆
    region (s2.rule_n + BitVec.ofNat 64 (4 * h5.toNat))
      (align8 (4 * h5.toNat) - 4 * h5.toNat) ⋆
    region (s2.partner + BitVec.ofNat 64 (4 * h5.toNat))
      (align8 (4 * h5.toNat) - 4 * h5.toNat) ⋆
    region (s2.flipped + BitVec.ofNat 64 h5.toNat) (align8 h5.toNat - h5.toNat) ⋆
    region (s2.in_net + BitVec.ofNat 64 (4 * h3.toNat))
      (align8 (4 * h3.toNat) - 4 * h3.toNat) ⋆
    region (s2.out_ref + BitVec.ofNat 64 (4 * h4.toNat))
      (align8 (4 * h4.toNat) - 4 * h4.toNat) ⋆
    gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
    region (s.w + top15) (s.wlen.toNat - top15.toNat) ⋆ R
  have hpack_eq : ∀ (bC roC rnC pC inC ouC : List (BitVec 32)) (fC : List (BitVec 8)),
      bC.length = h5.toNat → roC.length = h5.toNat → rnC.length = h5.toNat →
      pC.length = h5.toNat → fC.length = h5.toNat →
      inC.length = h3.toNat → ouC.length = h4.toNat →
      (aigArraysMem s2 aig olit ⋆ netTablesMem s2 bC roC rnC pC fC inC ouC ⋆
        gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
        region (s.w + top15) (s.wlen.toNat - top15.toNat) ⋆ R) =
      (array (t := i32) s2.bind bC ⋆ (array (t := i32) s2.rule_off roC ⋆
        array (t := i32) s2.rule_n rnC ⋆ array (t := i32) s2.partner pC ⋆
        array (t := i8) s2.flipped fC) ⋆ array (t := i32) s2.in_net inC ⋆
        array (t := i32) s2.out_ref ouC ⋆ array (t := i32) s2.olit olit ⋆ padTail) := by
    intro bC roC rnC pC inC ouC fC lb lro lrn lp lf lin lou
    dsimp only [padTail, aigArraysMem, netTablesMem]
    simp only [fc_arrayPad, Ty.bytes, Ty.size, Nat.reduceDiv, Nat.reduceAdd, Nat.one_mul,
      hP.2.2.2.1.1.olit_len, lb, lro, lrn, lp, lf, lin, lou]
    exact sep_pack_tables
  have hr2_pos10 : r2.set_pos (BitVec.ofNat 64 (10 + 0)) = r2 := arCtx_set_pos_eq_self rfl
  have h776 : 776 ≤ top15.toNat :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (hP.2.1.2.2 ▸ hb15)
  have hFailCore : ∀ (r' : ArCtx) (bC roC rnC pC inC ouC : List (BitVec 32))
      (fC : List (BitVec 8)) (m' : Mem 64),
      r'.w = r2.w → r'.wlen = r2.wlen →
      bC.length = h5.toNat → roC.length = h5.toNat → rnC.length = h5.toNat →
      pC.length = h5.toNat → fC.length = h5.toNat →
      inC.length = h3.toNat → ouC.length = h4.toNat →
      (bytes cx r'.toBytes ⋆ (bytes art artBytes ⋆
        (array (t := i32) s2.bind bC ⋆ (array (t := i32) s2.rule_off roC ⋆
          array (t := i32) s2.rule_n rnC ⋆ array (t := i32) s2.partner pC ⋆
          array (t := i8) s2.flipped fC) ⋆ array (t := i32) s2.in_net inC ⋆
          array (t := i32) s2.out_ref ouC ⋆ array (t := i32) s2.olit olit ⋆ padTail))) m' →
      Q (false, ⟨⟩) m' :=
      fun r' bC roC rnC pC inC ouC fC m' hw' hwl' lb lro lrn lp lf lin lou hm => by
    rw [← hpack_eq bC roC rnC pC inC ouC fC lb lro lrn lp lf lin lou] at hm
    change (bytes _ _ ⋆ (bytes _ _ ⋆ (_ ⋆ _ ⋆ _ ⋆
      region (s2.w + top15) (s2.wlen.toNat - _) ⋆ R))) m' at hm
    rw [← addr_add_toNat s2.w top15] at hm
    exact art_tables_fail hP s2 rfl rfl hgeom h776 ht15
      lb lro lrn lp lf lin lou hsn_len hsp_len hmn_len hmv_len hd_len hgy_len hcl_len hch_len
      hw' hwl' (sep_fail_in hm)
  have hm_unp : (bytes cx (r2.set_pos (BitVec.ofNat 64 (10 + 0))).toBytes ⋆
      (bytes art artBytes ⋆ (array (t := i32) r2.bind bindArr ⋆
        (array (t := i32) r2.rule_off ruleOff ⋆ (array (t := i32) r2.rule_n ruleN ⋆
          (array (t := i32) r2.partner partnerArr ⋆ (array (t := i8) r2.flipped flippedArr ⋆
            (array (t := i32) s2.in_net inNetArr ⋆ array (t := i32) s2.out_ref outRefArr ⋆
              array (t := i32) s2.olit olit ⋆ padTail)))))))) m_s2 := by
    rw [hr2_pos10]
    have hm1 := sep_pop_out hm_pop
    rw [hpack_eq bindArr ruleOff ruleN partnerArr inNetArr outRefArr flippedArr
      hb_len hro_len hrn_len hp_len hf_len hin_len hout_len] at hm1
    exact sep_unp_a hm1
  clear hm_pop
  refine FC.Ext.wp_congr_expr (artLoopASlice_eq cx ok9) ?_
  refine art_loopA_wp Γ hNW (h3 := h3) (h4 := h4) (h5 := h5) (M_nat := g.M)
    ok9 (artLoopBExpr cx) rfl rfl hP.2.2.2.2.1.1 hP.2.2.2.1.2 hP.2.2.2.2.2.2.2
    (Nat.le_of_eq hH.1.1.1) hH.1.1.2 hb_len hro_len hrn_len hp_len hf_len
    (fun r' bC roC rnC pC fC m' hw' hwl' lb lro lrn lp lf hmA =>
      hFailCore r' bC roC rnC pC inNetArr outRefArr fC m' hw' hwl'
        lb lro lrn lp lf hin_len hout_len (sep_pack_a hmA))
    (fun okA bC roC rnC pC fC mA lb lro lrn lp lf hinvA hmA => ?_) hm_unp
  refine FC.Ext.wp_congr_expr (artLoopBSlice_eq cx okA) ?_
  let roGrp : Mem 64 → Prop := array (t := i32) s2.rule_off roC ⋆ array (t := i32) s2.rule_n rnC ⋆
    array (t := i32) s2.partner pC ⋆ array (t := i8) s2.flipped fC
  let RFB : Mem 64 → Prop :=
    roGrp ⋆ array (t := i32) s2.out_ref outRefArr ⋆ array (t := i32) s2.olit olit ⋆ padTail
  refine art_loopB_wp Γ hNW (h2 := h2) (h3 := h3) (h4 := h4) (h5 := h5)
    okA (artLoopCExpr cx) rfl rfl rfl rfl hH.2.1.2.2 hP.2.2.2.2.2.2.2
    (Nat.le_of_eq hH.1.1.1) hH.1.1.2 lb hin_len
    (fun r' inC m' hw' hwl' linC hmB =>
      hFailCore r' bC roC rnC pC inC outRefArr fC m' hw' hwl'
        lb lro lrn lp lf linC hout_len (sep_b_fail hmB))
    (fun okB inC mB linC hinvB hmB => ?_) (sep_a_to_b hmA : (bytes cx _ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ RFB)))) mA)
  let RFC : Mem 64 → Prop := roGrp ⋆ array (t := i32) s2.in_net inC ⋆ padTail
  refine art_loopC_wp Γ hNW (h2 := h2) (h3 := h3) (h4 := h4) (h5 := h5) (g := g)
    okB rfl rfl rfl rfl hP.2.2.2.2.2.2.2 (Nat.le_of_eq hH.1.1.1) hH.1.1.2
    (by rw [← hP.2.2.2.2.1.2.2.2, hH.2.2.1.2]) hP.2.2.2.1.1.olit_len hP.2.2.2.1.1.olit_eq
    lb hout_len
    (fun r' ouC m' hw' hwl' louC hmC =>
      hFailCore r' bC roC rnC pC inC ouC fC m' hw' hwl'
        lb lro lrn lp lf linC louC (sep_c_fail hmC))
    (fun ouC mC louC hinvC hmC => by
      have hm1 : (bytes cx _ ⋆ (bytes art artBytes ⋆
        (array (t := i32) s2.bind bC ⋆ roGrp ⋆ array (t := i32) s2.in_net inC ⋆
          array (t := i32) s2.out_ref ouC ⋆ array (t := i32) s2.olit olit ⋆ padTail))) mC :=
        sep_c_fail hmC
      dsimp only [roGrp] at hm1
      rw [← hpack_eq bC roC rnC pC inC ouC fC lb lro lrn lp lf linC louC] at hm1
      exact art_build_true_post hP hH ht15 hgeom
        lb lro lrn lp lf linC louC hsn_len hsp_len hmn_len hmv_len hd_len hgy_len hcl_len hch_len
        hinvA hinvB hinvC (sep_c_post hm1))
    (sep_b_to_c hmB : (bytes cx _ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ RFC))))) mB)
/-! ## 6. Merged Allocation & Null-Check Phase + Header Check + Entry -/
private theorem arCtx_alloc15_eq {r1 : ArCtx} {h2 h3 h4 h5 h6 h7 h8 : BitVec 32}
    {mlo mhi top1 top2 top3 top4 top5 top6 top7 top8 top9 top10 top11 top12 top13 top14 top15
     pBind pRoff pRn pPart pFlip pIn pOut
     pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch : BitVec 64}
    (hr1 : r1 = (artMkS1 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi).toArCtx) :
    (((((((((((((((((((((((((((((r1.set_top top1).set_bind pBind).set_top top2).set_rule_off
      pRoff).set_top top3).set_rule_n pRn).set_top top4).set_partner pPart).set_top
      top5).set_flipped pFlip).set_top top6).set_in_net pIn).set_top top7).set_out_ref
      pOut).set_top top8).set_stk_n pStkN).set_top top9).set_stk_p pStkP).set_top
      top10).set_memo_n pMemN).set_top top11).set_memo_v pMemV).set_top top12).set_dense
      pDense).set_top top13).set_gsy pGsy).set_top top14).set_gcl pGcl).set_top top15).set_gch
      pGch =
      (artMkS2 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi top15 pBind pRoff pRn pPart pFlip pIn
        pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch).toArCtx := by subst hr1; rfl
private theorem art_alloc_null_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (hP : ArtPreOk cx art art_len s g aig olit artBytes R Q) {X : XPost} (ok9 : Bool)
    (h2 h3 h4 h5 h6 h7 h8 : BitVec 32) (mlo mhi : BitVec 64)
    (h4nw : 4 * (art_len >>> 2).toNat = artBytes.length) (hnw10 : 10 ≤ (art_len >>> 2).toNat)
    (hh2_word : h2 = BitVec.ofNat 32 (wordAt artBytes 2))
    (hspec : h2 = 0#32 ∨ h2 = 1#32 ∨ h2 = 2#32)
    (hh3_ev : h2 ≠ 2#32 → h3.toNat % 2 = 0 ∧ 2 ≤ h3.toNat) (hh3_I : h3 = s.I)
    (hh4_bd : if h2 = 2#32 then h4.toNat % 2 = 0 ∧ 2 ≤ h4.toNat ∧ h4.toNat / 2 ≤ 128
              else 1 ≤ h4.toNat ∧ h4.toNat ≤ 128)
    (hh4_O : h4 = s.O) (hh5_le : h5.toNat ≤ 0x3FFFFFFF)
    (hmasks : MasksOk (if h2 = 2#32 then h4.toNat / 2 else h4.toNat) mlo mhi) {mJ : Mem 64}
    (hmJ : (bytes cx (artMkS1 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi).toArCtx.toBytes ⋆
      (bytes art artBytes ⋆ artFramePre s aig olit R)) mJ) :
    wp Γ Q X (artAlloc1Expr cx ok9) mJ := by
  let r1 := (artMkS1 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi).toArCtx
  have hfail_s1 : Q (false, ⟨⟩) mJ := art_pre_fail_bytes hP r1 rfl rfl mJ hmJ
  have hmJ0 : (bytes cx r1.toBytes ⋆
      (region (s.w + BitVec.ofNat 64 s.top.toNat) (s.top.toNat - s.top.toNat) ⋆
       (region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
        artFrameMid art s aig olit artBytes R))) mJ := by
    rw [Nat.sub_self, region_zero, emp_sep]; exact sep_pre_mid hmJ
  clear hmJ
  refine wp_slice_k (k0 := artLoopAExpr cx ok9) (artAllocNullSlice_eq cx ok9) fun kNext hkNext => ?_
  unfold artAllocNullSlice
  c0_hfast_nogrp; refine wp_ar_ld32 644 hmJ0 r1.slice_n_nets rfl ?_
  c0_hfast_nogrp; refine wp_ar_ld32 640 hmJ0 r1.slice_n_in rfl ?_
  c0_hfast_nogrp; refine wp_ar_ld32 616 hmJ0 r1.slice_n_out rfl ?_
  c0_hfast_nogrp; refine wp_ar_ld64 72 hmJ0 r1.slice_nw rfl ?_
  c0_hfast_nogrp; refine wp_ar_ld64 80 hmJ0 r1.slice_pos rfl ?_
  c0_hfast_nogrp
  · exact hfail_s1
  · have hh3_le : h3.toNat ≤ 0x3FFFFFFF := by
      rw [hh3_I, hP.2.2.2.2.1.2.1]
      exact Nat.le_trans hP.2.2.2.1.1.i_le_m (Nat.le_trans hP.2.2.2.1.2 (by decide))
    have hh4_le256 : h4.toNat ≤ 256 := by
      by_cases hc2 : h2 = 2#32
      · rw [ite_eq_left hc2] at hh4_bd
        have hd := Nat.div_add_mod h4.toNat 2; rw [hh4_bd.1, Nat.add_zero] at hd
        exact hd ▸ Nat.mul_le_mul_left 2 hh4_bd.2.2
      · rw [ite_eq_right hc2] at hh4_bd; exact Nat.le_trans hh4_bd.2 (by decide)
    have hpos_le : 10 + h5.toNat + h3.toNat + h4.toNat ≤ (art_len >>> 2).toNat := by
      have hc := ‹¬ (2 ^ 64 - r1.pos.toNat + r1.nw.toNat) % 2 ^ 64 < _›
      change ¬ (2 ^ 64 - 10 + (art_len >>> 2).toNat) % 2 ^ 64 <
        (h5.toNat + h3.toNat + h4.toNat) % 2 ^ 64 at hc
      exact art_pos_sum_le hnw10 hh5_le hh3_le hh4_le256 hc
    have hwpos := hP.2.1.1.2; have hfit := hP.2.1.2.1
    refine wp_ar_ld32 644 hmJ0 r1.slice_n_nets rfl ?_; c0_hfast_nogrp
    refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit (Nat.le_refl _) hP.2.2.1.1
      hmJ0 ArCtx.set_bind ArCtx.set_bind_toBytes fun pBind top1 _ hb1 ht1 hB hm1 => ?_
    c0_hfast_nogrp; refine wp_ar_ld32 644 hm1 (ArCtx.slice_n_nets _) rfl ?_; c0_hfast_nogrp
    refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb1 ht1 hm1
      ArCtx.set_rule_off ArCtx.set_rule_off_toBytes fun pRoff top2 _ hb2 ht2 hRo hm2 => ?_
    c0_hfast_nogrp; refine wp_ar_ld32 644 hm2 (ArCtx.slice_n_nets _) rfl ?_; c0_hfast_nogrp
    refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb2 ht2 hm2
      ArCtx.set_rule_n ArCtx.set_rule_n_toBytes fun pRn top3 _ hb3 ht3 hRn hm3 => ?_
    c0_hfast_nogrp; refine wp_ar_ld32 644 hm3 (ArCtx.slice_n_nets _) rfl ?_; c0_hfast_nogrp
    refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb3 ht3 hm3
      ArCtx.set_partner ArCtx.set_partner_toBytes fun pPart top4 _ hb4 ht4 hPa hm4 => ?_
    c0_hfast_nogrp; refine wp_ar_ld32 644 hm4 (ArCtx.slice_n_nets _) rfl ?_; c0_hfast_nogrp
    refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb4 ht4 hm4
      ArCtx.set_flipped ArCtx.set_flipped_toBytes fun pFlip top5 _ hb5 ht5 hFl hm5 => ?_
    c0_hfast_nogrp; refine wp_ar_ld32 640 hm5 (ArCtx.slice_n_in _) rfl ?_; c0_hfast_nogrp
    refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb5 ht5 hm5
      ArCtx.set_in_net ArCtx.set_in_net_toBytes fun pIn top6 _ hb6 ht6 hIn hm6 => ?_
    c0_hfast_nogrp; refine wp_ar_ld32 616 hm6 (ArCtx.slice_n_out _) rfl ?_; c0_hfast_nogrp
    refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb6 ht6 hm6
      ArCtx.set_out_ref ArCtx.set_out_ref_toBytes fun pOut top7 _ hb7 ht7 hOu hm7 => ?_
    c0_hfast_nogrp; refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb7 ht7 hm7
      ArCtx.set_stk_n ArCtx.set_stk_n_toBytes fun pStkN top8 _ hb8 ht8 hSn hm8 => ?_
    c0_hfast_nogrp; refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb8 ht8 hm8
      ArCtx.set_stk_p ArCtx.set_stk_p_toBytes fun pStkP top9 _ hb9 ht9 hSp hm9 => ?_
    c0_hfast_nogrp; refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb9 ht9 hm9
      ArCtx.set_memo_n ArCtx.set_memo_n_toBytes fun pMemN top10 _ hb10 ht10 hMn hm10 => ?_
    c0_hfast_nogrp; refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb10 ht10 hm10
      ArCtx.set_memo_v ArCtx.set_memo_v_toBytes fun pMemV top11 _ hb11 ht11 hMv hm11 => ?_
    c0_hfast_nogrp; refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb11 ht11 hm11
      ArCtx.set_dense ArCtx.set_dense_toBytes fun pDense top12 _ hb12 ht12 hD hm12 => ?_
    c0_hfast_nogrp; refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb12 ht12 hm12
      ArCtx.set_gsy ArCtx.set_gsy_toBytes fun pGsy top13 _ hb13 ht13 hGy hm13 => ?_
    c0_hfast_nogrp; refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb13 ht13 hm13
      ArCtx.set_gcl ArCtx.set_gcl_toBytes fun pGcl top14 _ hb14 ht14 hCl hm14 => ?_
    c0_hfast_nogrp; refine wp_ar_aalloc_st Γ hAlloc rfl rfl rfl hwpos hfit hb14 ht14 hm14
      ArCtx.set_gch ArCtx.set_gch_toBytes fun pGch top15 _ hb15 ht15 hCh hm15 => ?_
    clear hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14
    let s2 := artMkS2 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi top15 pBind pRoff pRn pPart
      pFlip pIn pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch
    rw [arCtx_alloc15_eq (r1 := r1) rfl] at hm15
    have hfail15 : Q (false, ⟨⟩) _ :=
      art_mid_fail_bytes hP s2.toArCtx top15 _ rfl rfl hb15 ht15 hm15
    refine wp_ar_null_chk 88 hm15 s2.toArCtx.slice_bind hfail15 fun n1 => ?_
    refine wp_ar_null_chk 112 hm15 s2.toArCtx.slice_rule_off hfail15 fun n2 => ?_
    refine wp_ar_null_chk 120 hm15 s2.toArCtx.slice_rule_n hfail15 fun n3 => ?_
    refine wp_ar_null_chk 128 hm15 s2.toArCtx.slice_partner hfail15 fun n4 => ?_
    refine wp_ar_null_chk 136 hm15 s2.toArCtx.slice_flipped hfail15 fun n5 => ?_
    refine wp_ar_null_chk 96 hm15 s2.toArCtx.slice_in_net hfail15 fun n6 => ?_
    refine wp_ar_null_chk 104 hm15 s2.toArCtx.slice_out_ref hfail15 fun n7 => ?_
    refine wp_ar_null_chk 144 hm15 s2.toArCtx.slice_stk_n hfail15 fun n8 => ?_
    refine wp_ar_null_chk 152 hm15 s2.toArCtx.slice_stk_p hfail15 fun n9 => ?_
    refine wp_ar_null_chk 160 hm15 s2.toArCtx.slice_memo_n hfail15 fun n10 => ?_
    refine wp_ar_null_chk 168 hm15 s2.toArCtx.slice_memo_v hfail15 fun n11 => ?_
    refine wp_ar_null_chk 176 hm15 s2.toArCtx.slice_dense hfail15 fun n12 => ?_
    refine wp_ar_null_chk 184 hm15 s2.toArCtx.slice_gsy hfail15 fun n13 => ?_
    refine wp_ar_null_chk 192 hm15 s2.toArCtx.slice_gcl hfail15 fun n14 => ?_
    refine wp_ar_null_chk 200 hm15 s2.toArCtx.slice_gch hfail15 fun n15 => ?_
    change AllocStep s.w s.top pBind top1 ((4 : BitVec 64) * h5.setWidth 64).toNat at hB
    change AllocStep s.w top1 pRoff top2 ((4 : BitVec 64) * h5.setWidth 64).toNat at hRo
    change AllocStep s.w top2 pRn top3 ((4 : BitVec 64) * h5.setWidth 64).toNat at hRn
    change AllocStep s.w top3 pPart top4 ((4 : BitVec 64) * h5.setWidth 64).toNat at hPa
    change AllocStep s.w top4 pFlip top5 (h5.setWidth 64).toNat at hFl
    change AllocStep s.w top5 pIn top6 ((4 : BitVec 64) * h3.setWidth 64).toNat at hIn
    change AllocStep s.w top6 pOut top7 ((4 : BitVec 64) * h4.setWidth 64).toNat at hOu
    rw [bv64_mul4_setWidth32] at hB hRo hRn hPa hIn hOu; rw [FC.Ext.bv64_setWidth32_toNat] at hFl
    have hB' := allocStep_ok hB n1; have hRo' := allocStep_ok hRo n2
    have hRn' := allocStep_ok hRn n3; have hPa' := allocStep_ok hPa n4
    have hFl' := allocStep_ok hFl n5; have hIn' := allocStep_ok hIn n6
    have hOu' := allocStep_ok hOu n7; have hSn' := allocStep_ok hSn n8
    have hSp' := allocStep_ok hSp n9; have hMn' := allocStep_ok hMn n10
    have hMv' := allocStep_ok hMv n11; have hD' := allocStep_ok hD n12
    have hGy' := allocStep_ok hGy n13; have hCl' := allocStep_ok hCl n14
    have hCh' := allocStep_ok hCh n15
    have hgeom := art_build_geom (s := s2) hP.2.1.2.2 rfl
      hB'.1 hB'.2 hRo'.1 hRo'.2 hRn'.1 hRn'.2 hPa'.1 hPa'.2 hFl'.1 hFl'.2
      hIn'.1 hIn'.2 hOu'.1 hOu'.2 hSn'.1 hSn'.2 hSp'.1 hSp'.2 hMn'.1 hMn'.2
      hMv'.1 hMv'.2 hD'.1 hD'.2 hGy'.1 hGy'.2 hCl'.1 hCl'.2 hCh'.1 hCh'.2
      hP.2.2.1.2.1 hP.2.2.1.2.2
    have hH : ArtHdrOk art_len s artBytes h2 h3 h4 h5 mlo mhi :=
      ⟨⟨⟨h4nw, hpos_le⟩, ⟨hh2_word, hspec⟩⟩,
       ⟨⟨hh3_ev, ⟨hh3_I, hh3_le⟩⟩, ⟨⟨hh4_bd, hh4_O⟩, ⟨hh5_le, hmasks⟩⟩⟩⟩
    rw [hkNext]; exact art_loops_chain_wp Γ hNW hP hH ok9 hb15 ht15 hgeom hm15
private theorem arCtx_hdr_eq {h2 h3 h4 h5 h6 h7 h8 : BitVec 32} {mlo mhi : BitVec 64} :
    let r0 := (artMkS0 art art_len s).toArCtx
    ((((((((r0.set_spec h2).set_n_in h3).set_n_out h4).set_n_nets h5).set_n_gates h6).set_n_cones
      h7).set_n_main h8).set_mlo mlo).set_mhi mhi =
      (artMkS1 art art_len s h2 h3 h4 h5 h6 h7 h8 mlo mhi).toArCtx := rfl
private theorem art_hdr_chk_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (hP : ArtPreOk cx art art_len s g aig olit artBytes R Q) {X : XPost} (ok9 : Bool)
    (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : BitVec 32)
    (h4nw : 4 * (art_len >>> 2).toNat = artBytes.length) (hnw_gt9 : 9 < (art_len >>> 2).toNat)
    (hh2_word : h2 = BitVec.ofNat 32 (wordAt artBytes 2)) {m9 : Mem 64}
    (hm10 : (bytes cx (artMkS0 art art_len s).toArCtx.toBytes ⋆
      (bytes art artBytes ⋆ artFramePre s aig olit R)) m9) :
    wp Γ Q X (artHdrChkExpr cx h0 h1 h2 h3 h4 h5 h6 h7 h8 ok9 h9) m9 := by
  let r0 := (artMkS0 art art_len s).toArCtx
  have hfail9 : Q (false, ⟨⟩) m9 := art_pre_fail_bytes hP r0 rfl rfl m9 hm10
  refine wp_slice_k (k0 := artAlloc1Expr cx ok9)
    (artHdrChkSlice_eq cx h0 h1 h2 h3 h4 h5 h6 h7 h8 ok9 h9) fun kNext hkNext => ?_
  unfold artHdrChkSlice; c0_hfast_nogrp
  all_goals try contradiction
  all_goals try exact hfail9
  have hspec : h2 = 0#32 ∨ h2 = 1#32 ∨ h2 = 2#32 :=
    bv32_spec_cases ‹¬ BitVec.toNat 2 < h2.toNat›
  refine wp_join_group (fun (v : Tup Val [i32]) mW => mW = m9 ∧
    (h2 ≠ 2#32 → h3.toNat % 2 = 0 ∧ 2 ≤ h3.toNat) ∧ h3 = s.I ∧
    (if h2 = 2#32 then h4.toNat % 2 = 0 ∧ 2 ≤ h4.toNat ∧ h4.toNat / 2 ≤ 128
     else 1 ≤ h4.toNat ∧ h4.toNat ≤ 128) ∧ h4 = s.O ∧
    v.1.toNat = (if h2 = 2#32 then h4.toNat / 2 else h4.toNat)) ?_ ?_
  · intro Jmw v _ hv; rcases v with ⟨mw, ⟨⟩⟩
    have hmW := hv.1; subst hmW
    have hh3_ev := hv.2.1; have hh3_I := hv.2.2.1; have hh4_bd := hv.2.2.2.1
    have hh4_O := hv.2.2.2.2.1; have hmw_eq := hv.2.2.2.2.2; clear hv
    have ⟨hmw_ge1, hmw_le128⟩ : 1 ≤ mw.toNat ∧ mw.toNat ≤ 128 := by
      rw [hmw_eq]; by_cases hc2 : h2 = 2#32
      · rw [ite_eq_left hc2] at hh4_bd ⊢
        exact ⟨Nat.div_le_div_right (c := 2) hh4_bd.2.1, hh4_bd.2.2⟩
      · rw [ite_eq_right hc2] at hh4_bd ⊢; exact hh4_bd
    let mlo : BitVec 64 :=
      if mw.toNat ≥ 64 then ~~~0#64 else (1#64 <<< mw.setWidth 64) - 1#64
    let mhi : BitVec 64 := if mw.toNat ≥ 64 then
        if mw = 128#32 then ~~~0#64 else (1#64 <<< (mw - 64#32).setWidth 64) - 1#64
      else 0#64
    have hmasks : MasksOk (if h2 = 2#32 then h4.toNat / 2 else h4.toNat) mlo mhi :=
      hmw_eq ▸ MasksOk.of_set_masks mw hmw_ge1 hmw_le128
    let r1Pre : ArCtx :=
      ((((((r0.set_spec h2).set_n_in h3).set_n_out h4).set_n_nets h5).set_n_gates
        h6).set_n_cones h7).set_n_main h8
    c0_hfast_nogrp
    refine wp_ar_ld64 72 hm10 r0.slice_nw rfl ?_; c0_hfast_nogrp
    · exact hfail9
    · exact hfail9
    · have hh5_le : h5.toNat ≤ (1073741823 : BitVec 32).toNat :=
        Nat.le_of_not_lt ‹¬ BitVec.toNat 1073741823 < h5.toNat›
      refine wp_ar_st32 636 hm10 (r0.set_spec_toBytes h2) rfl fun _ m1 => ?_; c0_hfast_nogrp
      refine wp_ar_st32 640 m1 (ArCtx.set_n_in_toBytes _ h3) rfl fun _ m2 => ?_; c0_hfast_nogrp
      refine wp_ar_st32 616 m2 (ArCtx.set_n_out_toBytes _ h4) rfl fun _ m3 => ?_; c0_hfast_nogrp
      refine wp_ar_st32 644 m3 (ArCtx.set_n_nets_toBytes _ h5) rfl fun _ m4 => ?_; c0_hfast_nogrp
      refine wp_ar_st32 648 m4 (ArCtx.set_n_gates_toBytes _ h6) rfl fun _ m5 => ?_; c0_hfast_nogrp
      refine wp_ar_st32 652 m5 (ArCtx.set_n_cones_toBytes _ h7) rfl fun _ m6 => ?_; c0_hfast_nogrp
      refine wp_ar_st32 656 m6 (ArCtx.set_n_main_toBytes _ h8) rfl fun _ hms7 => ?_; c0_hfast_nogrp
      refine wp_join_group (fun _ mJ =>
        (bytes cx ((r1Pre.set_mlo mlo).set_mhi mhi).toBytes ⋆
          (bytes art artBytes ⋆ artFramePre s aig olit R)) mJ) ?_ ?_
      · intro J _ mJ hmJ; clear hm10 hfail9; rw [hkNext]
        rw [arCtx_hdr_eq (art := art) (art_len := art_len) (s := s)] at hmJ
        exact art_alloc_null_wp Γ hNW hAlloc hP ok9 h2 h3 h4 h5 h6 h7 h8 mlo mhi h4nw hnw_gt9
          hh2_word hspec hh3_ev hh3_I hh4_bd hh4_O hh5_le hmasks hmJ
      · intro J0 hJ0; clear hfail9; c0_hfast
        · refine wp_ar_st64 24 hms7 (r1Pre.set_mlo_toBytes _) rfl fun _ hma => ?_; c0_hfast_nogrp
          refine wp_ar_st64 32 hma ((r1Pre.set_mlo _).set_mhi_toBytes _) rfl fun _ hm_r => ?_
          c0_hfast; apply hJ0; have h128 : mw = 128#32 := ‹mw = 128›
          have hmlo : mlo = ~~~0#64 := by dsimp only [mlo]; rw [h128]; decide
          have hmhi : mhi = ~~~0#64 := by dsimp only [mhi]; rw [h128]; decide
          rw [hmlo, hmhi]; exact hm_r
        · refine wp_ar_st64 24 hms7 (r1Pre.set_mlo_toBytes _) rfl fun _ hma => ?_; c0_hfast_nogrp
          refine wp_ar_st64 32 hma ((r1Pre.set_mlo _).set_mhi_toBytes _) rfl fun _ hm_r => ?_
          c0_hfast; apply hJ0; have hne128 : mw ≠ 128#32 := ‹¬ mw = 128›
          have hge64 : 64 ≤ mw.toNat := Nat.le_of_lt
            ((show (64 : BitVec 32).toNat = 64 from rfl) ▸ ‹BitVec.toNat 64 < mw.toNat›)
          have hmlo : mlo = ~~~0#64 := ite_eq_left hge64
          have hmhi : mhi = (1#64 <<< (mw - 64#32).setWidth 64) - 1#64 := by
            dsimp only [mhi]; rw [ite_eq_left hge64, ite_eq_right hne128]
          rw [hmlo, hmhi, ← bv64_shl_sub64_lt128 hge64 hmw_le128 hne128]; exact hm_r
        · refine wp_ar_st64 24 hms7 (r1Pre.set_mlo_toBytes _) rfl fun _ hma => ?_; c0_hfast_nogrp
          refine wp_ar_st64 32 hma ((r1Pre.set_mlo _).set_mhi_toBytes _) rfl fun _ hm_r => ?_
          c0_hfast; apply hJ0; have heq64 : mw = 64#32 := ‹mw = 64›
          have hmlo : mlo = ~~~0#64 := by dsimp only [mlo]; rw [heq64]; decide
          have hmhi : mhi = 0#64 := by dsimp only [mhi]; rw [heq64]; decide
          rw [hmlo, hmhi]; exact hm_r
        · refine wp_ar_st64 24 hms7 (r1Pre.set_mlo_toBytes _) rfl fun _ hma => ?_; c0_hfast_nogrp
          refine wp_ar_st64 32 hma ((r1Pre.set_mlo _).set_mhi_toBytes _) rfl fun _ hm_r => ?_
          c0_hfast; apply hJ0
          have hle64 : mw.toNat ≤ (64 : BitVec 32).toNat :=
            Nat.le_of_not_lt ‹¬ BitVec.toNat 64 < mw.toNat›
          have hlt64 : mw.toNat < 64 :=
            Nat.lt_of_le_of_ne hle64 (fun h => ‹¬ mw = 64› (BitVec.eq_of_toNat_eq h))
          have hmlo : mlo = (1#64 <<< mw.setWidth 64) - 1#64 :=
            ite_eq_right fun h => absurd h (Nat.not_le.mpr hlt64)
          have hmhi : mhi = 0#64 := ite_eq_right fun h => absurd h (Nat.not_le.mpr hlt64)
          rw [hmlo, hmhi, ← bv64_shl_setWidth_lt64 hlt64]; exact hm_r
  · intro Jmw hJmw; c0_hfast_nogrp
    · refine wp_ar_ld32 624 hm10 r0.slice_I rfl ?_; c0_hfast_nogrp
      · exact hfail9
      · refine wp_ar_ld32 632 hm10 r0.slice_O rfl ?_; c0_hfast_nogrp
        all_goals try exact hfail9
        have h2eq : h2 = 2#32 := ‹h2 = 2›
        have h4ge2 : (2 : BitVec 32).toNat ≤ h4.toNat :=
          Nat.le_of_not_lt ‹¬ h4.toNat < BitVec.toNat 2›
        refine hJmw _ _ ⟨rfl, fun h => absurd h2eq h, ‹h3 = r0.I›,
          by rw [ite_eq_left h2eq]
             exact ⟨u32_and1_even ‹(h4 &&& 1) = 0›, h4ge2,
               u32_shr1_le128 (by rw [BitVec.lt_def]; exact ‹¬ BitVec.toNat 128 < _›)⟩,
          ‹h4 = r0.O›, by rw [ite_eq_left h2eq]; exact FC.Ext.bv32_ushr1_toNat h4⟩
    · refine wp_ar_ld32 624 hm10 r0.slice_I rfl ?_; c0_hfast_nogrp
      all_goals try exact hfail9
      refine wp_ar_ld32 632 hm10 r0.slice_O rfl ?_; c0_hfast_nogrp
      all_goals try exact hfail9
      have h2ne : h2 ≠ 2#32 := ‹¬ h2 = 2›
      have h3ge2 : (2 : BitVec 32).toNat ≤ h3.toNat :=
        Nat.le_of_not_lt ‹¬ h3.toNat < BitVec.toNat 2›
      have h4ge1 : (1 : BitVec 32).toNat ≤ h4.toNat :=
        Nat.le_of_not_lt ‹¬ h4.toNat < BitVec.toNat 1›
      have h4le : h4.toNat ≤ (128 : BitVec 32).toNat :=
        Nat.le_of_not_lt ‹¬ BitVec.toNat 128 < h4.toNat›
      exact hJmw _ _ ⟨rfl, fun _ => ⟨u32_and1_even ‹(h3 &&& 1) = 0›, h3ge2⟩, ‹h3 = r0.I›,
        by rw [ite_eq_right (fun h => absurd h h2ne)]; exact ⟨h4ge1, h4le⟩,
        ‹h4 = r0.O›, by rw [ite_eq_right (fun h => absurd h h2ne)]⟩

private theorem art_nw_step {Γ : LeanQbe.T.Env} (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (hP : ArtPreOk cx art art_len s g aig olit artBytes R Q) {rBase : ArCtx} {k : Nat} {X : XPost}
    {m : Mem 64} {t : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hk_lt : k + 1 < 2 ^ 64)
    (hr_art : rBase.art = art) (hr_w : rBase.w = s.w) (hr_wl : rBase.wlen = s.wlen)
    (hnw_le : 4 * rBase.nw.toNat ≤ artBytes.length)
    (hm : (bytes cx (rBase.set_pos (BitVec.ofNat 64 k)).toBytes ⋆
      (bytes art artBytes ⋆ artFramePre s aig olit R)) m)
    (hk : ∀ (v : BitVec 32) (m' : Mem 64),
      k < rBase.nw.toNat → v = BitVec.ofNat 32 (wordAt artBytes k) →
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (k + 1))).toBytes ⋆
        (bytes art artBytes ⋆ artFramePre s aig olit R)) m' →
      wp Γ Q X (t (true, v, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [.bool, i32]) "ar_next_word" (Arg.var cx, ())
      fun res => Expr.jnz (Arg.var res.1) (t res) (Expr.ret (Arg.imm false, ()))) m := by
  have hm' : (bytes cx (rBase.set_pos (BitVec.ofNat 64 k)).toBytes ⋆
      (bytes (rBase.set_pos (BitVec.ofNat 64 k)).art artBytes ⋆ artFramePre s aig olit R)) m := by
    change (bytes _ _ ⋆ (bytes rBase.art _ ⋆ _)) m; rwa [hr_art]
  refine wp_call_of_spec _ _ (wp_ar_next_word_bytes (r := rBase.set_pos (BitVec.ofNat 64 k))
    hNW hk_lt rfl (by change rBase.art.toNat + _ < _; rw [hr_art]; exact hP.2.2.2.2.2.2.2)
    hnw_le hm' ?_)
  rintro (_ | _) v m' ht hf <;> rw [wp_jnz]
  · refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [wp_ret]
    have hm_f := (hf rfl).2; change (bytes _ _ ⋆ (bytes rBase.art _ ⋆ _)) m' at hm_f
    rw [hr_art] at hm_f
    exact art_pre_fail_bytes hP (rBase.set_pos (BitVec.ofNat 64 k)) hr_w hr_wl m' hm_f
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    obtain ⟨hlt, hv, hm1⟩ := ht rfl; rw [arCtx_set_pos_set_pos] at hm1
    change (bytes _ _ ⋆ (bytes rBase.art _ ⋆ _)) m' at hm1; rw [hr_art] at hm1
    exact hk v m' hlt hv hm1

private theorem art_entry_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (hP : ArtPreOk cx art art_len s g aig olit artBytes R Q) {m : Mem 64} {X : XPost}
    (hm : (bytes cx s.toArCtx.toBytes ⋆ (bytes art artBytes ⋆ artFramePre s aig olit R)) m) :
    Func.wp Γ ar_parse_art_header_and_tables_body (cx, art, art_len, ⟨⟩) m Q X := by
  let rInit := s.toArCtx
  have hrInit_w : rInit.w = s.w := rfl
  have hrInit_wl : rInit.wlen = s.wlen := rfl
  refine FC.Ext.func_wp_eq (artEntrySlice_eq cx art art_len) ?_
  refine wp_slice_k (k0 := artHdrChkExpr cx) rfl fun kNext hkNext => ?_
  unfold artEntrySlice; c0_hfast_nogrp
  · exact art_pre_fail_bytes hP rInit hrInit_w hrInit_wl m hm
  · have h4nw : 4 * (art_len >>> 2).toNat = artBytes.length := by
      rw [← hP.2.2.2.2.2.2.1]; exact u64_and3_shr2 ‹art_len &&& 3 = 0›
    refine wp_ar_st64 64 hm (rInit.set_art_toBytes art) rfl fun _ hms1 => ?_; c0_hfast_nogrp
    refine wp_ar_st64 72 hms1 ((rInit.set_art art).set_nw_toBytes (art_len >>> 2)) rfl
      fun _ hms2 => ?_; c0_hfast_nogrp
    let rBase : ArCtx := (rInit.set_art art).set_nw (art_len >>> 2)
    refine wp_ar_st64 80 hms2 (rBase.set_pos_toBytes 0#64) rfl fun _ hm0 => ?_
    have hr_art : rBase.art = art := rfl
    have hnw_le : 4 * rBase.nw.toNat ≤ artBytes.length := Nat.le_of_eq h4nw
    refine art_nw_step hNW hP (k := 0) (by decide) hr_art rfl rfl hnw_le hm0 fun h0 _ _ _ hm1 => ?_
    refine art_nw_step hNW hP (k := 1) (by decide) hr_art rfl rfl hnw_le hm1 fun h1 _ _ _ hm2 => ?_
    refine art_nw_step hNW hP (k := 2) (by decide) hr_art rfl rfl hnw_le hm2 fun h2 _ _ w2 m3 => ?_
    refine art_nw_step hNW hP (k := 3) (by decide) hr_art rfl rfl hnw_le m3 fun h3 _ _ _ hm4 => ?_
    refine art_nw_step hNW hP (k := 4) (by decide) hr_art rfl rfl hnw_le hm4 fun h4 _ _ _ hm5 => ?_
    refine art_nw_step hNW hP (k := 5) (by decide) hr_art rfl rfl hnw_le hm5 fun h5 _ _ _ hm6 => ?_
    refine art_nw_step hNW hP (k := 6) (by decide) hr_art rfl rfl hnw_le hm6 fun h6 _ _ _ hm7 => ?_
    refine art_nw_step hNW hP (k := 7) (by decide) hr_art rfl rfl hnw_le hm7 fun h7 _ _ _ hm8 => ?_
    refine art_nw_step hNW hP (k := 8) (by decide) hr_art rfl rfl hnw_le hm8 fun h8 _ _ _ hm9 => ?_
    refine art_nw_step hNW hP (k := 9) (by decide) hr_art rfl rfl hnw_le hm9 fun h9 _ gt _ m10 => ?_
    have hr0_eq : rBase.set_pos (BitVec.ofNat 64 (9 + 1)) = (artMkS0 art art_len s).toArCtx := rfl
    rw [hr0_eq] at m10; rw [hkNext]
    exact art_hdr_chk_wp Γ hNW hAlloc hP true h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h4nw gt w2 m10

end Phases

private theorem ar_parse_art_header_and_tables_wp_core (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (cx art art_len : BitVec 64) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
    (artBytes : List UInt8) (R : Mem 64 → Prop)
    (hwpos : 0 < s.w.toNat) (hfit : s.w.toNat + s.wlen.toNat < 2 ^ 64)
    (htop_pre : s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length)
    (htop_le : s.top.toNat ≤ s.wlen.toNat) (haig_ptr : s.aig = s.w + 776#64)
    (hol_ptr : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)))
    (hrep : AigRep g aig olit) (hM_le : g.M ≤ 0x3FFFFFF0)
    (hM_eq : s.M.toNat = g.M) (hI_eq : s.I.toNat = g.I)
    (hA_eq : s.A.toNat = g.ands.length) (hO_eq : s.O.toNat = g.outs.length)
    (hrn0 : s.rs_n = 0#32) (hrpt0 : s.rs_ptop = 0#64)
    (hrc0 : s.rs_cap = 0#32) (hrpc0 : s.rs_pcap = 0#64)
    (hart_len : art_len.toNat = artBytes.length)
    (hart_fit : art.toNat + artBytes.length < 2 ^ 64)
    (hm : (arCtxMem cx s ⋆ array64 s.aig aig ⋆ array (t := i32) s.olit olit ⋆
      region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ bytes art artBytes ⋆ R) m)
    (hQ : ArtQSpec cx art s g aig olit artBytes R Q) :
    Func.wp Γ ar_parse_art_header_and_tables_body (cx, art, art_len, ⟨⟩) m Q X := by
  have hm0 : (arCtxMem cx s ⋆ (bytes art artBytes ⋆ artFramePre s aig olit R)) m := by
    dsimp only [artFramePre]; fperm hm
  have hP : ArtPreOk cx art art_len s g aig olit artBytes R Q :=
    ⟨hQ, ⟨⟨⟨arCtxMem_lengths hm0, hwpos⟩, ⟨hfit, htop_pre⟩⟩,
     ⟨⟨htop_le, ⟨haig_ptr, hol_ptr⟩⟩,
      ⟨⟨hrep, hM_le⟩, ⟨⟨hM_eq, hI_eq, hA_eq, hO_eq⟩, ⟨hrn0, hrpt0, hrc0, hrpc0⟩,
        hart_len, hart_fit⟩⟩⟩⟩⟩
  exact art_entry_wp Γ hNW hAlloc hP (arCtxMem_to_bytes_step hm0)

/-- WP soundness proof for `ar_parse_art_header_and_tables` against
`arParseArtHeaderAndTablesSpec`. -/
public theorem ar_parse_art_header_and_tables_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (hAlloc : Γ.Has "ar_aalloc" arAallocSpec) :
    ∀ xs m Q X, arParseArtHeaderAndTablesSpec xs m Q X →
      Func.wp Γ ar_parse_art_header_and_tables_body xs m Q X := by
  intro xs m Q X hSpec
  have hxs : xs = (xs.1, xs.2.1, xs.2.2.1, ()) := rfl
  rw [hxs]
  exact
    hSpec.elim fun s e1 => e1.elim fun g e2 => e2.elim fun aig e3 =>
    e3.elim fun olit e4 => e4.elim fun artBytes e5 => e5.elim fun R a0 =>
    let a1 := a0.2; let a2 := a1.2; let a3 := a2.2; let a4 := a3.2
    let a5 := a4.2; let a6 := a5.2; let a7 := a6.2; let a8 := a7.2
    let a9 := a8.2; let a10 := a9.2; let a11 := a10.2; let a12 := a11.2
    let a13 := a12.2; let a14 := a13.2; let a15 := a14.2; let a16 := a15.2
    let a17 := a16.2; let a18 := a17.2
    ar_parse_art_header_and_tables_wp_core Γ hNW hAlloc xs.1 xs.2.1 xs.2.2.1 m Q X
      s g aig olit artBytes R a0.1 a1.1 a2.1 a3.1 a4.1 a5.1 a6.1 a7.1
      a8.1 a9.1 a10.1 a11.1 a12.1 a13.1 a14.1 a15.1 a16.1 a17.1 a18.1 a18.2

end LeanQbe.T.Examples.Arisca.Proofs.Parse
