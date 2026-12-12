/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_collect_and_sort
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.C0Ast

/-!
# WP Soundness Proof for `kissat_forward_collect_and_sort`
(`Proofs.Forward.kissat_forward_collect_and_sort`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib.C0Ast.Tup

/-! ## 1. Lightweight Stepping Combinators & Pure Helpers -/

private theorem sep_2of2 {A B : Mem 64 → Prop} : (A ⋆ B) = (B ⋆ A) := by ac_rfl
private theorem sep_1of3 {A B C : Mem 64 → Prop} : (A ⋆ B ⋆ C) = (A ⋆ (B ⋆ C)) := by ac_rfl
private theorem sep_2of3 {A B C : Mem 64 → Prop} : (A ⋆ B ⋆ C) = (B ⋆ (A ⋆ C)) := by ac_rfl
private theorem sep_1of4 {A B C D : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D) = (A ⋆ (B ⋆ C ⋆ D)) := by ac_rfl
private theorem sep_2of4 {A B C D : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D) = (B ⋆ (A ⋆ C ⋆ D)) := by ac_rfl
private theorem sep_3of4 {A B C D : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D) = (C ⋆ (A ⋆ B ⋆ D)) := by ac_rfl
private theorem sep_1of8 {A B C D E F G H : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) = (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H)) := by ac_rfl
private theorem sep8_4 {A B C D E F G H : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) = (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ G ⋆ H)) := by ac_rfl
private theorem sep8_5 {A B C D E F G H : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) = (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F ⋆ G ⋆ H)) := by ac_rfl
private theorem sep8_next {A B C D E F G H : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) = (A ⋆ D ⋆ G ⋆ (B ⋆ C ⋆ E ⋆ F ⋆ H)) := by ac_rfl
private theorem sep8_mark {A B C D E F G H : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) = (A ⋆ D ⋆ B ⋆ C ⋆ G ⋆ (E ⋆ F ⋆ H)) := by ac_rfl
private theorem sep_rot2_r {A B C : Mem 64 → Prop} : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by ac_rfl
private theorem sep8_dec {A D B C' G E F H : Mem 64 → Prop} :
    (A ⋆ D ⋆ B ⋆ C' ⋆ G ⋆ (E ⋆ F ⋆ H)) = (A ⋆ G ⋆ (B ⋆ C' ⋆ D ⋆ E ⋆ F ⋆ H)) := by ac_rfl
private theorem sep8_ret {A G B C' D E F H : Mem 64 → Prop} :
    (A ⋆ G ⋆ (B ⋆ C' ⋆ D ⋆ E ⋆ F ⋆ H)) = (D ⋆ (A ⋆ (B ⋆ C' ⋆ E ⋆ F ⋆ G ⋆ H))) := by ac_rfl
private theorem sep8_unret {D A B C' E F G H : Mem 64 → Prop} :
    (A ⋆ (D ⋆ (B ⋆ C' ⋆ E ⋆ F ⋆ G ⋆ H))) = (A ⋆ B ⋆ C' ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) := by ac_rfl
private theorem sep8_scan {A B C D E F G H : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) = (D ⋆ B ⋆ C ⋆ (A ⋆ E ⋆ F ⋆ G ⋆ H)) := by ac_rfl
private theorem sep8_p2 {A B C D E F G H : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) = (D ⋆ E ⋆ F ⋆ (A ⋆ B ⋆ C ⋆ G ⋆ H)) := by ac_rfl
private theorem sep_2_to_4 {A B C D : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D) = (B ⋆ C ⋆ (A ⋆ D)) := by ac_rfl

private theorem bv64_add1_lt32 {i : BitVec 64} (h : i.toNat < 2 ^ 32) :
    (i + 1#64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add]; change (i.toNat + 1) % 2 ^ 64 = _; omega

private theorem bv32_add1_lt {k sz : BitVec 32} (h : k.toNat < sz.toNat) :
    (k + 1#32).toNat = k.toNat + 1 := by
  have := sz.isLt; rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 32 = _; omega

private theorem nat_sub_succ_lt {n i : Nat} (h : i < n) : n - (i + 1) < n - i := by omega
private theorem nat_sub_lt_of_gt {n a b : Nat} (h1 : a < b) (h2 : b ≤ n) : n - b < n - a := by
  omega
private theorem half_add_lt {len i : Nat} (h : i < len / 2) : len / 2 + i < len := by omega
private theorem lt60_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 60 :=
  Nat.lt_trans h (by decide)
private theorem add_lt64_of_lt32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a + b < 2 ^ 64 := by omega
private theorem bv64_add_no_ovf {a b : BitVec 64} (ha : a.toNat < 2 ^ 32)
    (hb : b.toNat < 2 ^ 32) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (add_lt64_of_lt32 ha hb)]

private theorem cs_wp_hdr_48 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Expr Val Cont rs} (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k h.arena_len) m) :
    wp Γ Q X (qA64 (Arg.var hp) (Arg.imm 48) fun p => Expr.load i64 (Arg.var p.1) k) m := by
  sym => fsteps_nogrp; ftactic => exact hk

private theorem cs_wp_hdr_928 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Expr Val Cont rs} (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k h.scratch_cap) m) :
    wp Γ Q X (qA64 (Arg.var hp) (Arg.imm 928) fun p => Expr.load i64 (Arg.var p.1) k) m := by
  sym => fsteps_nogrp; ftactic => exact hk

private theorem cs_wp_hdr_920 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Expr Val Cont rs} (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k h.scratch_buf) m) :
    wp Γ Q X (qA64 (Arg.var hp) (Arg.imm 920) fun p => Expr.load i64 (Arg.var p.1) k) m := by
  sym => fsteps_nogrp; ftactic => exact hk

private theorem cs_wp_hdr_ag_bump {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64}
    (sz : BitVec 32) {cont : Expr Val Cont rs} (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq ((h.set_arena_garbage (h.arena_garbage + 3#64 + sz.setWidth 64)).At hp) ⋆ R)
      m' → wp Γ Q X cont m') :
    wp Γ Q X (qA64 (Arg.var hp) (Arg.imm 472) fun p4 =>
      Expr.load i64 (Arg.var p4.1) fun ag0 =>
      qA64 (Arg.var ag0) (Arg.imm 3) fun p5 =>
      qZ32 (Arg.var sz) fun p6 =>
      qA64 (Arg.var p5.1) (Arg.var p6.1) fun p7 =>
      qA64 (Arg.var hp) (Arg.imm 472) fun p8 =>
      Expr.store (t := i64) (Arg.var p7.1) (Arg.var p8.1) cont) m := by
  sym => fsteps_nogrp; ftactic => exact hk _ (by framecalc)

private theorem cs_wp_qC64_ugt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i64) (e1 e2 : Expr Val Cont rs)
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e1 m)
    (hF : ¬ b.val.toNat < a.val.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (qC64 .ugt a b fun p => Expr.jnz (Arg.var p.1) e1 e2) m := by
  rw [wp_let]
  exact wp_jnz_decide (b.val.toNat < a.val.toNat)
    (by cases a <;> cases b <;> simp [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult]) hT hF

private theorem cs_wp_qC64_uge {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i64) (e1 e2 : Expr Val Cont rs)
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e1 m)
    (hF : ¬ b.val.toNat ≤ a.val.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (qC64 .uge a b fun p => Expr.jnz (Arg.var p.1) e1 e2) m := by
  rw [wp_let]
  exact wp_jnz_decide (b.val.toNat ≤ a.val.toNat)
    (by cases a <;> cases b <;> simp [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule]) hT hF

private theorem cs_wp_qA64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont rs) :
    wp Γ Q X (qA64 a b k) m = wp Γ Q X (k (a.val + b.val, ())) m := wp_let _ _

private theorem cs_wp_qM64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont rs) :
    wp Γ Q X (qM64 a b k) m = wp Γ Q X (k (a.val * b.val, ())) m := wp_let _ _

private theorem cs_wp_qZ32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Arg Val i32) (k : Tup Val [i64] → Expr Val Cont rs) :
    wp Γ Q X (qZ32 a k) m = wp Γ Q X (k (a.val.setWidth 64, ())) m := wp_let _ _

private theorem cs_wp_qT32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Arg Val i64) (k : Tup Val [i32] → Expr Val Cont rs) :
    wp Γ Q X (qT32 a k) m = wp Γ Q X (k (a.val.setWidth 32, ())) m := wp_let _ _

private theorem cs_wp_qA32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont rs) :
    wp Γ Q X (qA32 a b k) m = wp Γ Q X (k (a.val + b.val, ())) m := wp_let _ _

private theorem cs_wp_and32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont rs) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.and i32) (a, b, ())) k) m =
      wp Γ Q X (k (a.val &&& b.val, ())) m := wp_let _ _

private theorem cs_wp_or32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont rs) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.or i32) (a, b, ())) k) m =
      wp Γ Q X (k (a.val ||| b.val, ())) m := wp_let _ _

private theorem cs_wp_not32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont rs) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.not i32) (a, ())) k) m =
      wp Γ Q X (k (~~~a.val, ())) m := wp_let _ _

private theorem cs_wp_lshr32_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont rs) :
    wp Γ Q X (Expr.let_ (Op.mk (.lshr i32) (a, Arg.imm 1, ())) k) m =
      wp Γ Q X (k (a.val >>> (1 : Nat), ())) m := wp_let _ _

private theorem cs_wp_tr8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Arg Val i32) (k : Tup Val [i8] → Expr Val Cont rs) :
    wp Γ Q X (Expr.let_ (Op.mk (.trunc 32 8) (a, ())) k) m =
      wp Γ Q X (k (a.val.setWidth 8, ())) m := wp_let _ _

private theorem cs_wp_sx8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Arg Val i8) (k : Tup Val [i32] → Expr Val Cont rs) :
    wp Γ Q X (Expr.let_ (Op.mk (.sext 8 32) (a, ())) k) m =
      wp Γ Q X (k (a.val.signExtend 32, ())) m := wp_let _ _

private theorem cs_wp_load_i32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (idx : BitVec 64) {k : Val i32 → Expr Val Cont rs}
    (h : idx.toNat < xs.length) (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'h)) m) :
    wp Γ Q X (qM64 (Arg.var idx) (Arg.imm 4) fun p =>
      qA64 (Arg.var ptr) (Arg.var p.1) fun a => Expr.load i32 (Arg.var a.1) k) m := by
  sym => fsteps_nogrp; ftactic => exact hk

private theorem cs_wp_store_i32_raw {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (idx : BitVec 64) (val : Arg Val i32) {cont : Expr Val Cont rs}
    (h : idx.toNat < xs.length) (_h60 : idx.toNat < 2 ^ 60)
    (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) ptr (xs.set idx.toNat val.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (Expr.store (t := i32) val (Arg.var (ptr + idx * 4#64)) cont) m := by
  cases val <;>
    (dsimp only [Arg.val] at hk; sym => fsteps_nogrp; ftactic => exact hk _ (by framecalc))

private theorem cs_wp_store_i32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (idx : BitVec 64) (val : Arg Val i32) {cont : Expr Val Cont rs}
    (h : idx.toNat < xs.length) (h60 : idx.toNat < 2 ^ 60)
    (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) ptr (xs.set idx.toNat val.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (qM64 (Arg.var idx) (Arg.imm 4) fun p =>
      qA64 (Arg.var ptr) (Arg.var p.1) fun a =>
        Expr.store (t := i32) val (Arg.var a.1) cont) m := by
  rw [cs_wp_qM64, cs_wp_qA64]; exact cs_wp_store_i32_raw idx val h h60 hm hk

private theorem cs_wp_load_i8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (idx : BitVec 64) {k : Val i8 → Expr Val Cont rs}
    (h : idx.toNat < xs.length) (hm : (array (t := i8) ptr xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'h)) m) :
    wp Γ Q X (qA64 (Arg.var ptr) (Arg.var idx) fun a => Expr.load i8 (Arg.var a.1) k) m := by
  sym => fsteps_nogrp; ftactic => exact hk

private theorem cs_wp_qC64_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i64) (e1 e2 : Expr Val Cont rs)
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e1 m)
    (hF : ¬ a.val.toNat < b.val.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (qC64 .ult a b fun p => Expr.jnz (Arg.var p.1) e1 e2) m := by
  rw [wp_let]
  exact wp_jnz_decide (a.val.toNat < b.val.toNat)
    (by cases a <;> cases b <;> simp [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult]) hT hF

private theorem cs_wp_qC64_ule {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i64) (e1 e2 : Expr Val Cont rs)
    (hT : a.val.toNat ≤ b.val.toNat → wp Γ Q X e1 m)
    (hF : ¬ a.val.toNat ≤ b.val.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (qC64 .ule a b fun p => Expr.jnz (Arg.var p.1) e1 e2) m := by
  rw [wp_let]
  exact wp_jnz_decide (a.val.toNat ≤ b.val.toNat)
    (by cases a <;> cases b <;> simp [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule]) hT hF

private theorem cs_wp_qC32_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i32) (e1 e2 : Expr Val Cont rs)
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e1 m)
    (hF : ¬ a.val.toNat < b.val.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (qC32 .ult a b fun p => Expr.jnz (Arg.var p.1) e1 e2) m := by
  rw [wp_let]
  exact wp_jnz_decide (a.val.toNat < b.val.toNat)
    (by cases a <;> cases b <;> simp [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult]) hT hF

private theorem cs_wp_qC32_ule {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i32) (e1 e2 : Expr Val Cont rs)
    (hT : a.val.toNat ≤ b.val.toNat → wp Γ Q X e1 m)
    (hF : ¬ a.val.toNat ≤ b.val.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (qC32 .ule a b fun p => Expr.jnz (Arg.var p.1) e1 e2) m := by
  rw [wp_let]
  exact wp_jnz_decide (a.val.toNat ≤ b.val.toNat)
    (by cases a <;> cases b <;> simp [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule]) hT hF

private theorem cs_wp_qC32_uge {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i32) (e1 e2 : Expr Val Cont rs)
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e1 m)
    (hF : ¬ b.val.toNat ≤ a.val.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (qC32 .uge a b fun p => Expr.jnz (Arg.var p.1) e1 e2) m := by
  rw [wp_let]
  exact wp_jnz_decide (b.val.toNat ≤ a.val.toNat)
    (by cases a <;> cases b <;> simp [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule]) hT hF

private theorem cs_wp_qC32_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i32) (e1 e2 : Expr Val Cont rs)
    (hT : a.val = b.val → wp Γ Q X e1 m)
    (hF : a.val ≠ b.val → wp Γ Q X e2 m) :
    wp Γ Q X (qC32 .eq a b fun p => Expr.jnz (Arg.var p.1) e1 e2) m := by
  rw [wp_let]
  exact wp_jnz_decide (a.val = b.val)
    (by cases a <;> cases b <;> simp [Arg.val, liftCmp, CmpOp.evalBits]) hT hF

private theorem cs_wp_qC32_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i32) (e1 e2 : Expr Val Cont rs)
    (hT : a.val ≠ b.val → wp Γ Q X e1 m)
    (hF : ¬ a.val ≠ b.val → wp Γ Q X e2 m) :
    wp Γ Q X (qC32 .ne a b fun p => Expr.jnz (Arg.var p.1) e1 e2) m := by
  rw [wp_let]
  exact wp_jnz_decide (a.val ≠ b.val)
    (by cases a <;> cases b <;> simp [Arg.val, liftCmp, CmpOp.evalBits]) hT hF

private theorem cs_wp_qC32_sgt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i32) (e1 e2 : Expr Val Cont rs)
    (hT : b.val.slt a.val = true → wp Γ Q X e1 m)
    (hF : ¬ (b.val.slt a.val = true) → wp Γ Q X e2 m) :
    wp Γ Q X (qC32 .sgt a b fun p => Expr.jnz (Arg.var p.1) e1 e2) m := by
  rw [wp_let]
  exact wp_jnz_iff (b.val.slt a.val = true)
    (by cases a <;> cases b <;> simp [Arg.val, liftCmp, CmpOp.evalBits])
    hT hF

private theorem cs_half_toNat (rc : BitVec 64) :
    (rc >>> (1 : Nat)).toNat = rc.toNat / 2 := by grind

private theorem cs_lit_lt {F_cur : List (List Nat)} {cv al : Nat} {ar : List (BitVec 32)}
    {p : BitVec 64} {k sz : BitVec 32}
    (ha : ArenaClausesInv F_cur cv al ar) (hal : al ≤ ar.length)
    (hp : p.toNat ∈ arenaClauseRefs ar al) (hng : arenaClauseGarb ar p.toNat = false)
    (hsz : arenaClauseSize ar p.toNat = sz.toNat) (hk : k.toNat < sz.toNat)
    (hidx : p.toNat + 3 + k.toNat < ar.length) :
    (ar[p.toNat + 3 + k.toNat]'hidx).toNat < 2 * cv := by
  have hwf := ha.refs_wf p.toNat hp
  have hmem : (ar[p.toNat + 3 + k.toNat]'hidx).toNat ∈ arenaClauseLits ar p.toNat := by
    rw [arenaClauseLits_mem_iff (by omega)]
    refine ⟨k.toNat, by rw [hsz]; exact hk, ?_⟩
    rw [List.getElem?_eq_getElem hidx, Option.getD_some]
  exact ha.lits_lt p.toNat hp hng _ hmem

private theorem cs_clear_sub_pres {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {p : Nat} {hdr : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hp : p ∈ arenaClauseRefs ar al) (hp_lt : p < ar.length) (hhdr : hdr = arenaHdr ar p) :
    let v' := hdr &&& ~~~0x01000000#32
    let ar' := ar.set p v'
    ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al ∧
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' al) ar' ∧
    arenaClauseGarb ar' p = arenaClauseGarb ar p ∧
    arenaClauseSize ar' p = arenaClauseSize ar p ∧
    v' = arenaHdr ar' p := by
  intro v' ar'
  have hcb := fwd_bit24_clear_pres hdr
  have hgb : (v' &&& 0x00080000#32) = (arenaHdr ar p &&& 0x00080000#32) := by
    rw [← hhdr]; exact hcb.1
  have hsh : (v' &&& 0x00800000#32) = (arenaHdr ar p &&& 0x00800000#32) := by
    rw [← hhdr]; exact hcb.2
  have hu := arenaClausesInv_update_hdr_pres hal ha hp hgb hsh
  have hnd' := arenaVarsNodup_update_hdr_pres hal ha hnd hp hgb hsh
  have hgb_eq : ((ar'[p]?.getD 0#32 &&& 0x00080000#32) != 0#32) =
      ((ar[p]?.getD 0#32 &&& 0x00080000#32) != 0#32) := by
    dsimp only [ar']; rw [List.getElem?_set_self hp_lt, Option.getD_some, hgb]; unfold arenaHdr; rfl
  have hsrch' := arenaLargeSrchOk_set_hdr_pres ha hp hsrch hu.2.1
    (fun _ hne => List.getElem?_set_ne hne.symm) hgb_eq
  have hper := hu.2.2 p hp
  have hh' : v' = arenaHdr ar' p := by
    unfold arenaHdr; dsimp only [ar']; rw [List.getElem?_set_self hp_lt, Option.getD_some]
  exact ⟨hu.1, hnd', hu.2.1, hsrch', hper.1, hper.2.1, hh'⟩

private theorem cs_mark_garb_pres {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {p : Nat} {hdr : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hp : p ∈ arenaClauseRefs ar al) (hhdr : hdr = arenaHdr ar p) :
    let ar' := ar.set p (hdr ||| 0x00080000#32)
    ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al ∧
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' al) ar' := by
  subst hhdr
  have hm := arenaClausesInv_markGarb hal ha hp
  exact ⟨hm.2.1, hm.2.2.1 hnd, hm.1, arenaLargeSrchOk_markGarb hal ha hp hsrch⟩

private theorem cs_push_rr_refs {refs : List Nat} {rr : List (BitVec 32)} {ncand p : BitVec 64}
    (hrr : ∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ refs)
    (hnc_lt : ncand.toNat < rr.length) (hnc1 : (ncand + 1#64).toNat = ncand.toNat + 1)
    (hp32 : (p.setWidth 32).toNat = p.toNat) (hp_mem : p.toNat ∈ refs) :
    ∀ i < (ncand + 1#64).toNat,
      ((rr.set ncand.toNat (p.setWidth 32))[i]?.getD 0#32).toNat ∈ refs := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hnc1 ▸ hi)) with h | h
  · rw [List.getElem?_set_ne (by omega)]; exact hrr i h
  · subst h; rw [List.getElem?_set_self hnc_lt, Option.getD_some, hp32]; exact hp_mem

private theorem cs_hist_step_refs {refs : List Nat} {rr0 rr : List (BitVec 32)}
    {half ncand i : Nat} (hi_lt : i < ncand) (hnc_le : ncand ≤ half)
    (hi_rr : i < rr.length) (hhi_rr : half + i < rr.length)
    (hrr0 : ∀ k < ncand, (rr0[k]?.getD 0#32).toNat ∈ refs)
    (hlo : ∀ k < ncand, rr[k]? = rr0[k]?)
    (hhi : ∀ k < i, (rr[half + k]?.getD 0#32).toNat ∈ refs) :
    let cr := rr[i]'hi_rr
    let rr' := rr.set (half + i) cr
    cr.toNat ∈ refs ∧
    (∀ k < ncand, rr'[k]? = rr0[k]?) ∧
    (∀ k < i + 1, (rr'[half + k]?.getD 0#32).toNat ∈ refs) := by
  intro cr rr'
  have hcr : cr.toNat ∈ refs := by
    have h0 := hrr0 i hi_lt
    rwa [← hlo i hi_lt, List.getElem?_eq_getElem hi_rr, Option.getD_some] at h0
  refine ⟨hcr, fun k hk => by
    dsimp only [rr']; rw [List.getElem?_set_ne (by omega)]; exact hlo k hk,
    fun k hk => by
    dsimp only [rr']
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | h
    · rw [List.getElem?_set_ne (by omega)]; exact hhi k h
    · subst h; rw [List.getElem?_set_self hhi_rr, Option.getD_some]; exact hcr⟩

private theorem cs_scatter_step_refs {refs : List Nat} {rr0 rr : List (BitVec 32)}
    {half ncand pos : Nat} {cr : BitVec 32}
    (hpos : pos < ncand) (hnc_le : ncand ≤ half) (hhi_rr : half + pos < rr.length)
    (hcr : cr.toNat ∈ refs)
    (hlo : ∀ k < ncand, rr[k]? = rr0[k]?)
    (hhi : ∀ k < ncand, (rr[half + k]?.getD 0#32).toNat ∈ refs) :
    let rr' := rr.set (half + pos) cr
    (∀ k < ncand, rr'[k]? = rr0[k]?) ∧
    (∀ k < ncand, (rr'[half + k]?.getD 0#32).toNat ∈ refs) := by
  intro rr'
  refine ⟨fun k hk => by dsimp only [rr']; rw [List.getElem?_set_ne (by omega)]; exact hlo k hk,
    fun k hk => by
    dsimp only [rr']
    by_cases hke : k = pos
    · subst hke; rw [List.getElem?_set_self hhi_rr, Option.getD_some]; exact hcr
    · rw [List.getElem?_set_ne (by omega)]; exact hhi k hk⟩

private theorem cs_copy_step_eq {rr4 rr5 : List (BitVec 32)}
    {half ncand i : Nat} (hi_lt : i < ncand) (hnc_le : ncand ≤ half)
    (hi_rr : i < rr5.length) (hhi_rr : half + i < rr5.length)
    (hlo : ∀ k < i, rr5[k]? = rr4[half + k]?)
    (hhi : ∀ k < ncand, rr5[half + k]? = rr4[half + k]?) :
    let rr' := rr5.set i (rr5[half + i]'hhi_rr)
    (∀ k < i + 1, rr'[k]? = rr4[half + k]?) ∧
    (∀ k < ncand, rr'[half + k]? = rr4[half + k]?) := by
  intro rr'
  refine ⟨fun k hk => by
    dsimp only [rr']
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | h
    · rw [List.getElem?_set_ne (by omega)]; exact hlo k h
    · subst h
      rw [List.getElem?_set_self hi_rr, ← List.getElem?_eq_getElem hhi_rr]
      exact hhi k hi_lt,
    fun k hk => by dsimp only [rr']; rw [List.getElem?_set_ne (by omega)]; exact hhi k hk⟩

private noncomputable def csH (h : FullHdr) (ni nr : BitVec 64) : FullHdr :=
  { h with num_irred := ni, num_redundant := nr }

@[simp] private theorem csH_max_vars (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).max_vars = h.max_vars := rfl
@[simp] private theorem csH_cur_vars (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).cur_vars = h.cur_vars := rfl
@[simp] private theorem csH_arena_cap (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).arena_cap = h.arena_cap := rfl
@[simp] private theorem csH_arena_len (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).arena_len = h.arena_len := rfl
@[simp] private theorem csH_red_cap (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).red_cap = h.red_cap := rfl
@[simp] private theorem csH_scratch_cap (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).scratch_cap = h.scratch_cap := rfl
@[simp] private theorem csH_values (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).values = h.values := rfl
@[simp] private theorem csH_flags (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).flags = h.flags := rfl
@[simp] private theorem csH_arena (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).arena = h.arena := rfl
@[simp] private theorem csH_red_refs (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).red_refs = h.red_refs := rfl
@[simp] private theorem csH_scratch_buf (h : FullHdr) (ni nr : BitVec 64) :
    (csH h ni nr).scratch_buf = h.scratch_buf := rfl

private abbrev CsMem (F : FwdExtraFrame) (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl : List (BitVec 32)) (R : Mem 64 → Prop)
    (ag : BitVec 64) (ar rr scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  (Eq ((h.set_arena_garbage ag).At hp) ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr ⋆ F hp h ⋆ R) m

private abbrev CsMem1 (F : FwdExtraFrame) (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl : List (BitVec 32)) (R : Mem 64 → Prop)
    (ag ni nr : BitVec 64) (ar rr scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  (Eq (((csH h ni nr).set_arena_garbage ag).At hp) ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr ⋆ F hp h ⋆ R) m

private theorem cs_hdrFrame_ag (h : FullHdr) (ag : BitVec 64) :
    DenseHdrFrame h (h.set_arena_garbage ag) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem csH_frame_ag (h : FullHdr) (ni nr ag : BitVec 64) :
    DenseHdrFrame h ((csH h ni nr).set_arena_garbage ag) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem csH_fin (h : FullHdr) (ag ni nr : BitVec 64) :
    ((h.set_arena_garbage ag).set_num_irred ni).set_num_redundant nr =
      (csH h ni nr).set_arena_garbage ag := rfl

private theorem csH_decClauseCount (h : FullHdr) (ni nr ag : BitVec 64) (chdr : BitVec 32) :
    let hc := decClauseCountHdr ((csH h ni nr).set_arena_garbage ag) chdr
    hc = (csH h hc.num_irred hc.num_redundant).set_arena_garbage ag := by
  dsimp only; unfold decClauseCountHdr
  split <;> (try split) <;> (try split) <;> rfl

/-! ## 2. Phase 2 Bucket-Sort Sub-Proofs (`cs_p2_loop1_wp` .. `cs_p2_loop5_wp`, `cs_phase2_wp`) -/

private noncomputable def csP2Loop1Ast (scrPtr : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p =>
    qC64 .ule (Arg.var p.1) (Arg.imm 1000) fun p1 => Expr.jnz (Arg.var p1.1)
      (qM64 (Arg.var p.1) (Arg.imm 4) fun p2 =>
      qA64 (Arg.var scrPtr) (Arg.var p2.1) fun p3 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p3.1)
        (qA64 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js1.1 (Arg.var p.1, ())))
      cont) Blocks.nil)
    fun Js1 => Expr.jump Js1.1 (Arg.imm 0, ())

private noncomputable def csP2HistBucketAst (scrPtr : BitVec 64) (ld2 : BitVec 32)
    (Jj : Cont []) : Expr Val Cont [i64] :=
  qC32 .ule (Arg.var ld2) (Arg.imm 1000) fun p => Expr.jnz (Arg.var p.1)
    (qZ32 (Arg.var ld2) fun p => qM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    qA64 (Arg.var scrPtr) (Arg.var p.1) fun p =>
    qZ32 (Arg.var ld2) fun p12 => qM64 (Arg.var p12.1) (Arg.imm 4) fun p13 =>
    qA64 (Arg.var scrPtr) (Arg.var p13.1) fun p14 =>
    Expr.load i32 (Arg.var p14.1) fun ld3 => qA32 (Arg.var ld3) (Arg.imm 1) fun p15 =>
    Expr.store (Arg.var p15.1) (Arg.var p.1) (Expr.jump Jj ()))
    (Expr.jump Jj ())

private noncomputable def csP2Loop2Ast (arPtr rrPtr scrPtr half ncand : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js2 => Blocks.cons (fun p =>
    qC64 .ult (Arg.var p.1) (Arg.var ncand) fun p2 => Expr.jnz (Arg.var p2.1)
      (qM64 (Arg.var p.1) (Arg.imm 4) fun p3 =>
      qA64 (Arg.var rrPtr) (Arg.var p3.1) fun p4 => Expr.load i32 (Arg.var p4.1) fun ld1 =>
      qA64 (Arg.var half) (Arg.var p.1) fun p5 => qM64 (Arg.var p5.1) (Arg.imm 4) fun p6 =>
      qA64 (Arg.var rrPtr) (Arg.var p6.1) fun p7 => Expr.store (Arg.var ld1) (Arg.var p7.1)
        (qZ32 (Arg.var ld1) fun p8 => qA64 (Arg.var p8.1) (Arg.imm 2) fun p9 =>
        qM64 (Arg.var p9.1) (Arg.imm 4) fun p10 =>
        qA64 (Arg.var arPtr) (Arg.var p10.1) fun p11 =>
        Expr.load i32 (Arg.var p11.1) fun ld2 =>
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          qA64 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js2.1 (Arg.var p.1, ()))
          Blocks.nil) fun Jj =>
        csP2HistBucketAst scrPtr ld2 Jj.1))
      cont) Blocks.nil)
    fun Js2 => Expr.jump Js2.1 (Arg.imm 0, ())

private noncomputable def csP2Loop3Ast (scrPtr : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i32]]) (fun Js3 => Blocks.cons (fun p =>
    qC64 .ule (Arg.var p.1) (Arg.imm 1000) fun p3 => Expr.jnz (Arg.var p3.1)
      (qM64 (Arg.var p.1) (Arg.imm 4) fun p4 =>
      qA64 (Arg.var scrPtr) (Arg.var p4.1) fun p5 =>
      Expr.load i32 (Arg.var p5.1) fun ld1 =>
      qM64 (Arg.var p.1) (Arg.imm 4) fun p6 =>
      qA64 (Arg.var scrPtr) (Arg.var p6.1) fun p7 =>
      Expr.store (Arg.var p.2.1) (Arg.var p7.1)
        (qA32 (Arg.var p.2.1) (Arg.var ld1) fun p8 =>
        qA64 (Arg.var p.1) (Arg.imm 1) fun p =>
        Expr.jump Js3.1 (Arg.var p.1, Arg.var p8.1, ())))
      cont) Blocks.nil)
    fun Js3 => Expr.jump Js3.1 (Arg.imm 0, Arg.imm 0, ())

private noncomputable def csP2ScatBucketAst (rrPtr scrPtr half ncand : BitVec 64)
    (ld1 ld2 : BitVec 32) (Jj : Cont []) : Expr Val Cont [i64] :=
  qC32 .ule (Arg.var ld2) (Arg.imm 1000) fun p => Expr.jnz (Arg.var p.1)
    (qZ32 (Arg.var ld2) fun p => qM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    qA64 (Arg.var scrPtr) (Arg.var p.1) fun p =>
    Expr.load i32 (Arg.var p.1) fun ld3 => qZ32 (Arg.var ld3) fun p =>
    Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump Jj ()) Blocks.nil) fun Jk =>
    qC64 .ult (Arg.var p.1) (Arg.var ncand) fun p11 => Expr.jnz (Arg.var p11.1)
      (qA64 (Arg.var half) (Arg.var p.1) fun p12 =>
      qM64 (Arg.var p12.1) (Arg.imm 4) fun p13 =>
      qA64 (Arg.var rrPtr) (Arg.var p13.1) fun p14 =>
      Expr.store (t := i32) (Arg.var ld1) (Arg.var p14.1)
        (qZ32 (Arg.var ld2) fun p15 =>
        qM64 (Arg.var p15.1) (Arg.imm 4) fun p16 =>
        qA64 (Arg.var scrPtr) (Arg.var p16.1) fun p17 =>
        qA64 (Arg.var p.1) (Arg.imm 1) fun p =>
        qT32 (Arg.var p.1) fun p =>
        Expr.store (Arg.var p.1) (Arg.var p17.1) (Expr.jump Jk.1 ())))
      (Expr.jump Jk.1 ()))
    (Expr.jump Jj ())

private noncomputable def csP2Loop4Ast (arPtr rrPtr scrPtr half ncand : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js4 => Blocks.cons (fun p =>
    qC64 .ult (Arg.var p.1) (Arg.var ncand) fun p4 => Expr.jnz (Arg.var p4.1)
      (qM64 (Arg.var p.1) (Arg.imm 4) fun p5 =>
      qA64 (Arg.var rrPtr) (Arg.var p5.1) fun p6 =>
      Expr.load i32 (Arg.var p6.1) fun ld1 =>
      qZ32 (Arg.var ld1) fun p7 => qA64 (Arg.var p7.1) (Arg.imm 2) fun p8 =>
      qM64 (Arg.var p8.1) (Arg.imm 4) fun p9 =>
      qA64 (Arg.var arPtr) (Arg.var p9.1) fun p10 =>
      Expr.load i32 (Arg.var p10.1) fun ld2 =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        qA64 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js4.1 (Arg.var p.1, ()))
        Blocks.nil) fun Jj =>
      csP2ScatBucketAst rrPtr scrPtr half ncand ld1 ld2 Jj.1)
      cont) Blocks.nil)
    fun Js4 => Expr.jump Js4.1 (Arg.imm 0, ())

private noncomputable def csP2Loop5Ast (rrPtr half ncand : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js5 => Blocks.cons (fun p =>
    qC64 .ult (Arg.var p.1) (Arg.var ncand) fun p5 => Expr.jnz (Arg.var p5.1)
      (qM64 (Arg.var p.1) (Arg.imm 4) fun p6 =>
      qA64 (Arg.var rrPtr) (Arg.var p6.1) fun p7 =>
      qA64 (Arg.var half) (Arg.var p.1) fun p8 =>
      qM64 (Arg.var p8.1) (Arg.imm 4) fun p9 =>
      qA64 (Arg.var rrPtr) (Arg.var p9.1) fun p10 =>
      Expr.load i32 (Arg.var p10.1) fun ld =>
      Expr.store (Arg.var ld) (Arg.var p7.1)
        (qA64 (Arg.var p.1) (Arg.imm 1) fun p =>
        Expr.jump Js5.1 (Arg.var p.1, ())))
      cont) Blocks.nil)
    fun Js5 => Expr.jump Js5.1 (Arg.imm 0, ())

private noncomputable def csPhase2Ast (hp arPtr rrPtr half ncand : BitVec 64) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var ncand, ())) Blocks.nil) fun Js =>
  qC64 .ugt (Arg.var ncand) (Arg.imm 1) fun p => Expr.jnz (Arg.var p.1)
    (qA64 (Arg.var hp) (Arg.imm 928) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
    qC64 .uge (Arg.var ld) (Arg.imm 1008) fun p => Expr.jnz (Arg.var p.1)
      (qA64 (Arg.var hp) (Arg.imm 920) fun p => Expr.load i64 (Arg.var p.1) fun scrPtr =>
      csP2Loop1Ast scrPtr
        (csP2Loop2Ast arPtr rrPtr scrPtr half ncand
          (csP2Loop3Ast scrPtr
            (csP2Loop4Ast arPtr rrPtr scrPtr half ncand
              (csP2Loop5Ast rrPtr half ncand (Expr.jump Js.1 ()))))))
      (Expr.jump Js.1 ()))
    (Expr.jump Js.1 ())

private theorem cs_p2_loop1_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (scrPtr : BitVec 64) (scr0 : List (BitVec 32)) (R_p2 : Mem 64 → Prop)
    (cont : Expr Val Cont [i64]) (m0 : Mem 64)
    (hsc_ge : 1008 ≤ scr0.length)
    (hm0 : (array (t := i32) scrPtr scr0 ⋆ R_p2) m0)
    (hCont : ∀ (scr1 : List (BitVec 32)) (m1 : Mem 64),
      scr1.length = scr0.length →
      (array (t := i32) scrPtr scr1 ⋆ R_p2) m1 → wp Γ Q X cont m1) :
    wp Γ Q X (csP2Loop1Ast scrPtr cont) m0 := by
  unfold csP2Loop1Ast
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => 1001 - s.1.toNat)
    (fun (b, scr1) m1 => scr1.length = scr0.length ∧ b.toNat ≤ 1001 ∧
      (array (t := i32) scrPtr scr1 ⋆ R_p2) m1) ?_ ?_
  · intro _ hL1
    rw [wp_jump]; exact hL1 (0#64, scr0) m0 ⟨rfl, Nat.zero_le _, hm0⟩
  · rintro _ ⟨b, scr1⟩ m1 ⟨hsc1, hb_le, hm1⟩ hL1
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_qC64_ule _ _ _ _ (fun hb_lt => ?_) (fun _ => hCont scr1 m1 hsc1 hm1)
    dsimp only [Arg.val] at hb_lt
    have hb_lt' : b.toNat ≤ 1000 := hb_lt
    have hb1 : (b + 1#64).toNat = b.toNat + 1 := bv64_add1_lt32 (by omega)
    refine cs_wp_store_i32 b (Arg.imm 0) (by omega) (by omega) hm1 fun m1' hm1' => ?_
    rw [cs_wp_qA64, wp_jump]
    exact hL1 (b + 1#64, scr1.set b.toNat 0#32) m1'
      (by dsimp only; rw [hb1]; exact nat_sub_succ_lt (by omega))
      ⟨by simp [hsc1], by rw [hb1]; exact Nat.succ_le_of_lt (by omega), hm1'⟩

private theorem cs_p2_hist_bucket_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (scrPtr : BitVec 64) (ld2 : BitVec 32) (Jj : Cont [])
    (scr2 : List (BitVec 32)) (R_b : Mem 64 → Prop) (m : Mem 64)
    (hsc_ge : 1008 ≤ scr2.length)
    (hm : (array (t := i32) scrPtr scr2 ⋆ R_b) m)
    (hJj : ∀ (scr2' : List (BitVec 32)) (m' : Mem 64),
      scr2'.length = scr2.length →
      (array (t := i32) scrPtr scr2' ⋆ R_b) m' → Jj () m') :
    wp Γ Q X (csP2HistBucketAst scrPtr ld2 Jj) m := by
  unfold csP2HistBucketAst
  refine cs_wp_qC32_ule _ _ _ _ (fun hle => ?_) (fun _ => by rw [wp_jump]; exact hJj scr2 m rfl hm)
  dsimp only [Arg.val] at hle
  have hsz_le : ld2.toNat ≤ 1000 := hle
  have hsz64 : (ld2.setWidth 64).toNat = ld2.toNat := Common.bv32_setWidth64_toNat ld2
  have hsz_lt : (ld2.setWidth 64).toNat < scr2.length := by omega
  rw [cs_wp_qZ32, cs_wp_qM64, cs_wp_qA64, cs_wp_qZ32]; dsimp only [Arg.val]
  refine cs_wp_load_i32 (ld2.setWidth 64) hsz_lt hm ?_
  rw [cs_wp_qA32]; dsimp only [Arg.val]
  refine cs_wp_store_i32_raw (ld2.setWidth 64)
    (Arg.var (scr2[(ld2.setWidth 64).toNat]'hsz_lt + 1#32)) hsz_lt (by omega) hm
    fun m' hm' => ?_
  rw [wp_jump]; exact hJj _ m' (by simp) hm'

private theorem cs_p2_loop2_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (arPtr rrPtr scrPtr half ncand : BitVec 64) (refs0 : List Nat)
    (ar rr scr1 : List (BitVec 32)) (R_p2 : Mem 64 → Prop)
    (cont : Expr Val Cont [i64]) (m1 : Mem 64)
    (hsc_ge : 1008 ≤ scr1.length) (hrr_lt : rr.length < 2 ^ 32)
    (hhalf_eq : half.toNat = rr.length / 2) (hnc_le : ncand.toNat ≤ rr.length / 2)
    (href_ar : ∀ r ∈ refs0, r + 2 < ar.length)
    (hrr_ok : ∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ refs0)
    (hm1 : (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr ⋆
      array (t := i32) scrPtr scr1 ⋆ R_p2) m1)
    (hCont : ∀ (scr2 rr2 : List (BitVec 32)) (m2 : Mem 64),
      scr2.length = scr1.length → rr2.length = rr.length →
      (∀ k < ncand.toNat, rr2[k]? = rr[k]?) →
      (∀ k < ncand.toNat, (rr2[rr.length / 2 + k]?.getD 0#32).toNat ∈ refs0) →
      (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr2 ⋆
        array (t := i32) scrPtr scr2 ⋆ R_p2) m2 →
      wp Γ Q X cont m2) :
    wp Γ Q X (csP2Loop2Ast arPtr rrPtr scrPtr half ncand cont) m1 := by
  let L2St := BitVec 64 × List (BitVec 32) × List (BitVec 32)
  let L2Inv : L2St → Mem 64 → Prop := fun (i, scr2, rr2) m2 =>
    scr2.length = scr1.length ∧ rr2.length = rr.length ∧
    i.toNat ≤ ncand.toNat ∧
    (∀ k < ncand.toNat, rr2[k]? = rr[k]?) ∧
    (∀ k < i.toNat, (rr2[rr.length / 2 + k]?.getD 0#32).toNat ∈ refs0) ∧
    (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr2 ⋆
      array (t := i32) scrPtr scr2 ⋆ R_p2) m2
  unfold csP2Loop2Ast
  refine wp_while_state1 (α := L2St) (fun s => s.1)
    (fun s => ncand.toNat - s.1.toNat) L2Inv ?_ ?_
  · intro _ hL2
    rw [wp_jump]
    exact hL2 (0#64, scr1, rr) m1 ⟨rfl, rfl, Nat.zero_le _,
      fun _ _ => rfl, fun _ hk => by simp at hk, hm1⟩
  · rintro _ ⟨i, scr2, rr2⟩ m2 ⟨hsc2, hrr2, hi_le, hlo2, hhi2, hm2⟩ hL2
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_qC64_ult _ _ _ _ (fun hi_lt => ?_) (fun hi_ge =>
      hCont scr2 rr2 m2 hsc2 hrr2 hlo2
        (fun k hk => hhi2 k (Nat.lt_of_lt_of_le hk (Nat.not_lt.mp hi_ge))) hm2)
    dsimp only [Arg.val] at hi_lt
    have hi_half : i.toNat < rr.length / 2 := Nat.lt_of_lt_of_le hi_lt hnc_le
    have hi_rr0 : i.toNat < rr.length := Nat.lt_of_lt_of_le hi_half (Nat.div_le_self _ _)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt32 (Nat.lt_trans hi_rr0 hrr_lt)
    have hi_rr : i.toNat < rr2.length := hrr2.symm ▸ hi_rr0
    have hhi_rr : rr.length / 2 + i.toNat < rr2.length := hrr2.symm ▸ half_add_lt hi_half
    obtain ⟨hcr_ref, hlo3, hhi3⟩ := cs_hist_step_refs hi_lt hnc_le hi_rr hhi_rr hrr_ok hlo2 hhi2
    have hhi_eq : (half + i).toNat = rr.length / 2 + i.toNat := by
      rw [bv64_add_no_ovf (hhalf_eq ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hrr_lt)
        (Nat.lt_trans hi_rr0 hrr_lt), hhalf_eq]
    have hhi_lt : (half + i).toNat < rr2.length := hhi_eq.symm ▸ hhi_rr
    rw [sep_2of4] at hm2
    refine cs_wp_load_i32 i hi_rr hm2 ?_
    rw [cs_wp_qA64]; dsimp only [Arg.val]
    refine cs_wp_store_i32 (half + i) (Arg.var (rr2[i.toNat]'hi_rr)) hhi_lt
      (lt60_of_lt32 (Nat.lt_trans (hrr2 ▸ hhi_lt) hrr_lt)) hm2 fun m2a hm2a => ?_
    dsimp only [Arg.val] at hm2a
    rw [hhi_eq, ← sep_2of4] at hm2a
    let rr3 := rr2.set (rr.length / 2 + i.toNat) (rr2[i.toNat]'hi_rr)
    have hcr_ar64 : ((rr2[i.toNat]'hi_rr).setWidth 64 + 2#64).toNat < ar.length := by
      rw [bv64_add_no_ovf (by rw [Common.bv32_setWidth64_toNat]; exact (rr2[i.toNat]'hi_rr).isLt)
        (by decide), Common.bv32_setWidth64_toNat]
      exact href_ar _ hcr_ref
    rw [cs_wp_qZ32, cs_wp_qA64]; dsimp only [Arg.val]
    have hm2a_ar := hm2a; rw [sep_1of4] at hm2a_ar
    refine cs_wp_load_i32 ((rr2[i.toNat]'hi_rr).setWidth 64 + 2#64) hcr_ar64 hm2a_ar ?_
    refine wp_join_state0 (α := List (BitVec 32))
      (fun scr2' m2' => scr2'.length = scr1.length ∧
        (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr3 ⋆
          array (t := i32) scrPtr scr2' ⋆ R_p2) m2') ?_ ?_
    · intro _ scr2' m2' ⟨hsc2', hm2'⟩
      rw [Blocks.get_here, cs_wp_qA64, wp_jump]
      exact hL2 (i + 1#64, scr2', rr3) m2' (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hi_lt)
        ⟨hsc2', by simp [rr3, hrr2], by rw [hi1]; exact hi_lt, hlo3, by rw [hi1]; exact hhi3, hm2'⟩
    · intro Jj hJ2
      rw [sep_3of4] at hm2a
      exact cs_p2_hist_bucket_wp Γ Q X scrPtr _ Jj scr2 _ _ (hsc2 ▸ hsc_ge) hm2a
        fun scr2' m2' hsc2' hm2' => by
          rw [← sep_3of4] at hm2'
          exact hJ2 scr2' m2' ⟨hsc2'.trans hsc2, hm2'⟩

private theorem cs_p2_loop3_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (scrPtr : BitVec 64) (scr2 : List (BitVec 32)) (R_p2 : Mem 64 → Prop)
    (cont : Expr Val Cont [i64]) (m2 : Mem 64)
    (hsc_ge : 1008 ≤ scr2.length)
    (hm2 : (array (t := i32) scrPtr scr2 ⋆ R_p2) m2)
    (hCont : ∀ (scr3 : List (BitVec 32)) (m3 : Mem 64),
      scr3.length = scr2.length →
      (array (t := i32) scrPtr scr3 ⋆ R_p2) m3 → wp Γ Q X cont m3) :
    wp Γ Q X (csP2Loop3Ast scrPtr cont) m2 := by
  unfold csP2Loop3Ast
  refine wp_while_state (α := BitVec 64 × BitVec 32 × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => 1001 - s.1.toNat)
    (fun (b, _, scr3) m3 => scr3.length = scr2.length ∧ b.toNat ≤ 1001 ∧
      (array (t := i32) scrPtr scr3 ⋆ R_p2) m3) ?_ ?_
  · intro _ hL3
    rw [wp_jump]; exact hL3 (0#64, 0#32, scr2) m2 ⟨rfl, Nat.zero_le _, hm2⟩
  · rintro _ ⟨b, sum_b, scr3⟩ m3 ⟨hsc3, hb_le, hm3⟩ hL3
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_qC64_ule _ _ _ _ (fun hb_lt => ?_) (fun _ => hCont scr3 m3 hsc3 hm3)
    dsimp only [Arg.val] at hb_lt
    have hb_lt' : b.toNat ≤ 1000 := hb_lt
    have hb_scr : b.toNat < scr3.length := by omega
    have hb1 : (b + 1#64).toNat = b.toNat + 1 := bv64_add1_lt32 (by omega)
    refine cs_wp_load_i32 b hb_scr hm3 ?_
    refine cs_wp_store_i32 b (Arg.var sum_b) hb_scr (by omega) hm3 fun m3' hm3' => ?_
    rw [cs_wp_qA32, cs_wp_qA64, wp_jump]
    exact hL3 (b + 1#64, _, scr3.set b.toNat sum_b) m3'
      (by dsimp only; rw [hb1]; exact nat_sub_succ_lt (by omega))
      ⟨by simp [hsc3], by rw [hb1]; exact Nat.succ_le_of_lt (by omega), hm3'⟩

private theorem cs_p2_scat_bucket_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (rrPtr scrPtr half ncand : BitVec 64) (cr ld2 : BitVec 32) (Jj : Cont [])
    (rr4 scr4 : List (BitVec 32)) (R_b : Mem 64 → Prop) (m4 : Mem 64)
    (hsc_ge : 1008 ≤ scr4.length) (hrr_lt : rr4.length < 2 ^ 32)
    (hhalf_nc : half.toNat + ncand.toNat ≤ rr4.length)
    (hm4 : (array (t := i32) rrPtr rr4 ⋆ array (t := i32) scrPtr scr4 ⋆ R_b) m4)
    (hJj : ∀ (scr4' rr4' : List (BitVec 32)) (m4' : Mem 64),
      ((scr4' = scr4 ∧ rr4' = rr4) ∨
        ∃ pos < ncand.toNat, scr4'.length = scr4.length ∧
          rr4' = rr4.set (half.toNat + pos) cr) →
      (array (t := i32) rrPtr rr4' ⋆ array (t := i32) scrPtr scr4' ⋆ R_b) m4' →
      Jj () m4') :
    wp Γ Q X (csP2ScatBucketAst rrPtr scrPtr half ncand cr ld2 Jj) m4 := by
  let BInv : (List (BitVec 32) × List (BitVec 32)) → Mem 64 → Prop :=
      fun (scr', rr') m' =>
    ((scr' = scr4 ∧ rr' = rr4) ∨
      ∃ pos < ncand.toNat, scr'.length = scr4.length ∧ rr' = rr4.set (half.toNat + pos) cr) ∧
    (array (t := i32) rrPtr rr' ⋆ array (t := i32) scrPtr scr' ⋆ R_b) m'
  have hb0 : BInv (scr4, rr4) m4 := ⟨Or.inl ⟨rfl, rfl⟩, hm4⟩
  unfold csP2ScatBucketAst
  refine cs_wp_qC32_ule _ _ _ _ (fun hle => ?_)
    (fun _ => by rw [wp_jump]; exact hJj scr4 rr4 m4 (Or.inl ⟨rfl, rfl⟩) hm4)
  dsimp only [Arg.val] at hle
  have hsz_le : ld2.toNat ≤ 1000 := hle
  have hsz64 : (ld2.setWidth 64).toNat = ld2.toNat := Common.bv32_setWidth64_toNat ld2
  have hsz_lt : (ld2.setWidth 64).toNat < scr4.length := by omega
  rw [cs_wp_qZ32]; dsimp only [Arg.val]
  have hm4_scr := hm4; rw [sep_2of3] at hm4_scr
  refine cs_wp_load_i32 (ld2.setWidth 64) hsz_lt hm4_scr ?_
  rw [cs_wp_qZ32]; dsimp only [Arg.val]
  refine wp_join_state0 (α := List (BitVec 32) × List (BitVec 32)) BInv
    (fun _ ⟨scr', rr'⟩ m' ⟨hpost, hm'⟩ => by
      rw [Blocks.get_here, wp_jump]
      exact hJj scr' rr' m' hpost hm') ?_
  intro _ hJ5
  let pos32 := scr4[(ld2.setWidth 64).toNat]'hsz_lt
  refine cs_wp_qC64_ult _ _ _ _ (fun hpos_lt => ?_)
    (fun _ => by rw [wp_jump]; exact hJ5 (scr4, rr4) m4 hb0)
  dsimp only [Arg.val] at hpos_lt
  rw [Common.bv32_setWidth64_toNat] at hpos_lt
  have hpos_lt' : pos32.toNat < ncand.toNat := hpos_lt
  have hhp_eq : (half + pos32.setWidth 64).toNat = half.toNat + pos32.toNat := by
    rw [BitVec.toNat_add, Common.bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]
  have hhp_lt : (half + pos32.setWidth 64).toNat < rr4.length := by omega
  rw [cs_wp_qA64]; dsimp only [Arg.val]
  have hm4_rr := hm4; rw [sep_1of3] at hm4_rr
  refine cs_wp_store_i32 (half + pos32.setWidth 64) (Arg.var cr) hhp_lt (by omega) hm4_rr
    fun m4a hm4a => ?_
  dsimp only [Arg.val] at hm4a
  rw [hhp_eq, ← sep_1of3, sep_2of3] at hm4a
  rw [cs_wp_qZ32, cs_wp_qM64, cs_wp_qA64, cs_wp_qA64, cs_wp_qT32]; dsimp only [Arg.val]
  refine cs_wp_store_i32_raw (ld2.setWidth 64)
    (Arg.var ((pos32.setWidth 64 + 1#64).setWidth 32)) hsz_lt (by omega) hm4a
    fun m4b hm4b => ?_
  rw [← sep_2of3] at hm4b
  rw [wp_jump]
  exact hJ5 (_, _) m4b ⟨Or.inr ⟨pos32.toNat, hpos_lt, by simp, rfl⟩, hm4b⟩

private theorem cs_p2_loop4_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (arPtr rrPtr scrPtr half ncand : BitVec 64) (refs0 : List Nat)
    (ar rr0 rr2 scr3 : List (BitVec 32)) (R_p2 : Mem 64 → Prop)
    (cont : Expr Val Cont [i64]) (m3 : Mem 64)
    (hsc_ge : 1008 ≤ scr3.length) (hrr_lt : rr0.length < 2 ^ 32)
    (hrr2_len : rr2.length = rr0.length)
    (hhalf_eq : half.toNat = rr0.length / 2) (hnc_le : ncand.toNat ≤ rr0.length / 2)
    (href_ar : ∀ r ∈ refs0, r + 2 < ar.length)
    (hrr_ok : ∀ i < ncand.toNat, (rr0[i]?.getD 0#32).toNat ∈ refs0)
    (hlo2 : ∀ k < ncand.toNat, rr2[k]? = rr0[k]?)
    (hhi2 : ∀ k < ncand.toNat, (rr2[rr0.length / 2 + k]?.getD 0#32).toNat ∈ refs0)
    (hm3 : (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr2 ⋆
      array (t := i32) scrPtr scr3 ⋆ R_p2) m3)
    (hCont : ∀ (scr4 rr4 : List (BitVec 32)) (m4 : Mem 64),
      scr4.length = scr3.length → rr4.length = rr0.length →
      (∀ k < ncand.toNat, (rr4[rr0.length / 2 + k]?.getD 0#32).toNat ∈ refs0) →
      (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr4 ⋆
        array (t := i32) scrPtr scr4 ⋆ R_p2) m4 →
      wp Γ Q X cont m4) :
    wp Γ Q X (csP2Loop4Ast arPtr rrPtr scrPtr half ncand cont) m3 := by
  let ScatInv : (List (BitVec 32) × List (BitVec 32)) → Mem 64 → Prop :=
      fun (scr4, rr4) m4 =>
    scr4.length = scr3.length ∧ rr4.length = rr0.length ∧
    (∀ k < ncand.toNat, rr4[k]? = rr0[k]?) ∧
    (∀ k < ncand.toNat, (rr4[rr0.length / 2 + k]?.getD 0#32).toNat ∈ refs0) ∧
    (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr4 ⋆
      array (t := i32) scrPtr scr4 ⋆ R_p2) m4
  unfold csP2Loop4Ast
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32) × List (BitVec 32))
    (fun s => s.1) (fun s => ncand.toNat - s.1.toNat)
    (fun (i, scr4, rr4) m4 => i.toNat ≤ ncand.toNat ∧ ScatInv (scr4, rr4) m4) ?_ ?_
  · intro _ hL4
    rw [wp_jump]
    exact hL4 (0#64, scr3, rr2) m3 ⟨Nat.zero_le _, rfl, hrr2_len, hlo2, hhi2, hm3⟩
  · rintro _ ⟨i, scr4, rr4⟩ m4 ⟨hi_le, hsc4, hrr4, hlo4, hhi4, hm4⟩ hL4
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_qC64_ult _ _ _ _ (fun hi_lt => ?_)
      (fun _ => hCont scr4 rr4 m4 hsc4 hrr4 hhi4 hm4)
    dsimp only [Arg.val] at hi_lt
    have hi_half : i.toNat < rr0.length / 2 := Nat.lt_of_lt_of_le hi_lt hnc_le
    have hi_rr0 : i.toNat < rr0.length := Nat.lt_of_lt_of_le hi_half (Nat.div_le_self _ _)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt32 (Nat.lt_trans hi_rr0 hrr_lt)
    have hi_rr : i.toNat < rr4.length := hrr4.symm ▸ hi_rr0
    have hcr_ref : (rr4[i.toNat]'hi_rr).toNat ∈ refs0 := by
      have h0 := hrr_ok i.toNat hi_lt
      rwa [← hlo4 i.toNat hi_lt, List.getElem?_eq_getElem hi_rr, Option.getD_some] at h0
    have hcr_ar64 : ((rr4[i.toNat]'hi_rr).setWidth 64 + 2#64).toNat < ar.length := by
      rw [bv64_add_no_ovf (by rw [Common.bv32_setWidth64_toNat]; exact (rr4[i.toNat]'hi_rr).isLt)
        (by decide), Common.bv32_setWidth64_toNat]
      exact href_ar _ hcr_ref
    have hm4_rr := hm4; rw [sep_2of4] at hm4_rr
    refine cs_wp_load_i32 i hi_rr hm4_rr ?_
    rw [cs_wp_qZ32, cs_wp_qA64]; dsimp only [Arg.val]
    have hm4_ar := hm4; rw [sep_1of4] at hm4_ar
    refine cs_wp_load_i32 ((rr4[i.toNat]'hi_rr).setWidth 64 + 2#64) hcr_ar64 hm4_ar ?_
    refine wp_join_state0 (α := List (BitVec 32) × List (BitVec 32)) ScatInv ?_ ?_
    · rintro _ ⟨scr4', rr4'⟩ m4' hSc
      rw [Blocks.get_here, cs_wp_qA64, wp_jump]
      exact hL4 (i + 1#64, scr4', rr4') m4' (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hi_lt)
        ⟨by rw [hi1]; exact hi_lt, hSc⟩
    · intro Jj hJ4
      have hm4_b := hm4; rw [sep_2_to_4] at hm4_b
      exact cs_p2_scat_bucket_wp Γ Q X rrPtr scrPtr half ncand
        (rr4[i.toNat]'hi_rr) (ar[((rr4[i.toNat]'hi_rr).setWidth 64 + 2#64).toNat]'hcr_ar64)
        Jj rr4 scr4 (array (t := i32) arPtr ar ⋆ R_p2) m4
        (hsc4 ▸ hsc_ge) (hrr4 ▸ hrr_lt) (by omega) hm4_b
        (fun scr4' rr4' m4' hpost hm4' => by
          rw [← sep_2_to_4] at hm4'
          rcases hpost with ⟨rfl, rfl⟩ | ⟨pos, hpos, hsc', rfl⟩
          · exact hJ4 (scr4', rr4') m4' ⟨hsc4, hrr4, hlo4, hhi4, hm4'⟩
          · rw [hhalf_eq] at hm4'
            obtain ⟨hlo5, hhi5⟩ := cs_scatter_step_refs hpos hnc_le (by omega)
              hcr_ref hlo4 hhi4
            exact hJ4 (scr4', _) m4'
              ⟨hsc'.trans hsc4, by simp [hrr4], hlo5, hhi5, hm4'⟩)

private theorem cs_p2_loop5_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (rrPtr half ncand : BitVec 64) (rr4 : List (BitVec 32)) (R_p2 : Mem 64 → Prop)
    (cont : Expr Val Cont [i64]) (m4 : Mem 64)
    (hrr_lt : rr4.length < 2 ^ 32)
    (hhalf_eq : half.toNat = rr4.length / 2) (hnc_le : ncand.toNat ≤ rr4.length / 2)
    (hm4 : (array (t := i32) rrPtr rr4 ⋆ R_p2) m4)
    (hCont : ∀ (rr5 : List (BitVec 32)) (m5 : Mem 64),
      rr5.length = rr4.length →
      (∀ k < ncand.toNat, rr5[k]? = rr4[rr4.length / 2 + k]?) →
      (array (t := i32) rrPtr rr5 ⋆ R_p2) m5 → wp Γ Q X cont m5) :
    wp Γ Q X (csP2Loop5Ast rrPtr half ncand cont) m4 := by
  unfold csP2Loop5Ast
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32))
    (fun s => s.1) (fun s => ncand.toNat - s.1.toNat)
    (fun (i, rr5) m5 => rr5.length = rr4.length ∧ i.toNat ≤ ncand.toNat ∧
      (∀ k < i.toNat, rr5[k]? = rr4[rr4.length / 2 + k]?) ∧
      (∀ k < ncand.toNat, rr5[rr4.length / 2 + k]? = rr4[rr4.length / 2 + k]?) ∧
      (array (t := i32) rrPtr rr5 ⋆ R_p2) m5) ?_ ?_
  · intro _ hL5
    rw [wp_jump]
    exact hL5 (0#64, rr4) m4 ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk, fun _ _ => rfl, hm4⟩
  · rintro _ ⟨i, rr5⟩ m5 ⟨hrr5, hi_le, hlo5, hhi5, hm5⟩ hL5
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_qC64_ult _ _ _ _ (fun hi_lt => ?_) (fun hi_ge =>
      hCont rr5 m5 hrr5
        (fun k hk => hlo5 k (Nat.lt_of_lt_of_le hk (Nat.not_lt.mp hi_ge))) hm5)
    dsimp only [Arg.val] at hi_lt
    have hi_half : i.toNat < rr4.length / 2 := Nat.lt_of_lt_of_le hi_lt hnc_le
    have hi_rr4 : i.toNat < rr4.length := Nat.lt_of_lt_of_le hi_half (Nat.div_le_self _ _)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt32 (Nat.lt_trans hi_rr4 hrr_lt)
    have hhi_rr : rr4.length / 2 + i.toNat < rr5.length := hrr5.symm ▸ half_add_lt hi_half
    have hhi_eq : (half + i).toNat = rr4.length / 2 + i.toNat := by
      rw [bv64_add_no_ovf (hhalf_eq ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hrr_lt)
        (Nat.lt_trans hi_rr4 hrr_lt), hhalf_eq]
    have hhi_lt : (half + i).toNat < rr5.length := hhi_eq.symm ▸ hhi_rr
    have hi_rr : i.toNat < rr5.length := hrr5.symm ▸ hi_rr4
    obtain ⟨hlo5', hhi5'⟩ := cs_copy_step_eq hi_lt hnc_le hi_rr hhi_rr hlo5 hhi5
    rw [cs_wp_qM64, cs_wp_qA64, cs_wp_qA64]; dsimp only [Arg.val]
    refine cs_wp_load_i32 (half + i) hhi_lt hm5 ?_
    refine cs_wp_store_i32_raw i (Arg.var (rr5[(half + i).toNat]'hhi_lt)) hi_rr
      (lt60_of_lt32 (Nat.lt_trans hi_rr4 hrr_lt)) hm5 fun m5' hm5' => ?_
    dsimp only [Arg.val] at hm5'
    simp only [hhi_eq] at hm5'
    rw [cs_wp_qA64, wp_jump]
    exact hL5 (i + 1#64, _) m5' (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hi_lt)
      ⟨by simp [hrr5], by rw [hi1]; exact hi_lt, by rw [hi1]; exact hlo5', hhi5', hm5'⟩

private theorem cs_p2_all_loops_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (arPtr rrPtr scrPtr half ncand : BitVec 64) (refs0 : List Nat)
    (ar rr scr0 : List (BitVec 32)) (R_p2 : Mem 64 → Prop)
    (cont : Expr Val Cont [i64]) (m0 : Mem 64)
    (hsc_ge : 1008 ≤ scr0.length) (hrr_lt : rr.length < 2 ^ 32)
    (hhalf_eq : half.toNat = rr.length / 2) (hnc_le : ncand.toNat ≤ rr.length / 2)
    (href_ar : ∀ r ∈ refs0, r + 2 < ar.length)
    (hrr_ok : ∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ refs0)
    (hm0 : (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr ⋆
      array (t := i32) scrPtr scr0 ⋆ R_p2) m0)
    (hCont : ∀ (rr5 scr4 : List (BitVec 32)) (m5 : Mem 64),
      rr5.length = rr.length → scr4.length = scr0.length →
      (∀ k < ncand.toNat, (rr5[k]?.getD 0#32).toNat ∈ refs0) →
      (array (t := i32) arPtr ar ⋆ array (t := i32) rrPtr rr5 ⋆
        array (t := i32) scrPtr scr4 ⋆ R_p2) m5 →
      wp Γ Q X cont m5) :
    wp Γ Q X
      (csP2Loop1Ast scrPtr
        (csP2Loop2Ast arPtr rrPtr scrPtr half ncand
          (csP2Loop3Ast scrPtr
            (csP2Loop4Ast arPtr rrPtr scrPtr half ncand
              (csP2Loop5Ast rrPtr half ncand cont))))) m0 := by
  rw [sep_3of4] at hm0
  refine cs_p2_loop1_wp Γ Q X scrPtr scr0 _ _ m0 hsc_ge hm0 fun scr1 m1 hsc1 hm1 => ?_
  rw [← sep_3of4] at hm1
  refine cs_p2_loop2_wp Γ Q X arPtr rrPtr scrPtr half ncand refs0 ar rr scr1 R_p2 _ m1
    (hsc1 ▸ hsc_ge) hrr_lt hhalf_eq hnc_le href_ar hrr_ok hm1
    fun scr2 rr2 m2 hsc2 hrr2 hlo2 hhi2 hm2 => ?_
  have hsc20 := hsc2.trans hsc1
  rw [sep_3of4] at hm2
  refine cs_p2_loop3_wp Γ Q X scrPtr scr2 _ _ m2 (hsc20 ▸ hsc_ge) hm2 fun scr3 m3 hsc3 hm3 => ?_
  have hsc30 := hsc3.trans hsc20
  rw [← sep_3of4] at hm3
  refine cs_p2_loop4_wp Γ Q X arPtr rrPtr scrPtr half ncand refs0 ar rr rr2 scr3 R_p2 _ m3
    (hsc30 ▸ hsc_ge) hrr_lt hrr2 hhalf_eq hnc_le href_ar hrr_ok hlo2 hhi2 hm3
    fun scr4 rr4 m4 hsc4 hrr4 hhi4 hm4 => ?_
  have hsc40 := hsc4.trans hsc30
  rw [sep_2of4] at hm4
  refine cs_p2_loop5_wp Γ Q X rrPtr half ncand rr4 _ _ m4
    (hrr4 ▸ hrr_lt) (hrr4.symm ▸ hhalf_eq) (hrr4.symm ▸ hnc_le) hm4
    fun rr5 m5 hrr5 hlo5 hm5 => by
      rw [← sep_2of4] at hm5
      exact hCont rr5 scr4 m5 (hrr5.trans hrr4) hsc40
        (fun k hk => by rw [hlo5 k hk, hrr4]; exact hhi4 k hk) hm5

private theorem cs_phase2_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (Q : Post [i64]) (X : XPost) (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl ar0 ar rr scr0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (ncand ag : BitVec 64) (mp : Mem 64)
    (hok0 : CollectSortOk h vals fl ar0 rr scr0)
    (har_len : ar.length = h.arena_cap.toNat) (hrr_len : rr.length = h.red_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hnd : ArenaVarsNodup h.arena_len.toNat ar)
    (hsrch : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar)
    (hrefs : arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat)
    (hnc_le : ncand.toNat ≤ h.red_cap.toNat / 2)
    (hrr_ok : ∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hmp : CsMem F hp h vals fl R ag ar rr scr0 mp)
    (hQ : ∀ (ncand ag' : BitVec 64) (ar' rr' scr' : List (BitVec 32)) (m' : Mem 64),
      let h' := h.set_arena_garbage ag'
      CollectSortOk h' vals fl ar' rr' scr' →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      ArenaVarsNodup h.arena_len.toNat ar' →
      arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
      ncand.toNat ≤ h.red_cap.toNat / 2 →
      (∀ i < ncand.toNat, (rr'[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar' h.arena_len.toNat) →
      (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.arena ar' ⋆ array (t := i32) h.red_refs rr' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ F hp h' ⋆ R) m' → Q (ncand, ()) m') :
    wp Γ Q X (csPhase2Ast hp h.arena h.red_refs (h.red_cap >>> (1 : Nat)) ncand) mp := by
  have hrc_lt := hok0.red_cap_lt; unfold dimacsBound at hrc_lt
  have hrr_lt : rr.length < 2 ^ 32 := by omega
  have hhalf_eq : (h.red_cap >>> (1 : Nat)).toNat = rr.length / 2 := by
    rw [hrr_len]; exact cs_half_toNat h.red_cap
  let refs0 := arenaClauseRefs ar0 h.arena_len.toNat
  have href_ar : ∀ r ∈ refs0, r + 2 < ar.length := fun r hr => by
    have hwf := ha.refs_wf r (hrefs.symm ▸ hr); have := hok0.arena_len_le; omega
  let FinSt := List (BitVec 32) × List (BitVec 32)
  let FinInv : FinSt → Mem 64 → Prop := fun (rrf, scrf) mf =>
    rrf.length = h.red_cap.toNat ∧ scrf.length = h.scratch_cap.toNat ∧
    (∀ k < ncand.toNat, (rrf[k]?.getD 0#32).toNat ∈ refs0) ∧
    CsMem F hp h vals fl R ag ar rrf scrf mf
  unfold csPhase2Ast
  refine wp_join_state0 (α := FinSt) FinInv ?_ ?_
  · rintro _ ⟨rrf, scrf⟩ mf ⟨hrrf, hscrf, hrrf_ok, hmf⟩
    rw [Blocks.get_here, wp_ret]
    refine hQ ncand ag ar rrf scrf mf
      ⟨hok0.max_vars_lt, hok0.arena_cap_lt, hok0.red_cap_lt, hok0.scratch_cap_lt,
       hok0.cur_vars_le, hok0.arena_len_le, hok0.vals_len, hok0.fl_len, har_len,
       hrrf, hscrf⟩ ha hnd hrefs hsrch hnc_le (fun i hi => hrefs.symm ▸ hrrf_ok i hi) ?_
    unfold CsMem at hmf
    rw [hF hp h (h.set_arena_garbage ag) (cs_hdrFrame_ag h ag)] at hmf
    exact hmf
  · intro _ hJf
    have hskip : FinInv (rr, scr0) mp := ⟨hrr_len, hok0.scr_len, hrr_ok, hmp⟩
    refine cs_wp_qC64_ugt _ _ _ _ (fun _ => ?_)
      (fun _ => by rw [wp_jump]; exact hJf (rr, scr0) mp hskip)
    have hmp_h := hmp; unfold CsMem at hmp_h; rw [sep_1of8] at hmp_h
    refine cs_wp_hdr_928 hmp_h ?_
    refine cs_wp_qC64_uge _ _ _ _ (fun hsc_ge => ?_)
      (fun _ => by rw [wp_jump]; exact hJf (rr, scr0) mp hskip)
    dsimp only [Arg.val, FullHdr.set_arena_garbage] at hsc_ge
    refine cs_wp_hdr_920 hmp_h ?_
    dsimp only [FullHdr.set_arena_garbage]
    have hmp_p2 := hmp; unfold CsMem at hmp_p2; rw [sep8_p2] at hmp_p2
    exact cs_p2_all_loops_wp Γ Q X h.arena h.red_refs h.scratch_buf
      (h.red_cap >>> (1 : Nat)) ncand refs0 ar rr scr0 _ _ mp
      (hok0.scr_len.symm ▸ hsc_ge) hrr_lt hhalf_eq (hrr_len.symm ▸ hnc_le) href_ar hrr_ok
      hmp_p2 fun rr5 scr4 m5 hrr5 hsc4 hrr5_ok hm5 => by
        rw [wp_jump]; rw [← sep8_p2] at hm5
        exact hJf (rr5, scr4) m5 ⟨hrr5.trans hrr_len, hsc4.trans hok0.scr_len, hrr5_ok, hm5⟩

/-! ## 3. Phase 1 Sub-ASTs, Combinator Proofs, and Main Soundness Proofs -/

private noncomputable def csCandClearSubAst (arPtr p : BitVec 64) (hdr_p : BitVec 32)
    (Jc : Tup Cont [[i32]]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var hdr_p, Arg.imm 16777216, ())) fun p1 =>
  qC32 .ne (Arg.var p1.1) (Arg.imm 0) fun p2 =>
  Expr.jnz (Arg.var p2.1)
    (Expr.let_ (Op.mk (OpCode.not i32) (Arg.imm 16777216, ())) fun p3 =>
    Expr.let_ (Op.mk (OpCode.and i32) (Arg.var hdr_p, Arg.var p3.1, ())) fun p4 =>
    qM64 (Arg.var p) (Arg.imm 4) fun p5 =>
    qA64 (Arg.var arPtr) (Arg.var p5.1) fun p6 =>
    Expr.store (t := i32) (Arg.var p4.1) (Arg.var p6.1)
      (Expr.jump Jc.1 (Arg.var p4.1, ())))
    (Expr.jump Jc.1 (Arg.var hdr_p, ()))

private noncomputable def csCandScanAst (arPtr valsPtr flPtr p : BitVec 64)
    (sz_p : BitVec 32) (Jbrk : Tup Cont [[.bool, i32, i32]]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32]]) (fun Lk => Blocks.cons (fun st =>
    qC32 .ult (Arg.var st.2.1) (Arg.var sz_p) fun p1 =>
    Expr.jnz (Arg.var p1.1)
      (qA64 (Arg.var p) (Arg.imm 3) fun p2 =>
      qZ32 (Arg.var st.2.1) fun p3 =>
      qA64 (Arg.var p2.1) (Arg.var p3.1) fun p4 =>
      qM64 (Arg.var p4.1) (Arg.imm 4) fun p5 =>
      qA64 (Arg.var arPtr) (Arg.var p5.1) fun p6 =>
      Expr.load i32 (Arg.var p6.1) fun lit =>
      Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun sc =>
        qZ32 (Arg.var lit) fun q1 =>
        qA64 (Arg.var valsPtr) (Arg.var q1.1) fun q2 =>
        Expr.load i8 (Arg.var q2.1) fun v8 =>
        Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun q3 =>
        Expr.let_ (Op.mk (.sext 8 32) (Arg.var v8, ())) fun q4 =>
        Expr.let_ (Op.mk (.sext 8 32) (Arg.var q3.1, ())) fun q5 =>
        qC32 .sgt (Arg.var q4.1) (Arg.var q5.1) fun q6 =>
        Expr.jnz (Arg.var q6.1)
          (Expr.jump Jbrk.1 (Arg.imm true, Arg.var sc.1, Arg.var st.2.1, ()))
          (qA32 (Arg.var st.2.1) (Arg.imm 1) fun q7 =>
          Expr.jump Lk.1 (Arg.var sc.1, Arg.var q7.1, ()))) Blocks.nil) fun Js =>
      Expr.let_ (Op.mk (.lshr i32) (Arg.var lit, Arg.imm 1, ())) fun r1 =>
      qZ32 (Arg.var r1.1) fun r2 =>
      qM64 (Arg.var r2.1) (Arg.imm 4) fun r3 =>
      qA64 (Arg.var flPtr) (Arg.var r3.1) fun r4 =>
      Expr.load i32 (Arg.var r4.1) fun fv =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var fv, Arg.imm 8, ())) fun r5 =>
      qC32 .ne (Arg.var r5.1) (Arg.imm 0) fun r6 =>
      Expr.jnz (Arg.var r6.1)
        (qA32 (Arg.var st.1) (Arg.imm 1) fun r7 => Expr.jump Js.1 (Arg.var r7.1, ()))
        (Expr.jump Js.1 (Arg.var st.1, ())))
      (Expr.jump Jbrk.1 (Arg.imm false, Arg.var st.1, Arg.var st.2.1, ()))) Blocks.nil)
    fun Lk => Expr.jump Lk.1 (Arg.imm 0, Arg.imm 0, ())

private noncomputable def csCandRetireAst (hp arPtr ncand p : BitVec 64)
    (sz_p hdr_c : BitVec 32) (J40 : Tup Cont [[i64]]) (p32 : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
    (Arg.var hp, Arg.var p32, ()) fun _ =>
  Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
    (Arg.var hp, Arg.var hdr_c, ()) fun _ =>
  qM64 (Arg.var p) (Arg.imm 4) fun p1 =>
  qA64 (Arg.var arPtr) (Arg.var p1.1) fun p2 =>
  Expr.let_ (Op.mk (OpCode.or i32) (Arg.var hdr_c, Arg.imm 524288, ())) fun p3 =>
  Expr.store (t := i32) (Arg.var p3.1) (Arg.var p2.1)
    (qA64 (Arg.var hp) (Arg.imm 472) fun p4 =>
    Expr.load i64 (Arg.var p4.1) fun ag0 =>
    qA64 (Arg.var ag0) (Arg.imm 3) fun p5 =>
    qZ32 (Arg.var sz_p) fun p6 =>
    qA64 (Arg.var p5.1) (Arg.var p6.1) fun p7 =>
    qA64 (Arg.var hp) (Arg.imm 472) fun p8 =>
    Expr.store (t := i64) (Arg.var p7.1) (Arg.var p8.1)
      (Expr.jump J40.1 (Arg.var ncand, ())))

private noncomputable def csCandPushRrAst (rrPtr half ncand p : BitVec 64)
    (sz_p sc : BitVec 32) (J41 : Tup Cont [[i64]]) : Expr Val Cont [i64] :=
  qC32 .ule (Arg.var sz_p) (Arg.imm 1000) fun p1 =>
  Expr.jnz (Arg.var p1.1)
    (qC32 .uge (Arg.var sc) (Arg.imm 2) fun p2 =>
    Expr.jnz (Arg.var p2.1)
      (qC64 .ult (Arg.var ncand) (Arg.var half) fun p3 =>
      Expr.jnz (Arg.var p3.1)
        (qM64 (Arg.var ncand) (Arg.imm 4) fun p4 =>
        qA64 (Arg.var rrPtr) (Arg.var p4.1) fun p5 =>
        qT32 (Arg.var p) fun p6 =>
        Expr.store (t := i32) (Arg.var p6.1) (Arg.var p5.1)
          (qA64 (Arg.var ncand) (Arg.imm 1) fun p7 =>
          Expr.jump J41.1 (Arg.var p7.1, ())))
        (Expr.jump J41.1 (Arg.var ncand, ())))
      (Expr.jump J41.1 (Arg.var ncand, ())))
    (Expr.jump J41.1 (Arg.var ncand, ()))

private noncomputable def csPhase1CandAst
    (Js : Tup Cont [[i64, i64]]) (ncand p : BitVec 64) (hdr_p sz_p np32 : BitVec 32)
    (clearSub : Tup Cont [[i32]] → Expr Val Cont [i64])
    (scanSub : Tup Cont [[.bool, i32, i32]] → Expr Val Cont [i64])
    (retireSub : BitVec 32 → Tup Cont [[i64]] → BitVec 32 → Expr Val Cont [i64])
    (pushRrSub : BitVec 32 → Tup Cont [[i64]] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  qZ32 (Arg.var np32) fun pnp =>
  Expr.group (sig := [[i64, i32]]) (fun _ => Blocks.cons (fun p1 =>
    Expr.jump Js.1 (Arg.var p1.1, Arg.var pnp.1, ())) Blocks.nil) fun Jp =>
  Expr.let_ (Op.mk (OpCode.or i32) (Arg.imm 524288, Arg.imm 4194304, ())) fun gm =>
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var hdr_p, Arg.var gm.1, ())) fun ga =>
  qC32 .eq (Arg.var ga.1) (Arg.imm 0) fun ge =>
  Expr.jnz (Arg.var ge.1)
    (qC32 .uge (Arg.var sz_p) (Arg.imm 3) fun sg =>
    Expr.jnz (Arg.var sg.1)
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun ph =>
        Expr.group (sig := [[.bool, i32, i32]]) (fun _ => Blocks.cons (fun pb =>
          Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pr =>
            Expr.jump Jp.1 (Arg.var pr.1, Arg.var ph.1, ())) Blocks.nil) fun J40 =>
          Expr.jnz (Arg.var pb.1)
            (qT32 (Arg.var p) fun pp32 => retireSub ph.1 J40 pp32.1)
            (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pr2 =>
              Expr.jump J40.1 (Arg.var pr2.1, ())) Blocks.nil) fun J41 =>
            pushRrSub pb.2.1 J41)) Blocks.nil) fun Jbrk =>
        scanSub Jbrk) Blocks.nil) fun Jc =>
      clearSub Jc)
      (Expr.jump Jp.1 (Arg.var ncand, Arg.var hdr_p, ())))
    (Expr.jump Jp.1 (Arg.var ncand, Arg.var hdr_p, ()))

private noncomputable def csPhase1LoopAst (hp arPtr : BitVec 64)
    (candSub : Tup Cont [[i64, i64]] → BitVec 64 → BitVec 64 →
      BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [i64])
    (p2Sub : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p1 =>
    qA64 (Arg.var hp) (Arg.imm 48) fun p2 => Expr.load i64 (Arg.var p2.1) fun alen =>
    qC64 .ult (Arg.var p1.2.1) (Arg.var alen) fun p3 =>
    Expr.jnz (Arg.var p3.1)
      (qM64 (Arg.var p1.2.1) (Arg.imm 4) fun p4 =>
      qA64 (Arg.var arPtr) (Arg.var p4.1) fun p5 =>
      Expr.load i32 (Arg.var p5.1) fun hdr_p =>
      qA64 (Arg.var p1.2.1) (Arg.imm 2) fun p6 =>
      qM64 (Arg.var p6.1) (Arg.imm 4) fun p7 =>
      qA64 (Arg.var arPtr) (Arg.var p7.1) fun p8 =>
      Expr.load i32 (Arg.var p8.1) fun sz_p =>
      qT32 (Arg.var p1.2.1) fun p9 =>
      Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
        (Arg.var hp, Arg.var p9.1, ()) fun np =>
      candSub Js p1.1 p1.2.1 hdr_p sz_p np.1)
      (p2Sub p1.1)) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ())

private noncomputable def csBodyHdrAst (hp : BitVec 64)
    (loopSub : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  qA64 (Arg.var hp) (Arg.imm 112) fun p1 => Expr.load i64 (Arg.var p1.1) fun arPtr =>
  qA64 (Arg.var hp) (Arg.imm 64) fun p2 => Expr.load i64 (Arg.var p2.1) fun valsPtr =>
  qA64 (Arg.var hp) (Arg.imm 800) fun p3 => Expr.load i64 (Arg.var p3.1) fun flPtr =>
  qA64 (Arg.var hp) (Arg.imm 424) fun p4 => Expr.load i64 (Arg.var p4.1) fun rrPtr =>
  qA64 (Arg.var hp) (Arg.imm 440) fun p5 => Expr.load i64 (Arg.var p5.1) fun rc =>
  Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p6 =>
  Expr.let_ (Op.mk (.lshr i64) (Arg.var rc, Arg.var p6.1, ())) fun p7 =>
  loopSub arPtr valsPtr flPtr rrPtr p7.1

private theorem cs_body_rfl (hp : BitVec 64) :
    kissat_forward_collect_and_sort_body Val Cont (hp, ()) =
      csBodyHdrAst hp (fun arPtr valsPtr flPtr rrPtr half =>
        csPhase1LoopAst hp arPtr
          (fun Js ncand p hdr_p sz_p np32 =>
            csPhase1CandAst Js ncand p hdr_p sz_p np32
              (fun Jc => csCandClearSubAst arPtr p hdr_p Jc)
              (fun Jbrk => csCandScanAst arPtr valsPtr flPtr p sz_p Jbrk)
              (fun hdr_c J40 p32 => csCandRetireAst hp arPtr ncand p sz_p hdr_c J40 p32)
              (fun sc J41 => csCandPushRrAst rrPtr half ncand p sz_p sc J41))
          (fun ncand => csPhase2Ast hp arPtr rrPtr half ncand)) := rfl

private theorem cs_body_hdr_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (hp : BitVec 64) (h : FullHdr) (R_hdr : Mem 64 → Prop) (m0 : Mem 64)
    {loopSub : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i64]}
    (hm0 : (Eq (h.At hp) ⋆ R_hdr) m0)
    (hLoop : wp Γ Q X
      (loopSub h.arena h.values h.flags h.red_refs (h.red_cap >>> (1 : Nat))) m0) :
    wp Γ Q X (csBodyHdrAst hp loopSub) m0 := by
  unfold csBodyHdrAst
  sym =>
    fsteps_nogrp
    ftactic => exact hLoop

private theorem cs_cand_clear_sub_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (arPtr p : BitVec 64) (hdr_p : BitVec 32) (Jc : Cont [i32])
    (ar : List (BitVec 32)) (R_sub : Mem 64 → Prop) (mp : Mem 64)
    (hp_ar : p.toNat < ar.length) (har_lt : ar.length < 2 ^ 32)
    (hmp : (array (t := i32) arPtr ar ⋆ R_sub) mp)
    (hSet : ∀ m',
      (array (t := i32) arPtr (ar.set p.toNat (hdr_p &&& ~~~0x01000000#32)) ⋆ R_sub) m' →
      Jc (hdr_p &&& ~~~0x01000000#32, ()) m')
    (hKeep : Jc (hdr_p, ()) mp) :
    wp Γ Q X (csCandClearSubAst arPtr p hdr_p (Jc, ())) mp := by
  unfold csCandClearSubAst
  rw [cs_wp_and32]; dsimp only [Arg.val]
  refine cs_wp_qC32_ne _ _ _ _ (fun _ => ?_) (fun _ => by rw [wp_jump]; exact hKeep)
  rw [cs_wp_not32, cs_wp_and32]; dsimp only [Arg.val]
  refine cs_wp_store_i32 p (Arg.var (hdr_p &&& ~~~0x01000000#32)) hp_ar (by omega) hmp
    fun m' hm' => ?_
  rw [wp_jump]; exact hSet m' hm'

private theorem cs_cand_scan_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (arPtr valsPtr flPtr p : BitVec 64) (sz_p : BitVec 32)
    (Jbrk : Cont [.bool, i32, i32])
    (arc : List (BitVec 32)) (vals : List (BitVec 8)) (flc : List (BitVec 32))
    (R_scan : Mem 64 → Prop) (mc : Mem 64)
    (har_lt : arc.length < 2 ^ 32)
    (hlits_ok : ∀ (k : BitVec 32), k.toNat < sz_p.toNat →
      ∃ hpi : p.toNat + 3 + k.toNat < arc.length,
        (arc[p.toNat + 3 + k.toNat]'hpi).toNat < vals.length ∧
        ((arc[p.toNat + 3 + k.toNat]'hpi) >>> (1 : Nat)).toNat < flc.length)
    (hmc : (array (t := i32) arPtr arc ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i32) flPtr flc ⋆ R_scan) mc)
    (hBrk : ∀ (sat_b : Bool) (sc kk : BitVec 32), Jbrk (sat_b, sc, kk, ()) mc) :
    wp Γ Q X (csCandScanAst arPtr valsPtr flPtr p sz_p (Jbrk, ())) mc := by
  unfold csCandScanAst
  refine wp_while_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun s => (s.1, s.2, ())) (fun s => sz_p.toNat - s.2.toNat)
    (fun s => s.2.toNat ≤ sz_p.toNat) ?_ ?_
  · intro _ hLk
    rw [wp_jump]; exact hLk (0#32, 0#32) (Nat.zero_le _)
  · rintro _ ⟨scnt_k, k⟩ hk_le hLk
    rw [Blocks.get_here]; dsimp only
    refine cs_wp_qC32_ult _ _ _ _ (fun hk_lt => ?_)
      (fun _ => by rw [wp_jump]; exact hBrk false scnt_k k)
    dsimp only [Arg.val] at hk_lt
    obtain ⟨hpi_ar, hl_vlt, hfl_lt_k⟩ := hlits_ok k hk_lt
    have hk1 : (k + 1#32).toNat = k.toNat + 1 := bv32_add1_lt hk_lt
    have hidx_eq : (p + 3#64 + k.setWidth 64).toNat = p.toNat + 3 + k.toNat := by
      have := k.isLt
      have h3 : (3#64).toNat = 3 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_add, Common.bv32_setWidth64_toNat, h3,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hidx_lt : (p + 3#64 + k.setWidth 64).toNat < arc.length := by omega
    rw [cs_wp_qA64, cs_wp_qZ32, cs_wp_qA64]; dsimp only [Arg.val]
    have hmc_ar := hmc; rw [sep_1of4] at hmc_ar
    refine cs_wp_load_i32 (p + 3#64 + k.setWidth 64) hidx_lt hmc_ar ?_
    let lit := arc[(p + 3#64 + k.setWidth 64).toNat]'hidx_lt
    have hlit_eq : lit = arc[p.toNat + 3 + k.toNat]'hpi_ar := by simp [lit, hidx_eq]
    refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
      (fun _ => True) ?_ ?_
    · intro _ sc' _
      rw [Blocks.get_here]; dsimp only
      rw [cs_wp_qZ32]; dsimp only [Arg.val]
      have hmc_v := hmc; rw [sep_2of4] at hmc_v
      have hlit_v : (lit.setWidth 64).toNat < vals.length := by
        rw [Common.bv32_setWidth64_toNat, hlit_eq]; exact hl_vlt
      refine cs_wp_load_i8 (lit.setWidth 64) hlit_v hmc_v ?_
      rw [cs_wp_tr8, cs_wp_sx8, cs_wp_sx8]
      refine cs_wp_qC32_sgt _ _ _ _
        (fun _ => by rw [wp_jump]; exact hBrk true sc' k)
        (fun _ => by
          rw [cs_wp_qA32, wp_jump]
          exact hLk (sc', k + 1#32) (by dsimp only; rw [hk1]; exact nat_sub_succ_lt hk_lt)
            (by dsimp only; rw [hk1]; exact hk_lt))
    · intro Js hJs
      rw [cs_wp_lshr32_1, cs_wp_qZ32]; dsimp only [Arg.val]
      have hmc_f := hmc; rw [sep_3of4] at hmc_f
      have hlit_f : ((lit >>> (1 : Nat)).setWidth 64).toNat < flc.length := by
        rw [Common.bv32_setWidth64_toNat, hlit_eq]; exact hfl_lt_k
      refine cs_wp_load_i32 ((lit >>> (1 : Nat)).setWidth 64) hlit_f hmc_f ?_
      rw [cs_wp_and32]; dsimp only [Arg.val]
      refine cs_wp_qC32_ne _ _ _ _
        (fun _ => by rw [cs_wp_qA32, wp_jump]; exact hJs (scnt_k + 1#32) trivial)
        (fun _ => by rw [wp_jump]; exact hJs scnt_k trivial)

private theorem cs_cand_push_rr_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (rrPtr half ncand p : BitVec 64) (sz_p sc : BitVec 32) (J41 : Cont [i64])
    (rr : List (BitVec 32)) (R_sub : Mem 64 → Prop) (mc : Mem 64)
    (hrr_lt : rr.length < 2 ^ 32) (hhalf_le : half.toNat ≤ rr.length)
    (hmc : (array (t := i32) rrPtr rr ⋆ R_sub) mc)
    (hPush : ncand.toNat < half.toNat → (ncand + 1#64).toNat = ncand.toNat + 1 →
      ∀ (m' : Mem 64),
        (array (t := i32) rrPtr (rr.set ncand.toNat (p.setWidth 32)) ⋆ R_sub) m' →
        J41 (ncand + 1#64, ()) m')
    (hKeep : J41 (ncand, ()) mc) :
    wp Γ Q X (csCandPushRrAst rrPtr half ncand p sz_p sc (J41, ())) mc := by
  unfold csCandPushRrAst
  refine cs_wp_qC32_ule _ _ _ _ (fun _ => ?_) (fun _ => by rw [wp_jump]; exact hKeep)
  refine cs_wp_qC32_uge _ _ _ _ (fun _ => ?_) (fun _ => by rw [wp_jump]; exact hKeep)
  refine cs_wp_qC64_ult _ _ _ _ (fun hnc_lt => ?_) (fun _ => by rw [wp_jump]; exact hKeep)
  dsimp only [Arg.val] at hnc_lt
  have hnc_rr : ncand.toNat < rr.length := by omega
  have hnc1 : (ncand + 1#64).toNat = ncand.toNat + 1 := bv64_add1_lt32 (by omega)
  rw [cs_wp_qM64, cs_wp_qA64, cs_wp_qT32]; dsimp only [Arg.val]
  refine cs_wp_store_i32_raw ncand (Arg.var (p.setWidth 32)) hnc_rr (by omega) hmc
    fun m' hm' => ?_
  rw [cs_wp_qA64, wp_jump]; exact hPush hnc_lt hnc1 m' hm'

private theorem cs_cand_retire_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (Q : Post [i64]) (X : XPost) (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (flc arc rr scr0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (refs0 : List Nat) (ncand p ag ni nr : BitVec 64) (sz_p hdr_c : BitVec 32)
    (J40 : Cont [i64]) (mc : Mem 64)
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound) (hac_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hflc_len : flc.length = h.max_vars.toNat)
    (harc : arc.length = h.arena_cap.toNat)
    (hp_lt : p.toNat < h.arena_len.toNat) (hp32 : (p.setWidth 32).toNat = p.toNat)
    (hac : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arc)
    (hndc : ArenaVarsNodup h.arena_len.toNat arc)
    (hrefsc : arenaClauseRefs arc h.arena_len.toNat = refs0)
    (hsrchc : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arc h.arena_len.toNat) arc)
    (hp_refc : p.toNat ∈ arenaClauseRefs arc h.arena_len.toNat)
    (hszc : arenaClauseSize arc p.toNat = sz_p.toNat)
    (hhc : hdr_c = arenaHdr arc p.toNat)
    (hmc : CsMem1 F hp h vals flc R ag ni nr arc rr scr0 mc)
    (hJ40 : ∀ (ag' ni' nr' : BitVec 64) (fl' ar' : List (BitVec 32)) (mr : Mem 64),
      fl'.length = h.max_vars.toNat → ar'.length = h.arena_cap.toNat →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      ArenaVarsNodup h.arena_len.toNat ar' →
      arenaClauseRefs ar' h.arena_len.toNat = refs0 →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
      CsMem1 F hp h vals fl' R ag' ni' nr' ar' rr scr0 mr →
      J40 (ncand, ()) mr) :
    wp Γ Q X (csCandRetireAst hp h.arena ncand p sz_p hdr_c (J40, ()) (p.setWidth 32)) mc := by
  have hac_lt' := hac_lt; unfold dimacsBound at hac_lt'
  have _ := hp_lt
  have hwf_c := hac.refs_wf p.toNat hp_refc
  let h_s := (csH h ni nr).set_arena_garbage ag
  unfold csCandRetireAst
  refine wp_call_of_spec _ _ (hMarkRem (hp, p.setWidth 32, ()) mc _ X ?_)
  refine ⟨h_s, arc, vals, flc,
    array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R,
    hmv_lt, hac_lt, hcv_le, hal_le, harc, hvals_len, hflc_len, (by rw [hp32]; omega),
    fun _ => by
      have har2 : (arc[p.toNat + 2]'(by omega)).toNat = sz_p.toNat := by
        rw [← hszc]; unfold arenaClauseSize
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hwf_bd : p.toNat + 3 + sz_p.toNat ≤ h.arena_len.toNat := by
        rw [hszc] at hwf_c; exact Nat.le_trans hwf_c.2.2.1 hwf_c.2.2.2.1
      change (p.setWidth 32).toNat + 3 + _ ≤ h.arena_len.toNat
      rw [hp32, List.getElem?_eq_getElem (by omega), Option.getD_some, har2]
      exact hwf_bd,
    ?_, fun fl' m1 hfl'_len _ hm1 => ?_⟩
  · rw [← hF hp h h_s (csH_frame_ag h ni nr ag)]
    change (Eq (h_s.At hp) ⋆ array (t := i32) h.arena arc ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.flags flc ⋆ F hp h ⋆ _) mc
    unfold CsMem1 at hmc; rw [sep8_mark] at hmc; exact hmc
  · have hfl' : fl'.length = h.max_vars.toNat := hfl'_len.trans hflc_len
    refine wp_call_of_spec _ _ (hDec (hp, hdr_c, ()) m1 _ X ?_)
    refine ⟨h_s,
      array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.arena arc ⋆ array (t := i32) h.red_refs rr ⋆
      array (t := i32) h.scratch_buf scr0 ⋆ R,
      by change (Eq (h_s.At hp) ⋆ array (t := i32) h.arena arc ⋆ array (t := i8) h.values vals ⋆
           array (t := i32) h.flags fl' ⋆ F hp h_s ⋆ _) m1 at hm1
         rw [sep8_dec] at hm1; exact hm1,
      fun m2 hm2 => ?_⟩
    let hc := decClauseCountHdr h_s hdr_c
    have hhc_eq := csH_decClauseCount h ni nr ag hdr_c
    rw [hhc_eq, ← hF hp h _ (csH_frame_ag h _ _ ag), sep8_ret] at hm2
    have hmg := cs_mark_garb_pres (harc ▸ hal_le) hac hndc hsrchc hp_refc hhc
    have hp_arc : p.toNat < arc.length := harc.symm ▸ Nat.lt_of_lt_of_le hp_lt hal_le
    dsimp only
    rw [cs_wp_qM64, cs_wp_qA64, cs_wp_or32]; dsimp only [Arg.val]
    refine cs_wp_store_i32_raw p (Arg.var (hdr_c ||| 0x00080000#32)) hp_arc (by omega) hm2
      fun m3 hm3 => ?_
    dsimp only [Arg.val] at hm3
    rw [sep_rot2_r] at hm3
    refine cs_wp_hdr_ag_bump sz_p hm3 fun m4 hm4 => ?_
    rw [wp_jump]; rw [sep8_unret] at hm4
    exact hJ40 (ag + 3#64 + sz_p.setWidth 64) hc.num_irred hc.num_redundant fl'
      (arc.set p.toNat (hdr_c ||| 0x00080000#32)) m4 hfl' (by simp [harc])
      hmg.1 hmg.2.1 (hmg.2.2.1.trans hrefsc) hmg.2.2.2 hm4

private theorem cs_phase1_cand_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (Js : Cont [i64, i64]) (ncand p : BitVec 64) (hdr_p sz_p np32 : BitVec 32)
    (mp : Mem 64) {α_cand α_hdr : Type}
    (CandInv : BitVec 64 → α_cand → Mem 64 → Prop)
    (HdrInv : BitVec 32 → α_hdr → Mem 64 → Prop)
    (st0 : α_cand)
    {clearSub : Tup Cont [[i32]] → Expr Val Cont [i64]}
    {scanSub : Tup Cont [[.bool, i32, i32]] → Expr Val Cont [i64]}
    {retireSub : BitVec 32 → Tup Cont [[i64]] → BitVec 32 → Expr Val Cont [i64]}
    {pushRrSub : BitVec 32 → Tup Cont [[i64]] → Expr Val Cont [i64]}
    (h0 : CandInv ncand st0 mp)
    (hClear : (hdr_p &&& (0x00080000#32 ||| 0x00400000#32)) = 0#32 → 3 ≤ sz_p.toNat →
      ∀ (Jc : Cont [i32]),
        (∀ hdr_c st_h mc, HdrInv hdr_c st_h mc → Jc (hdr_c, ()) mc) →
        wp Γ Q X (clearSub (Jc, ())) mp)
    (hScan : ∀ hdr_c st_h mc, HdrInv hdr_c st_h mc →
      ∀ (Jbrk : Cont [.bool, i32, i32]),
        (∀ sat_b sc kk, Jbrk (sat_b, sc, kk, ()) mc) →
        wp Γ Q X (scanSub (Jbrk, ())) mc)
    (hRetire : ∀ hdr_c st_h mc, HdrInv hdr_c st_h mc →
      ∀ (J40 : Cont [i64]),
        (∀ st' mr, CandInv ncand st' mr → J40 (ncand, ()) mr) →
        wp Γ Q X (retireSub hdr_c (J40, ()) (p.setWidth 32)) mc)
    (hPushRr : ∀ hdr_c st_h mc, HdrInv hdr_c st_h mc →
      ∀ (sc : BitVec 32) (J41 : Cont [i64]),
        (∀ nc' st' mr, CandInv nc' st' mr → J41 (nc', ()) mr) →
        wp Γ Q X (pushRrSub sc (J41, ())) mc)
    (hNextIter : ∀ ncj stj mj, CandInv ncj stj mj → Js (ncj, np32.setWidth 64, ()) mj) :
    wp Γ Q X
      (csPhase1CandAst (Js, ()) ncand p hdr_p sz_p np32 clearSub scanSub retireSub pushRrSub)
      mp := by
  unfold csPhase1CandAst
  rw [cs_wp_qZ32]; dsimp only [Arg.val]
  refine wp_join_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × α_cand)
    (fun st => (st.1, st.2.1, ())) (fun (ncj, _hdj, stj) mj => CandInv ncj stj mj) ?_ ?_
  · rintro _ ⟨ncj, _hdj, stj⟩ mj hmj
    rw [Blocks.get_here]; dsimp only; rw [wp_jump]
    exact hNextIter ncj stj mj hmj
  · intro _ hJp
    rw [cs_wp_or32, cs_wp_and32]; dsimp only [Arg.val]
    refine cs_wp_qC32_eq _ _ _ _ (fun hgr0 => ?_)
      (fun _ => by rw [wp_jump]; exact hJp (ncand, hdr_p, st0) mp h0)
    refine cs_wp_qC32_uge _ _ _ _ (fun hsz3 => ?_)
      (fun _ => by rw [wp_jump]; exact hJp (ncand, hdr_p, st0) mp h0)
    refine wp_join_state (ts := [i32]) (α := BitVec 32 × α_hdr)
      (fun st => (st.1, ())) (fun (hdr_c, st_h) mc => HdrInv hdr_c st_h mc) ?_
      (fun Jc hJc => hClear hgr0 hsz3 Jc fun hdr_c st_h mc hmc => hJc (hdr_c, st_h) mc hmc)
    rintro _ ⟨hdr_c, st_h⟩ mc hmc
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state (ts := [.bool, i32, i32]) (α := Bool × BitVec 32 × BitVec 32)
      (fun b => (b.1, b.2.1, b.2.2, ())) (fun _ ms => ms = mc) ?_
      (fun Jbrk hBrk =>
        hScan hdr_c st_h mc hmc Jbrk fun sat_b sc kk => hBrk (sat_b, sc, kk) mc rfl)
    rintro _ ⟨sat_b, sc, _kk⟩ ms hms; subst ms
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state (ts := [i64]) (α := BitVec 64 × α_cand)
      (fun st => (st.1, ())) (fun (nc', st') mr => CandInv nc' st' mr)
      (fun _ ⟨nc', st'⟩ mr hC => by
        rw [Blocks.get_here]; dsimp only; rw [wp_jump]; exact hJp (nc', hdr_c, st') mr hC) ?_
    intro J40 hJ40
    cases sat_b
    · refine wp_jnz_false rfl ?_
      refine wp_join_state (ts := [i64]) (α := BitVec 64 × α_cand)
        (fun st => (st.1, ())) (fun (nc', st') mr => CandInv nc' st' mr)
        (fun _ ⟨nc', st'⟩ mr hC => by
          rw [Blocks.get_here]; dsimp only; rw [wp_jump]; exact hJ40 (nc', st') mr hC)
        (fun J41 hJ41 => hPushRr hdr_c st_h mc hmc sc J41
          fun nc' st' mr hC => hJ41 (nc', st') mr hC)
    · refine wp_jnz_true rfl ?_
      rw [cs_wp_qT32]; dsimp only [Arg.val]
      exact hRetire hdr_c st_h mc hmc J40 fun st' mr hC => hJ40 (ncand, st') mr hC

private theorem cs_phase1_loop_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith F))
    (Q : Post [i64]) (X : XPost) (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl0 ar0 rr0 scr0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (m0 : Mem 64)
    {candSub : Tup Cont [[i64, i64]] → BitVec 64 → BitVec 64 →
      BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [i64]}
    {p2Sub : BitVec 64 → Expr Val Cont [i64]}
    (hok0 : CollectSortOk h vals fl0 ar0 rr0 scr0)
    (ha0 : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar0)
    (hnd0 : ArenaVarsNodup h.arena_len.toNat ar0)
    (hsrch0 : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar0 h.arena_len.toNat) ar0)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl0 ⋆
      array (t := i32) h.arena ar0 ⋆ array (t := i32) h.red_refs rr0 ⋆
      array (t := i32) h.scratch_buf scr0 ⋆ F hp h ⋆ R) m0)
    (hCand : ∀ (Js : Cont [i64, i64]) (ncand p ag ni nr : BitVec 64)
        (flc ar rr : List (BitVec 32)) (hdr_p sz_p np32 : BitVec 32) (mp : Mem 64),
      flc.length = h.max_vars.toNat → ar.length = h.arena_cap.toNat →
      rr.length = h.red_cap.toNat →
      p.toNat < h.arena_len.toNat → p.toNat < ar.length →
      (p.setWidth 32).toNat = p.toNat →
      p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat →
      hdr_p = arenaHdr ar p.toNat → sz_p.toNat = arenaClauseSize ar p.toNat →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar →
      ArenaVarsNodup h.arena_len.toNat ar →
      arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar →
      ncand.toNat ≤ h.red_cap.toNat / 2 →
      (∀ i < ncand.toNat,
        (rr[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat) →
      CsMem1 F hp h vals flc R ag ni nr ar rr scr0 mp →
      (∀ (ncj agj nij nrj : BitVec 64) (flj arj rrj : List (BitVec 32)) (mj : Mem 64),
        flj.length = h.max_vars.toNat → arj.length = h.arena_cap.toNat →
        rrj.length = h.red_cap.toNat →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arj →
        ArenaVarsNodup h.arena_len.toNat arj →
        arenaClauseRefs arj h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat →
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arj h.arena_len.toNat) arj →
        ncj.toNat ≤ h.red_cap.toNat / 2 →
        (∀ i < ncj.toNat,
          (rrj[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat) →
        CsMem1 F hp h vals flj R agj nij nrj arj rrj scr0 mj →
        Js (ncj, np32.setWidth 64, ()) mj) →
      wp Γ Q X (candSub (Js, ()) ncand p hdr_p sz_p np32) mp)
    (hP2 : ∀ (ncand ag ni nr : BitVec 64) (flc ar rr : List (BitVec 32)) (mp : Mem 64),
      flc.length = h.max_vars.toNat → ar.length = h.arena_cap.toNat →
      rr.length = h.red_cap.toNat →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar →
      ArenaVarsNodup h.arena_len.toNat ar →
      arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar →
      ncand.toNat ≤ h.red_cap.toNat / 2 →
      (∀ i < ncand.toNat,
        (rr[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat) →
      CsMem1 F hp h vals flc R ag ni nr ar rr scr0 mp →
      wp Γ Q X (p2Sub ncand) mp) :
    wp Γ Q X (csPhase1LoopAst hp h.arena candSub p2Sub) m0 := by
  have hac_lt := hok0.arena_cap_lt; have hal_le := hok0.arena_len_le
  have hfl0_len := hok0.fl_len
  unfold dimacsBound at hac_lt
  let refs0 := arenaClauseRefs ar0 h.arena_len.toNat
  let Phase1St := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  let Phase1Inv : Phase1St → Mem 64 → Prop := fun (ncand, p, ag, ni, nr, flc, ar, rr) mp =>
    p.toNat ≤ h.arena_len.toNat ∧
    (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ refs0) ∧
    flc.length = h.max_vars.toNat ∧
    ar.length = h.arena_cap.toNat ∧ rr.length = h.red_cap.toNat ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
    ArenaVarsNodup h.arena_len.toNat ar ∧
    arenaClauseRefs ar h.arena_len.toNat = refs0 ∧
    Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
    ncand.toNat ≤ h.red_cap.toNat / 2 ∧
    (∀ i < ncand.toNat, (rr[i]?.getD 0#32).toNat ∈ refs0) ∧
    CsMem1 F hp h vals flc R ag ni nr ar rr scr0 mp
  unfold csPhase1LoopAst
  refine wp_while_state (α := Phase1St) (fun st => (st.1, st.2.1, ()))
    (fun st => h.arena_len.toNat - st.2.1.toNat) Phase1Inv ?_ ?_
  · intro _ hLoop
    rw [wp_jump]
    refine hLoop (0#64, 0#64, h.arena_garbage, h.num_irred, h.num_redundant,
      fl0, ar0, rr0) m0 ⟨Nat.zero_le _, ?_, hfl0_len, hok0.ar_len, hok0.rr_len,
      ha0, hnd0, rfl, hsrch0, Nat.zero_le _, fun _ hi => by simp at hi, hm0⟩
    by_cases hz : h.arena_len.toNat = 0
    · exact Or.inl hz.symm
    · exact Or.inr (arenaClauseRefs_zero_mem ha0 (Nat.pos_of_ne_zero hz))
  · rintro Js ⟨ncand, p, ag, ni, nr, flc, ar, rr⟩ mp
      ⟨hp_le, hp_mem, hflc_len, har_len, hrr_len, ha, hnd, hrefs, hsrch,
       hnc_le, hrr_ok, hmp⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    have hmp_h := hmp; unfold CsMem1 at hmp_h; rw [sep_1of8] at hmp_h
    refine cs_wp_hdr_48 hmp_h ?_
    refine cs_wp_qC64_ult _ _ _ _ (fun hp_lt => ?_) (fun _ =>
      hP2 ncand ag ni nr flc ar rr mp hflc_len har_len hrr_len ha hnd hrefs hsrch hnc_le hrr_ok hmp)
    dsimp only [Arg.val, FullHdr.set_arena_garbage, csH_arena_len] at hp_lt
    have hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat :=
      hrefs.symm ▸ hp_mem.resolve_left (Nat.ne_of_lt hp_lt)
    have hwf_p := ha.refs_wf p.toNat hp_ref
    have har_lt32 : ar.length < 2 ^ 32 := har_len.symm ▸ Nat.lt_trans hac_lt (by decide)
    have hp_ar : p.toNat < ar.length := har_len.symm ▸ Nat.lt_of_lt_of_le hp_lt hal_le
    have hp2_ar : p.toNat + 2 < ar.length :=
      har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _)
        hwf_p.1) hal_le
    have hp2_eq : (p + 2#64).toNat = p.toNat + 2 :=
      bv64_add_no_ovf (Nat.lt_trans hp_ar har_lt32) (by decide)
    have hp2_bv_ar : (p + 2#64).toNat < ar.length := hp2_eq.symm ▸ hp2_ar
    have hp32 : (p.setWidth 32).toNat = p.toNat :=
      bv64_setWidth32_toNat (Nat.lt_trans hp_ar har_lt32)
    have hnb := arenaNextOff_bounds (ar := ar) (alen := h.arena_len.toNat) (cref := p.toNat) hwf_p.1
    have hnp_mem : arenaNextOff ar h.arena_len.toNat p.toNat = h.arena_len.toNat ∨
        arenaNextOff ar h.arena_len.toNat p.toNat ∈ refs0 := by
      rw [← hrefs]; exact arenaClauseRefs_next_mem ha hp_ref
    have hmp_ar := hmp; unfold CsMem1 at hmp_ar; rw [sep8_4] at hmp_ar
    refine cs_wp_load_i32 p hp_ar hmp_ar ?_
    rw [cs_wp_qA64]; dsimp only [Arg.val]
    refine cs_wp_load_i32 (p + 2#64) hp2_bv_ar hmp_ar ?_
    rw [cs_wp_qT32]; dsimp only [Arg.val]
    let h_s := (csH h ni nr).set_arena_garbage ag
    refine wp_call_of_spec _ _ (hNext _ mp _ X ?_)
    dsimp only [arenaNextSpecWith, T.vals, Arg.val]
    refine ⟨h_s, ar,
      array (t := i8) h.values vals ⋆ array (t := i32) h.flags flc ⋆
      array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R,
      ⟨hal_le, har_len, Nat.lt_trans hac_lt (by decide)⟩, ?_, ?_⟩
    · rw [← hF hp h h_s (csH_frame_ag h ni nr ag)]
      change (Eq (h_s.At hp) ⋆ array (t := i32) h.arena ar ⋆ F hp h ⋆ _) mp
      have hmp_n := hmp; unfold CsMem1 at hmp_n; rw [sep8_next] at hmp_n; exact hmp_n
    · let np32 := BitVec.ofNat 32 (arenaNextOff ar h_s.arena_len.toNat (p.setWidth 32).toNat)
      have hnp_lt32 : arenaNextOff ar h.arena_len.toNat p.toNat < 2 ^ 32 :=
        Nat.lt_of_le_of_lt hnb.2 (Nat.lt_of_le_of_lt hal_le (har_len ▸ har_lt32))
      have hnp_toNat : (np32.setWidth 64).toNat = arenaNextOff ar h.arena_len.toNat p.toNat := by
        have hal_s : h_s.arena_len = h.arena_len := rfl
        dsimp only [np32]; rw [hal_s, hp32, Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hnp_lt32]
      have hhdr_eq : ar[p.toNat]'hp_ar = arenaHdr ar p.toNat := by
        unfold arenaHdr; rw [List.getElem?_eq_getElem hp_ar, Option.getD_some]
      have hsz_eq : (ar[(p + 2#64).toNat]'hp2_bv_ar).toNat = arenaClauseSize ar p.toNat := by
        unfold arenaClauseSize
        simp only [hp2_eq, List.getElem?_eq_getElem hp2_ar, Option.getD_some]
      exact hCand Js ncand p ag ni nr flc ar rr
        (ar[p.toNat]'hp_ar) (ar[(p + 2#64).toNat]'hp2_bv_ar) np32 mp
        hflc_len har_len hrr_len hp_lt hp_ar hp32 hp_ref hhdr_eq hsz_eq
        ha hnd hrefs hsrch hnc_le hrr_ok hmp
        (fun ncj agj nij nrj flj arj rrj mj hflj harj hrrj haj hndj hrefsj hsrchj
            hncj hrrj_ok hmj =>
          hLoop (ncj, np32.setWidth 64, agj, nij, nrj, flj, arj, rrj) mj
            (by
              dsimp only; rw [hnp_toNat]
              exact nat_sub_lt_of_gt
                (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hnb.1) hnb.2)
            ⟨by rw [hnp_toNat]; exact hnb.2, by rw [hnp_toNat]; exact hnp_mem,
             hflj, harj, hrrj, haj, hndj, hrefsj, hsrchj, hncj, hrrj_ok, hmj⟩)

/-- Framed WP soundness proof for `kissat_forward_collect_and_sort`. -/
private theorem kissat_forward_collect_and_sort_wp_framed (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF)) :
    ∀ a m Q X, forwardCollectAndSortSpecWith F a m Q X →
      Func.wp Γ kissat_forward_collect_and_sort_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, vals, fl0, ar0, rr0, scr0, R, hok0, ha0, hnd0, hsrch0,
    hm0, hQ⟩
  have hmv_lt := hok0.max_vars_lt; have hac_lt := hok0.arena_cap_lt
  have hrc_lt := hok0.red_cap_lt; have hcv_le := hok0.cur_vars_le
  have hal_le := hok0.arena_len_le; have hvals_len := hok0.vals_len
  have hmv_lt' := hmv_lt; have hac_lt' := hac_lt; have hrc_lt' := hrc_lt
  unfold dimacsBound at hmv_lt' hac_lt' hrc_lt'
  let refs0 := arenaClauseRefs ar0 h.arena_len.toNat
  unfold Func.wp
  rw [cs_body_rfl hp]
  have hm0_hdr := hm0; rw [sep_1of8] at hm0_hdr
  refine cs_body_hdr_wp Γ Q X hp h _ m0 hm0_hdr ?_
  exact cs_phase1_loop_wp Γ F hF hNext Q X F_cur hp h vals fl0 ar0 rr0 scr0 R m0
    hok0 ha0 hnd0 hsrch0 hm0
    (fun Js ncand p ag ni nr flc ar rr hdr_p sz_p np32 mp
        hflc_len har_len hrr_len hp_lt hp_ar hp32 hp_ref hhdr_eq hsz_eq
        ha hnd hrefs hsrch hnc_le hrr_ok hmp hNextIter => by
      have hp_refs0 : p.toNat ∈ refs0 := by change p.toNat ∈ arenaClauseRefs ar0 _; rwa [← hrefs]
      let CSt := BitVec 64 × BitVec 64 × BitVec 64 ×
        List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
      let CInv : BitVec 64 → CSt → Mem 64 → Prop :=
          fun ncj (agj, nij, nrj, flj, arj, rrj) mj =>
        flj.length = h.max_vars.toNat ∧ arj.length = h.arena_cap.toNat ∧
        rrj.length = h.red_cap.toNat ∧
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arj ∧
        ArenaVarsNodup h.arena_len.toNat arj ∧
        arenaClauseRefs arj h.arena_len.toNat = refs0 ∧
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arj h.arena_len.toNat) arj ∧
        ncj.toNat ≤ h.red_cap.toNat / 2 ∧
        (∀ i < ncj.toNat, (rrj[i]?.getD 0#32).toNat ∈ refs0) ∧
        CsMem1 F hp h vals flj R agj nij nrj arj rrj scr0 mj
      let HInv : BitVec 32 → List (BitVec 32) → Mem 64 → Prop := fun hdr_c arc mc =>
        arc.length = h.arena_cap.toNat ∧
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arc ∧
        ArenaVarsNodup h.arena_len.toNat arc ∧
        arenaClauseRefs arc h.arena_len.toNat = refs0 ∧
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arc h.arena_len.toNat) arc ∧
        arenaClauseGarb arc p.toNat = false ∧
        arenaClauseSize arc p.toNat = sz_p.toNat ∧
        hdr_c = arenaHdr arc p.toNat ∧
        CsMem1 F hp h vals flc R ag ni nr arc rr scr0 mc
      exact cs_phase1_cand_wp Γ Q X Js ncand p hdr_p sz_p np32 mp CInv HInv
        (ag, ni, nr, flc, ar, rr)
        ⟨hflc_len, har_len, hrr_len, ha, hnd, hrefs, hsrch, hnc_le, hrr_ok, hmp⟩
        (fun hgr0 _ Jc hJc => by
          have hng : arenaClauseGarb ar p.toNat = false := by
            unfold arenaClauseGarb; rw [← hhdr_eq]
            simp only [bv32_and_garb_red_eq_zero hgr0, bne_self_eq_false]
          have hmp_ar := hmp; unfold CsMem1 at hmp_ar; rw [sep8_4] at hmp_ar
          exact cs_cand_clear_sub_wp Γ Q X h.arena p hdr_p Jc ar _ mp hp_ar
            (har_len.symm ▸ Nat.lt_trans hac_lt' (by decide)) hmp_ar
            (fun m' hm' => by
              rw [← sep8_4] at hm'
              have hcl := cs_clear_sub_pres (har_len ▸ hal_le) ha hnd hsrch hp_ref hp_ar hhdr_eq
              exact hJc _ _ m' ⟨by simp [har_len], hcl.1, hcl.2.1, hcl.2.2.1.trans hrefs,
                hcl.2.2.2.1, hcl.2.2.2.2.1.trans hng, hcl.2.2.2.2.2.1.trans hsz_eq.symm,
                hcl.2.2.2.2.2.2, hm'⟩)
            (hJc hdr_p ar mp ⟨har_len, ha, hnd, hrefs, hsrch, hng, hsz_eq.symm, hhdr_eq, hmp⟩))
        (fun _ arc mc ⟨harc, hac, _, hrefsc, _, hngc, hszc, _, hmc⟩ Jbrk hBrk => by
          have hp_refc : p.toNat ∈ arenaClauseRefs arc h.arena_len.toNat := by
            rw [hrefsc]; exact hp_refs0
          have hmc_s := hmc; unfold CsMem1 at hmc_s; rw [sep8_scan] at hmc_s
          exact cs_cand_scan_wp Γ Q X h.arena h.values h.flags p sz_p Jbrk arc vals flc _ mc
            (harc.symm ▸ Nat.lt_trans hac_lt' (by decide))
            (fun k hk => by
              have hpi : p.toNat + 3 + k.toNat < arc.length := by
                have hwf_c := hac.refs_wf p.toNat hp_refc; omega
              have hl_lt := cs_lit_lt hac (harc ▸ hal_le) hp_refc hngc hszc hk hpi
              refine ⟨hpi, by omega, ?_⟩
              rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega)
            hmc_s hBrk)
        (fun hdr_c arc mc ⟨harc, hac, hndc, hrefsc, hsrchc, _, hszc, hhc, hmc⟩ J40 hJ40 =>
          cs_cand_retire_wp Γ F hF hMarkRem hDec Q X F_cur hp h vals flc arc rr scr0 R
            refs0 ncand p ag ni nr sz_p hdr_c J40 mc
            hmv_lt hac_lt hcv_le hal_le hvals_len hflc_len harc hp_lt hp32
            hac hndc hrefsc hsrchc (by rw [hrefsc]; exact hp_refs0) hszc hhc hmc
            (fun ag' ni' nr' fl' ar' mr hfl' har' ha' hnd' hrefs' hsrch' hmr =>
              hJ40 (ag', ni', nr', fl', ar', rr) mr
                ⟨hfl', har', hrr_len, ha', hnd', hrefs', hsrch', hnc_le, hrr_ok, hmr⟩))
        (fun _ arc mc ⟨harc, hac, hndc, hrefsc, hsrchc, _, _, _, hmc⟩ sc J41 hJ41 => by
          have hhalf_eq := cs_half_toNat h.red_cap
          have hmc_r := hmc; unfold CsMem1 at hmc_r; rw [sep8_5] at hmc_r
          exact cs_cand_push_rr_wp Γ Q X h.red_refs (h.red_cap >>> (1 : Nat)) ncand p sz_p sc J41
            rr _ mc (hrr_len.symm ▸ Nat.lt_trans hrc_lt' (by decide))
            (by rw [hhalf_eq, hrr_len]; exact Nat.div_le_self _ _) hmc_r
            (fun hnc_lt hnc1 m' hm' => by
              rw [← sep8_5] at hm'
              rw [hhalf_eq] at hnc_lt
              have hrr' := cs_push_rr_refs hrr_ok (hrr_len.symm ▸ Nat.lt_of_lt_of_le hnc_lt
                (Nat.div_le_self _ _)) hnc1 hp32 hp_refs0
              exact hJ41 (ncand + 1#64) (ag, ni, nr, flc, arc, rr.set ncand.toNat (p.setWidth 32))
                m' ⟨hflc_len, harc, by simp [hrr_len], hac, hndc, hrefsc, hsrchc,
                  by rw [hnc1]; exact hnc_lt, hrr', hm'⟩)
            (hJ41 ncand (ag, ni, nr, flc, arc, rr) mc
              ⟨hflc_len, harc, hrr_len, hac, hndc, hrefsc, hsrchc, hnc_le, hrr_ok, hmc⟩))
        (fun ncj ⟨agj, nij, nrj, flj, arj, rrj⟩ mj
            ⟨hflj, harj, hrrj, haj, hndj, hrefsj, hsrchj, hncj, hrrj_ok, hmj⟩ =>
          hNextIter ncj agj nij nrj flj arj rrj mj
            hflj harj hrrj haj hndj hrefsj hsrchj hncj hrrj_ok hmj))
    (fun ncand ag ni nr flc ar rr mp hflc_len har_len hrr_len ha hnd hrefs hsrch hnc_le hrr_ok
        hmp => by
      have h2 := cs_phase2_wp Γ F hF Q X F_cur hp (csH h ni nr) vals flc ar0 ar rr scr0 R
        ncand ag mp
        ⟨by simpa only [csH_max_vars] using hok0.max_vars_lt,
         by simpa only [csH_arena_cap] using hok0.arena_cap_lt,
         by simpa only [csH_red_cap] using hok0.red_cap_lt,
         by simpa only [csH_scratch_cap] using hok0.scratch_cap_lt,
         by simpa only [csH_cur_vars, csH_max_vars] using hok0.cur_vars_le,
         by simpa only [csH_arena_len, csH_arena_cap] using hok0.arena_len_le,
         by simpa only [csH_max_vars] using hvals_len,
         by simpa only [csH_max_vars] using hflc_len,
         by simpa only [csH_arena_cap] using hok0.ar_len,
         by simpa only [csH_red_cap] using hrr_len,
         by simpa only [csH_scratch_cap] using hok0.scr_len⟩
        (by simp only [csH_arena_cap]; exact har_len)
        (by simp only [csH_red_cap]; exact hrr_len)
        (by simp only [csH_cur_vars, csH_arena_len]; exact ha)
        (by simp only [csH_arena_len]; exact hnd)
        (by simp only [csH_arena_len]; exact hsrch)
        (by simp only [csH_arena_len]; exact hrefs)
        (by simp only [csH_red_cap]; exact hnc_le)
        (by simp only [csH_arena_len]; exact hrr_ok)
        (by simp only [CsMem, csH_values, csH_flags, csH_arena, csH_red_refs, csH_scratch_buf]
            unfold CsMem1 at hmp
            rwa [hF hp h (csH h ni nr) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩] at hmp)
        (fun ncand' ag' ar' rr' scr' m' hok' ha' hnd' hrefs' hsrch' hnc' hrr' hm' => by
          rw [← csH_fin h ag' ni nr] at hok' hm'
          simp only [csH_cur_vars, csH_arena_len, csH_red_cap]
            at ha' hnd' hrefs' hsrch' hnc' hrr'
          simp only [csH_values, csH_flags, csH_arena, csH_red_refs, csH_scratch_buf] at hm'
          exact hQ ncand' ag' ni nr flc ar' rr' scr' m' hok' ha' hnd' hrefs' hsrch' hnc' hrr' hm')
      simpa only [csH_arena, csH_red_refs, csH_red_cap] using h2)

/-- Unframed small-footprint WP soundness proof for `kissat_forward_collect_and_sort`. -/
public theorem kissat_forward_collect_and_sort_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, forwardCollectAndSortSpec a m Q X →
      Func.wp Γ kissat_forward_collect_and_sort_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F_cur, vals, fl, ar, rr, scr, R, hok, ha, hnd, hsrch, hm, hQ⟩
  exact kissat_forward_collect_and_sort_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (arenaNextSpecWith_emp_of_spec hNext) (forwardMarkRemovedClauseSpecWith_emp_of_spec hMarkRem)
    (decClauseCountSpecWith_emp_of_spec hDec) (hp, ()) m Q X
    ⟨h, F_cur, vals, fl, ar, rr, scr, R, hok, ha, hnd, hsrch,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun ncand ag' ni' nr' fl' ar' rr' scr' m' hok' ha' hnd' hrefs' hsrch' hnc hrr hm' =>
        hQ ncand ag' ni' nr' fl' ar' rr' scr' m' hok' ha' hnd' hrefs' hsrch' hnc hrr
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
