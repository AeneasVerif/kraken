/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReduceLitInv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch

/-!
# Post-Loop Compaction & Unit-Assignment Proof for `kissat_transitive_reduce_literal`
(`Proofs.Transitive.ReduceLitPost`)

Defines `trLitPostExpr` (watch compaction, sentinel tail fill, `wvec`/`wusable`/`num_binary`
update, and `kissat_assign_unit` tail) and proves `tr_lit_post_wp` via `O(1)` `FC.Head` steppers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive

/-- Post-loop watch-compaction and optional unit-addition subexpression of
`kissat_transitive_reduce_literal_body`. -/
public abbrev trLitPostExpr (V : Ty → Type) (L : List Ty → Type)
    (p : Tup V [i64, i32, .bool]) (ld_2 ld_3 : V i64)
    (p_19 p_29 : Tup V [i64]) (p_30 : Tup V [.bool, i64, i64]) :
    Expr V L [.bool] :=
  Expr.group (fun (_Js : Tup L [[i64]]) => Blocks.cons (fun (_p_31 : Tup V [i64]) => Expr.jnz
    (Arg.var p_30.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1048, ()) } fun
    (p_32 : Tup V [i64]) => Expr.load i64 (Arg.var p_32.fst) fun (ld : V i64) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ()) } fun (p_33
    : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1048, ()) } fun
    (p_34 : Tup V [i64]) => Expr.store (Arg.var p_33.fst) (Arg.var p_34.fst) (Expr.call (as :=
    [i64, i32]) (bs := [.bool]) "kissat_assign_unit" (Arg.var p.fst, Arg.var p.snd.fst, ()) fun (p
    : Tup V [.bool]) => Expr.ret (Arg.var p.fst, ()))) (Expr.ret (Arg.imm true, ())))
    Blocks.nil) fun (Js : Tup L [[i64]]) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
      args := (Arg.var p_30.snd.fst, Arg.imm 0, ()) }
    fun (p_31 : Tup V [.bool]) => Expr.jnz (Arg.var p_31.fst) (Expr.group (fun (Js_1 : Tup L
    [[i64, i64]]) => Blocks.cons (fun (p_32 : Tup V [i64, i64]) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var p_32.fst, Arg.var p_29.fst, ()) }
    fun (p_33 : Tup V [.bool]) => Expr.jnz (Arg.var p_33.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_32.fst, Arg.imm 4, ()) } fun
    (p : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_3, Arg.var p.fst, ()) } fun
    (p : Tup V [i64]) => Expr.load i32 (Arg.var p.fst) fun (ld : V i32) => Expr.group (fun (_Js
    : Tup L [[i64, i64]]) => Blocks.cons (fun (p : Tup V [i64, i64]) => Expr.jump Js_1.fst
    (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun (Js : Tup L [[i64, i64]]) =>
    Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var ld, Arg.imm 4294967295, ()) }
    fun (p : Tup V [.bool]) => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_32.fst, Arg.imm 1, ()) } fun
    (p : Tup V [i64]) => Expr.jump Js.fst (Arg.var p.fst, Arg.var p_32.snd.fst, ())) (Expr.group
    (fun (_Js_2 : Tup L [[i64, i64]]) => Blocks.cons (fun (p : Tup V [i64, i64]) => Expr.jump
    Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun (Js : Tup L [[i64, i64]]) =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld, Arg.imm 2147483648, ()) }
    fun (p : Tup V [i32]) => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.ne i32 .bool rfl,
      args := (Arg.var p.fst, Arg.imm 0, ()) }
    fun (p : Tup V [.bool]) => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_32.snd.fst, Arg.imm 4, ()) }
    fun (p : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_3, Arg.var p.fst, ()) } fun
    (p : Tup V [i64]) => Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_32.snd.fst, Arg.imm 1, ()) }
    fun (p : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_32.fst, Arg.imm 1, ()) } fun
    (p_34 : Tup V [i64]) => Expr.jump Js.fst (Arg.var p_34.fst, Arg.var p.fst, ()))) (Expr.group
    (fun (_Js_2 : Tup L [[i64, i64]]) => Blocks.cons (fun (p : Tup V [i64, i64]) => Expr.jump
    Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun (Js : Tup L [[i64, i64]]) =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_32.fst, Arg.imm 1, ()) } fun
    (p : Tup V [i64]) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var p.fst, Arg.var p_29.fst, ()) }
    fun (p : Tup V [.bool]) => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_32.snd.fst, Arg.imm 4, ()) }
    fun (p : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_3, Arg.var p.fst, ()) } fun
    (p : Tup V [i64]) => Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_32.snd.fst, Arg.imm 1, ()) }
    fun (p : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) } fun (p
    : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_3, Arg.var p.fst, ()) } fun
    (p : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_32.fst, Arg.imm 1, ()) } fun
    (p_34 : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_34.fst, Arg.imm 4, ()) } fun
    (p_35 : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_3, Arg.var p_35.fst, ()) }
    fun (p_36 : Tup V [i64]) => Expr.load i32 (Arg.var p_36.fst) fun (ld : V i32) => Expr.store
    (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_32.snd.fst, Arg.imm 2, ()) }
    fun (p : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_32.fst, Arg.imm 2, ()) } fun
    (p_37 : Tup V [i64]) => Expr.jump Js.fst (Arg.var p_37.fst, Arg.var p.fst, ())))) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_32.fst, Arg.imm 1, ()) } fun
    (p : Tup V [i64]) => Expr.jump Js.fst (Arg.var p.fst, Arg.var p_32.snd.fst, ())))))
    (Expr.let_
      { sig := [i64, i64], code := OpCode.sub i64,
        args := (Arg.var p_32.snd.fst, Arg.var p_19.fst, ()) }
      fun (p_ns : Tup V [i64]) =>
    Expr.group (fun (Js_2 : Tup L [[i64]]) => Blocks.cons (fun (p_34 : Tup V [i64]) =>
    Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var p_34.fst, Arg.var p_29.fst, ()) }
    fun (p_35 : Tup V [.bool]) => Expr.jnz (Arg.var p_35.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_34.fst, Arg.imm 4, ()) } fun
    (p : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_3, Arg.var p.fst, ()) } fun
    (p : Tup V [i64]) => Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_34.fst, Arg.imm 1, ()) } fun
    (p : Tup V [i64]) => Expr.jump Js_2.fst (Arg.var p.fst, ()))) (Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.snd.fst, ()) } fun (p_36 : Tup
    V [i64]) => Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
    fun (p_37 : Tup V [i64]) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.shl i64,
      args := (Arg.var p_36.fst, Arg.var p_37.fst, ()) }
    fun (p_38 : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_38.fst, Arg.imm 1, ()) } fun
    (p_39 : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_39.fst, Arg.imm 4, ()) } fun
    (p_40 : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_2, Arg.var p_40.fst, ()) }
    fun (p_41 : Tup V [i64]) => Expr.let_
    { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_ns.fst, ()) } fun (p_44 : Tup
    V [i32]) => Expr.store (Arg.var p_44.fst) (Arg.var p_41.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 464, ()) } fun
    (p_45 : Tup V [i64]) => Expr.load i64 (Arg.var p_45.fst) fun (ld : V i64) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.add i64,
      args := (Arg.var ld, Arg.var p_30.snd.fst, ()) }
    fun (p_46 : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 464, ()) } fun
    (p_47 : Tup V [i64]) => Expr.store (Arg.var p_46.fst) (Arg.var p_47.fst) (Expr.group (fun
    (_Js_3 : Tup L [[]]) => Blocks.cons (fun (_p : Tup V []) => Expr.jump Js.fst (Arg.var
    p_32.fst, ())) Blocks.nil) fun (Js : Tup L [[]]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 504, ()) } fun
    (p_48 : Tup V [i64]) => Expr.load i64 (Arg.var p_48.fst) fun (ld : V i64) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.uge i64 .bool rfl,
      args := (Arg.var ld, Arg.var p_30.snd.fst, ()) }
    fun (p_49 : Tup V [.bool]) => Expr.jnz (Arg.var p_49.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 504, ()) } fun
    (p_50 : Tup V [i64]) => Expr.load i64 (Arg.var p_50.fst) fun (ld : V i64) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.sub i64,
      args := (Arg.var ld, Arg.var p_30.snd.fst, ()) }
    fun (p_51 : Tup V [i64]) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 504, ()) } fun
    (p : Tup V [i64]) => Expr.store (Arg.var p_51.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ()))))) Blocks.nil) fun (Js : Tup L [[i64]]) => Expr.jump Js.fst (Arg.var
    p_32.snd.fst, ()))) Blocks.nil) fun (Js : Tup L [[i64, i64]]) => Expr.jump Js.fst (Arg.var
    p_19.fst, Arg.var p_19.fst, ())) (Expr.jump Js.fst (Arg.var p_30.snd.snd.fst, ()))

/-! ## 1. Pure `Nat`/`BitVec`, `LitMem` & `O(1)` Head-Step Micro-Kit -/

private theorem rlp_bv64_ofNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem rlp_add_ofNat (n k : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := (BitVec.ofNat_add n k).symm

private theorem rlp_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem rlp_shl1_add1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< ((BitVec.signExtend 64 1#32).toNat % 64) + 1#64).toNat =
      2 * x.toNat + 1 := by
  have h1 : (BitVec.signExtend 64 1#32).toNat % 64 = 1 := rfl
  have hx : 2 * (x.setWidth 64).toNat < 2 ^ 64 := by
    rw [tr_bv32_setWidth64]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) (by decide)
  have hsh : (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat := by
    rw [tr_bv64_shl1 hx, tr_bv32_setWidth64]
  rw [h1, tr_bv64_add1 (by
    rw [hsh]; exact Nat.lt_trans
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) 1) (by decide)),
    hsh]

private theorem rlp_2l1_lt_4mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1

private theorem rlp_set_wstk_idem (vs : ArrVals) (xs ys : List (BitVec 32)) :
    (vs.set .watch_stk xs).set .watch_stk ys = vs.set .watch_stk ys := by
  apply ArrVals.ext; intro a
  by_cases h : a = .watch_stk
  · subst h
    exact (ArrVals.get_set_self _ .watch_stk _).trans (ArrVals.get_set_self _ .watch_stk _).symm
  · exact ((ArrVals.get_set_ne _ h _).trans (ArrVals.get_set_ne _ h _)).trans
      (ArrVals.get_set_ne _ h _).symm

private theorem rlp_litMem_hdr_iff (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R_ctx R : Mem 64 → Prop) :
    LitMem hp h vs R_ctx R =
      (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.flags vs.flags ⋆
        (array (t := i32) h.trail vs.trail ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (array (t := i32) h.watch_stk vs.watch_stk ⋆ (ArrSet h transLitRestArrs vs ⋆
        (R_ctx ⋆ R)))))))) := by
  funext m; simp only [LitMem, sep_assoc]

private theorem rlp_litMem_wstk_iff (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R_ctx R : Mem 64 → Prop) :
    LitMem hp h vs R_ctx R =
      (array (t := i32) h.watch_stk vs.watch_stk ⋆
        (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.flags vs.flags ⋆
        (array (t := i32) h.trail vs.trail ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (ArrSet h transLitRestArrs vs ⋆ (R_ctx ⋆ R)))))))) := by
  rw [rlp_litMem_hdr_iff]; funext m
  rw [← sep_assoc (array (t := i32) h.watch_vec _), sep_comm (array (t := i32) h.watch_vec _),
      sep_assoc, ← sep_assoc (array (t := i32) h.trail _), sep_comm (array (t := i32) h.trail _),
      sep_assoc, ← sep_assoc (array (t := i32) h.flags _), sep_comm (array (t := i32) h.flags _),
      sep_assoc, ← sep_assoc (array (t := i8) h.values _), sep_comm (array (t := i8) h.values _),
      sep_assoc, ← sep_assoc (Eq (h.At hp)), sep_comm (Eq (h.At hp)), sep_assoc]

private theorem rlp_litMem_wvec_iff (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R_ctx R : Mem 64 → Prop) :
    LitMem hp h vs R_ctx R =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.flags vs.flags ⋆
        (array (t := i32) h.trail vs.trail ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
        (ArrSet h transLitRestArrs vs ⋆ (R_ctx ⋆ R)))))))) := by
  rw [rlp_litMem_hdr_iff]; funext m
  rw [← sep_assoc (array (t := i32) h.trail _), sep_comm (array (t := i32) h.trail _), sep_assoc,
      ← sep_assoc (array (t := i32) h.flags _), sep_comm (array (t := i32) h.flags _), sep_assoc,
      ← sep_assoc (array (t := i8) h.values _), sep_comm (array (t := i8) h.values _), sep_assoc,
      ← sep_assoc (Eq (h.At hp)), sep_comm (Eq (h.At hp)), sep_assoc]

private theorem rlp_litMem_set_wstk (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (ws' : List (BitVec 32)) (R_ctx R : Mem 64 → Prop) :
    (array (t := i32) h.watch_stk ws' ⋆
      (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.flags vs.flags ⋆
      (array (t := i32) h.trail vs.trail ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
      (ArrSet h transLitRestArrs vs ⋆ (R_ctx ⋆ R)))))))) =
    LitMem hp h (vs.set .watch_stk ws') R_ctx R := by
  rw [rlp_litMem_wstk_iff]
  have h0 : ArrSet h transLitRestArrs (vs.set .watch_stk ws') = ArrSet h transLitRestArrs vs :=
    ArrSet.set_of_not_mem (h := h) (as := transLitRestArrs) (vs := vs) (a := .watch_stk)
      (by decide) ws'
  erw [h0]; rfl

private theorem rlp_litMem_set_wvec (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (wv' : List (BitVec 32)) (R_ctx R : Mem 64 → Prop) :
    (array (t := i32) h.watch_vec wv' ⋆
      (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.flags vs.flags ⋆
      (array (t := i32) h.trail vs.trail ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (ArrSet h transLitRestArrs vs ⋆ (R_ctx ⋆ R)))))))) =
    LitMem hp h (vs.set .watch_vec wv') R_ctx R := by
  rw [rlp_litMem_wvec_iff]
  have h0 : ArrSet h transLitRestArrs (vs.set .watch_vec wv') = ArrSet h transLitRestArrs vs :=
    ArrSet.set_of_not_mem (h := h) (as := transLitRestArrs) (vs := vs) (a := .watch_vec)
      (by decide) wv'
  erw [h0]; rfl

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
variable {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals} {R_ctx R : Mem 64 → Prop}

private theorem rlp_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : LitMem hp h vs R_ctx R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ _) m := rlp_litMem_hdr_iff hp h vs R_ctx R ▸ hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem rlp_st_hdr {off : Nat} {v0 : BitVec 64} {v : Arg Val i64}
    {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hval : h'.values = h.values) (hfl : h'.flags = h.flags)
    (htrl : h'.trail = h.trail) (hwv : h'.watch_vec = h.watch_vec)
    (hws : h'.watch_stk = h.watch_stk)
    (hrest : ArrSet h' transLitRestArrs vs = ArrSet h transLitRestArrs vs)
    (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h' vs R_ctx R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ _) m := rlp_litMem_hdr_iff hp h vs R_ctx R ▸ hm
  rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  rw [rlp_litMem_hdr_iff, hrest, hval, hfl, htrl, hwv, hws]
  show (bytes hp h'.toBytes ⋆ _) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem rlp_ld_wstk {base idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hb : base = h.watch_stk) (hn : idx.toNat = n) (hlt : n < vs.watch_stk.length)
    (hm : LitMem hp h vs R_ctx R m) (hk : wp Γ Q X (k (vs.watch_stk[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m := by
  subst hb
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (rlp_addr4 hn) hlt (rlp_litMem_wstk_iff .. ▸ hm) hk

private theorem rlp_st_wstk_at {base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {a : Arg Val i64} {k : Expr Val Cont [.bool]} (hb : base = h.watch_stk)
    (ha : a.val = base + idx * 4#64) (hn : idx.toNat = n) (hlt : n < vs.watch_stk.length)
    (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h (vs.set .watch_stk (vs.watch_stk.set n v.val)) R_ctx R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v a k) m := by
  subst hb
  exact wp_store_array (t := i32) (by decide) (ha.trans (rlp_addr4 hn)) hlt
    (rlp_litMem_wstk_iff .. ▸ hm) fun m' hm' => hk m' (rlp_litMem_set_wstk .. ▸ hm')

private theorem rlp_st_wstk {base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [.bool]} (hb : base = h.watch_stk) (hn : idx.toNat = n)
    (hlt : n < vs.watch_stk.length) (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h (vs.set .watch_stk (vs.watch_stk.set n v.val)) R_ctx R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| rlp_st_wstk_at hb rfl hn hlt hm hk

private theorem rlp_st_wvec_at {base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {a : Arg Val i64} {k : Expr Val Cont [.bool]} (hb : base = h.watch_vec)
    (ha : a.val = base + idx * 4#64) (hn : idx.toNat = n) (hlt : n < vs.watch_vec.length)
    (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h (vs.set .watch_vec (vs.watch_vec.set n v.val)) R_ctx R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v a k) m := by
  subst hb
  exact wp_store_array (t := i32) (by decide) (ha.trans (rlp_addr4 hn)) hlt
    (rlp_litMem_wvec_iff .. ▸ hm) fun m' hm' => hk m' (rlp_litMem_set_wvec .. ▸ hm')

private theorem rlp_addI {x c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var x, .imm c, ())) k) m := head_wp_add rfl rfl hk
private theorem rlp_addV {x y : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var x, .var y, ())) k) m := head_wp_add rfl rfl hk
private theorem rlp_subV {x y : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x - y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (.var x, .var y, ())) k) m := head_wp_sub rfl rfl hk
private theorem rlp_mul4 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var x, .imm 4#64, ())) k) m := head_wp_mul rfl rfl hk
private theorem rlp_andI {x c : BitVec 32} {k : Tup Val [i32] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x &&& c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var x, .imm c, ())) k) m := head_wp_and rfl rfl hk
private theorem rlp_z32 {x : BitVec 32} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) hk
private theorem rlp_t32 {x : BitVec 64} {k : Tup Val [i32] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (.var x, ())) k) m := head_wp_trunc rfl (by decide) hk

private theorem rlp_jnz_ult {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem rlp_jnz_ugt0 {va : BitVec 64} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : 0 < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat = 0 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var va, .imm 0#64, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_zero.mp (Nat.le_of_not_lt (of_decide_eq_false hf))))

private theorem rlp_jnz_uge {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem rlp_jnz_eq32I {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem rlp_jnz_ne32I {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end HeadKit

/-! ## 2. Direct `FC.Head` WP Proofs for `trLitPostExpr` -/

/-- WP lemma for `trLitPostExpr` (watch compaction + optional unit assignment). -/
public theorem tr_lit_post_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hAu : Γ.Has "kissat_assign_unit" (assignUnitCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_c : FullHdr}
    {vs0 vs_c : ArrVals} {src : BitVec 32} {stop_early : Bool}
    {off sz end_v red : Nat} {w0_64 wend_64 p_fin : Val i64} {failed : Bool}
    {R_ctx R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {mb : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hwat0 : DenseWatchLargeOk h0 vs0)
    (hdm0 : h0.dense_mode = 0#64) (hcl0 : h0.cur_level = 0#64)
    (hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat)
    (hoff_def : off = watchOff vs0.watch_vec src.toNat)
    (hsz_def : sz = watchSize vs0.watch_vec src.toNat) (hend_def : end_v = off + sz)
    (_hend_le_wlen : off + sz ≤ h0.wlen.toNat)
    (hw0_to : w0_64.toNat = off) (hwend_to : wend_64.toNat = end_v)
    (hred_le : red ≤ end_v - off)
    (hto_c : TransOuterInv F0 F_cur h0 vs0 src.toNat off p_fin.toNat end_v red h_c vs_c)
    (hfail_c : failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hcx_c : Ctx hp h_c vs_c R_ctx) (hmb : LitMem hp h_c vs_c R_ctx R mb)
    (hQ : ∀ ok h' vs' R_ctx' m', TransLitFrame h0 h' → vs'.arena = vs0.arena →
      DenseHdrBounds h' → ArrLensOk h' transLitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      (ok = false → F0.Unsat) → Ctx hp h' vs' R_ctx' →
      (Eq (h'.At hp) ⋆ ArrSet h' transLitArrs vs' ⋆ R_ctx' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (trLitPostExpr Val Cont (hp, src, stop_early, ())
      h_c.watch_vec h_c.watch_stk (w0_64, ()) (wend_64, ())
      (failed, BitVec.ofNat 64 red, p_fin, ())) mb := by
  have _ := hoff_def; have _ := hsz_def; have _ := hend_def
  have hb_c := hto_c.base
  have hend_u64 : end_v < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hb_c.end_le_wlen hb_c.bounds.wlen_le)
      hb_c.bounds.wcap_lt) (by unfold dimacsBound; decide)
  have hoff_u64 : off < 2 ^ 64 := Nat.lt_of_le_of_lt hb_c.off_le_end hend_u64
  have hred_u64 : red < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hred_le (Nat.sub_le end_v off)) hend_u64
  have hred_bv : (BitVec.ofNat 64 red).toNat = red := rlp_bv64_ofNat hred_u64
  dsimp only [trLitPostExpr]
  refine wp_join_state (α := Val i64 × FullHdr × ArrVals) (fun st => (st.1, ()))
    (fun st m_au => TransLitHdrStep h0 st.2.1 ∧ DenseHdrBounds st.2.1 ∧
      ArrLensOk st.2.1 transLitArrs st.2.2 ∧ CoreWitnessInv F0 F_cur st.2.1 st.2.2 ∧
      DenseWatchLargeOk st.2.1 st.2.2 ∧ st.2.2.arena = vs0.arena ∧ Ctx hp st.2.1 st.2.2 R_ctx ∧
      LitMem hp st.2.1 st.2.2 R_ctx R m_au)
    (fun _ st m_au ⟨hst_f, hb_f, hl_f, hw_f, hwat_f, har_f, hcx_f, hm_au⟩ => by
      rw [Blocks.get_here]
      let h_f := st.2.1; let vs_f := st.2.2
      refine head_wp_jnz rfl (fun hft => ?_) (fun _ => head_wp_ret rfl <|
        hQ true h_f vs_f R_ctx m_au (transLitFrame_of_hdrStep hst_f hdm0 hcl0) har_f
          hb_f hl_f hw_f hwat_f (fun hc => Bool.noConfusion hc) hcx_f
          (litMem_eq_arrSet hp h_f vs_f R_ctx R ▸ hm_au))
      have hft' : failed = true := hft
      refine rlp_ld_hdr (by decide) h_f.slice_trans_cnt hm_au <| rlp_addI <|
        rlp_st_hdr (by decide) h_f.slice_trans_cnt (h_f.set_trans_cnt_toBytes _) rfl rfl rfl rfl
          rfl (by cases h_f; rfl) hm_au fun m_t hm_t => head_wp_call rfl ?_
      let h_t := h_f.set_trans_cnt (h_f.trans_cnt + 1#64)
      have hst_t : TransLitHdrStep h0 h_t := transLitHdrStep_trans hst_f (by cases h_f; rfl)
      have hcx_t := hCtx.hdr_step (h' := h_t) (by cases h_f; rfl) hcx_f
      have hfr_t := transLitFrame_of_hdrStep hst_t hdm0 hcl0
      have hcv_f : h_f.cur_vars = h0.cur_vars := by dsimp only [h_f]; rw [hst_f]; rfl
      exact hAu (hp, src, ()) m_t _ X ⟨h_t, F0, F_cur, vs_f, R_ctx, R,
        denseHdrBounds_of_transLitHdrStep (by cases h_f; rfl) hb_f,
        arrLensOk_congr_hdr (h' := h_t) (by cases h_f; rfl) hl_f,
        coreWitnessInv_congr_hdr hw_f rfl rfl rfl rfl rfl rfl id,
        Proofs.Dense.denseWatchLargeOk_congr hwat_f rfl rfl rfl rfl rfl rfl rfl,
        by rw [hfr_t.dense_mode], fun _ => hfail_c hft', hcx_t,
        litMem_eq_arrSet hp h_t vs_f R_ctx R ▸ hm_t,
        fun ok h' vs' R_ctx' m' hfr' har' hb' hl' hw' hwat' huns hcx' hm' => head_wp_ret rfl <|
          hQ ok h' vs' R_ctx' m' (hfr_t.trans hfr') (har'.trans har_f) hb' hl' hw' hwat'
            (fun h => huns (hcv_f ▸ hsrc_lt) h) hcx' hm'⟩) ?_
  intro Js hJs
  refine rlp_jnz_ugt0 (fun _ => ?_) (fun hr0_bv => ?_)
  · -- Compaction loop (`red > 0`)
    refine wp_while_state (ts := [i64, i64]) (α := Nat × Nat × FullHdr × ArrVals)
      (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
      (fun st => end_v - st.1)
      (fun st mc => TransCompactInv F0 F_cur h0 vs0 src.toNat off st.2.1 st.1 end_v red
        st.2.2.1 st.2.2.2 ∧ Ctx hp st.2.2.1 st.2.2.2 R_ctx ∧
        LitMem hp st.2.2.1 st.2.2.2 R_ctx R mc)
      (fun _ hJc => head_wp_jump rfl rfl <|
        (BitVec.eq_of_toNat_eq (hw0_to.trans (rlp_bv64_ofNat hoff_u64).symm) :
          w0_64 = BitVec.ofNat 64 off) ▸
        hJc (off, off, h_c, vs_c) mb ⟨TransCompactInv.init hto_c, hcx_c, hmb⟩) ?_
    rintro Jc ⟨p_c, q_c, h_ci, vs_ci⟩ mc ⟨hci, hcx_ci, hmc⟩ ihc
    rw [Blocks.get_here]; dsimp only at hci hcx_ci hmc ⊢
    have hqr := hci.q_range
    have hpc_bv : (BitVec.ofNat 64 p_c).toNat = p_c :=
      rlp_bv64_ofNat (Nat.lt_of_le_of_lt hqr.2.2 hend_u64)
    have hqc_bv : (BitVec.ofNat 64 q_c).toNat = q_c :=
      rlp_bv64_ofNat (Nat.lt_of_le_of_lt (Nat.le_trans hqr.2.1 hqr.2.2) hend_u64)
    refine rlp_jnz_ult (fun hp_ult => ?_) (fun hp_uge => ?_)
    · have hp_lt : p_c < end_v := hpc_bv ▸ hwend_to ▸ hp_ult
      have hsrc_ci : src.toNat < 2 * h_ci.cur_vars.toNat := hci.base.cur_vars_eq ▸ hsrc_lt
      have hp_wlen : p_c < vs_ci.watch_stk.length :=
        hci.base.wstk_len.symm ▸ Nat.lt_of_lt_of_le hp_lt
          (Nat.le_trans hci.base.end_le_wlen hci.base.bounds.wlen_le)
      have hq_wlen : q_c < vs_ci.watch_stk.length := Nat.lt_of_le_of_lt hqr.2.1 hp_wlen
      have h_wstk_eq : h_c.watch_stk = h_ci.watch_stk := by
        rw [hci.base.hdr_step, hb_c.hdr_step]; rfl
      let w := vs_ci.watch_stk[p_c]'hp_wlen
      have hw_get : vs_ci.watch_stk[p_c]? = some w := List.getElem?_eq_getElem hp_wlen
      refine rlp_ld_wstk h_wstk_eq hpc_bv hp_wlen hmc ?_
      refine wp_join_state (ts := [i64, i64]) (α := Nat × Nat × FullHdr × ArrVals)
        (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
        (fun st mn => end_v - st.1 < end_v - p_c ∧
          TransCompactInv F0 F_cur h0 vs0 src.toNat off st.2.1 st.1 end_v red st.2.2.1 st.2.2.2 ∧
          Ctx hp st.2.2.1 st.2.2.2 R_ctx ∧ LitMem hp st.2.2.1 st.2.2.2 R_ctx R mn)
        (fun _ st mn ⟨hdec, hci2, hcx2, hmn⟩ => by
          rw [Blocks.get_here]; exact head_wp_jump rfl rfl (ihc st mn hdec ⟨hci2, hcx2, hmn⟩)) ?_
      intro _ hJc1
      refine rlp_jnz_eq32I (fun htomb => ?_) (fun hne_tomb => ?_)
      · refine rlp_addI <| head_wp_jump rfl ?_ <|
          hJc1 (p_c + 1, q_c, h_ci, vs_ci) mc
            ⟨Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self p_c),
             hci.step_tomb hp_lt hw_get htomb, hcx_ci, hmc⟩
        exact Prod.ext (rlp_add_ofNat p_c 1) rfl
      refine wp_join_state (ts := [i64, i64]) (α := Nat × Nat × FullHdr × ArrVals)
        (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
        (fun st mn => end_v - st.1 < end_v - p_c ∧
          TransCompactInv F0 F_cur h0 vs0 src.toNat off st.2.1 st.1 end_v red st.2.2.1 st.2.2.2 ∧
          Ctx hp st.2.2.1 st.2.2.2 R_ctx ∧ LitMem hp st.2.2.1 st.2.2.2 R_ctx R mn)
        (fun _ st mn h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJc1 st mn h)) ?_
      intro _ hJc2
      refine rlp_andI <| rlp_jnz_ne32I (fun hfl => ?_) (fun hfl0 => ?_)
      · refine rlp_st_wstk h_wstk_eq hqc_bv hq_wlen hmc fun m1 hm1 => rlp_addI <| rlp_addI <|
          head_wp_jump rfl ?_ <|
          hJc2 (p_c + 1, q_c + 1, h_ci, vs_ci.set .watch_stk (vs_ci.watch_stk.set q_c w)) m1
            ⟨Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self p_c),
             hci.step_bin hp_lt hsrc_ci hw_get hne_tomb hfl,
             hCtx.set_watch_stk (ws' := vs_ci.watch_stk.set q_c w) List.length_set hcx_ci, hm1⟩
        exact Prod.ext (rlp_add_ofNat p_c 1) (Prod.ext (rlp_add_ofNat q_c 1) rfl)
      · obtain ⟨hp1_lt, w1, hw1_get, hstep_lg⟩ := hci.step_large hp_lt hsrc_ci hw_get hfl0
        have hp1_bv : (BitVec.ofNat 64 p_c + 1#64).toNat = p_c + 1 := by
          rw [rlp_add_ofNat p_c 1,
            rlp_bv64_ofNat (Nat.lt_of_lt_of_le hp1_lt (Nat.le_of_lt hend_u64))]
        have hq1_bv : (BitVec.ofNat 64 q_c + 1#64).toNat = q_c + 1 := by
          rw [rlp_add_ofNat q_c 1,
            rlp_bv64_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_right hqr.2.1 1)
              (Nat.lt_trans hp1_lt hend_u64))]
        have hp1_wlen : p_c + 1 < vs_ci.watch_stk.length :=
          hci.base.wstk_len.symm ▸ Nat.lt_of_lt_of_le hp1_lt
            (Nat.le_trans hci.base.end_le_wlen hci.base.bounds.wlen_le)
        have hq1_wlen : q_c + 1 < vs_ci.watch_stk.length :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right hqr.2.1 1) hp1_wlen
        refine wp_join_state (ts := [i64, i64]) (α := Nat × Nat × FullHdr × ArrVals)
          (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
          (fun st mn => end_v - st.1 < end_v - p_c ∧
            TransCompactInv F0 F_cur h0 vs0 src.toNat off st.2.1 st.1 end_v red st.2.2.1 st.2.2.2 ∧
            Ctx hp st.2.2.1 st.2.2.2 R_ctx ∧ LitMem hp st.2.2.1 st.2.2.2 R_ctx R mn)
          (fun _ st mn h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJc2 st mn h)) ?_
        intro _ hJc3
        refine rlp_addI <| rlp_jnz_ult (fun _ => ?_)
          (fun hge => False.elim (Nat.not_lt.mpr (hp1_bv ▸ hwend_to ▸ hge) hp1_lt))
        refine rlp_st_wstk h_wstk_eq hqc_bv hq_wlen hmc fun m1 hm1 => ?_
        dsimp only [Arg.val] at hm1
        refine rlp_addI <| rlp_mul4 <| rlp_addV <| rlp_addI <|
          rlp_ld_wstk h_wstk_eq hp1_bv (List.length_set.symm ▸ hp1_wlen) hm1 ?_
        have hld_w1 : (vs_ci.set .watch_stk (vs_ci.watch_stk.set q_c w)).watch_stk[p_c + 1]'(
            List.length_set.symm ▸ hp1_wlen) = w1 :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (by
            change (vs_ci.watch_stk.set q_c w)[p_c + 1]? = some w1
            rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hqr.2.1))]; exact hw1_get))
        refine rlp_st_wstk_at h_wstk_eq rfl hq1_bv (List.length_set.symm ▸ hq1_wlen) hm1
          fun m2 hm2 => rlp_addI <| rlp_addI <| ?_
        dsimp only [Arg.val] at hm2; dsimp only [w] at hld_w1
        rw [rlp_set_wstk_idem, hld_w1] at hm2
        refine head_wp_jump rfl ?_ <|
          hJc3 (p_c + 2, q_c + 2, h_ci,
              vs_ci.set .watch_stk ((vs_ci.watch_stk.set q_c w).set (q_c + 1) w1)) m2
            ⟨Nat.sub_lt_sub_left hp_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2)), hstep_lg,
             hCtx.set_watch_stk (ws' := (vs_ci.watch_stk.set q_c w).set (q_c + 1) w1)
               (by rw [List.length_set, List.length_set]) hcx_ci, hm2⟩
        exact Prod.ext (rlp_add_ofNat p_c 2) (Prod.ext (rlp_add_ofNat q_c 2) rfl)
    · -- Post-compaction sentinel fill & header update (`p_c = end_v`)
      have hp_eq : p_c = end_v := Nat.le_antisymm hqr.2.2 (hpc_bv ▸ hwend_to ▸ hp_uge)
      subst p_c
      obtain ⟨hq_eq, hq_ge, hq_le, hsl_c, hpeq_c⟩ := hci.at_end
      subst hq_eq
      refine rlp_subV <| wp_while_state1 (t := i64) (α := Nat × FullHdr × ArrVals)
        (fun st => BitVec.ofNat 64 st.1) (fun st => end_v - st.1)
        (fun st ms => end_v - red ≤ st.1 ∧ st.1 ≤ end_v ∧
          TransOuterBase F0 F_cur h0 vs0 src.toNat off end_v st.2.1 st.2.2 ∧
          WatchSliceOk F_cur st.2.1.cur_vars.toNat st.2.1.arena_len.toNat st.2.2.arena
            st.2.2.watch_stk src.toNat off (end_v - off - red) ∧
          arenaWatchLargePairs st.2.2.watch_stk off (end_v - off - red) =
            arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src.toNat)
              (watchSize vs0.watch_vec src.toNat) ∧
          Ctx hp st.2.1 st.2.2 R_ctx ∧ LitMem hp st.2.1 st.2.2 R_ctx R ms)
        (fun _ hJq => head_wp_jump rfl rfl <| hJq (end_v - red, h_ci, vs_ci) mc
          ⟨Nat.le_refl _, hq_le, hci.base, hsl_c, hpeq_c, hcx_ci, hmc⟩) ?_
      rintro Jq ⟨q_s, h_s, vs_s⟩ ms ⟨hq_ge2, hq_le2, hb_s, hsl_s, hpeq_s, hcx_s, hms⟩ ihq
      rw [Blocks.get_here]; dsimp only at hq_ge2 hq_le2 hb_s hsl_s hpeq_s hcx_s hms ⊢
      have hqs_bv : (BitVec.ofNat 64 q_s).toNat = q_s :=
        rlp_bv64_ofNat (Nat.lt_of_le_of_lt hq_le2 hend_u64)
      have hsrc_s : src.toNat < 2 * h_s.cur_vars.toNat := hb_s.cur_vars_eq ▸ hsrc_lt
      have h_s_stk : h_c.watch_stk = h_s.watch_stk := by rw [hb_s.hdr_step, hb_c.hdr_step]; rfl
      have h_s_wv : h_c.watch_vec = h_s.watch_vec := by rw [hb_s.hdr_step, hb_c.hdr_step]; rfl
      refine rlp_jnz_ult (fun hq_ult => ?_) (fun _ => ?_)
      · have hq_lt : q_s < end_v := hqs_bv ▸ hwend_to ▸ hq_ult
        have hq_wlen : q_s < vs_s.watch_stk.length :=
          hb_s.wstk_len.symm ▸ Nat.lt_of_lt_of_le hq_lt
            (Nat.le_trans hb_s.end_le_wlen hb_s.bounds.wlen_le)
        have hsub_rc : end_v - off - red = end_v - red - off := Nat.sub_right_comm end_v off red
        obtain ⟨hb_s', hsl_s', hp_s'⟩ := hb_s.sentinel_fill_step hsrc_s
          ⟨Nat.le_sub_of_add_le
            (Nat.add_comm red off ▸ (Nat.le_sub_iff_add_le hb_s.off_le_end).mp hred_le),
           hq_ge2, hq_lt⟩ (hsub_rc ▸ hsl_s)
        refine rlp_st_wstk h_s_stk hqs_bv hq_wlen hms fun m1 hm1 => rlp_addI <|
          head_wp_jump rfl ?_ <|
          ihq (q_s + 1, h_s, vs_s.set .watch_stk (vs_s.watch_stk.set q_s 0xFFFFFFFF#32)) m1
            (Nat.sub_lt_sub_left hq_lt (Nat.lt_succ_self q_s))
            ⟨Nat.le_trans hq_ge2 (Nat.le_succ q_s), hq_lt, hb_s', hsub_rc.symm ▸ hsl_s',
             by rw [hsub_rc]; exact hp_s'.trans (hsub_rc ▸ hpeq_s),
             hCtx.set_watch_stk (ws' := vs_s.watch_stk.set q_s 0xFFFFFFFF#32)
               List.length_set hcx_s, hm1⟩
        exact Prod.ext (rlp_add_ofNat q_s 1) rfl
      · have hwv_len_s : 2 * src.toNat + 1 < vs_s.watch_vec.length := by
          have h1 : vs_s.watch_vec.length = 4 * h_s.max_vars.toNat :=
            hb_s.lens .watch_vec (by decide)
          rw [h1]; exact rlp_2l1_lt_4mv hsrc_s hb_s.bounds.cur_vars_le
        have hoff_le_er : off ≤ end_v - red :=
          Nat.le_sub_of_add_le
            (Nat.add_comm red off ▸ (Nat.le_sub_iff_add_le hb_s.off_le_end).mp hred_le)
        have hsz_fin : BitVec.setWidth 32 (BitVec.ofNat 64 (end_v - red) - w0_64) =
            BitVec.ofNat 32 (end_v - off - red) := BitVec.eq_of_toNat_eq <| by
          have her64 : (BitVec.ofNat 64 (end_v - red)).toNat = end_v - red :=
            rlp_bv64_ofNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hend_u64)
          rw [BitVec.toNat_setWidth,
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (her64.symm ▸ hw0_to.symm ▸ hoff_le_er)),
            her64, hw0_to, BitVec.toNat_ofNat, Nat.sub_right_comm]
        refine rlp_z32 <| head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl rfl <|
          rlp_addI <| rlp_mul4 <| rlp_addV <| rlp_t32 <|
          rlp_st_wvec_at h_s_wv rfl (rlp_shl1_add1_u32 src) hwv_len_s hms fun m1 hm1 => ?_
        rw [hsz_fin] at hm1
        let vs_w := vs_s.set .watch_vec
          (vs_s.watch_vec.set (2 * src.toNat + 1) (BitVec.ofNat 32 (end_v - off - red)))
        have hcx_wv := hCtx.set_watch_vec
          (wv' := vs_s.watch_vec.set (2 * src.toNat + 1) (BitVec.ofNat 32 (end_v - off - red)))
          List.length_set hcx_s
        let h_wu := h_s.set_wusable (h_s.wusable + BitVec.ofNat 64 red)
        refine rlp_ld_hdr (by decide) h_s.slice_wusable hm1 <| rlp_addV <|
          rlp_st_hdr (by decide) h_s.slice_wusable (h_s.set_wusable_toBytes _) rfl rfl rfl rfl
            rfl (by cases h_s; rfl) hm1 fun m2 hm2 => ?_
        refine wp_join0 (fun mn => ∃ nb' : BitVec 64,
          let h_fin := h_wu.set_num_binary nb'
          Ctx hp h_fin vs_w R_ctx ∧ LitMem hp h_fin vs_w R_ctx R mn)
          (fun _ mn ⟨nb', hcx_fin, hmn⟩ => by
            rw [Blocks.get_here]
            obtain ⟨hst_fin, hb_fin, hl_fin, hw_fin, hwat_fin⟩ :=
              hb_s.of_compact_done hw0 hwat0 hdm0 hcl0 hsrc_s hred_le hsl_s hpeq_s
                (wu' := h_s.wusable + BitVec.ofNat 64 red) (nb' := nb')
            exact head_wp_jump rfl rfl <|
              hJs (BitVec.ofNat 64 end_v, h_wu.set_num_binary nb', vs_w) mn
                ⟨hst_fin, hb_fin, hl_fin, hw_fin, hwat_fin, hb_s.arena_eq, hcx_fin, hmn⟩) ?_
        intro _ hJnb
        refine rlp_ld_hdr (by decide) h_wu.slice_num_binary hm2 <|
          rlp_jnz_uge (fun _ => ?_) (fun _ => ?_)
        · refine rlp_ld_hdr (by decide) h_wu.slice_num_binary hm2 <| rlp_subV <|
            rlp_st_hdr (by decide) h_wu.slice_num_binary (h_wu.set_num_binary_toBytes _)
              rfl rfl rfl rfl rfl (by cases h_s; rfl) hm2 fun m3 hm3 => head_wp_jump rfl rfl <|
            hJnb m3 ⟨h_wu.num_binary - BitVec.ofNat 64 red,
              hCtx.hdr_step (h' := h_wu.set_num_binary _) (by cases h_s; rfl) hcx_wv, hm3⟩
        · have hnb_self : h_wu.set_num_binary h_wu.num_binary = h_wu := by cases h_s; rfl
          exact head_wp_jump rfl rfl <| hJnb m2 ⟨h_wu.num_binary,
            hnb_self.symm ▸ hCtx.hdr_step (h' := h_wu) (by cases h_s; rfl) hcx_wv,
            hnb_self.symm ▸ hm2⟩
  · -- Zero reductions (`red = 0`)
    have hr0 : red = 0 := hred_bv ▸ hr0_bv
    subst hr0
    obtain ⟨hw_c, hwat_c⟩ := hto_c.of_reduced0 hw0 hwat0 hdm0 hcl0 hsrc_lt
    exact head_wp_jump rfl rfl <| hJs (p_fin, h_c, vs_c) mb
      ⟨hb_c.hdr_step, hb_c.bounds, hb_c.lens, hw_c, hwat_c, hb_c.arena_eq, hcx_c, hmb⟩

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
