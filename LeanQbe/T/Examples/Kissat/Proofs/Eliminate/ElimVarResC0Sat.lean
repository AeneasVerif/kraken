/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarPureFast
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# `c0_sat` & Shared Resolution-Loop Invariants for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarResC0Sat`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`,
`set_option framecalc.check true`, `set_option framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. `c0_sat` Sub-Block Expressions (`@[expose] public def`) -/

@[expose] public noncomputable def evResMarkPushBody (hp fl vals scr cv : BitVec 64)
    (hdr ov hidx : BitVec 32) (Js : Cont []) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p1 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p1.fst, Arg.var cv, ()))
    fun p2 => Expr.jnz (Arg.var p2.fst)
    (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p3 =>
    Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p3.fst, Arg.imm 4, ())) fun p4 =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fl, Arg.var p4.fst, ())) fun p5 =>
    Expr.load i32 (Arg.var p5.fst) fun ld1 =>
    Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld1, Arg.imm 1, ())) fun p6 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var p6.fst, Arg.imm 0, ()))
      fun p7 => Expr.jnz (Arg.var p7.fst)
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p8 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p8.fst, Arg.imm 4, ())) fun p9 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fl, Arg.var p9.fst, ())) fun p10 =>
      Expr.load i32 (Arg.var p10.fst) fun ld2 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld2, Arg.imm 2, ())) fun p11 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var p11.fst, Arg.imm 0, ()))
        fun p12 => Expr.jnz (Arg.var p12.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p13 =>
        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p14 =>
        Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p13.fst, Arg.var p14.fst, ())) fun p15 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var vals, Arg.var p15.fst, ())) fun p16 =>
        Expr.load i8 (Arg.var p16.fst) fun ld_v =>
        Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p17 =>
        Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld_v, ())) fun p18 =>
        Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p17.fst, ())) fun p19 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
          (Arg.var p18.fst, Arg.var p19.fst, ())) fun p20 => Expr.jnz (Arg.var p20.fst)
          (Expr.group (fun _Js_p => Blocks.cons (fun (_b : Tup Val []) =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var hidx, ())) fun p21 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p21.fst, Arg.imm 4, ())) fun p22 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p22.fst, ())) fun p23 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var hidx, ())) fun p24 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p24.fst, Arg.imm 4, ())) fun p25 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p25.fst, ())) fun p26 =>
            Expr.load i32 (Arg.var p26.fst) fun ld_h =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_h, ())) fun p27 =>
            Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
              (Arg.var hp, Arg.var p27.fst, Arg.var ov, ()) fun c_push =>
            Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var c_push.fst, ())) fun p28 =>
            Expr.store (Arg.var p28.fst) (Arg.var p23.fst) (Expr.jump Js ())) Blocks.nil)
            fun Jp =>
            Expr.let_ (Op.mk (OpCode.and i32) (Arg.var hdr, Arg.imm 4194304, ())) fun p29 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
              (Arg.var p29.fst, Arg.imm 0, ())) fun p30 => Expr.jnz (Arg.var p30.fst)
              (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p31 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p31.fst, Arg.imm 4, ())) fun p32 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fl, Arg.var p32.fst, ())) fun p33 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p34 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p34.fst, Arg.imm 4, ())) fun p35 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fl, Arg.var p35.fst, ())) fun p36 =>
              Expr.load i32 (Arg.var p36.fst) fun ld3 =>
              Expr.let_ (Op.mk (OpCode.or i32) (Arg.var ld3, Arg.imm 16, ())) fun p37 =>
              Expr.store (Arg.var p37.fst) (Arg.var p33.fst) (Expr.jump Jp.fst ()))
              (Expr.jump Jp.fst ()))
          (Expr.jump Js ())) (Expr.jump Js ())) (Expr.jump Js ())) (Expr.jump Js ())

@[expose] public noncomputable def evResC0SatDelExpr (hp ar vals scr : BitVec 64)
    (c0 csz0 l0 qk0 : BitVec 32) (J579 : Cont [.bool, i32]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var c0, ())) fun p1 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p2.fst, ())) fun p3 =>
  Expr.load i32 (Arg.var p3.fst) fun hdr =>
  Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count" (Arg.var hp, Arg.var hdr, ())
    fun _c =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var c0, ())) fun p4 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p4.fst, Arg.imm 4, ())) fun p5 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p5.fst, ())) fun p6 =>
  Expr.let_ (Op.mk (OpCode.or i32) (Arg.var hdr, Arg.imm 524288, ())) fun p7 =>
  Expr.store (Arg.var p7.fst) (Arg.var p6.fst)
  (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 472, ())) fun p8 =>
  Expr.load i64 (Arg.var p8.fst) fun ld_ag =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_ag, Arg.imm 3, ())) fun p9 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var csz0, ())) fun p10 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p9.fst, Arg.var p10.fst, ())) fun p11 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 472, ())) fun p12 =>
  Expr.store (Arg.var p11.fst) (Arg.var p12.fst)
  (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 800, ())) fun p13 =>
  Expr.load i64 (Arg.var p13.fst) fun ld_fl =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun p14 =>
  Expr.load i64 (Arg.var p14.fst) fun ld_cv =>
  Expr.group (fun _J621 => Blocks.cons (fun (b_hidx : Tup Val [i32]) =>
    Expr.group (fun J623 => Blocks.cons (fun (b_k2 : Tup Val [i32]) =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
        (Arg.var b_k2.fst, Arg.var csz0, ())) fun p15 => Expr.jnz (Arg.var p15.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var c0, ())) fun p16 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p16.fst, Arg.imm 3, ())) fun p17 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var b_k2.fst, ())) fun p18 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p17.fst, Arg.var p18.fst, ())) fun p19 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p19.fst, Arg.imm 4, ())) fun p20 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p20.fst, ())) fun p21 =>
        Expr.load i32 (Arg.var p21.fst) fun l2 =>
        Expr.group (fun _J633 => Blocks.cons (fun (_b : Tup Val []) =>
          Expr.let_ (Op.mk (OpCode.add i32) (Arg.var b_k2.fst, Arg.imm 1, ())) fun p22 =>
          Expr.jump J623.fst (Arg.var p22.fst, ())) Blocks.nil) fun J633 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var l2, Arg.var l0, ()))
          fun p23 => Expr.jnz (Arg.var p23.fst)
          (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var l2, Arg.imm 1, ())) fun p24 =>
          Expr.group (fun _J638 => Blocks.cons (fun (_b : Tup Val []) =>
            Expr.jump J633.fst ()) Blocks.nil) fun J638 =>
          evResMarkPushBody hp ld_fl vals scr ld_cv hdr p24.fst b_hidx.fst J638.fst)
          (Expr.jump J633.fst ()))
        (Expr.jump J579 (Arg.imm true, Arg.var qk0, ()))) Blocks.nil) fun J623 =>
    Expr.jump J623.fst (Arg.imm 0, ())) Blocks.nil) fun J621 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 928, ())) fun p25 =>
  Expr.load i64 (Arg.var p25.fst) fun ld_sc =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool rfl) (Arg.var ld_sc, Arg.imm 16384, ()))
    fun p26 => Expr.jnz (Arg.var p26.fst)
    (Expr.jump J621.fst (Arg.imm 4133, ())) (Expr.jump J621.fst (Arg.imm 1059, ()))))

@[expose] public noncomputable def evResC0SatExpr (hp ar vals scr : BitVec 64)
    (a_lit c0 : BitVec 32) (J428 : Cont [.bool]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var c0, Arg.imm 2147483648, ())) fun p1 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var p1.fst, Arg.imm 0, ()))
    fun p2 => Expr.jnz (Arg.var p2.fst)
    (Expr.group (fun _J556 => Blocks.cons (fun (b : Tup Val [.bool]) =>
      Expr.jump J428 (Arg.var b.fst, ())) Blocks.nil) fun J556 =>
    Expr.let_ (Op.mk (OpCode.and i32) (Arg.var c0, Arg.imm 2147483647, ())) fun p3 =>
    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p3.fst, ())) fun p4 =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var vals, Arg.var p4.fst, ())) fun p5 =>
    Expr.load i8 (Arg.var p5.fst) fun ld_v =>
    Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p6 =>
    Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld_v, ())) fun p7 =>
    Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p6.fst, ())) fun p8 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i32 Ty.bool rfl) (Arg.var p7.fst, Arg.var p8.fst, ()))
      fun p9 => Expr.jnz (Arg.var p9.fst)
      (Expr.jump J556.fst (Arg.imm true, ())) (Expr.jump J556.fst (Arg.imm false, ())))
    (Expr.group (fun _J566 => Blocks.cons (fun (b : Tup Val [.bool]) =>
      Expr.jump J428 (Arg.var b.fst, ())) Blocks.nil) fun J566 =>
    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var c0, ())) fun p3 =>
    Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p3.fst, Arg.imm 4, ())) fun p4 =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p4.fst, ())) fun p5 =>
    Expr.load i32 (Arg.var p5.fst) fun hdr =>
    Expr.let_ (Op.mk (OpCode.and i32) (Arg.var hdr, Arg.imm 524288, ())) fun p6 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var p6.fst, Arg.imm 0, ()))
      fun p7 => Expr.jnz (Arg.var p7.fst) (Expr.jump J566.fst (Arg.imm true, ()))
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var c0, ())) fun p8 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p8.fst, Arg.imm 2, ())) fun p9 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p9.fst, Arg.imm 4, ())) fun p10 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p10.fst, ())) fun p11 =>
      Expr.load i32 (Arg.var p11.fst) fun csz0 =>
      Expr.group (fun _J579 => Blocks.cons (fun (b : Tup Val [.bool, i32]) =>
        Expr.jump J566.fst (Arg.var b.fst, ())) Blocks.nil) fun J579 =>
      Expr.group (fun J581 => Blocks.cons (fun (b_qk : Tup Val [i32]) =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
          (Arg.var b_qk.fst, Arg.var csz0, ())) fun p12 => Expr.jnz (Arg.var p12.fst)
          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var c0, ())) fun p13 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p13.fst, Arg.imm 3, ())) fun p14 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var b_qk.fst, ())) fun p15 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p14.fst, Arg.var p15.fst, ())) fun p16 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p16.fst, Arg.imm 4, ())) fun p17 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p17.fst, ())) fun p18 =>
          Expr.load i32 (Arg.var p18.fst) fun l0 =>
          Expr.group (fun _J591 => Blocks.cons (fun (_b : Tup Val []) =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var b_qk.fst, Arg.imm 1, ())) fun p19 =>
            Expr.jump J581.fst (Arg.var p19.fst, ())) Blocks.nil) fun J591 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var l0, Arg.var a_lit, ()))
            fun p20 => Expr.jnz (Arg.var p20.fst)
            (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var l0, ())) fun p21 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var vals, Arg.var p21.fst, ())) fun p22 =>
            Expr.load i8 (Arg.var p22.fst) fun ld_v =>
            Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p23 =>
            Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld_v, ())) fun p24 =>
            Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p23.fst, ())) fun p25 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i32 Ty.bool rfl)
              (Arg.var p24.fst, Arg.var p25.fst, ())) fun p26 => Expr.jnz (Arg.var p26.fst)
              (evResC0SatDelExpr hp ar vals scr c0 csz0 l0 b_qk.fst J579.fst)
              (Expr.jump J591.fst ()))
            (Expr.jump J591.fst ()))
          (Expr.jump J579.fst (Arg.imm false, Arg.var b_qk.fst, ()))) Blocks.nil) fun J581 =>
      Expr.jump J581.fst (Arg.imm 0, ())))

/-! ## 2. Shared Invariants & Pure Helpers -/

@[expose] public def BveSlotOk (F_cur : List (List Nat)) (cv al : Nat) (ar : List (BitVec 32))
    (lit : Nat) (w : BitVec 32) : Prop :=
  if (w &&& 0x80000000#32) ≠ 0#32 then
    let ot := (w &&& 0x7FFFFFFF#32).toNat
    ot < 2 * cv ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, ot])
  else
    w.toNat ∈ arenaClauseRefs ar al

public theorem bveSlotOk_of_entry {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (h : BveEntryOk F_cur cv al ar lit w) : BveSlotOk F_cur cv al ar lit w := by
  unfold BveEntryOk at h; unfold BveSlotOk
  by_cases hc : (w &&& 0x80000000#32) ≠ 0#32
  · simp only [eq_true hc, ↓reduceIte] at h ⊢; exact h
  · simp only [eq_false hc, ↓reduceIte] at h ⊢; exact h.1

public theorem bveSlotOk_congr_refs {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (h : BveSlotOk F_cur cv al ar lit w) (hr : arenaClauseRefs ar' al' = arenaClauseRefs ar al) :
    BveSlotOk F_cur cv al' ar' lit w := by
  unfold BveSlotOk; rwa [hr]

@[expose] public def EvC0Ok (F_cur : List (List Nat)) (cv al : Nat) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (a_lit c0 : BitVec 32) : Prop :=
  if (c0 &&& 0x80000000#32) ≠ 0#32 then
    let ot := (c0 &&& 0x7FFFFFFF#32).toNat
    ot < 2 * cv ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [a_lit.toNat, ot]) ∧
    vals[ot]?.getD 0#8 ≠ 1#8
  else
    c0.toNat ∈ arenaClauseRefs ar al ∧
    (∀ l ∈ arenaClauseLits ar c0.toNat, l < 2 * cv) ∧
    ((arenaClauseLits ar c0.toNat).map (· / 2)).Nodup ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar c0.toNat)) ∧
    ∀ l ∈ arenaClauseLits ar c0.toNat, l ≠ a_lit.toNat → vals[l]?.getD 0#8 ≠ 1#8

public structure EvResState (F : ElimExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp r_off : BitVec 64) (h0 : FullHdr) (vs0 vs2 vsG : ArrVals) (R : Mem 64 → Prop)
    (rp : BitVec 64) (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  inv : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m
  refs : arenaClauseRefs vs.arena h.arena_len.toNat = arenaClauseRefs vs2.arena h0.arena_len.toNat
  alen : h.arena_len = h0.arena_len
  cv : h.cur_vars = h0.cur_vars
  scap : h.scratch_cap = h0.scratch_cap
  pre : ∀ idx < bveHeapIdx h0, vs.scratch_buf[idx]? = vsG.scratch_buf[idx]?
  hhi : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
  r_lo : r_off.toNat ≤ rp.toNat
  r_hi : rp.toNat ≤ h0.scratch_cap.toNat
  res : ResBufOk F_cur h0.cur_vars.toNat vs.scratch_buf rp.toNat r_off.toNat

public structure EvSideBounds (F_cur : List (List Nat)) (r_off : BitVec 64)
    (h0 : FullHdr) (vs2 vsG : ArrVals)
    (a_off a_n a_mask a_lit b_off b_n b_mask : BitVec 32) : Prop where
  al_lt : a_lit.toNat < 2 * h0.cur_vars.toNat
  a_off_hi : a_off.toNat + a_n.toNat ≤ bveHeapIdx h0
  b_off_hi : b_off.toNat + b_n.toNat ≤ bveHeapIdx h0
  a_mask_hi : a_mask.toNat + (a_n.toNat + 31) / 32 ≤ bveHeapIdx h0
  b_mask_hi : b_mask.toNat + (b_n.toNat + 31) / 32 ≤ bveHeapIdx h0
  bhi_lt_r : bveHeapIdx h0 < r_off.toNat
  r_off_le : r_off.toNat ≤ h0.scratch_cap.toNat
  scap_ge : 2048 ≤ h0.scratch_cap.toNat
  a_ok : ∀ i < a_n.toNat,
    BveSlotOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena a_lit.toNat
      (vsG.scratch_buf[a_off.toNat + i]?.getD 0#32)
  b_ok : ∀ j < b_n.toNat,
    BveSlotOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena (a_lit.toNat ^^^ 1)
      (vsG.scratch_buf[b_off.toNat + j]?.getD 0#32)

public theorem nat_two_mul_xor1 (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    simp [show (2 * n + 1) / 2 = n by omega, show (2 * n) / 2 = n by omega]

public theorem EvSideBounds.swap {F_cur : List (List Nat)} {r_off : BitVec 64}
    {h0 : FullHdr} {vs2 vsG : ArrVals} {a_off a_n a_mask a_lit b_off b_n b_mask b_lit : BitVec 32}
    (hb : EvSideBounds F_cur r_off h0 vs2 vsG a_off a_n a_mask a_lit b_off b_n b_mask)
    (hbl : b_lit.toNat = a_lit.toNat ^^^ 1) :
    EvSideBounds F_cur r_off h0 vs2 vsG b_off b_n b_mask b_lit a_off a_n a_mask := by
  refine ⟨by rw [hbl]; exact elim_nat_xor1_lt_two_mul hb.al_lt, hb.b_off_hi, hb.a_off_hi,
    hb.b_mask_hi, hb.a_mask_hi, hb.bhi_lt_r, hb.r_off_le, hb.scap_ge, ?_, ?_⟩
  · intro i hi; rw [hbl]; exact hb.b_ok i hi
  · intro j hj
    have hxor : b_lit.toNat ^^^ 1 = a_lit.toNat := by rw [hbl]; exact nat_xor1_xor1 _
    rw [hxor]; exact hb.a_ok j hj

public theorem resBufOk_congr_range {F_cur : List (List Nat)} {cv r_end p : Nat}
    {scr scr' : List (BitVec 32)}
    (h : ResBufOk F_cur cv scr r_end p)
    (heq : ∀ i, p ≤ i → i < r_end → scr'[i]? = scr[i]?) :
    ResBufOk F_cur cv scr' r_end p := by
  induction h with
  | nil => exact .nil
  | @cons p sz hle hsz hlt hnd hent htail ih =>
    have h1 : ∀ k < sz, scr'[p + 1 + k]? = scr[p + 1 + k]? :=
      fun k hk => heq (p + 1 + k) (by omega) (by omega)
    refine .cons hle (by rw [heq p (Nat.le_refl _) (by omega)]; exact hsz)
      (fun k hk => by rw [h1 k hk]; exact hlt k hk)
      (by
        have hm : (List.range sz).map (fun k => (scr'[p + 1 + k]?.getD 0#32).toNat / 2) =
            (List.range sz).map (fun k => (scr[p + 1 + k]?.getD 0#32).toNat / 2) :=
          List.map_congr_left fun k hk => by rw [List.mem_range] at hk; rw [h1 k hk]
        rw [hm]; exact hnd)
      (by
        have hm : (List.range sz).map (fun k => (scr'[p + 1 + k]?.getD 0#32).toNat) =
            (List.range sz).map (fun k => (scr[p + 1 + k]?.getD 0#32).toNat) :=
          List.map_congr_left fun k hk => by rw [List.mem_range] at hk; rw [h1 k hk]
        rw [hm]; exact hent)
      (ih fun i hi1 hi2 => heq i (by omega) hi2)

public theorem wp_ternary_u32_any {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t f : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t.val else f.val, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b) (Expr.jump Js.fst (t, ()))
          (Expr.jump Js.fst (f, ()))) m := by
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun x m' => x = (if b then t.val else f.val) ∧ m' = m) ?_ ?_
  · rintro _ x m' ⟨rfl, rfl⟩; rw [Blocks.get_here]; exact hk
  · intro _ hJ
    cases b <;> sym =>
     fsteps_nogrp
     ftactic => exact ⟨rfl, rfl⟩

private theorem mem_arenaClauseLits_of_idx {ar : List (BitVec 32)} {cr k : Nat}
    (hk : k < arenaClauseSize ar cr) (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length) :
    (ar[cr + 3 + k]'(by omega)).toNat ∈ arenaClauseLits ar cr := by
  unfold arenaClauseLits; rw [List.mem_map]
  refine ⟨ar[cr + 3 + k]'(by omega), ?_, rfl⟩
  rw [List.mem_iff_getElem]
  exact ⟨k, by simp; omega, by simp⟩

private theorem forall_arenaClauseLits_of_idx {ar : List (BitVec 32)} {cr : Nat}
    {P : Nat → Prop} (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length)
    (hP : ∀ k < arenaClauseSize ar cr, P (ar[cr + 3 + k]?.getD 0#32).toNat) :
    ∀ l ∈ arenaClauseLits ar cr, P l := by
  intro l hl; unfold arenaClauseLits at hl; rw [List.mem_map] at hl
  obtain ⟨x, hx, rfl⟩ := hl; rw [List.mem_iff_getElem] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  simp only [List.length_take, List.length_drop, Nat.lt_min] at hk
  simp only [List.getElem_take, List.getElem_drop]
  have h := hP k hk.1
  rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h

private theorem bv8_ne_one_of_not_sgt0 {b : BitVec 8}
    (hnsgt : BitVec.slt 0#32 (BitVec.signExtend 32 b) = false) : b ≠ 1#8 := by
  intro h; subst h; exact absurd hnsgt (by decide)

/-! ## 3. Mark-Push & `c0_sat` WP Proofs -/

private theorem ev_res_mark_push_wp {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {hdr ov hidx : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hscap_ge : 2048 ≤ h.scratch_cap.toNat) (hhidx_eq : hidx.toNat = bveHeapIdx h)
    (hhlen_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hK : ∀ (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h vs' m' →
      vs'.arena = vs.arena → vs'.values = vs.values →
      vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      (∀ i < h.scratch_cap.toNat, i ≠ bveHeapIdx h → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.group (fun _Js => Blocks.cons k Blocks.nil) fun Js =>
        evResMarkPushBody hp h.flags h.values h.scratch_buf h.cur_vars hdr ov hidx Js.fst) m := by
  dsimp only [evResMarkPushBody]
  refine wp_join_state (ts := []) (α := ArrVals) (fun _ => ())
    (fun vs' m' =>
      ElimVarInv F F0 F_cur hp h0 vs0 R h vs' m' ∧
      vs'.arena = vs.arena ∧ vs'.values = vs.values ∧
      vs'.watch_vec = vs.watch_vec ∧ vs'.watch_stk = vs.watch_stk ∧
      (∀ i < h.scratch_cap.toNat, i ≠ bveHeapIdx h → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ?_ ?_
  · rintro _ vs' m' ⟨hs', har', hval', hwv', hws', hscr_oth, hhi'⟩
    rw [Blocks.get_here]
    exact hK vs' m' hs' har' hval' hwv' hws' hscr_oth hhi'
  · intro _ hJ
    have hnoop := hJ vs m ⟨hs, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, hhlen_ok⟩
    have hfl_len : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
    have hval_len : vs.values.length = 2 * h.max_vars.toNat := hs.lens .values (by decide)
    have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
      hs.lens .scratch_buf (by decide)
    have hmv := hs.bounds.max_vars_lt
    have hcv := hs.bounds.cur_vars_le
    have hsc := hs.cap.scratch_cap_lt
    have hm_fl : (Eq (h.At hp) ⋆ (array (t := i32) h.flags vs.flags ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evFlArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
      have hm := hs.mem
      rw [ArrSet.carve (h := h) (vs := vs) evFlArrs evFlArrs_sub
        elimVarArrs_nodup evFlArrs_nodup] at hm
      exact ev_sep_carve1.mp hm
    sym =>
     fsteps_nogrp
     · ftactic =>
        have hm_val : (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆
            (ArrSet h (elimVarArrs.filter (· ∉ evValsArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
          have hm := hs.mem
          rw [ArrSet.carve (h := h) (vs := vs) evValsArrs evValsArrs_sub
            elimVarArrs_nodup evValsArrs_nodup] at hm
          exact ev_sep_carve1.mp hm
        clear hm_fl
        sym =>
         fsteps_nogrp
         · ftactic =>
            refine wp_join_state (ts := []) (α := ArrVals) (fun _ => ())
              (fun vsF mF =>
                ElimVarInv F F0 F_cur hp h0 vs0 R h vsF mF ∧
                vsF.arena = vs.arena ∧ vsF.values = vs.values ∧
                vsF.watch_vec = vs.watch_vec ∧ vsF.watch_stk = vs.watch_stk ∧
                vsF.scratch_buf = vs.scratch_buf) ?_ ?_
            · rintro _ vsF mF ⟨hsF, harF, hvalF, hwvF, hwsF, hscrF⟩
              rw [Blocks.get_here]; dsimp only
              have hscr_lenF : vsF.scratch_buf.length = h.scratch_cap.toNat :=
                hsF.lens .scratch_buf (by decide)
              have hhidx_lt : hidx.toNat < h.scratch_cap.toNat := by
                rw [hhidx_eq]; unfold bveHeapIdx; split <;> omega
              have hm_scr : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vsF.scratch_buf ⋆
                  (ArrSet h (elimVarArrs.filter (· ∉ evScrArrs)) vsF ⋆ (F hp h ⋆ R)))) mF := by
                have hm := hsF.mem
                rw [ArrSet.carve (h := h) (vs := vsF) evScrArrs evScrArrs_sub
                  elimVarArrs_nodup evScrArrs_nodup] at hm
                exact ev_sep_carve1.mp hm
              clear hm_val
              sym =>
               fsteps_nogrp
               ftactic =>
                have hhlenF : ((vsF.scratch_buf[hidx.toNat]'(by
                    rw [hscr_lenF]; exact hhidx_lt)).setWidth 64).toNat ≤ h.cur_vars.toNat := by
                  rw [FC.bv32_setWidth64_toNat]
                  have h1 := hhlen_ok
                  rw [← hhidx_eq, ← hscrF,
                    List.getElem?_eq_getElem (by rw [hscr_lenF]; exact hhidx_lt),
                    Option.getD_some] at h1
                  exact h1
                refine elimVar_call_heap_push hPush hsF hhlenF ?_
                intro hlen1 vs1 m1 hle1 hs1 har1 hval1 hscr1 hwv1 hws1 _hfl1
                have hscr_len1 : vs1.scratch_buf.length = h.scratch_cap.toNat :=
                  hs1.lens .scratch_buf (by decide)
                have hm_scr1 : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs1.scratch_buf ⋆
                    (ArrSet h (elimVarArrs.filter (· ∉ evScrArrs)) vs1 ⋆ (F hp h ⋆ R)))) m1 := by
                  have hm := hs1.mem
                  rw [ArrSet.carve (h := h) (vs := vs1) evScrArrs evScrArrs_sub
                    elimVarArrs_nodup evScrArrs_nodup] at hm
                  exact ev_sep_carve1.mp hm
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  rename_i mS pkS hpkS_eq hpkS_len hmS
                  have hsS := ev_set_scr_hidx hs1 hpkS_len hmS
                  refine hJ { vs1 with scratch_buf := pkS } mS
                    ⟨hsS, har1.trans harF, hval1.trans hvalF, hwv1.trans hwvF, hws1.trans hwsF,
                     fun i hi hne => ?_, ?_⟩
                  · dsimp only
                    rw [hpkS_eq, List.getElem?_set_ne (by rw [hhidx_eq]; exact fun h => hne h.symm),
                      hscr1, hscrF]
                  · dsimp only
                    have hlt_lim : hlen1.toNat < 2 ^ 32 := by unfold dimacsBound at hmv; omega
                    rw [hpkS_eq, ← hhidx_eq, List.getElem?_set_self (by
                      rw [hscr_len1]; exact hhidx_lt), Option.getD_some,
                      BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt_lim]
                    exact hle1
            · intro _ hJp
              have hm_fl2 : (Eq (h.At hp) ⋆ (array (t := i32) h.flags vs.flags ⋆
                  (ArrSet h (elimVarArrs.filter (· ∉ evFlArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
                have hm := hs.mem
                rw [ArrSet.carve (h := h) (vs := vs) evFlArrs evFlArrs_sub
                  elimVarArrs_nodup evFlArrs_nodup] at hm
                exact ev_sep_carve1.mp hm
              clear hm_val
              sym =>
               fsteps_nogrp
               · ftactic =>
                  rename_i mF pkF hpkF_eq hpkF_len hmF
                  exact hJp { vs with flags := pkF } mF
                    ⟨ev_set_fl_elim_c hs hpkF_len hmF, rfl, rfl, rfl, rfl, rfl⟩
               · ftactic => exact hJp vs m ⟨hs, rfl, rfl, rfl, rfl, rfl⟩
         · ftactic => exact hnoop
     · ftactic => exact hnoop
     · ftactic => exact hnoop
     · ftactic => exact hnoop

private theorem ev_res_c0_sat_del_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp r_off rp : BitVec 64}
    {c0 csz0 l0 qk0 : BitVec 32} {h0 h : FullHdr} {vs0 vs2 vsG vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {J579 : Cont [.bool, i32]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hst : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp h vs m)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat) (hbhi_lt_r : bveHeapIdx h0 < r_off.toNat)
    (hcr : c0.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsz_eq : csz0.toNat = arenaClauseSize vs.arena c0.toNat)
    (hJ579 : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp h' vs' m' →
      J579 (true, qk0, ()) m') :
    wp Γ Q X (evResC0SatDelExpr hp h0.arena h0.values h0.scratch_buf c0 csz0 l0 qk0 J579) m := by
  dsimp only [evResC0SatDelExpr]
  have hs := hst.inv
  have har_len : vs.arena.length = h.arena_cap.toNat := hs.lens .arena (by decide)
  have hwf := hs.wit.arena.refs_wf c0.toNat hcr
  have hac_lt := hs.bounds.arena_cap_lt
  have hal_le := hs.bounds.arena_len_le
  have har_p : h.arena = h0.arena := congrArg FullHdrCfg.arena hs.frame.cfg
  have hm_ar : (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evArenaArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
    have hm := hs.mem
    rw [ArrSet.carve (h := h) (vs := vs) evArenaArrs evArenaArrs_sub
      elimVarArrs_nodup evArenaArrs_nodup] at hm
    exact ev_sep_carve1.mp hm
  rw [har_p] at hm_ar
  sym =>
   fsteps_nogrp
   ftactic =>
    refine elimVar_call_dec_clause hF hDec hs ?_
    intro hD mD hsD hcvD halD hscD _helD _hecD _hcfgD
    have har_pD : hD.arena = h0.arena := congrArg FullHdrCfg.arena hsD.frame.cfg
    have hm_arD := elimVar_carve_pure hsD
    have har_lenD : vs.arena.length = hD.arena_cap.toNat := hsD.lens .arena (by decide)
    have hac_ltD := hsD.bounds.arena_cap_lt
    have hal_leD := hsD.bounds.arena_len_le
    rw [har_pD] at hm_arD
    sym =>
     fsteps_nogrp
     ftactic =>
      rename_i mA pkA hpkA_eq hpkA_len hmA mG hmG
      rw [← har_pD] at hmG
      have hcrD : c0.toNat ∈ arenaClauseRefs vs.arena hD.arena_len.toNat := by
        rw [halD]; exact hcr
      let ar' := vs.arena.set c0.toNat (vs.arena[c0.toNat]?.getD 0#32 ||| 0x00080000#32)
      let vsG1 : ArrVals := { vs with arena := ar' }
      let hG := hD.set_arena_garbage (hD.arena_garbage + 3#64 + csz0.setWidth 64)
      have hpkA_val : pkA = ar' := by
        dsimp only [ar']
        rw [hpkA_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hsG : ElimVarInv F F0 F_cur hp h0 vs0 R hG vsG1 mG := by
        rw [hpkA_val] at hmG
        exact elimVar_mark_garb hF hsD hcrD hmG
      have hscG : hG.scratch_cap = h0.scratch_cap := hscD.trans hst.scap
      have hcvG : hG.cur_vars = h0.cur_vars := hcvD.trans hst.cv
      have halG : hG.arena_len = h0.arena_len := halD.trans hst.alen
      have hbhiG : bveHeapIdx hG = bveHeapIdx h0 := by simp [bveHeapIdx, hscG]
      have hrefsG : arenaClauseRefs vsG1.arena hG.arena_len.toNat =
          arenaClauseRefs vs2.arena h0.arena_len.toNat := by
        have hgarb : GateClausesMarkedGarb (fun i => i = c0.toNat) vs.arena ar' :=
          ⟨List.length_set, fun i hi => by
            by_cases he : i = c0.toNat
            · right; exact ⟨he, by subst he; rw [List.getElem?_set_self hi]⟩
            · left; exact List.getElem?_set_ne (Ne.symm he)⟩
        have h1 := (gateClausesMarkedGarb_preserves_arena (by omega) hsD.wit.arena
          hsD.wit.srch_ok hgarb (fun _ hi => hi ▸ hcrD)).1
        change arenaClauseRefs ar' hD.arena_len.toNat = _
        rw [h1, halD]; exact hst.refs
      have hstG : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp hG vsG1 mG :=
        ⟨hsG, hrefsG, halG, hcvG, hscG, hst.pre,
         by change (vs.scratch_buf[bveHeapIdx hG]?.getD 0#32).toNat ≤ hD.cur_vars.toNat
            rw [hbhiG, hcvD]; rw [← show bveHeapIdx h = bveHeapIdx h0 by
              simp [bveHeapIdx, hst.scap]]; exact hst.hhi,
         hst.r_lo, hst.r_hi, hst.res⟩
      refine wp_ternary_u32_load_sc (ev_sep_lr4.mpr hsG.mem) _ ?_
      dsimp only
      let hidx : BitVec 32 := if BitVec.ule 16384#64 hG.scratch_cap then 4133#32 else 1059#32
      have hhidx : hidx.toNat = bveHeapIdx hG := by
        dsimp only [hidx, bveHeapIdx, BitVec.ule]
        by_cases h16 : 16384 ≤ hG.scratch_cap.toNat <;> simp [h16]
      have hszG : csz0.toNat = arenaClauseSize vsG1.arena c0.toNat := by
        rw [hsz_eq]; unfold arenaClauseSize
        change _ = ((vs.arena.set c0.toNat _)[c0.toNat + 2]?.getD 0#32).toNat
        rw [List.getElem?_set_ne (by omega)]
      have hcrG : c0.toNat ∈ arenaClauseRefs vsG1.arena hG.arena_len.toNat := by
        rw [hrefsG, ← hst.refs]; exact hcr
      have hwfG := hsG.wit.arena.refs_wf c0.toNat hcrG
      refine wp_while_state (ts := [i32]) (α := BitVec 32 × ArrVals) (fun s => (s.1, ()))
        (fun s => csz0.toNat - s.1.toNat)
        (fun (k2, vsK) mK =>
          EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp hG vsK mK ∧
          vsK.arena = vsG1.arena ∧ k2.toNat ≤ csz0.toNat) ?_ ?_
      · intro _ hInit
        sym =>
         fsteps_nogrp
         ftactic => exact hInit (0#32, vsG1) mG ⟨hstG, rfl, Nat.zero_le _⟩
      · rintro _ ⟨k2, vsK⟩ mK ⟨hstK, harK, hk2_le⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        have hsK := hstK.inv
        have har_lenK : vsK.arena.length = hG.arena_cap.toNat := hsK.lens .arena (by decide)
        have har_pK : hG.arena = h0.arena := congrArg FullHdrCfg.arena hsK.frame.cfg
        have hval_pK : hG.values = h0.values := congrArg FullHdrCfg.values hsK.frame.cfg
        have hscr_pK : hG.scratch_buf = h0.scratch_buf :=
          congrArg FullHdrCfg.scratch_buf hsK.frame.cfg
        have hm_arK : (Eq (hG.At hp) ⋆ (array (t := i32) hG.arena vsK.arena ⋆
            (ArrSet hG (elimVarArrs.filter (· ∉ evArenaArrs)) vsK ⋆ (F hp hG ⋆ R)))) mK := by
          have hm := hsK.mem
          rw [ArrSet.carve (h := hG) (vs := vsK) evArenaArrs evArenaArrs_sub
            elimVarArrs_nodup evArenaArrs_nodup] at hm
          exact ev_sep_carve1.mp hm
        rw [har_pK] at hm_arK
        have hac_ltK := hsK.bounds.arena_cap_lt
        have hal_leK := hsK.bounds.arena_len_le
        sym =>
         fsteps_nogrp
         · ftactic =>
            have hk2_lt : k2.toNat < csz0.toNat := by assumption
            have hk2_1 : (k2 + 1#32).toNat = k2.toNat + 1 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold dimacsBound at hac_ltK; omega)]
            refine wp_join_state (ts := []) (α := ArrVals) (fun _ => ())
              (fun vsN mN =>
                EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp hG vsN mN ∧
                vsN.arena = vsG1.arena) ?_ ?_
            · rintro _ vsN mN ⟨hstN, harN⟩
              rw [Blocks.get_here]
              sym =>
               fsteps_nogrp
               ftactic =>
                exact hLoop (k2 + 1#32, vsN) mN (by dsimp only; omega) ⟨hstN, harN, by omega⟩
            · intro _ hJnext
              sym =>
               fsteps_nogrp
               · ftactic =>
                  rw [← hval_pK, ← hscr_pK]
                  refine ev_res_mark_push_wp (h := hG) hPush hsK
                    (by rw [hscG]; exact hscap_ge) hhidx hstK.hhi ?_
                  intro vsN mN hsN harN _hvalN _hwvN _hwsN hscr_oth hhiN
                  have hpreN : ∀ idx < bveHeapIdx h0,
                      vsN.scratch_buf[idx]? = vsG.scratch_buf[idx]? := fun idx hi => by
                    have := hstK.r_lo; have := hstK.r_hi
                    rw [hscr_oth idx (by rw [hscG]; omega) (by rw [hbhiG]; omega)]
                    exact hstK.pre idx hi
                  have hresN : ResBufOk F_cur h0.cur_vars.toNat vsN.scratch_buf
                      rp.toNat r_off.toNat :=
                    resBufOk_congr_range hstK.res fun idx hi1 hi2 =>
                      have := hstK.r_hi
                      hscr_oth idx (by rw [hscG]; omega) (by rw [hbhiG]; omega)
                  exact hJnext vsN mN ⟨⟨hsN, harN ▸ hstK.refs, hstK.alen, hstK.cv, hstK.scap,
                    hpreN, hhiN, hstK.r_lo, hstK.r_hi, hresN⟩, harN.trans harK⟩
               · ftactic => exact hJnext vsK mK ⟨hstK, harK⟩
         · ftactic => exact hJ579 hG vsK mK hstK

public theorem ev_res_c0_sat_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp r_off rp : BitVec 64}
    {a_lit c0 : BitVec 32} {h0 h : FullHdr} {vs0 vs2 vsG vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {J428 : Cont [.bool]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hst : EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp h vs m)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat) (hbhi_lt_r : bveHeapIdx h0 < r_off.toNat)
    (hc0_slot : BveSlotOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena a_lit.toNat c0)
    (hJ428 : ∀ (sat : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp h' vs' m' →
      (sat = false →
        EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0) →
      J428 (sat, ()) m') :
    wp Γ Q X (evResC0SatExpr hp h0.arena h0.values h0.scratch_buf a_lit c0 J428) m := by
  dsimp only [evResC0SatExpr]
  have hs := hst.inv
  have har_p : h.arena = h0.arena := congrArg FullHdrCfg.arena hs.frame.cfg
  have hval_p : h.values = h0.values := congrArg FullHdrCfg.values hs.frame.cfg
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hs.lens .values (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hs.lens .arena (by decide)
  have hmv := hs.bounds.max_vars_lt
  have hcv_le := hs.bounds.cur_vars_le
  have hac_lt := hs.bounds.arena_cap_lt
  have hal_le := hs.bounds.arena_len_le
  have hc0_cur : BveSlotOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena a_lit.toNat c0 := by
    rw [hst.cv]
    exact bveSlotOk_congr_refs hc0_slot hst.refs
  sym =>
   fsteps_nogrp
   · ftactic =>
      have hbin : (c0 &&& 0x80000000#32) ≠ 0#32 := by assumption
      have hot : (c0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [a_lit.toNat, (c0 &&& 0x7FFFFFFF#32).toNat]) := by
        unfold BveSlotOk at hc0_cur; rw [ite_eq_left (fun h => absurd h hbin)] at hc0_cur
        exact hc0_cur
      refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ()))
        (fun b m' => m' = m ∧ (b = false →
          vs.values[(c0 &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8)) ?_ ?_
      · rintro _ b m' ⟨hm', hnb⟩
        subst m'; rw [Blocks.get_here]; dsimp only
        refine hJ428 b h vs m hst fun hbf => ?_
        unfold EvC0Ok; rw [ite_eq_left (fun h => absurd h hbin), ← hst.cv]
        exact ⟨hot.1, hot.2, hnb hbf⟩
      · intro _ hJ556
        have hm_val : (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆
            (ArrSet h (elimVarArrs.filter (· ∉ evValsArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
          have hm := hs.mem
          rw [ArrSet.carve (h := h) (vs := vs) evValsArrs evValsArrs_sub
            elimVarArrs_nodup evValsArrs_nodup] at hm
          exact ev_sep_carve1.mp hm
        rw [hval_p] at hm_val
        sym =>
         fsteps_nogrp
         · ftactic => exact ⟨rfl, fun h => by cases h⟩
         · ftactic =>
            rename_i hc
            refine ⟨rfl, fun _ => ?_⟩
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            have hmask : (c0 &&& 0x7FFFFFFF#32).toNat = c0.toNat % 2147483648 :=
              elim_bv32_and_litMask_toNat c0
            exact bv8_ne_one_of_not_sgt0 (by simpa only [hmask] using hc)
   · ftactic =>
      have hnb : (c0 &&& 0x80000000#32) = 0#32 := by assumption
      have hcr : c0.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
        unfold BveSlotOk at hc0_cur; rw [ite_eq_right (fun h => h hnb)] at hc0_cur; exact hc0_cur
      have hwf := hs.wit.arena.refs_wf c0.toNat hcr
      refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals) (fun s => (s.1, ()))
        (fun (sat, h', vs') m' =>
          EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp h' vs' m' ∧
          (sat = false →
            EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0)) ?_ ?_
      · rintro _ ⟨sat, h', vs'⟩ m' ⟨hst', hok'⟩
        rw [Blocks.get_here]; dsimp only
        exact hJ428 sat h' vs' m' hst' hok'
      · intro _ hJ566
        have hm_ar : (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
            (ArrSet h (elimVarArrs.filter (· ∉ evArenaArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
          have hm := hs.mem
          rw [ArrSet.carve (h := h) (vs := vs) evArenaArrs evArenaArrs_sub
            elimVarArrs_nodup evArenaArrs_nodup] at hm
          exact ev_sep_carve1.mp hm
        rw [har_p] at hm_ar
        sym =>
         fsteps_nogrp
         · ftactic => exact hJ566 (true, h, vs) m ⟨hst, fun h => by cases h⟩
         · ftactic =>
            have hng : arenaClauseGarb vs.arena c0.toNat = false := by
              unfold arenaClauseGarb arenaHdr
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some, bne_eq_false_iff_eq]
              assumption
            have hent_c0 : (cnfOfClauses F_cur).EntailsClause
                (cnfClause (arenaClauseLits vs.arena c0.toNat)) :=
              hs.wit.arena.entails c0.toNat hcr hng
            have hlits_lt : ∀ l ∈ arenaClauseLits vs.arena c0.toNat, l < 2 * h.cur_vars.toNat :=
              hs.wit.arena.lits_lt c0.toNat hcr hng
            have hnd_c0 : ((arenaClauseLits vs.arena c0.toNat).map (· / 2)).Nodup :=
              hs.nodup c0.toNat hcr hng
            let csz0 := vs.arena[c0.toNat + 2]'(by omega)
            have hsz_eq : csz0.toNat = arenaClauseSize vs.arena c0.toNat := by
              dsimp only [csz0]; unfold arenaClauseSize
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            refine wp_join_state (ts := [.bool, i32]) (α := Bool × BitVec 32 × FullHdr × ArrVals)
              (fun s => (s.1, s.2.1, ()))
              (fun (sat, _qk, h', vs') m' =>
                EvResState F F0 F_cur hp r_off h0 vs0 vs2 vsG R rp h' vs' m' ∧
                (sat = false →
                  EvC0Ok F_cur h0.cur_vars.toNat h0.arena_len.toNat vs'.arena vs'.values a_lit c0))
              ?_ ?_
            · rintro _ ⟨sat, _qk, h', vs'⟩ m' ⟨hst', hok'⟩
              rw [Blocks.get_here]; dsimp only
              exact hJ566 (sat, h', vs') m' ⟨hst', hok'⟩
            · intro _ hJ579
              refine wp_while_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                (fun qk => csz0.toNat - qk.toNat)
                (fun qk m' => m' = m ∧ qk.toNat ≤ csz0.toNat ∧
                  ∀ k < qk.toNat,
                    let l := (vs.arena[c0.toNat + 3 + k]?.getD 0#32).toNat
                    l ≠ a_lit.toNat → vs.values[l]?.getD 0#8 ≠ 1#8) ?_ ?_
              · intro _ hInit
                sym =>
                 fsteps_nogrp
                 ftactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => by change _ < 0 at hk; omega⟩
              · rintro _ qk m' ⟨hm', hqk_le, hqk_nsat⟩ hLoop
                subst m'; rw [Blocks.get_here]; dsimp only
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                    have hqk_lt : qk.toNat < csz0.toNat := by assumption
                    have hqk1 : (qk + 1).toNat = qk.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by unfold dimacsBound at hac_lt; omega)]
                    have hbd_c0 : c0.toNat + 3 + arenaClauseSize vs.arena c0.toNat ≤
                        vs.arena.length := by
                      have := hwf.2.2.1; have := hwf.2.2.2.1; omega
                    have hl0_mem : (vs.arena[c0.toNat + 3 + qk.toNat]'(by omega)).toNat ∈
                        arenaClauseLits vs.arena c0.toNat :=
                      mem_arenaClauseLits_of_idx (by omega) hbd_c0
                    have hl0_lt : (vs.arena[c0.toNat + 3 + qk.toNat]'(by omega)).toNat <
                        2 * h.cur_vars.toNat := hlits_lt _ hl0_mem
                    have hl0_lt_comm : (vs.arena[c0.toNat + qk.toNat + 3]'(by omega)).toNat <
                        2 * h.cur_vars.toNat := by
                      simpa only [show c0.toNat + 3 + qk.toNat = c0.toNat + qk.toNat + 3 by omega]
                        using hl0_lt
                    refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
                      (fun _ mN => mN = m ∧
                        ((vs.arena[c0.toNat + 3 + qk.toNat]'(by omega)).toNat ≠ a_lit.toNat →
                          vs.values[(vs.arena[c0.toNat + 3 + qk.toNat]'(by omega)).toNat]?.getD
                            0#8 ≠ 1#8)) ?_ ?_
                    · rintro _ ⟨⟩ mN ⟨hmN, hl0_ns⟩
                      subst mN; rw [Blocks.get_here]
                      sym =>
                       fsteps_nogrp
                       · ftactic => omega
                       · ftactic =>
                          refine ⟨rfl, by omega, ?_⟩
                          intro k hk
                          rcases Nat.lt_or_eq_of_le
                            (Nat.lt_succ_iff.mp (by omega : k < qk.toNat + 1)) with hlt | rfl
                          · exact hqk_nsat k hlt
                          · intro hne
                            have hge : vs.arena[c0.toNat + 3 + qk.toNat]? =
                                some (vs.arena[c0.toNat + 3 + qk.toNat]'(by omega)) :=
                              List.getElem?_eq_getElem (by omega)
                            rw [hge, Option.getD_some] at hne ⊢
                            exact hl0_ns hne
                    · intro _ hJ591
                      have hm_val : (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆
                          (ArrSet h (elimVarArrs.filter (· ∉ evValsArrs)) vs ⋆ (F hp h ⋆ R))))
                          m := by
                        have hm := hs.mem
                        rw [ArrSet.carve (h := h) (vs := vs) evValsArrs evValsArrs_sub
                          elimVarArrs_nodup evValsArrs_nodup] at hm
                        exact ev_sep_carve1.mp hm
                      rw [hval_p] at hm_val
                      clear hm_ar
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                          refine ev_res_c0_sat_del_wp hF hDec hPush hst hscap_ge hbhi_lt_r
                            hcr hsz_eq fun h' vs' m' hst' => ?_
                          exact hJ579 (true, qk, h', vs') m' ⟨hst', fun h => by cases h⟩
                       · ftactic =>
                          rename_i hc
                          refine hJ591 () m ⟨rfl, fun _ => ?_⟩
                          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                          exact bv8_ne_one_of_not_sgt0 (by
                            simpa only [show c0.toNat + qk.toNat + 3 = c0.toNat + 3 + qk.toNat by
                              omega] using hc)
                       · ftactic =>
                          have heq : vs.arena[c0.toNat + qk.toNat + 3]'(by omega) = a_lit := by
                            assumption
                          refine hJ591 () m ⟨rfl, fun hne => absurd ?_ hne⟩
                          have := congrArg BitVec.toNat heq
                          simpa only [show c0.toNat + qk.toNat + 3 = c0.toNat + 3 + qk.toNat by
                            omega] using this
                 · ftactic =>
                    have hqk_eq : qk.toNat = csz0.toNat := by
                      have hng : ¬ qk.toNat < csz0.toNat := by assumption
                      omega
                    refine hJ579 (false, qk, h, vs) m ⟨hst, fun _ => ?_⟩
                    unfold EvC0Ok; rw [ite_eq_right (fun h => h hnb)]
                    refine ⟨by rw [← hst.alen]; exact hcr, by rw [← hst.cv]; exact hlits_lt,
                      hnd_c0, hent_c0, ?_⟩
                    exact forall_arenaClauseLits_of_idx (by omega) fun k hk => hqk_nsat k (by omega)

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
