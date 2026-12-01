/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Pure-Literal Fast-Path WP Proof for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarPureFast`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`,
`set_option framecalc.check true`, `set_option framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Scalar Update & Ternary Control Shorthands -/

public theorem ev_set_oom {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hm' : (Eq ((h.set_oom 1#64).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_oom 1#64) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl hm'

public theorem ev_set_bve_cnt {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_bve_cnt v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_bve_cnt v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl hm'

public theorem ev_set_num_binary {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_num_binary v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_num_binary v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl hm'

public theorem ev_set_res_sz {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_res_sz v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_res_sz v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl hm'

public theorem ev_set_res_sz_inc {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64} (huns : (cnfOfClauses F_cur).Unsat)
    (hm' : (Eq (((h.set_res_sz v).set_inconsistent 1#64).At hp) ⋆
      (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R ((h.set_res_sz v).set_inconsistent 1#64) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => huns)
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl hm'

public theorem wp_ternary_u32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t f : BitVec 32) (k : Tup Val [i32] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b) (Expr.jump Js.fst (Arg.imm t, ()))
          (Expr.jump Js.fst (Arg.imm f, ()))) m := by
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun x m' => x = (if b then t else f) ∧ m' = m) ?_ ?_
  · rintro _ x m' ⟨rfl, rfl⟩
    rw [Blocks.get_here]; exact hk
  · intro _ hJ
    cases b <;> sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, rfl⟩

public theorem wp_ternary_u32_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t f : BitVec 32) (k : Tup Val [i32] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b) (Expr.jump Js.fst (Arg.var t, ()))
          (Expr.jump Js.fst (Arg.var f, ()))) m := by
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun x m' => x = (if b then t else f) ∧ m' = m) ?_ ?_
  · rintro _ x m' ⟨rfl, rfl⟩
    rw [Blocks.get_here]; exact hk
  · intro _ hJ
    cases b <;> sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, rfl⟩

public theorem wp_ternary_u64_zext {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t : BitVec 32) (f : BitVec 64) (k : Tup Val [i64] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t.setWidth 64 else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i64]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm t, ()) }
            fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
          (Expr.jump Js.fst (Arg.imm f, ()))) m := by
  refine wp_join_state (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
    (fun x m' => x = (if b then t.setWidth 64 else f) ∧ m' = m) ?_ ?_
  · rintro _ x m' ⟨rfl, rfl⟩
    rw [Blocks.get_here]; exact hk
  · intro _ hJ
    cases b <;> sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, rfl⟩

/-! ## 2. Pure-Literal Fast-Path Expression & WP Proof -/

public abbrev evPureFastExpr (p : Tup Val [i64, i32]) (wvec : BitVec 64) (pl nl nn : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 912, ())) fun p_28 => Expr.load i64
    (Arg.var p_28.fst) fun ld => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 904,
    ())) fun p_29 => Expr.load i64 (Arg.var p_29.fst) fun ld_8 => Expr.let_ (Op.mk (OpCode.cmp
    CmpOp.uge i64 Ty.bool rfl) (Arg.var ld, Arg.var ld_8, ())) fun p_30 => Expr.jnz (Arg.var
    p_30.fst) (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 760, ())) fun p =>
    Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 2, ()))) (Expr.group (fun
    _Js => Blocks.cons (fun (p_31 : Tup Val [i32]) => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
    p.fst, Arg.imm 112, ())) fun p_32 => Expr.load i64 (Arg.var p_32.fst) fun ld => Expr.let_
    (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 120, ())) fun p_33 => Expr.load i64 (Arg.var
    p_33.fst) fun ld_9 => Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_31.fst, ())) fun p_34 =>
    Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_35 => Expr.let_ (Op.mk (OpCode.shl
    i64) (Arg.var p_34.fst, Arg.var p_35.fst, ())) fun p_36 => Expr.let_ (Op.mk (OpCode.mul i64)
    (Arg.var p_36.fst, Arg.imm 4, ())) fun p_37 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
    wvec, Arg.var p_37.fst, ())) fun p_38 => Expr.load i32 (Arg.var p_38.fst) fun ld_10 =>
    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_10, ())) fun p_39 => Expr.let_ (Op.mk
    (OpCode.zext 32 64) (Arg.var p_31.fst, ())) fun p_40 => Expr.let_ (Op.mk (OpCode.sext 32 64)
    (Arg.imm 1, ())) fun p_41 => Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p_40.fst, Arg.var
    p_41.fst, ())) fun p_42 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_42.fst, Arg.imm 1,
    ())) fun p_43 => Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_43.fst, Arg.imm 4, ())) fun p_44
    => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var wvec, Arg.var p_44.fst, ())) fun p_45 =>
    Expr.load i32 (Arg.var p_45.fst) fun ld_11 => Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var
    ld_11, ())) fun p_46 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_39.fst, Arg.var p_46.fst,
    ())) fun p_47 => Expr.group (fun Js => Blocks.cons (fun (p_48 : Tup Val [i64]) => Expr.let_
    (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p_48.fst, Arg.var p_47.fst, ())) fun
    p_49 => Expr.jnz (Arg.var p_49.fst) (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_48.fst,
    Arg.imm 4, ())) fun p_50 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_9, Arg.var p_50.fst,
    ())) fun p_51 => Expr.load i32 (Arg.var p_51.fst) fun ld_12 => Expr.let_ (Op.mk (OpCode.add
    i64) (Arg.var p_48.fst, Arg.imm 1, ())) fun p_52 => Expr.group (fun _Js_1 => Blocks.cons (fun
    (p : Tup Val [i64]) => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    (Op.mk (OpCode.and i32) (Arg.var ld_12, Arg.imm 2147483648, ())) fun p_53 => Expr.let_ (Op.mk
    (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var p_53.fst, Arg.imm 0, ())) fun p_54 => Expr.jnz
    (Arg.var p_54.fst) (Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld_12, Arg.imm 2147483647, ()))
    fun p_55 => Expr.group (fun _Js_1 => Blocks.cons (fun (_p : Tup Val []) => Expr.jump Js.fst
    (Arg.var p_52.fst, ())) Blocks.nil) fun Js => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32
    Ty.bool rfl) (Arg.var p_55.fst, Arg.var p_31.fst, ())) fun p_56 => Expr.jnz (Arg.var p_56.fst)
    (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_remove_binary_watch" (Arg.var p.fst,
    Arg.var p_55.fst, Arg.var p_31.fst, ()) fun _p_57 => Expr.group (fun _Js_1 => Blocks.cons (fun
    (_p : Tup Val []) => Expr.jump Js.fst ()) Blocks.nil) fun Js => Expr.let_ (Op.mk (OpCode.add
    i64) (Arg.var p.fst, Arg.imm 504, ())) fun p_58 => Expr.load i64 (Arg.var p_58.fst) fun ld =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p_59
    => Expr.jnz (Arg.var p_59.fst) (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 504,
    ())) fun p_60 => Expr.load i64 (Arg.var p_60.fst) fun ld => Expr.let_ (Op.mk (OpCode.sub i64)
    (Arg.var ld, Arg.imm 1, ())) fun p_61 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst,
    Arg.imm 504, ())) fun p => Expr.store (Arg.var p_61.fst) (Arg.var p.fst) (Expr.jump Js.fst
    ())) (Expr.jump Js.fst ())) (Expr.jump Js.fst ())) (Expr.group (fun _Js_1 => Blocks.cons (fun
    (p : Tup Val [i64]) => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p_52.fst, Arg.var p_47.fst, ())) fun
    p_55 => Expr.jnz (Arg.var p_55.fst) (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_52.fst,
    Arg.imm 4, ())) fun p_56 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_9, Arg.var p_56.fst,
    ())) fun p_57 => Expr.load i32 (Arg.var p_57.fst) fun ld_13 => Expr.let_ (Op.mk (OpCode.add
    i64) (Arg.var p_52.fst, Arg.imm 1, ())) fun p_58 => Expr.group (fun _Js_1 => Blocks.cons (fun
    (_p : Tup Val []) => Expr.jump Js.fst (Arg.var p_58.fst, ())) Blocks.nil) fun Js => Expr.let_
    (Op.mk (OpCode.zext 32 64) (Arg.var ld_13, ())) fun p_59 => Expr.let_ (Op.mk (OpCode.mul i64)
    (Arg.var p_59.fst, Arg.imm 4, ())) fun p_60 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld,
    Arg.var p_60.fst, ())) fun p_61 => Expr.load i32 (Arg.var p_61.fst) fun ld_14 => Expr.let_
    (Op.mk (OpCode.or i32) (Arg.imm 524288, Arg.imm 4194304, ())) fun p_62 => Expr.let_ (Op.mk
    (OpCode.and i32) (Arg.var ld_14, Arg.var p_62.fst, ())) fun p_63 => Expr.let_ (Op.mk
    (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var p_63.fst, Arg.imm 0, ())) fun p_64 => Expr.jnz
    (Arg.var p_64.fst) (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_13, ())) fun p_65 =>
    Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_65.fst, Arg.imm 4, ())) fun p_66 => Expr.let_
    (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p_66.fst, ())) fun p_67 => Expr.let_ (Op.mk
    (OpCode.zext 32 64) (Arg.var ld_13, ())) fun p_68 => Expr.let_ (Op.mk (OpCode.mul i64)
    (Arg.var p_68.fst, Arg.imm 4, ())) fun p_69 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld,
    Arg.var p_69.fst, ())) fun p_70 => Expr.load i32 (Arg.var p_70.fst) fun ld_15 => Expr.let_
    (Op.mk (OpCode.or i32) (Arg.var ld_15, Arg.imm 524288, ())) fun p_71 => Expr.store (Arg.var
    p_71.fst) (Arg.var p_67.fst) (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 472,
    ())) fun p_72 => Expr.load i64 (Arg.var p_72.fst) fun ld_16 => Expr.let_ (Op.mk (OpCode.add
    i64) (Arg.var ld_16, Arg.imm 3, ())) fun p_73 => Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var
    ld_13, ())) fun p_74 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_74.fst, Arg.imm 2, ()))
    fun p_75 => Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_75.fst, Arg.imm 4, ())) fun p_76 =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p_76.fst, ())) fun p_77 => Expr.load
    i32 (Arg.var p_77.fst) fun ld => Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun
    p_78 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_73.fst, Arg.var p_78.fst, ())) fun p_79
    => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 472, ())) fun p => Expr.store
    (Arg.var p_79.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))) (Expr.jump Js.fst ())) (Expr.jump
    Js.fst (Arg.var p_52.fst, ())))) (Expr.group (fun Js => Blocks.cons (fun (p_50 : Tup Val
    [i64]) => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p_50.fst, Arg.var
    p_47.fst, ())) fun p_51 => Expr.jnz (Arg.var p_51.fst) (Expr.let_ (Op.mk (OpCode.mul i64)
    (Arg.var p_50.fst, Arg.imm 4, ())) fun p => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_9,
    Arg.var p.fst, ())) fun p => Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_50.fst, Arg.imm 1, ())) fun p => Expr.jump
    Js.fst (Arg.var p.fst, ()))) (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_31.fst, ())) fun
    p_52 => Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_53 => Expr.let_ (Op.mk
    (OpCode.shl i64) (Arg.var p_52.fst, Arg.var p_53.fst, ())) fun p_54 => Expr.let_ (Op.mk
    (OpCode.add i64) (Arg.var p_54.fst, Arg.imm 1, ())) fun p_55 => Expr.let_ (Op.mk (OpCode.mul
    i64) (Arg.var p_55.fst, Arg.imm 4, ())) fun p_56 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
    wvec, Arg.var p_56.fst, ())) fun p_57 => Expr.store (t := i32) (Arg.imm 0) (Arg.var p_57.fst)
    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 464, ())) fun p_58 => Expr.load i64
    (Arg.var p_58.fst) fun ld => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p_46.fst,
    ())) fun p_59 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 464, ())) fun p_60
    => Expr.store (Arg.var p_59.fst) (Arg.var p_60.fst) (Expr.let_ (Op.mk (OpCode.add i64)
    (Arg.var p.fst, Arg.imm 896, ())) fun p_61 => Expr.load i64 (Arg.var p_61.fst) fun ld =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 912, ())) fun p_62 => Expr.load i64
    (Arg.var p_62.fst) fun ld_12 => Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ld_12, Arg.imm 4,
    ())) fun p_63 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p_63.fst, ())) fun
    p_64 => Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p_31.fst, Arg.imm 2147483647, ())) fun p_65
    => Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p_65.fst, Arg.imm 2147483648, ())) fun p_66 =>
    Expr.store (Arg.var p_66.fst) (Arg.var p_64.fst) (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
    ld_12, Arg.imm 1, ())) fun p_67 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm
    912, ())) fun p_68 => Expr.store (Arg.var p_67.fst) (Arg.var p_68.fst) (Expr.call (as := [i64,
    i32, i32]) (bs := []) "kissat_deactivate_variable" (Arg.var p.fst, Arg.var p.snd.fst, Arg.imm
    2, ()) fun _p_69 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1088, ())) fun
    p_70 => Expr.load i64 (Arg.var p_70.fst) fun ld => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
    ld, Arg.imm 1, ())) fun p_71 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm
    1088, ())) fun p => Expr.store (Arg.var p_71.fst) (Arg.var p.fst) (Expr.ret (Arg.imm 1,
    ())))))))) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var p_39.fst, ()))) Blocks.nil) fun Js
    => Expr.jump Js.fst (Arg.var p_39.fst, ())) Blocks.nil) fun Js => Expr.let_ (Op.mk (OpCode.cmp
    CmpOp.eq i32 Ty.bool rfl) (Arg.var nn, Arg.imm 0, ())) fun p => Expr.jnz (Arg.var p.fst)
    (Expr.jump Js.fst (Arg.var pl, ())) (Expr.jump Js.fst (Arg.var nl, ()))) 

public theorem elimVar_pure_fast_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v pl nl nn : BitVec 32}
    {h0 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs2 m2)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (evPureFastExpr (hp, v, ()) h0.watch_vec pl nl nn) m2 := by
  have hm2_4 := ev_sep_lr4.mpr hs2.mem
  dsimp only [evPureFastExpr]
  sym =>
   fsteps_nogrp
   · ftactic =>
      rename_i mOom hmOom
      exact elimVar_finish hQ (ev_set_oom hF hs2 hmOom) 2#64 (Or.inr (Or.inl rfl))
        (fun h => by cases h)
   · ftactic =>
      have hel_lt : h0.extend_len.toNat < h0.extend_cap.toNat := by
        have : ¬ h0.extend_cap.toNat ≤ h0.extend_len.toNat := by assumption
        omega
      refine wp_ternary_u32_var (nn == 0#32) pl nl _ ?_
      dsimp only
      generalize hpure_def : (if (nn == 0#32) = true then pl else nl) = pure_lit
      have hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat := by
        rw [← hpure_def]; split <;> assumption
      have hdw2 := elimVar_dense_watches hs2
      have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hs2.bounds.max_vars_lt
      have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hs2.bounds.cur_vars_le
      have hwv_len2 : vs2.watch_vec.length = 4 * h0.max_vars.toNat :=
        hs2.lens .watch_vec (by decide)
      have hwcap0 := hs2.bounds.wcap_lt
      have hwlen0 := hs2.bounds.wlen_le
      have hm2_p := elimVar_carve_pure hs2
      clear hm2_4
      sym =>
       fsteps_nogrp
       ftactic =>
        let poff : BitVec 64 :=
          (vs2.watch_vec[2 * pure_lit.toNat]'(by rw [hwv_len2]; omega)).setWidth 64
        let psz : BitVec 64 :=
          (vs2.watch_vec[2 * pure_lit.toNat + 1]'(by rw [hwv_len2]; omega)).setWidth 64
        let pend : BitVec 64 := poff + psz
        have hpoff_eq : poff.toNat = watchOff vs2.watch_vec pure_lit.toNat := by
          dsimp only [poff, watchOff]
          rw [FC.bv32_setWidth64_toNat, List.getElem?_eq_getElem (by rw [hwv_len2]; omega),
            Option.getD_some]
        have hpsz_eq : psz.toNat = watchSize vs2.watch_vec pure_lit.toNat := by
          dsimp only [psz, watchSize]
          rw [FC.bv32_setWidth64_toNat, List.getElem?_eq_getElem (by rw [hwv_len2]; omega),
            Option.getD_some]
        have hlay_bd := hdw2.layout.bounds pure_lit.toNat hpure_lt
        have hpend_eq : pend.toNat = poff.toNat + psz.toNat := by
          dsimp only [pend]
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        let PureInv : (BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
          fun (p, hL, vsL) mL =>
            ElimVarInv F F0 F_cur hp h0 vs0 R hL vsL mL ∧
            poff.toNat ≤ p.toNat ∧ p.toNat ≤ pend.toNat ∧
            hL.extend_len.toNat < hL.extend_cap.toNat ∧
            watchOff vsL.watch_vec pure_lit.toNat = poff.toNat ∧
            watchSize vsL.watch_vec pure_lit.toNat = psz.toNat ∧
            DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
              vsL.arena vsL.watch_stk pure_lit.toNat p.toNat (pend.toNat - p.toNat)
        refine wp_while_state (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals)
          (fun s => (s.1, ())) (fun s => pend.toNat - s.1.toNat) PureInv ?_ ?_
        · intro _ hInit
          have hslice0 : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat
              vs2.arena vs2.watch_stk pure_lit.toNat poff.toNat (pend.toNat - poff.toNat) := by
            rw [show pend.toNat - poff.toNat = watchSize vs2.watch_vec pure_lit.toNat by omega,
              hpoff_eq]
            exact hdw2.slices pure_lit.toNat hpure_lt
          sym =>
           fsteps_nogrp
           ftactic =>
            exact hInit (poff, h0, vs2) m2
              ⟨hs2, Nat.le_refl _, by omega, hel_lt, hpoff_eq.symm, hpsz_eq.symm, hslice0⟩
        · rintro _ ⟨p, hL, vsL⟩ mL ⟨hsL, hpo_le, hp_le, helL, hoffL, hszL, hsliceL⟩ hLoop
          rw [Blocks.get_here]; dsimp only
          have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
          have har_pL : hL.arena = h0.arena := congrArg FullHdrCfg.arena hsL.frame.cfg
          have hwv_pL : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hsL.frame.cfg
          have hws_pL : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hsL.frame.cfg
          have hmL_p := elimVar_carve_pure hsL
          rw [har_pL, hwv_pL, hws_pL] at hmL_p
          sym =>
           fsteps_nogrp
           · ftactic =>
              have hp_lt : p.toNat < pend.toNat := by
                dsimp only [pend, poff, psz]
                rw [BitVec.toNat_add, FC.bv32_setWidth64_toNat, FC.bv32_setWidth64_toNat]
                assumption
              have hwslL : vsL.watch_stk.length = hL.wcap.toNat := hsL.lens .watch_stk (by decide)
              have hwcapL := hsL.bounds.wcap_lt
              have hwlenL := hsL.bounds.wlen_le
              have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
                (by rw [hcvL]; exact hpure_lt)
              have hp1_nat : (p + 1#64).toNat = p.toNat + 1 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              sym =>
               fsteps_nogrp
               ftactic =>
                refine wp_join_state (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals)
                  (fun s => (s.1, ()))
                  (fun s m' => pend.toNat - s.1.toNat < pend.toNat - p.toNat ∧ PureInv s m')
                  ?_ ?_
                · rintro _ s m' ⟨hlt, hinv⟩
                  rw [Blocks.get_here]; dsimp only
                  exact hLoop s m' hlt hinv
                · intro _ hJstep
                  generalize hrem_eq : pend.toNat - p.toNat = rem_tot at hsliceL
                  cases hsliceL with
                  | empty => omega
                  | @bin _ rem w0 hw0_get hbin_ne _ hot_lt _ htail =>
                    have hw0_eq : vsL.watch_stk[p.toNat]'(by rw [hwslL]; omega) = w0 := by
                      have h1 : vsL.watch_stk[p.toNat]? = some w0 := hw0_get
                      rw [List.getElem?_eq_getElem (by rw [hwslL]; omega)] at h1
                      exact Option.some.inj h1
                    sym =>
                     fsteps_nogrp
                     ftactic =>
                      refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
                        (fun s m' => PureInv (p + 1#64, s.1, s.2) m') ?_ ?_
                      · rintro _ ⟨hR, vsR⟩ mR hinvR
                        rw [Blocks.get_here]; dsimp only
                        exact hJstep (p + 1#64, hR, vsR) mR ⟨by dsimp only; omega, hinvR⟩
                      · intro _ hJbin
                        sym =>
                         fsteps_nogrp
                         · ftactic =>
                            have hot_ne :
                                (vsL.watch_stk[p.toNat]'(by rw [hwslL]; omega) &&&
                                  0x7FFFFFFF#32) ≠ pure_lit := by assumption
                            refine elimVar_call_remove_bin hRem hsL hot_ne
                              (by rw [hcvL]; exact hpure_lt) ?_
                            intro wu' vsR mR hsR harR hoffR hszR hstkR
                            have htailR : DenseWatchSliceOk F_cur hL.cur_vars.toNat
                                hL.arena_len.toNat vsR.arena vsR.watch_stk pure_lit.toNat
                                (p + 1#64).toNat (pend.toNat - (p + 1#64).toNat) := by
                              rw [hp1_nat, show pend.toNat - (p.toNat + 1) = rem by omega, harR]
                              have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
                                rw [CNF.entails_def]; exact fun _ h => h
                              exact denseWatchSliceOk_mono hent (Nat.le_refl _) (fun _ h => h)
                                (fun j hj => hstkR (p.toNat + 1 + j) (by omega)
                                  (by rw [hoffL]; omega) (by rw [hoffL, hszL]; omega)) htail
                            have hmR4 := ev_sep_lr4.mpr hsR.mem
                            sym =>
                             fsteps_nogrp
                             ftactic =>
                              refine wp_join_state (ts := []) (α := FullHdr) (fun _ => ())
                                (fun hNb mNb => ElimVarInv F F0 F_cur hp h0 vs0 R hNb vsR mNb ∧
                                  hNb.cur_vars = hL.cur_vars ∧ hNb.arena_len = hL.arena_len ∧
                                  hNb.extend_len.toNat < hNb.extend_cap.toNat) ?_ ?_
                              · rintro _ hNb mNb ⟨hsNb, hcvNb, halNb, helNb⟩
                                rw [Blocks.get_here]; dsimp only
                                exact hJbin (hNb, vsR) mNb
                                  ⟨hsNb, by omega, by omega, helNb, hoffR.trans hoffL,
                                   hszR.trans hszL, by rw [hcvNb, halNb]; exact htailR⟩
                              · intro _ hJnb
                                sym =>
                                 fsteps_nogrp
                                 · ftactic =>
                                    rename_i mNb hmNb
                                    exact hJnb _ mNb
                                      ⟨ev_set_num_binary hF hsR hmNb, rfl, rfl, helL⟩
                                 · ftactic =>
                                    exact hJnb _ mR ⟨hsR, rfl, rfl, helL⟩
                         · ftactic =>
                            have htail1 : DenseWatchSliceOk F_cur hL.cur_vars.toNat
                                hL.arena_len.toNat vsL.arena vsL.watch_stk pure_lit.toNat
                                (p + 1#64).toNat (pend.toNat - (p + 1#64).toNat) := by
                              rw [hp1_nat, show pend.toNat - (p.toNat + 1) = rem by omega]
                              exact htail
                            exact hJbin (hL, vsL) mL
                              ⟨hsL, by omega, by omega, helL, hoffL, hszL, htail1⟩
                  | @occ _ rem w0 cr hw0_get hcr_get hbin0 _ _ hcr_ref htail =>
                    have hw0_eq : vsL.watch_stk[p.toNat]'(by rw [hwslL]; omega) = w0 := by
                      have h1 : vsL.watch_stk[p.toNat]? = some w0 := hw0_get
                      rw [List.getElem?_eq_getElem (by rw [hwslL]; omega)] at h1
                      exact Option.some.inj h1
                    have hcr_eq : vsL.watch_stk[p.toNat + 1]'(by rw [hwslL]; omega) = cr := by
                      have h1 : vsL.watch_stk[p.toNat + 1]? = some cr := hcr_get
                      rw [List.getElem?_eq_getElem (by rw [hwslL]; omega)] at h1
                      exact Option.some.inj h1
                    have hwf := hsL.wit.arena.refs_wf cr.toNat hcr_ref
                    have harlL : vsL.arena.length = hL.arena_cap.toNat :=
                      hsL.lens .arena (by decide)
                    have halL := hsL.bounds.arena_len_le
                    have hacL := hsL.bounds.arena_cap_lt
                    have hp2_nat : ((p + 1#64) + 1#64).toNat = p.toNat + 2 := by
                      rw [BitVec.toNat_add, hp1_nat, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega)]
                    sym =>
                     fsteps_nogrp
                     ftactic =>
                      refine wp_join_state (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals)
                        (fun s => (s.1, ()))
                        (fun s m' => pend.toNat - s.1.toNat < pend.toNat - p.toNat ∧ PureInv s m')
                        ?_ ?_
                      · rintro _ s m' ⟨hlt, hinv⟩
                        rw [Blocks.get_here]; dsimp only
                        exact hJstep s m' ⟨hlt, hinv⟩
                      · intro _ hJocc
                        sym =>
                         fsteps_nogrp
                         ftactic =>
                          refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
                            (fun s m' => PureInv ((p + 1#64) + 1#64, s.1, s.2) m') ?_ ?_
                          · rintro _ ⟨hG, vsG⟩ mG hinvG
                            rw [Blocks.get_here]; dsimp only
                            exact hJocc ((p + 1#64) + 1#64, hG, vsG) mG
                              ⟨by dsimp only; omega, hinvG⟩
                          · intro _ hJg
                            sym =>
                             fsteps_nogrp
                             · ftactic =>
                                rename_i mA pkA hpkA_eq hpkA_len hmA mG hmG
                                clear hmA
                                cases hpkA_eq
                                rw [← har_pL, ← hwv_pL, ← hws_pL] at hmG
                                simp only [hcr_eq] at hmG
                                have hset_eq :
                                    vsL.arena.set cr.toNat
                                      (vsL.arena[cr.toNat]'(by rw [harlL]; omega) |||
                                        0x00080000#32) =
                                    vsL.arena.set cr.toNat
                                      (vsL.arena[cr.toNat]?.getD 0#32 ||| 0x00080000#32) := by
                                  rw [List.getElem?_eq_getElem (by rw [harlL]; omega),
                                    Option.getD_some]
                                have hsG := elimVar_mark_garb hF hsL hcr_ref
                                  (by rw [← hset_eq]; exact hmG)
                                have hmark_refs :=
                                  (arenaClausesInv_markGarb (by rw [harlL]; exact halL)
                                    hsL.wit.arena hcr_ref).1
                                have htailG : DenseWatchSliceOk F_cur hL.cur_vars.toNat
                                    hL.arena_len.toNat
                                    (vsL.arena.set cr.toNat
                                      (vsL.arena[cr.toNat]?.getD 0#32 ||| 0x00080000#32))
                                    vsL.watch_stk pure_lit.toNat ((p + 1#64) + 1#64).toNat
                                    (pend.toNat - ((p + 1#64) + 1#64).toNat) := by
                                  rw [hp2_nat, show pend.toNat - (p.toNat + 2) = rem by omega]
                                  have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) :=
                                    by rw [CNF.entails_def]; exact fun _ h => h
                                  exact denseWatchSliceOk_mono hent (Nat.le_refl _)
                                    (fun r hr => hmark_refs ▸ hr) (fun _ _ => rfl) htail
                                exact hJg (_, _) mG
                                  ⟨hsG, by omega, by omega, helL, hoffL, hszL, htailG⟩
                             · ftactic =>
                                have htail2 : DenseWatchSliceOk F_cur hL.cur_vars.toNat
                                    hL.arena_len.toNat vsL.arena vsL.watch_stk pure_lit.toNat
                                    ((p + 1#64) + 1#64).toNat
                                    (pend.toNat - ((p + 1#64) + 1#64).toNat) := by
                                  rw [hp2_nat, show pend.toNat - (p.toNat + 2) = rem by omega]
                                  exact htail
                                exact hJg (hL, vsL) mL
                                  ⟨hsL, by omega, by omega, helL, hoffL, hszL, htail2⟩
           · ftactic =>
              have hmL_k := hmL_p
              have hwvlL : vsL.watch_vec.length = 4 * hL.max_vars.toNat :=
                hsL.lens .watch_vec (by decide)
              have hmvL := hsL.bounds.max_vars_lt
              have hcvL_le := hsL.bounds.cur_vars_le
              have hwslL : vsL.watch_stk.length = hL.wcap.toNat := hsL.lens .watch_stk (by decide)
              have hwcapL := hsL.bounds.wcap_lt
              have hwlenL := hsL.bounds.wlen_le
              have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
                (by rw [hcvL]; exact hpure_lt)
              let SentInv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
                fun (k, wstkK) mK =>
                  poff.toNat ≤ k.toNat ∧ k.toNat ≤ pend.toNat ∧ wstkK.length = hL.wcap.toNat ∧
                  (∀ idx < hL.wcap.toNat, (idx < poff.toNat ∨ pend.toNat ≤ idx) →
                    wstkK[idx]? = vsL.watch_stk[idx]?) ∧
                  (Eq (hL.At hp) ⋆ (array (t := i32) h0.arena vsL.arena ⋆
                    (array (t := i32) h0.watch_vec vsL.watch_vec ⋆
                      (array (t := i32) h0.watch_stk wstkK ⋆
                        (ArrSet hL (elimVarArrs.filter (· ∉ evPureArrs)) vsL ⋆
                          (F hp hL ⋆ R)))))) mK
              refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
                (fun s => (s.1, ())) (fun s => pend.toNat - s.1.toNat) SentInv ?_ ?_
              · intro _ hKinit
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  exact hKinit (poff, vsL.watch_stk) mL
                    ⟨Nat.le_refl _, by omega, hwslL, fun _ _ _ => rfl, hmL_k⟩
              · rintro _ ⟨k, wstkK⟩ mK ⟨hk_lo, hk_hi, hkl, hothK, hmK⟩ hKloop
                rw [Blocks.get_here]; dsimp only
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                    rename_i mK' pk hpk_eq hpk_len hmK'
                    have hk_lt : k.toNat < pend.toNat := by
                      dsimp only [pend, poff, psz]
                      rw [BitVec.toNat_add, FC.bv32_setWidth64_toNat, FC.bv32_setWidth64_toNat]
                      assumption
                    have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    refine hKloop (k + 1#64, pk) mK' (by dsimp only; omega)
                      ⟨by omega, by omega, hpk_len.trans hkl, fun idx hidx hor => ?_, hmK'⟩
                    rw [hpk_eq, List.getElem?_set_ne (by omega)]
                    exact hothK idx hidx hor
                 · ftactic =>
                    sym =>
                     fsteps_nogrp
                     ftactic =>
                      rename_i mW pkW hpkW_eq _ hmW mClr hmClr
                      rw [hpkW_eq, ← har_pL, ← hwv_pL, ← hws_pL] at hmClr
                      have hsClr := elimVar_clear_pure_watches hF hsL
                        (by rw [hcvL]; exact hpure_lt) hkl
                        (fun idx hidx hor => hothK idx hidx (by rw [hoffL, hszL] at hor; omega))
                        hmClr
                      have hmExt := elimVar_carve_ext hsClr
                      dsimp only at hmExt
                      rw [show ∀ x, (hL.set_wusable x).extend_stk = hL.extend_stk from fun _ => rfl]
                        at hmExt
                      have hex_len : vsL.extend_stk.length = hL.extend_cap.toNat :=
                        hsClr.lens .extend_stk (by decide)
                      have hec_lt : hL.extend_cap.toNat < dimacsBound := hsClr.cap.extend_cap_lt
                      unfold dimacsBound at hec_lt
                      clear hmK hmW hmClr
                      sym =>
                       fsteps_nogrp
                       ftactic =>
                        rename_i mE pkE hpkE_eq hpkE_len pkW2 hpkW2_eq _ hmE mExt hmExt'
                        rw [hpkW2_eq] at hmExt'
                        have hel1 : (hL.extend_len + 1#64).toNat = hL.extend_len.toNat + 1 := by
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        have hsExt := elimVar_update_ext hF hsClr (hpkE_len.trans hex_len)
                          (by omega : (hL.extend_len + 1#64).toNat ≤ hL.extend_cap.toNat) hmExt'
                        refine elimVar_call_deactivate hDeact hsExt
                          (by rw [hsExt.frame.cur_vars]; exact hv0) ?_
                        intro hD vsD mD hsD _ _ _
                        have hmD4 := ev_sep_lr4.mpr hsD.mem
                        sym =>
                         fsteps_nogrp
                         ftactic =>
                          rename_i mFin hmFin
                          exact elimVar_finish hQ (ev_set_bve_cnt hF hsD hmFin) 1#64
                            (Or.inl rfl) (fun h => by cases h)

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
