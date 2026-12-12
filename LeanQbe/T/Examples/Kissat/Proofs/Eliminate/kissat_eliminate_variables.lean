/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variables
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarsHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_eliminate_variables`
(`Proofs.Eliminate.kissat_eliminate_variables`)

Proves `kissat_eliminate_variables_wp_framed` (over any `ElimFrameOk F`) and the canonical
`Spec.Eliminate.eliminateVariablesSpec` soundness theorem `kissat_eliminate_variables_wp`
with `0` `public section`, `set_option framecalc.check true`, and
`set_option framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate

private c0_subexpr_slice! elimVarsHdrLoadsSlice from kissat_eliminate_variables_body at
  []
  cut [kAfter at [to_group]]

private c0_subexpr! elimVarsOuterIterSub from kissat_eliminate_variables_body at
  [to_group, body 0, to_jnz, jnzF, body 0, to_group, entry, body 0]

private noncomputable def ElimVarsArrJoinInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 hCur : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : ArrVals → Mem 64 → Prop :=
  fun vs1 m1 => ElimVarsInv F F0 F_cur hp h0 vs0 R hCur vs1 m1

private noncomputable def ElimVarsPushJoinInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 h2a : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : (BitVec 64 × ArrVals) → Mem 64 → Prop :=
  fun s mp' => s.1.toNat ≤ h0.cur_vars.toNat ∧
    ElimVarsInv F F0 F_cur hp h0 vs0 R h2a s.2 mp'

private noncomputable def ElimVarsFwdJoinInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : (Bool × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (_, hf, vsf) mf => ElimVarsInv F F0 F_cur hp h0 vs0 R hf vsf mf

private noncomputable def ElimVarsStoreHlenJoinInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 hi : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : ArrVals → Mem 64 → Prop :=
  fun vsp2 mp2 =>
    ElimVarsInv F F0 F_cur hp h0 vs0 R hi vsp2 mp2 ∧
    (2048 ≤ hi.scratch_cap.toNat →
      (vsp2.scratch_buf[bveHeapIdx hi]?.getD 0#32).toNat ≤ hi.cur_vars.toNat)

private noncomputable def ElimVarsFlEndInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (hf, vsf) mf => ElimVarsInv F F0 F_cur hp h0 vs0 R hf vsf mf

private noncomputable def ElimVarsFlOrInv (F : ElimExtraFrame) (hp : BitVec 64)
    (h0 hb : FullHdr) (vsb : ArrVals) (nb2 : BitVec 64)
    (R : Mem 64 → Prop) : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (ki, fl) mL =>
    ki.toNat ≤ h0.cur_vars.toNat ∧ fl.length = h0.max_vars.toNat ∧
    (Eq ((hb.set_elim_bound nb2).At hp) ⋆ (array (t := i32) h0.flags fl ⋆
      (ArrSet (hb.set_elim_bound nb2) (elimVarsArrs.filter (· ∉ elimFlArrs)) vsb ⋆
        (F hp (hb.set_elim_bound nb2) ⋆ R)))) mL

private noncomputable def ElimVarsFlAndInv (F : ElimExtraFrame) (hp : BitVec 64)
    (h0 hb : FullHdr) (vsb : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (ki, fl) mL =>
    ki.toNat ≤ h0.cur_vars.toNat ∧ fl.length = h0.max_vars.toNat ∧
    (Eq (hb.At hp) ⋆ (array (t := i32) h0.flags fl ⋆
      (ArrSet hb (elimVarsArrs.filter (· ∉ elimFlArrs)) vsb ⋆ (F hp hb ⋆ R)))) mL

private noncomputable def ElimVarsOccInv (F : ElimExtraFrame) (hp : BitVec 64)
    (h0 h2 : FullHdr) (vs2w : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (li, ws2) mO =>
    li.toNat ≤ 2 * h2.cur_vars.toNat ∧ ws2.length = 2 * h2.max_vars.toNat ∧
    (Eq (h2.At hp) ⋆ (array (t := i32) h2.watch_vec vs2w.watch_vec ⋆
      (array (t := i32) h2.watch_stk vs2w.watch_stk ⋆
        (array (t := i32) h0.work_stk2 ws2 ⋆
          (ArrSet h2 (elimVarsArrs.filter (· ∉ elimOccArrs)) vs2w ⋆ (F hp h2 ⋆ R)))))) mO

private noncomputable def ElimVarsMclrInv (F : ElimExtraFrame) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (ci, mc) mL =>
    ci.toNat ≤ h0.cur_vars.toNat ∧ mc.length = h0.max_vars.toNat ∧
    (Eq (h0.At hp) ⋆ (array (t := i32) h0.min_clr mc ⋆
      (ArrSet h0 (elimVarsArrs.filter (· ∉ elimMclrArrs)) vs0 ⋆ (F hp h0 ⋆ R)))) mL

private noncomputable def ElimVarsHpInitInv (F : ElimExtraFrame) (hp : BitVec 64)
    (h0 h2 : FullHdr) (vs2 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (ii, ws1) mL =>
    ii.toNat ≤ h0.cur_vars.toNat ∧ ws1.length = 2 * h0.max_vars.toNat ∧
    (Eq (h2.At hp) ⋆ (array (t := i32) h0.work_stk1 ws1 ⋆
      (ArrSet h2 (elimVarsArrs.filter (· ∉ elimWs1Arrs)) vs2 ⋆ (F hp h2 ⋆ R)))) mL

private noncomputable def ElimVarsOutBrInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) :
    (Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (_, _, _, _, hb, vsb) mb => ElimVarsInv F F0 F_cur hp h0 vs0 R hb vsb mb

private noncomputable def ElimVarsOutLoopInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) :
    (Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (_, _, _, rd, hr, vsr) mr =>
    rd.toNat ≤ 2 ∧ ElimVarsInv F F0 F_cur hp h0 vs0 R hr vsr mr

private noncomputable def ElimVarsPushScanInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 h2a : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : (BitVec 64 × BitVec 64 × ArrVals) → Mem 64 → Prop :=
  fun (hlp, ii, vsp) mp =>
    ii.toNat ≤ h0.cur_vars.toNat ∧ hlp.toNat ≤ h0.cur_vars.toNat ∧
    ElimVarsInv F F0 F_cur hp h0 vs0 R h2a vsp mp

private noncomputable def ElimVarsInBrInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) :
    (Bool × BitVec 64 × Bool × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (_, _, _, hi, vsi) mi => ElimVarsInv F F0 F_cur hp h0 vs0 R hi vsi mi

private noncomputable def ElimVarsInLoopInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : (BitVec 64 × Bool × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (hli, _, hi, vsi) mi =>
    hli.toNat ≤ h0.cur_vars.toNat ∧ ElimVarsInv F F0 F_cur hp h0 vs0 R hi vsi mi

private noncomputable def elimVarsPostLoopExpr (hp res_lim flags_p : BitVec 64)
    (fc hl : Bool) (hln rd : BitVec 64) : Expr Val Cont [i64] :=
  (Blocks.cons (fun (p : Tup Val [.bool, .bool, i64, i64]) =>
    Expr.group (fun (_Js : Tup Cont [[]]) =>
      Blocks.cons (fun (_p : Tup Val []) =>
        Expr.group (fun (_Js : Tup Cont [[i64]]) =>
          Blocks.cons (fun (p : Tup Val [i64]) => Expr.ret (Arg.var p.fst, ()))
            Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool (by decide))
          (Arg.var ld, Arg.imm 0, ())) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 20, ()))
          (Expr.jump Js.fst (Arg.imm 1, ()))) Blocks.nil) fun Js =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p_1 =>
    Expr.load i64 (Arg.var p_1.fst) fun ld =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
      (Arg.var ld, Arg.imm 0, ())) fun p_2 =>
    Expr.jnz (Arg.var p_2.fst)
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun p_3 =>
      Expr.load i64 (Arg.var p_3.fst) fun ld =>
      Expr.group (fun (_Js_1 : Tup Cont [[.bool]]) =>
        Blocks.cons (fun (p : Tup Val [.bool]) =>
          Expr.group (fun (_Js_2 : Tup Cont [[]]) =>
            Blocks.cons (fun (_p : Tup Val []) => Expr.jump Js.fst ()) Blocks.nil) fun Js =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1008, ())) fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld_1 =>
            Expr.group (fun (_Js_2 : Tup Cont [[]]) =>
              Blocks.cons (fun (_p : Tup Val []) => Expr.jump Js.fst ()) Blocks.nil) fun Js =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
              (Arg.var ld_1, Arg.imm 16, ())) fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.group (fun (_Js_2 : Tup Cont [[i64]]) =>
                Blocks.cons (fun (p : Tup Val [i64]) =>
                  Expr.group (fun (_Js_3 : Tup Cont [[i64]]) =>
                    Blocks.cons (fun (p : Tup Val [i64]) =>
                      Expr.let_ (Op.mk (OpCode.add i64)
                        (Arg.var hp, Arg.imm 1008, ())) fun p_4 =>
                      Expr.store (Arg.var p.fst) (Arg.var p_4.fst)
                        (Expr.group (fun (Js_4 : Tup Cont [[i64]]) =>
                          Blocks.cons (fun (p : Tup Val [i64]) =>
                            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                              (Arg.var p.fst, Arg.var ld, ())) fun p_5 =>
                            Expr.jnz (Arg.var p_5.fst)
                              (Expr.let_ (Op.mk (OpCode.mul i64)
                                (Arg.var p.fst, Arg.imm 4, ())) fun p_6 =>
                              Expr.let_ (Op.mk (OpCode.add i64)
                                (Arg.var flags_p, Arg.var p_6.fst, ())) fun p_7 =>
                              Expr.let_ (Op.mk (OpCode.mul i64)
                                (Arg.var p.fst, Arg.imm 4, ())) fun p_8 =>
                              Expr.let_ (Op.mk (OpCode.add i64)
                                (Arg.var flags_p, Arg.var p_8.fst, ())) fun p_9 =>
                              Expr.load i32 (Arg.var p_9.fst) fun ld =>
                              Expr.let_ (Op.mk (OpCode.or i32)
                                (Arg.var ld, Arg.imm 16, ())) fun p_10 =>
                              Expr.store (Arg.var p_10.fst) (Arg.var p_7.fst)
                                (Expr.let_ (Op.mk (OpCode.add i64)
                                  (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                Expr.jump Js_4.fst (Arg.var p.fst, ())))
                              (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
                        Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun Js =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
                    (Arg.var p.fst, Arg.imm 16, ())) fun p_4 =>
                  Expr.jnz (Arg.var p_4.fst) (Expr.jump Js.fst (Arg.imm 16, ()))
                    (Expr.jump Js.fst (Arg.var p.fst, ()))) Blocks.nil) fun Js =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                (Arg.var ld_1, Arg.imm 0, ())) fun p =>
              Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
                (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p =>
                Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var ld_1, Arg.var p.fst, ())) fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ()))) (Expr.jump Js.fst ()))
            (Expr.group (fun (Js_2 : Tup Cont [[i64]]) =>
              Blocks.cons (fun (p : Tup Val [i64]) =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                  (Arg.var p.fst, Arg.var ld, ())) fun p_4 =>
                Expr.jnz (Arg.var p_4.fst)
                  (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p_5 =>
                  Expr.let_ (Op.mk (OpCode.add i64)
                    (Arg.var flags_p, Arg.var p_5.fst, ())) fun p_6 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p_7 =>
                  Expr.let_ (Op.mk (OpCode.add i64)
                    (Arg.var flags_p, Arg.var p_7.fst, ())) fun p_8 =>
                  Expr.load i32 (Arg.var p_8.fst) fun ld =>
                  Expr.let_ (Op.mk (OpCode.not i32) (Arg.imm 16, ())) fun p_9 =>
                  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld, Arg.var p_9.fst, ()))
                    fun p_10 =>
                  Expr.store (Arg.var p_10.fst) (Arg.var p_6.fst)
                    (Expr.let_ (Op.mk (OpCode.add i64)
                      (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                    Expr.jump Js_2.fst (Arg.var p.fst, ()))) (Expr.jump Js.fst ()))
                Blocks.nil) fun Js =>
            Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun Js =>
      Expr.jnz (Arg.var p.snd.fst) (Expr.jump Js.fst (Arg.imm false, ()))
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1144, ())) fun p_4 =>
        Expr.load i64 (Arg.var p_4.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ule i64 Ty.bool (by decide))
          (Arg.var ld, Arg.var res_lim, ())) fun p_5 =>
        Expr.jnz (Arg.var p_5.fst)
          (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
            (Arg.var p.snd.snd.fst, Arg.imm 0, ())) fun p_6 =>
          Expr.jnz (Arg.var p_6.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 760, ())) fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
              (Arg.var ld, Arg.imm 0, ())) fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 168, ())) fun p =>
              Expr.load i64 (Arg.var p.fst) fun ld =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
                (Arg.var ld, Arg.imm 0, ())) fun p =>
              Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
                (Expr.jump Js.fst (Arg.imm false, ())))
              (Expr.jump Js.fst (Arg.imm false, ())))
            (Expr.jump Js.fst (Arg.imm false, ())))
          (Expr.jump Js.fst (Arg.imm false, ()))))
      (Expr.jump Js.fst ())) Blocks.nil).get Member.here (fc, hl, hln, rd, ())

/-- Factored post-loop `complete` / `!complete` flags-update & return block for
`kissat_eliminate_variables_wp_framed`. -/
private theorem elimVars_post_loop_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp res_lim : BitVec 64)
    (h0 hb : FullHdr) (vs0 vsb : ArrVals) (R : Mem 64 → Prop)
    (fc hl : Bool) (hln : BitVec 64) (rd : BitVec 64) (mb : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsFrame h0 h' → DenseHdrBounds h' →
      ArrLensOk h' elimVarsArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hsb : ElimVarsInv F F0 F_cur hp h0 vs0 R hb vsb mb) :
    wp Γ Q X (elimVarsPostLoopExpr hp res_lim h0.flags fc hl hln rd) mb := by
  unfold elimVarsPostLoopExpr
  rw [Blocks.get_here]; dsimp only
  have hmb := hsb.mem
  have hcvb : hb.cur_vars = h0.cur_vars := hsb.frame.cur_vars
  have hmvb : hb.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsb.frame.cfg
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmvb]; exact hsb.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcvb, ← hmvb]; exact hsb.bounds.cur_vars_le
  unfold dimacsBound at hmv0
  refine wp_join_state0 (α := FullHdr × ArrVals)
    (ElimVarsFlEndInv F F0 F_cur hp h0 vs0 R) ?_ ?_
  · rintro _ ⟨hf, vsf⟩ mf hsf
    rw [Blocks.get_here]
    have hmf := hsf.mem
    refine wp_join_state1 (t := i64) (α := BitVec 64) id
      (fun r m' => m' = mf ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat)) ?_ ?_
    · rintro _ r _ ⟨rfl, hr, huns⟩
      rw [Blocks.get_here]
      sym => fsteps_nogrp; ftactic => exact elimVars_finish hQ hsf r hr huns
    · intro _ _
      sym =>
       fsteps_nogrp
       · ftactic =>
           exact ⟨rfl, Or.inr rfl, fun _ => elimVars_unsat_of_inc hsf (by assumption)⟩
       · ftactic => exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩
  intro _ hJe
  sym =>
   fsteps_nogrp
   · ftactic =>
      refine wp_join_state1 (t := .bool) (α := Bool) id (fun _ m' => m' = mb) ?_ ?_
      · rintro _ comp mb0 rfl
        rw [Blocks.get_here]
        refine wp_join_state0 (α := FullHdr × ArrVals)
          (ElimVarsFlEndInv F F0 F_cur hp h0 vs0 R) ?_ ?_
        · rintro _ ⟨hf, vsf⟩ mf hsf
          rw [Blocks.get_here]; exact hJe (hf, vsf) mf hsf
        intro _ hJc
        sym =>
         fsteps_nogrp
         · ftactic =>
            refine wp_join_state0 (α := FullHdr × ArrVals)
              (ElimVarsFlEndInv F F0 F_cur hp h0 vs0 R) ?_ ?_
            · rintro _ ⟨hf, vsf⟩ mf hsf
              rw [Blocks.get_here]; exact hJc (hf, vsf) mf hsf
            intro _ hJb
            sym =>
             fsteps_nogrp
             · ftactic =>
                refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ m' => m' = mb0) ?_ ?_
                · rintro _ nb1 mb1 rfl
                  rw [Blocks.get_here]
                  refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ m' => m' = mb1) ?_ ?_
                  · rintro _ nb2 mb2 rfl
                    rw [Blocks.get_here]
                    sym =>
                     fsteps_nogrp
                     ftactic =>
                      rename_i mb3 hmb3
                      have hsb1 := elimVars_set_scalar (h' := hb.set_elim_bound nb2) hF hsb rfl rfl
                        rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl
                        hmb3
                      have hfl_eq : hb.flags = h0.flags := congrArg FullHdrCfg.flags hsb.frame.cfg
                      have hm_fl0 := elimVars_carve_fl hsb1
                      rw [show (hb.set_elim_bound nb2).flags = h0.flags from hfl_eq] at hm_fl0
                      have hfll0 : vsb.flags.length = h0.max_vars.toNat := by
                        rw [← hmvb]; exact hsb.lens .flags (by decide)
                      refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
                        (fun s => (s.1, ())) (fun s => h0.cur_vars.toNat - s.1.toNat)
                        (ElimVarsFlOrInv F hp h0 hb vsb nb2 R) ?_ ?_
                      · intro _ hJ
                        exact hJ (0#64, vsb.flags) mb3 ⟨Nat.zero_le _, hfll0, hm_fl0⟩
                      rintro _ ⟨ki, fl⟩ mL ⟨hki_le, hfll, hmL⟩ hJ
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                          rename_i mL' pk _ hpk_len hmL'
                          have hki_lt : ki.toNat < h0.cur_vars.toNat := by rw [← hcvb]; assumption
                          have hinc := elimVars_bv_inc hki_lt (by omega)
                          exact hJ (ki + 1#64, pk) mL' (by dsimp only; omega)
                            ⟨by omega, hpk_len.trans hfll, hmL'⟩
                       · ftactic =>
                          rw [← hfl_eq] at hmL
                          have hfl_b : fl.length = (hb.set_elim_bound nb2).max_vars.toNat := by
                            change fl.length = hb.max_vars.toNat; rw [hmvb]; exact hfll
                          exact hJb (hb.set_elim_bound nb2, { vsb with flags := fl }) mL
                            (elimVars_update_flags hsb1 hfl_b hmL)
                  · intro _ _
                    sym => fsteps_nogrp; (· ftactic => rfl); (· ftactic => rfl)
                · intro _ _
                  sym => fsteps_nogrp; (· ftactic => rfl); (· ftactic => rfl)
             · ftactic => exact hJb (hb, vsb) mb0 hsb
         · ftactic =>
            have hfl_eq : hb.flags = h0.flags := congrArg FullHdrCfg.flags hsb.frame.cfg
            have hm_fl0 := elimVars_carve_fl hsb
            rw [hfl_eq] at hm_fl0
            have hfll0 : vsb.flags.length = h0.max_vars.toNat := by
              rw [← hmvb]; exact hsb.lens .flags (by decide)
            refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
              (fun s => (s.1, ())) (fun s => h0.cur_vars.toNat - s.1.toNat)
              (ElimVarsFlAndInv F hp h0 hb vsb R) ?_ ?_
            · intro _ hJ
              exact hJ (0#64, vsb.flags) mb0 ⟨Nat.zero_le _, hfll0, hm_fl0⟩
            rintro _ ⟨ki, fl⟩ mL ⟨hki_le, hfll, hmL⟩ hJ
            rw [Blocks.get_here]; dsimp only
            sym =>
             fsteps_nogrp
             · ftactic =>
                rename_i mL' pk _ hpk_len hmL'
                have hki_lt : ki.toNat < h0.cur_vars.toNat := by rw [← hcvb]; assumption
                have hinc := elimVars_bv_inc hki_lt (by omega)
                exact hJ (ki + 1#64, pk) mL' (by dsimp only; omega)
                  ⟨by omega, hpk_len.trans hfll, hmL'⟩
             · ftactic =>
                rw [← hfl_eq] at hmL
                exact hJc (hb, { vsb with flags := fl }) mL
                  (elimVars_update_flags hsb (by rw [hmvb]; exact hfll) hmL)
      · intro _ _
        sym =>
         fsteps_nogrp
         all_goals ftactic => rfl
   · ftactic => exact hJe (hb, vsb) mb hsb

/-- Factored `if (h->scratch_cap >= 2048) { hlen = (u64)scr_el[hidx_el]; }` reload block. -/
private theorem elimVars_reload_hlen_wp (Γ : Env) (F : ElimExtraFrame)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp scr_p : BitVec 64) (hidx_el : BitVec 32)
    (h0 h_in : FullHdr) (vs0 vs_in : ArrVals) (R : Mem 64 → Prop)
    (hln_in : BitVec 64) (m_in : Mem 64)
    (Q : Post [i64]) (X : XPost) (k : Tup Val [i64] → Expr Val Cont [i64])
    (hs_in : ElimVarsInv F F0 F_cur hp h0 vs0 R h_in vs_in m_in)
    (hscr_in : h_in.scratch_buf = scr_p) (hhidx_in : hidx_el.toNat = bveHeapIdx h_in)
    (hhln_le : hln_in.toNat ≤ h0.cur_vars.toNat)
    (hhi_in : 2048 ≤ h_in.scratch_cap.toNat →
      (vs_in.scratch_buf[bveHeapIdx h_in]?.getD 0#32).toNat ≤ h_in.cur_vars.toNat)
    (hK : ∀ (hln' : BitVec 64),
      hln'.toNat ≤ h0.cur_vars.toNat → wp Γ Q X (k (hln', ())) m_in) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i64]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 928, ())) fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool (by decide))
          (Arg.var ld, Arg.imm 2048, ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var hidx_el, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr_p, Arg.var p.fst, ())) fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ()))
          (Expr.jump Js.fst (Arg.var hln_in, ()))) m_in := by
  have hsc_lt : h_in.scratch_cap.toNat < dimacsBound := hs_in.cap.elim.scratch_cap_lt
  unfold dimacsBound at hsc_lt
  refine wp_join_state (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
    (fun hln' m' => hln'.toNat ≤ h0.cur_vars.toNat ∧ m' = m_in) ?_ ?_
  · rintro _ hln' m1 ⟨hhln', rfl⟩
    rw [Blocks.get_here]
    exact hK hln' hhln'
  · intro _ _
    have hm_sc := elimVars_carve_scr hs_in
    rw [hscr_in] at hm_sc
    have hscl : vs_in.scratch_buf.length = h_in.scratch_cap.toNat :=
      hs_in.lens .scratch_buf (by decide)
    have hidx_cv := elimVars_bveHeapIdx_cases hhidx_in
    sym =>
     fsteps_nogrp
     · ftactic =>
        refine ⟨?_, rfl⟩
        have h2048 : 2048 ≤ h_in.scratch_cap.toNat := by assumption
        have hget := hhi_in h2048
        rw [← hhidx_in, List.getElem?_eq_getElem (by omega), Option.getD_some,
          hs_in.frame.cur_vars] at hget
        rw [FC.bv32_setWidth64_toNat]
        exact hget
     · ftactic => exact ⟨hhln_le, rfl⟩

/-- Factored post-`kissat_eliminate_variable` continuation (reload `hlen` from `scr[hidx_el]`,
check `st == 20 || inconsistent != 0`, check `st == 2`, flush units while connected, reload `hlen`,
and update `round_elim`) for `kissat_eliminate_variables_wp_framed`. -/
private theorem elimVars_post_elimVar_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hFl : Γ.Has "kissat_bve_flush_units_while_connected"
      (bveFlushUnitsWhileConnectedSpecWith F))
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp scr_p : BitVec 64) (hidx_el : BitVec 32)
    (h0 hv_h : FullHdr) (vs0 vsv : ArrVals) (R : Mem 64 → Prop)
    (st hli1 b0 : BitVec 64) (hl rei : Bool) (mv : Mem 64)
    (Q : Post [i64]) (X : XPost) (JinBr : Cont [.bool, i64, .bool]) (Jin : Cont [i64, .bool])
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsFrame h0 h' → DenseHdrBounds h' →
      ArrLensOk h' elimVarsArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hInBr : ∀ (hln_v : BitVec 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R hv_h vsv mv → JinBr (hl, hln_v, rei, ()) mv)
    (hJin : ∀ (hln_v : BitVec 64) (re_e : Bool) (hf_h : FullHdr) (vsf_v : ArrVals) (mf_v : Mem 64),
      hln_v.toNat ≤ h0.cur_vars.toNat → hf_h.fuel = hv_h.fuel →
      ElimVarsInv F F0 F_cur hp h0 vs0 R hf_h vsf_v mf_v → Jin (hln_v, re_e, ()) mf_v)
    (hscr_v : hv_h.scratch_buf = scr_p)
    (hhidx_v : hidx_el.toNat = bveHeapIdx hv_h)
    (hhli1_le : hli1.toNat ≤ h0.cur_vars.toNat)
    (hhi_v : 2048 ≤ hv_h.scratch_cap.toNat →
      (vsv.scratch_buf[bveHeapIdx hv_h]?.getD 0#32).toNat ≤ hv_h.cur_vars.toNat)
    (hunsv : st = 20#64 → F0.Unsat)
    (hsv : ElimVarsInv F F0 F_cur hp h0 vs0 R hv_h vsv mv) :
    wp Γ Q X
      (Expr.group (fun (_Js_9 : Tup Cont [[i64]]) =>
        Blocks.cons (fun (p_80 : Tup Val [i64]) =>
          Expr.group (fun (_Js_r : Tup Cont [[]]) =>
            Blocks.cons (fun (_p_r : Tup Val []) =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ())) fun p_a =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var p_a.fst) (Expr.ret (Arg.imm 20, ())))
              Blocks.nil) fun Js_r =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
            (Arg.var st, Arg.imm 20, ())) fun p_81 =>
          Expr.jnz (Arg.var p_81.fst) (Expr.jump Js_r.fst ())
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p_82 =>
            Expr.load i64 (Arg.var p_82.fst) fun ld_21 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool (by decide))
              (Arg.var ld_21, Arg.imm 0, ())) fun p_83 =>
            Expr.jnz (Arg.var p_83.fst) (Expr.jump Js_r.fst ())
              (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                (Arg.var st, Arg.imm 2, ())) fun p_84 =>
              Expr.jnz (Arg.var p_84.fst)
                (Expr.jump JinBr (Arg.var hl, Arg.var p_80.fst, Arg.var rei, ()))
                (Expr.call (as := [i64, .bool]) (bs := [.bool])
                  "kissat_bve_flush_units_while_connected" (Arg.var hp, Arg.imm true, ())
                  fun p_85 =>
                Expr.jnz (Arg.var p_85.fst)
                  (Expr.group (fun (_Js_h : Tup Cont [[i64]]) =>
                    Blocks.cons (fun (p_h : Tup Val [i64]) =>
                      Expr.group (fun (_Js : Tup Cont [[.bool]]) =>
                        Blocks.cons (fun (p : Tup Val [.bool]) =>
                          Expr.jump Jin (Arg.var p_h.fst, Arg.var p.fst, ())) Blocks.nil) fun Js =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1088, ())) fun p =>
                      Expr.load i64 (Arg.var p.fst) fun ld_22 =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
                        (Arg.var ld_22, Arg.var b0, ())) fun p =>
                      Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
                        (Expr.jump Js.fst (Arg.var rei, ()))) Blocks.nil) fun Js_h =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 928, ())) fun p_6 =>
                    Expr.load i64 (Arg.var p_6.fst) fun ld =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool (by decide))
                      (Arg.var ld, Arg.imm 2048, ())) fun p_7 =>
                    Expr.jnz (Arg.var p_7.fst)
                      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var hidx_el, ())) fun p =>
                      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr_p, Arg.var p.fst, ()))
                        fun p =>
                      Expr.load i32 (Arg.var p.fst) fun ld =>
                      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun p =>
                      Expr.jump Js_h.fst (Arg.var p.fst, ()))
                      (Expr.jump Js_h.fst (Arg.var p_80.fst, ())))
                  (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ())) fun p_a =>
                   Expr.store (t := i64) (Arg.imm 0) (Arg.var p_a.fst)
                     (Expr.ret (Arg.imm 20, ()))))))) Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 928, ())) fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool (by decide))
          (Arg.var ld, Arg.imm 2048, ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var hidx_el, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr_p, Arg.var p.fst, ())) fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ()))
          (Expr.jump Js.fst (Arg.var hli1, ()))) mv := by
  refine elimVars_reload_hlen_wp Γ F F0 F_cur hp scr_p hidx_el h0 hv_h vs0 vsv R hli1 mv Q X _
    hsv hscr_v hhidx_v hhli1_le hhi_v ?_
  intro hln_v hhln_v
  refine wp_join_state0 (α := Unit) (fun _ m' => m' = mv ∧ F0.Unsat) ?_ ?_
  · rintro _ ⟨⟩ m' ⟨rfl, huns⟩
    rw [Blocks.get_here]
    have hmv_m := hsv.mem
    sym =>
     fsteps_nogrp
     ftactic =>
      rename_i mA hmA
      have hsA := elimVars_set_scalar (h' := hv_h.set_ant_sz 0#64) hF hsv rfl rfl rfl rfl rfl rfl
        rfl rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl hmA
      exact elimVars_finish hQ hsA 20#64 (Or.inr rfl) (fun _ => huns)
  intro _ hJuns
  have hmv_m := hsv.mem
  sym =>
   fsteps_nogrp
   · ftactic => exact hJuns () mv ⟨rfl, hunsv (by assumption)⟩
   · ftactic => exact hJuns () mv ⟨rfl, elimVars_unsat_of_inc hsv (by assumption)⟩
   · ftactic => exact hsv
   · ftactic =>
      clear hmv_m
      refine elimVars_call_flush_connected hFl hsv (fun _ => hhi_v) ?_
      intro okf hf_h vsf_v mf_v hsf_v hhi_fl hunsf hfu_fl
      have hmf_v := hsf_v.mem
      sym =>
       fsteps_nogrp
       · ftactic =>
          clear hmf_v
          have hsc_fl : hf_h.scratch_cap = hv_h.scratch_cap :=
            (congrArg FullHdrCfg.scratch_cap hsf_v.frame.cfg).trans
              (congrArg FullHdrCfg.scratch_cap hsv.frame.cfg).symm
          have hscr_fl : hf_h.scratch_buf = scr_p :=
            (congrArg FullHdrCfg.scratch_buf hsf_v.frame.cfg).trans
              ((congrArg FullHdrCfg.scratch_buf hsv.frame.cfg).symm.trans hscr_v)
          have hhidx_fl : hidx_el.toNat = bveHeapIdx hf_h := by
            rw [hhidx_v]; simp only [bveHeapIdx, hsc_fl]
          refine elimVars_reload_hlen_wp Γ F F0 F_cur hp scr_p hidx_el h0 hf_h vs0 vsf_v R hln_v
            mf_v Q X _ hsf_v hscr_fl hhidx_fl hhln_v (hhi_fl rfl) ?_
          intro hln_v' hhln_v'
          have hmf_v := hsf_v.mem
          refine wp_join_state1 (t := .bool) (α := Bool) id (fun _ m' => m' = mf_v) ?_ ?_
          rotate_left 1
          · intro _ _
            sym => fsteps_nogrp; all_goals ftactic => rfl
          rintro _ re_e mf_v1 rfl
          rw [Blocks.get_here]
          exact hJin hln_v' re_e hf_h vsf_v mf_v1 hhln_v' hfu_fl hsf_v
       · ftactic =>
          rename_i mA hmA
          have hsA := elimVars_set_scalar (h' := hf_h.set_ant_sz 0#64) hF hsf_v rfl rfl rfl rfl rfl
            rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl hmA
          exact elimVars_finish hQ hsA 20#64 (Or.inr rfl) (fun _ => hunsf (by assumption))

/-- Factored post-inner-loop block (`h->ant_sz = 0; if (h->inconsistent == 0) { flush_large;
dense_collect; }`, `fwd_complete` update, and round break/continue). -/
private theorem elimVars_inbr_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hFlL : Γ.Has "kissat_flush_large_connected" (flushLargeConnectedSpecWith F))
    (hCol : Γ.Has "kissat_dense_collect" (denseCollectSpecWith F))
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp res_lim : BitVec 64)
    (h0 h3 : FullHdr) (vs0 vs3 : ArrVals) (R : Mem 64 → Prop)
    (fc1 hl1 : Bool) (hln1 : BitVec 64) (re1 : Bool) (rd : BitVec 64) (m3 : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (JoutBr Jout : Cont [.bool, .bool, i64, i64])
    (hOutBr : ∀ (fc2 : Bool) (h4 : FullHdr) (vs4 : ArrVals) (m4 : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h4 vs4 m4 →
      JoutBr (fc2, hl1, hln1, rd, ()) m4)
    (hJout : ∀ (fc2 : Bool) (h4 : FullHdr) (vs4 : ArrVals) (m4 : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h4 vs4 m4 →
      Jout (fc2, hl1, hln1, rd + 1#64, ()) m4)
    (hs3 : ElimVarsInv F F0 F_cur hp h0 vs0 R h3 vs3 m3) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ())) fun p_a =>
       Expr.store (t := i64) (Arg.imm 0) (Arg.var p_a.fst)
       (Expr.group (fun (_Js_8 : Tup Cont [[]]) =>
        Blocks.cons (fun (_p_36 : Tup Val []) =>
          Expr.group (fun (_Js_9 : Tup Cont [[.bool]]) =>
            Blocks.cons (fun (p : Tup Val [.bool]) =>
              Expr.jnz (Arg.var p.fst)
                (Expr.jump JoutBr (Arg.var p.fst, Arg.var hl1, Arg.var hln1, Arg.var rd, ()))
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var rd, Arg.imm 1, ())) fun p_37 =>
                Expr.jump Jout (Arg.var p.fst, Arg.var hl1, Arg.var hln1,
                  Arg.var p_37.fst, ()))) Blocks.nil) fun Js =>
          Expr.jnz (Arg.var re1) (Expr.jump Js.fst (Arg.imm false, ()))
            (Expr.jnz (Arg.var hl1) (Expr.jump Js.fst (Arg.imm false, ()))
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1144, ())) fun p_37 =>
              Expr.load i64 (Arg.var p_37.fst) fun ld =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
                (Arg.var ld, Arg.var res_lim, ())) fun p =>
              Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm false, ()))
                (Expr.jump Js.fst (Arg.var fc1, ()))))) Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p_36 =>
        Expr.load i64 (Arg.var p_36.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
          (Arg.var ld, Arg.imm 0, ())) fun p_37 =>
        Expr.jnz (Arg.var p_37.fst)
          (Expr.call (as := [i64]) (bs := []) "kissat_flush_large_connected" (Arg.var hp, ())
            fun _p_38 =>
          Expr.call (as := [i64]) (bs := []) "kissat_dense_collect" (Arg.var hp, ()) fun _p =>
          Expr.jump Js.fst ())
          (Expr.jump Js.fst ()))) m3 := by
  have hm3 := hs3.mem
  sym =>
   fsteps_nogrp
   ftactic =>
    rename_i m3a hm3a
    have hs3a := elimVars_set_scalar (h' := h3.set_ant_sz 0#64) hF hs3 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl hm3a
    clear hm3 hm3a
    have hm3 := hs3a.mem
    refine wp_join_state0 (α := FullHdr × ArrVals)
      (fun (h4, vs4) m4 => ElimVarsInv F F0 F_cur hp h0 vs0 R h4 vs4 m4) ?_ ?_
    rotate_left 1
    · intro _ hJcol
      sym =>
       fsteps_nogrp
       · ftactic =>
          clear hm3
          refine elimVars_call_flush_and_collect hFlL hCol hs3a ?_
          intro h4 vs4 m4 hs4
          exact hJcol (h4, vs4) m4 hs4
       · ftactic => exact hJcol (h3.set_ant_sz 0#64, vs3) m3a hs3a
    rintro _ ⟨h4, vs4⟩ m4 hs4
    rw [Blocks.get_here]
    have hm4 := hs4.mem
    refine wp_join_state1 (t := .bool) (α := Bool) id (fun _ m' => m' = m4) ?_ ?_
    rotate_left 1
    · intro _ _; sym => fsteps_nogrp; all_goals ftactic => rfl
    rintro _ fc2 m4' rfl
    rw [Blocks.get_here]
    sym =>
     fsteps_nogrp
     · ftactic => exact hOutBr fc2 h4 vs4 m4' hs4
     · ftactic => exact hJout fc2 h4 vs4 m4' hs4

/-- Factored `occ_cnt` initialization loop (`work_stk2[0 .. 2*cv)` + `h->ant_sz = 1`) before the
BVE heap build each round. -/
private theorem elimVars_occ_init_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 h2 : FullHdr) (vs0 vs2w : ArrVals) (R : Mem 64 → Prop) (mL : Mem 64)
    (Q : Post [i64]) (X : XPost) (kRest : Expr Val Cont [i64])
    (hs2w : ElimVarsInv F F0 F_cur hp h0 vs0 R h2 vs2w mL)
    (hRest : ∀ (ws2' : List (BitVec 32)) (mA : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R (h2.set_ant_sz 1#64) { vs2w with work_stk2 := ws2' } mA →
      wp Γ Q X kRest mA) :
    wp Γ Q X
      (Expr.group (fun (Js_li : Tup Cont [[i64]]) =>
        Blocks.cons (fun (p_li : Tup Val [i64]) =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
            (Arg.var p_li.fst, Arg.var (h2.cur_vars <<< (1#64 : BitVec 64)), ())) fun p_c =>
          Expr.jnz (Arg.var p_c.fst)
            (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p1 =>
             Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p_li.fst, Arg.var p1.fst, ())) fun p2 =>
             Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p2.fst, Arg.imm 4, ())) fun p3 =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h2.watch_vec, Arg.var p3.fst, ())) fun p4 =>
             Expr.load i32 (Arg.var p4.fst) fun ld_off =>
             Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_off, ())) fun p_off =>
             Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p5 =>
             Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p_li.fst, Arg.var p5.fst, ())) fun p6 =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p6.fst, Arg.imm 1, ())) fun p7 =>
             Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p7.fst, Arg.imm 4, ())) fun p8 =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h2.watch_vec, Arg.var p8.fst, ())) fun p9 =>
             Expr.load i32 (Arg.var p9.fst) fun ld_sz =>
             Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_sz, ())) fun p_sz =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_off.fst, Arg.var p_sz.fst, ()))
               fun p_end =>
             Expr.group (fun (Js_wp : Tup Cont [[i64, i32]]) =>
               Blocks.cons (fun (p_w : Tup Val [i64, i32]) =>
                 Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                   (Arg.var p_w.fst, Arg.var p_end.fst, ())) fun p_wc =>
                 Expr.jnz (Arg.var p_wc.fst)
                   (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_w.fst, Arg.imm 4, ())) fun pa =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h2.watch_stk, Arg.var pa.fst, ()))
                      fun pb =>
                    Expr.load i32 (Arg.var pb.fst) fun ld_w0 =>
                    Expr.group (fun (_Js_b : Tup Cont [[i64]]) =>
                      Blocks.cons (fun (p_wp : Tup Val [i64]) =>
                        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_w.snd.fst, Arg.imm 1, ()))
                          fun p_oc =>
                        Expr.jump Js_wp.fst (Arg.var p_wp.fst, Arg.var p_oc.fst, ()))
                        Blocks.nil) fun Js_b =>
                    Expr.let_ (Op.mk (OpCode.and i32)
                      (Arg.var ld_w0, Arg.imm 0x80000000, ())) fun p_and =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                      (Arg.var p_and.fst, Arg.imm 0, ())) fun p_bin =>
                    Expr.jnz (Arg.var p_bin.fst)
                      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_w.fst, Arg.imm 1, ()))
                        fun p_w1 => Expr.jump Js_b.fst (Arg.var p_w1.fst, ()))
                      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_w.fst, Arg.imm 2, ()))
                        fun p_w2 => Expr.jump Js_b.fst (Arg.var p_w2.fst, ())))
                   (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_li.fst, Arg.imm 4, ())) fun pd =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.work_stk2, Arg.var pd.fst, ()))
                      fun pe =>
                    Expr.store (Arg.var p_w.snd.fst) (Arg.var pe.fst)
                      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_li.fst, Arg.imm 1, ()))
                        fun p_li1 => Expr.jump Js_li.fst (Arg.var p_li1.fst, ())))) Blocks.nil)
               fun Js_wp => Expr.jump Js_wp.fst (Arg.var p_off.fst, Arg.imm 0, ()))
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ())) fun p_a =>
             Expr.store (t := i64) (Arg.imm 1) (Arg.var p_a.fst) kRest)) Blocks.nil)
        fun Js_li => Expr.jump Js_li.fst (Arg.imm 0, ())) mL := by
  have hmv2 : h2.max_vars.toNat < 2 * dimacsBound := hs2w.bounds.max_vars_lt
  have hcv2 : h2.cur_vars.toNat ≤ h2.max_vars.toNat := hs2w.bounds.cur_vars_le
  have hwc2 : h2.wcap.toNat < 2 * dimacsBound := hs2w.bounds.wcap_lt
  have hwl2 : h2.wlen.toNat ≤ h2.wcap.toNat := hs2w.bounds.wlen_le
  unfold dimacsBound at hmv2 hwc2
  have hwv_l : vs2w.watch_vec.length = 4 * h2.max_vars.toNat := hs2w.lens .watch_vec (by decide)
  have hws_l : vs2w.watch_stk.length = h2.wcap.toNat := hs2w.lens .watch_stk (by decide)
  have hws2_l : vs2w.work_stk2.length = 2 * h2.max_vars.toNat := hs2w.lens .work_stk2 (by decide)
  have hws2_p : h2.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hs2w.frame.cfg
  have hlay : WatchStackLayout h2.cur_vars.toNat h2.wlen.toNat vs2w.watch_vec vs2w.watch_stk := by
    have hmw := hs2w.wit.watches; unfold ModeWatchesInv at hmw
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs2w.dense)] at hmw; exact hmw.1
  have hm0 := elimVars_carve_occ hs2w
  rw [hws2_p] at hm0
  refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
    (fun s => (s.1, ())) (fun s => 2 * h2.cur_vars.toNat - s.1.toNat)
    (ElimVarsOccInv F hp h0 h2 vs2w R) ?_ ?_
  · intro _ hJli; exact hJli (0#64, vs2w.work_stk2) mL ⟨Nat.zero_le _, hws2_l, hm0⟩
  rintro _ ⟨li, ws2⟩ mO ⟨hli_le, hws2_len, hmO⟩ hJli
  rw [Blocks.get_here]; dsimp only
  sym =>
   fsteps_nogrp
   · ftactic =>
      have hli_lt : li.toNat < 2 * h2.cur_vars.toNat := by omega
      have hbd := hlay.bounds li.toNat hli_lt
      unfold watchOff watchSize at hbd
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem?_eq_getElem (by omega), Option.getD_some] at hbd
      let woff := (vs2w.watch_vec[2 * li.toNat]'(by omega)).setWidth 64
      let wsz := (vs2w.watch_vec[2 * li.toNat + 1]'(by omega)).setWidth 64
      let wend := woff + wsz
      have hwoff_n : woff.toNat = (vs2w.watch_vec[2 * li.toNat]'(by omega)).toNat :=
        FC.bv32_setWidth64_toNat _
      have hwsz_n : wsz.toNat = (vs2w.watch_vec[2 * li.toNat + 1]'(by omega)).toNat :=
        FC.bv32_setWidth64_toNat _
      have hwend_n : wend.toNat = woff.toNat + wsz.toNat := by
        change (woff + wsz).toNat = _; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
        (fun s => (s.1, s.2, ())) (fun s => wend.toNat - s.1.toNat)
        (fun (w, _) mW => mW = mO ∧ w.toNat ≤ wend.toNat + 1) ?_ ?_
      · intro _ hJw; exact hJw (woff, 0#32) mO ⟨rfl, by omega⟩
      rintro _ ⟨w, oc⟩ mW ⟨rfl, hw_le⟩ hJw
      rw [Blocks.get_here]; dsimp only
      sym =>
       fsteps_nogrp
       · ftactic =>
          have hw_lt : w.toNat < wend.toNat := by omega
          refine wp_join_state1 (t := i64) (α := BitVec 64) id
            (fun w' m' => m' = mW ∧ w.toNat < w'.toNat ∧ w'.toNat ≤ wend.toNat + 1) ?_ ?_
          · rintro _ w' m' ⟨rfl, hgt, hle⟩
            rw [Blocks.get_here]
            sym =>
             fsteps_nogrp
             ftactic => exact hJw (w', oc + 1#32) m' (by dsimp only; omega) ⟨rfl, hle⟩
          · intro _ _
            sym =>
             fsteps_nogrp
             · ftactic =>
                have h1 : (w + 1#64).toNat = w.toNat + 1 := elimVars_bv_inc (by omega) (by omega)
                exact ⟨rfl, by change w.toNat < (w + 1#64).toNat; omega,
                  by change (w + 1#64).toNat ≤ _; omega⟩
             · ftactic =>
                have h2 : (w + 2#64).toNat = w.toNat + 2 := by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                exact ⟨rfl, by change w.toNat < (w + 2#64).toNat; omega,
                  by change (w + 2#64).toNat ≤ _; omega⟩
       · ftactic =>
          rename_i mO' pk _ hpk_len hmO'
          have hinc := elimVars_bv_inc hli_lt (by omega)
          exact hJli (li + 1#64, pk) mO' (by dsimp only; omega)
            ⟨by omega, hpk_len.trans hws2_len, hmO'⟩
   · ftactic =>
      rename_i mA hmA
      have hs2o := elimVars_update_ws2 hs2w hws2_len (by rw [← hws2_p] at hmO; exact hmO)
      have hmA' : (Eq ((h2.set_ant_sz 1#64).At hp) ⋆
          (ArrSet h2 elimVarsArrs { vs2w with work_stk2 := ws2 } ⋆ (F hp h2 ⋆ R))) mA := by
        rw [← hws2_p] at hmA
        rw [ArrSet.carve (h := h2) (vs := { vs2w with work_stk2 := ws2 }) elimOccArrs
          (by decide) elimVarsArrs_nodup (by decide)]
        have hrest : ArrSet h2 (elimVarsArrs.filter (· ∉ elimOccArrs))
            { vs2w with work_stk2 := ws2 } =
            ArrSet h2 (elimVarsArrs.filter (· ∉ elimOccArrs)) vs2w := by
          have heq : { vs2w with work_stk2 := ws2 } = vs2w.set .work_stk2 ws2 := by
            cases vs2w; rfl
          rw [heq]
          exact ArrSet.set_of_not_mem (a := .work_stk2) (by decide) ws2
        rw [hrest]
        simp only [elimOccArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hmA ⊢
        framecalc
      have hs2a := elimVars_set_scalar (h' := h2.set_ant_sz 1#64) hF hs2o rfl rfl rfl rfl rfl
        rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl hmA'
      exact hRest ws2 mA hs2a

private theorem elimVars_mclr_init_wp (Γ : Env) (F : ElimExtraFrame)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (kRest : Expr Val Cont [i64])
    (hs0 : ElimVarsInv F F0 F_cur hp h0 vs0 R h0 vs0 m)
    (hRest : ∀ (vs1 : ArrVals) (m1 : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h0 vs1 m1 → wp Γ Q X kRest m1) :
    wp Γ Q X
      (Expr.group (fun (Js_mc : Tup Cont [[i64]]) =>
        Blocks.cons (fun (p_ci : Tup Val [i64]) =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
            (Arg.var p_ci.fst, Arg.var h0.cur_vars, ())) fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_ci.fst, Arg.imm 4, ())) fun p_2 =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.min_clr, Arg.var p_2.fst, ())) fun p_3 =>
             Expr.store (t := i32) (Arg.imm 0) (Arg.var p_3.fst)
               (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_ci.fst, Arg.imm 1, ())) fun p =>
                Expr.jump Js_mc.fst (Arg.var p.fst, ())))
            (Expr.group (fun (_Js_sc : Tup Cont [[]]) =>
              Blocks.cons (fun (_p : Tup Val []) => kRest) Blocks.nil)
              fun Js_sc =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 928, ())) fun p =>
              Expr.load i64 (Arg.var p.fst) fun ld =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool (by decide))
                (Arg.var ld, Arg.imm 16384, ())) fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 920, ())) fun p =>
                 Expr.load i64 (Arg.var p.fst) fun ld =>
                 Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4188, ())) fun p =>
                 Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
                 Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
                 Expr.store (t := i32) (Arg.imm 1) (Arg.var p.fst) (Expr.jump Js_sc.fst ()))
                (Expr.jump Js_sc.fst ()))) Blocks.nil)
        fun Js_mc => Expr.jump Js_mc.fst (Arg.imm 0, ())) m := by
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hs0.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hs0.bounds.cur_vars_le
  have hsc0_lt : h0.scratch_cap.toNat < dimacsBound := hs0.cap.elim.scratch_cap_lt
  unfold dimacsBound at hmv0 hsc0_lt
  have hm_mc0 := elimVars_carve_mclr hs0
  have hmcl0 : vs0.min_clr.length = h0.max_vars.toNat := hs0.lens .min_clr (by decide)
  refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
    (fun s => (s.1, ())) (fun s => h0.cur_vars.toNat - s.1.toNat)
    (ElimVarsMclrInv F hp h0 vs0 R) ?_ ?_
  · intro _ hJ; exact hJ (0#64, vs0.min_clr) m ⟨Nat.zero_le _, hmcl0, hm_mc0⟩
  rintro _ ⟨ci, mc⟩ mL ⟨hci_le, hmcl, hmL⟩ hJ
  rw [Blocks.get_here]; dsimp only
  sym =>
   fsteps_nogrp
   · ftactic =>
      rename_i mL' pk hpk_eq _ hmL'
      have hci_lt : ci.toNat < h0.cur_vars.toNat := by assumption
      subst hpk_eq
      have hinc := elimVars_bv_inc hci_lt (by omega)
      exact hJ (ci + 1#64, mc.set ci.toNat 0#32) mL' (by dsimp only; omega)
        ⟨by omega, by rw [List.length_set]; exact hmcl, hmL'⟩
   · ftactic =>
      have hs1_mc := elimVars_update_mclr hs0 hmcl hmL
      clear hmL hm_mc0
      refine wp_join_state0 (α := ArrVals)
        (ElimVarsArrJoinInv F F0 F_cur hp h0 h0 vs0 R) ?_ ?_
      rotate_left 1
      · intro _ hJscr
        have hm_sc := elimVars_carve_scr hs1_mc
        have hscl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat :=
          hs1_mc.lens .scratch_buf (by decide)
        sym =>
         fsteps_nogrp
         · ftactic =>
            rename_i mS pk _ hpk_len hmS
            exact hJscr _ mS (elimVars_update_scr hs1_mc (hpk_len.trans hscl0) hmS)
         · ftactic => exact hJscr _ mL hs1_mc
      rintro _ vs1 m1 hs1
      rw [Blocks.get_here]
      exact hRest vs1 m1 hs1

private theorem elimVars_fwd_round_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith F))
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp res_lim : BitVec 64)
    (h0 hr : FullHdr) (vs0 vsr : ArrVals) (R : Mem 64 → Prop)
    (fc hl : Bool) (hln rd : BitVec 64) (mr : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (JoutBr : Cont [.bool, .bool, i64, i64]) (Jfwd : Cont [.bool])
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsFrame h0 h' → DenseHdrBounds h' →
      ArrLensOk h' elimVarsArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hOutBr : ∀ (hf' : FullHdr) (vsf : ArrVals) (mf : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R hf' vsf mf → JoutBr (fc, hl, hln, rd, ()) mf)
    (hJfwd : ∀ (fc1 : Bool) (hf : FullHdr) (vsf : ArrVals) (mf : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R hf vsf mf → Jfwd (fc1, ()) mf)
    (hsr : ElimVarsInv F F0 F_cur hp h0 vs0 R hr vsr mr) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
        (Arg.var rd, Arg.imm 0, ())) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1120, ())) fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_forward_subsume_during_elimination"
           (Arg.var hp, Arg.var res_lim, ()) fun p =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1120, ())) fun p_1 =>
         Expr.store (t := i64) (Arg.var ld) (Arg.var p_1.fst)
           (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
             (Arg.var p.fst, Arg.imm 20, ())) fun p_2 =>
            Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 20, ()))
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p_3 =>
               Expr.load i64 (Arg.var p_3.fst) fun ld =>
               Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool (by decide))
                 (Arg.var ld, Arg.imm 0, ())) fun p_4 =>
               Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm 20, ()))
                 (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 760, ())) fun p_5 =>
                  Expr.load i64 (Arg.var p_5.fst) fun ld =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool (by decide))
                    (Arg.var ld, Arg.imm 0, ())) fun p_6 =>
                  Expr.jnz (Arg.var p_6.fst)
                    (Expr.jump JoutBr (Arg.var fc, Arg.var hl, Arg.var hln, Arg.var rd, ()))
                    (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                      (Arg.var p.fst, Arg.imm 2, ())) fun p =>
                     Expr.jump Jfwd (Arg.var p.fst, ()))))))
        (Expr.jump Jfwd (Arg.var fc, ()))) mr := by
  have hmr := hsr.mem
  sym =>
   fsteps_nogrp
   · ftactic =>
      clear hmr
      refine elimVars_call_fwd hFwd hsr ?_
      intro fs hf vsf mf hsf huns_fs
      have hmf := hsf.mem
      sym =>
       fsteps_nogrp
       · ftactic =>
          have hsfa := elimVars_set_scalar (h' := hf.set_fwd_sub_cnt hr.fwd_sub_cnt)
            hF hsf rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl
            rfl rfl rfl rfl (by assumption)
          exact elimVars_finish hQ hsfa 20#64 (Or.inr rfl) (fun _ => huns_fs (by assumption))
       · ftactic =>
          have hsfa := elimVars_set_scalar (h' := hf.set_fwd_sub_cnt hr.fwd_sub_cnt)
            hF hsf rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl
            rfl rfl rfl rfl (by assumption)
          exact elimVars_finish hQ hsfa 20#64 (Or.inr rfl)
            (fun _ => elimVars_unsat_of_inc hsfa (by assumption))
       · ftactic =>
          have hsfa := elimVars_set_scalar (h' := hf.set_fwd_sub_cnt hr.fwd_sub_cnt)
            hF hsf rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl
            rfl rfl rfl rfl (by assumption)
          exact hOutBr (hf.set_fwd_sub_cnt hr.fwd_sub_cnt) vsf _ hsfa
       · ftactic =>
          have hsfa := elimVars_set_scalar (h' := hf.set_fwd_sub_cnt hr.fwd_sub_cnt)
            hF hsf rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl
            rfl rfl rfl rfl (by assumption)
          exact hJfwd (decide (fs = 2#64)) (hf.set_fwd_sub_cnt hr.fwd_sub_cnt) vsf _ hsfa
   · ftactic => exact hJfwd fc hr vsr mr hsr

private theorem elimVars_ws1_init_wp (Γ : Env) (F : ElimExtraFrame)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 h2 : FullHdr) (vs0 vs2 : ArrVals) (R : Mem 64 → Prop) (m2 : Mem 64)
    (Q : Post [i64]) (X : XPost) (kRest : Expr Val Cont [i64])
    (hs2 : ElimVarsInv F F0 F_cur hp h0 vs0 R h2 vs2 m2)
    (hRest : ∀ (vs2w : ArrVals) (mL : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h2 vs2w mL → wp Γ Q X kRest mL) :
    wp Γ Q X
      (Expr.group (fun (Js : Tup Cont [[i64]]) =>
        Blocks.cons (fun (p : Tup Val [i64]) =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
            (Arg.var p.fst, Arg.var h2.cur_vars, ())) fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.max_vars, Arg.var p.fst, ())) fun p_2 =>
             Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 4, ())) fun p_3 =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.work_stk1, Arg.var p_3.fst, ()))
               fun p_4 =>
             Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_4.fst)
               (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ())))
            kRest) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m2 := by
  have hcv2 : h2.cur_vars = h0.cur_vars := hs2.frame.cur_vars
  have hmv2 : h2.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hs2.frame.cfg
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hmv2 ▸ hs2.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcv2 ▸ hmv2 ▸ hs2.bounds.cur_vars_le
  unfold dimacsBound at hmv0
  have hws1_eq : h2.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hs2.frame.cfg
  have hm_w0 := elimVars_carve_ws1 hs2
  rw [hws1_eq] at hm_w0
  have hwsl0 : vs2.work_stk1.length = 2 * h0.max_vars.toNat := by
    rw [← hmv2]; exact hs2.lens .work_stk1 (by decide)
  refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
    (fun s => (s.1, ())) (fun s => h0.cur_vars.toNat - s.1.toNat)
    (ElimVarsHpInitInv F hp h0 h2 vs2 R) ?_ ?_
  · intro _ hJ; exact hJ (0#64, vs2.work_stk1) m2 ⟨Nat.zero_le _, hwsl0, hm_w0⟩
  rintro _ ⟨ii, ws1⟩ mL ⟨hii_le, hwsl, hmL⟩ hJ
  rw [Blocks.get_here]; dsimp only
  sym =>
   fsteps_nogrp
   · ftactic =>
      rename_i mL' pk _ hpk_len hmL'
      have hii_lt : ii.toNat < h0.cur_vars.toNat := by rw [← hcv2]; assumption
      have hinc := elimVars_bv_inc hii_lt (by omega)
      exact hJ (ii + 1#64, pk) mL' (by dsimp only; omega)
        ⟨by omega, hpk_len.trans hwsl, hmL'⟩
   · ftactic =>
      rw [← hws1_eq] at hmL
      exact hRest _ mL (elimVars_update_ws1 hs2 (by rw [hmv2]; exact hwsl) hmL)

private theorem elimVars_push_iter_wp (Γ : Env) (F : ElimExtraFrame)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp hlp ii : BitVec 64)
    (h0 h2a : FullHdr) (vs0 vsp : ArrVals) (R : Mem 64 → Prop) (mp : Mem 64)
    (Q : Post [i64]) (X : XPost) (Jp : Cont [i64, i64])
    (hsp : ElimVarsInv F F0 F_cur hp h0 vs0 R h2a vsp mp)
    (hii_lt : ii.toNat < h0.cur_vars.toNat) (hhlp_le : hlp.toNat ≤ h0.cur_vars.toNat)
    (hJp : ∀ (hlp' : BitVec 64) (vsp' : ArrVals) (mp' : Mem 64),
      hlp'.toNat ≤ h0.cur_vars.toNat →
      ElimVarsInv F F0 F_cur hp h0 vs0 R h2a vsp' mp' →
      Jp (hlp', ii + 1#64, ()) mp') :
    wp Γ Q X
      (Expr.group (fun (_Js_1 : Tup Cont [[i64]]) =>
        Blocks.cons (fun (p_2 : Tup Val [i64]) =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ii, Arg.imm 1, ())) fun p =>
          Expr.jump Jp (Arg.var p_2.fst, Arg.var p.fst, ())) Blocks.nil)
        fun Js_1 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ii, Arg.imm 4, ())) fun p_2 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.flags, Arg.var p_2.fst, ())) fun p_3 =>
        Expr.load i32 (Arg.var p_3.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.or i32) (Arg.imm 1, Arg.imm 16, ())) fun p_4 =>
        Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld, Arg.var p_4.fst, ())) fun p_5 =>
        Expr.let_ (Op.mk (OpCode.or i32) (Arg.imm 1, Arg.imm 16, ())) fun p_6 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
          (Arg.var p_5.fst, Arg.var p_6.fst, ())) fun p_7 =>
        Expr.jnz (Arg.var p_7.fst)
          (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_8 =>
           Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var ii, Arg.var p_8.fst, ())) fun p_9 =>
           Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.values, Arg.var p_9.fst, ())) fun p_10 =>
           Expr.load i8 (Arg.var p_10.fst) fun ld =>
           Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p_11 =>
           Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld, ())) fun p_12 =>
           Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_11.fst, ())) fun p_13 =>
           Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
             (Arg.var p_12.fst, Arg.var p_13.fst, ())) fun p_14 =>
           Expr.jnz (Arg.var p_14.fst)
             (Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var ii, ())) fun p_15 =>
              Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
                (Arg.var hp, Arg.var hlp, Arg.var p_15.fst, ()) fun p =>
              Expr.jump Js_1.fst (Arg.var p.fst, ()))
             (Expr.jump Js_1.fst (Arg.var hlp, ())))
          (Expr.jump Js_1.fst (Arg.var hlp, ()))) mp := by
  have hmv2 : h2a.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsp.frame.cfg
  have hcv2 : h2a.cur_vars = h0.cur_vars := hsp.frame.cur_vars
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hmv2 ▸ hsp.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcv2 ▸ hmv2 ▸ hsp.bounds.cur_vars_le
  unfold dimacsBound at hmv0
  have hmp_fv := elimVars_carve_fv hsp
  rw [show h2a.flags = h0.flags from congrArg FullHdrCfg.flags hsp.frame.cfg,
      show h2a.values = h0.values from congrArg FullHdrCfg.values hsp.frame.cfg] at hmp_fv
  have hfll_p : vsp.flags.length = h0.max_vars.toNat := by
    rw [← hmv2]; exact hsp.lens .flags (by decide)
  have hvall_p : vsp.values.length = 2 * h0.max_vars.toNat := by
    rw [← hmv2]; exact hsp.lens .values (by decide)
  refine wp_join_state (ts := [i64]) (α := BitVec 64 × ArrVals) (fun s => (s.1, ()))
    (ElimVarsPushJoinInv F F0 F_cur hp h0 h2a vs0 R) ?_ ?_
  · rintro _ ⟨hlp', vsp'⟩ mp' ⟨hhlp', hsp'⟩
    rw [Blocks.get_here]; dsimp only
    sym => fsteps_nogrp; ftactic => exact hJp hlp' vsp' mp' hhlp' hsp'
  · intro _ hJstep
    sym =>
     fsteps_nogrp
     · ftactic =>
        clear hmp_fv
        refine elimVars_call_push hPush hsp (by rw [hcv2]; exact hhlp_le) ?_
        intro hlp' vsp' mp' hhlp' hsp' _
        exact hJstep (hlp', vsp') mp' ⟨by rw [← hcv2]; exact hhlp', hsp'⟩
     · ftactic => exact hJstep (hlp, vsp) mp ⟨hhlp_le, hsp⟩
     · ftactic => exact hJstep (hlp, vsp) mp ⟨hhlp_le, hsp⟩

private theorem elimVars_store_hlen_wp (Γ : Env) (F : ElimExtraFrame)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp scr_p hval : BitVec 64) (hidx_el : BitVec 32)
    (h0 hi : FullHdr) (vs0 vs1 : ArrVals) (R : Mem 64 → Prop) (mp1 : Mem 64)
    (Q : Post [i64]) (X : XPost) (Jwr : Cont [])
    (hsp1 : ElimVarsInv F F0 F_cur hp h0 vs0 R hi vs1 mp1)
    (hscr : hi.scratch_buf = scr_p) (hhidx : hidx_el.toNat = bveHeapIdx hi)
    (hhval_le : hval.toNat ≤ h0.cur_vars.toNat)
    (hJwr : ∀ (vs2 : ArrVals) (mp2 : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R hi vs2 mp2 →
      (2048 ≤ hi.scratch_cap.toNat →
        (vs2.scratch_buf[bveHeapIdx hi]?.getD 0#32).toNat ≤ hi.cur_vars.toNat) →
      Jwr () mp2) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 928, ())) fun p_4 =>
       Expr.load i64 (Arg.var p_4.fst) fun ld_1 =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool (by decide))
         (Arg.var ld_1, Arg.imm 2048, ())) fun p_5 =>
       Expr.jnz (Arg.var p_5.fst)
         (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var hidx_el, ())) fun p_6 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_6.fst, Arg.imm 4, ())) fun p_7 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr_p, Arg.var p_7.fst, ())) fun p_8 =>
          Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var hval, ())) fun p =>
          Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_8.fst) (Expr.jump Jwr ()))
         (Expr.jump Jwr ())) mp1 := by
  have hcvi : hi.cur_vars = h0.cur_vars := hsp1.frame.cur_vars
  have hmvi : hi.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsp1.frame.cfg
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hmvi ▸ hsp1.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcvi ▸ hmvi ▸ hsp1.bounds.cur_vars_le
  have hsc_lt : hi.scratch_cap.toNat < dimacsBound := hsp1.cap.elim.scratch_cap_lt
  unfold dimacsBound at hmv0 hsc_lt
  have hmp1_sc := elimVars_carve_scr hsp1
  rw [hscr] at hmp1_sc
  have hscl1 : vs1.scratch_buf.length = hi.scratch_cap.toNat := hsp1.lens .scratch_buf (by decide)
  have hidx_ci := elimVars_bveHeapIdx_cases hhidx
  sym =>
   fsteps_nogrp
   · ftactic =>
      rename_i mp2 pk hpk_eq hpk_len hmp2
      rw [← hscr] at hmp2
      have hsp2 := elimVars_update_scr hsp1 (hpk_len.trans hscl1) hmp2
      refine hJwr _ mp2 hsp2 fun _ => ?_
      change (pk[bveHeapIdx hi]?.getD 0#32).toNat ≤ _
      rw [← hhidx, hpk_eq, List.getElem?_set_self (by omega), Option.getD_some]
      change (BitVec.setWidth 32 hval).toNat ≤ _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hcvi]
      exact hhval_le
   · ftactic =>
      have hlt : ¬ 2048 ≤ hi.scratch_cap.toNat := by assumption
      exact hJwr vs1 mp1 hsp1 fun h2048 => absurd h2048 hlt

private theorem elimVars_hdr_loads_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop} {m : Mem 64}
    {kAfter : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i64]}
    (hm : (Eq (h0.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kAfter h0.flags h0.values h0.work_stk1 h0.work_stk2 h0.max_vars
      h0.min_clr h0.cur_vars) m) :
    wp Γ Q X (elimVarsHdrLoadsSlice hp kAfter) m := by
  unfold elimVarsHdrLoadsSlice
  sym => fsteps_nogrp; ftactic => exact hk

private theorem elimVars_outer_iter_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith F))
    (hFl : Γ.Has "kissat_bve_flush_units_while_connected"
      (bveFlushUnitsWhileConnectedSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hPop : Γ.Has "kissat_elim_heap_pop" elimHeapPopSpec)
    (hVar : Γ.Has "kissat_eliminate_variable" (eliminateVariableSpecWith F))
    (hFlL : Γ.Has "kissat_flush_large_connected" (flushLargeConnectedSpecWith F))
    (hCol : Γ.Has "kissat_dense_collect" (denseCollectSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp res_lim hln rd : BitVec 64}
    {fc hl : Bool} {h0 hr : FullHdr} {vs0 vsr : ArrVals} {R : Mem 64 → Prop} {mr : Mem 64}
    {Q : Post [i64]} {X : XPost} {JoutBr Jout : Cont [.bool, .bool, i64, i64]}
    (hsr : ElimVarsInv F F0 F_cur hp h0 vs0 R hr vsr mr)
    (hOutBr : ∀ (s : Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals) (m' : Mem 64),
      ElimVarsOutBrInv F F0 F_cur hp h0 vs0 R s m' →
      JoutBr (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()) m')
    (hJout : ∀ (s : Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals) (m' : Mem 64),
      2 - s.2.2.2.1.toNat < 2 - rd.toNat →
      ElimVarsOutLoopInv F F0 F_cur hp h0 vs0 R s m' →
      Jout (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()) m')
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsFrame h0 h' → DenseHdrBounds h' →
      ArrLensOk h' elimVarsArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (elimVarsOuterIterSub hp res_lim h0.flags h0.values h0.work_stk1 h0.work_stk2
      h0.max_vars (JoutBr, ()) (Jout, ()) fc hl hln rd) mr := by
  unfold elimVarsOuterIterSub
  have hmvr : hr.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsr.frame.cfg
  have hcvr : hr.cur_vars = h0.cur_vars := hsr.frame.cur_vars
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hmvr ▸ hsr.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcvr ▸ hmvr ▸ hsr.bounds.cur_vars_le
  unfold dimacsBound at hmv0
  have hmr := hsr.mem
  sym =>
   fsteps_nogrp
   · ftactic => exact hOutBr (fc, hl, hln, rd, hr, vsr) mr hsr
   · ftactic =>
      have hrd_lt : rd.toNat < 2 := by
        have hlt : rd.toNat < (2#64).toNat := by assumption
        simpa only [BitVec.toNat_ofNat] using hlt
      clear hmr
      refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
        (fun s => (s.1, ())) (ElimVarsFwdJoinInv F F0 F_cur hp h0 vs0 R) ?_ ?_
      rotate_left 1
      · intro _ hJfwd
        exact elimVars_fwd_round_wp Γ F hF hFwd F0 F_cur hp res_lim h0 hr vs0 vsr R
          fc hl hln rd mr Q X _ _ hQ
          (fun hf' vsf mf hsfa => hOutBr (fc, hl, hln, rd, hf', vsf) mf hsfa)
          (fun fc1 hf vsf mf hsf => hJfwd (fc1, hf, vsf) mf hsf) hsr
      rintro _ ⟨fc1, hf, vsf⟩ mf hsf
      rw [Blocks.get_here]; dsimp only
      refine elimVars_call_flush_connected hFl hsf (fun hc => by cases hc) ?_
      intro _ok1 h2 vs2 m2 hs2 _ huns1 _
      have hm2 := hs2.mem
      sym =>
       fsteps_nogrp
       · ftactic =>
          have hcv2 : h2.cur_vars = h0.cur_vars := hs2.frame.cur_vars
          have hsc2 : h2.scratch_cap = h0.scratch_cap :=
            congrArg FullHdrCfg.scratch_cap hs2.frame.cfg
          clear hm2
          refine elimVars_ws1_init_wp Γ F F0 F_cur hp h0 h2 vs0 vs2 R m2 Q X _ hs2 ?_
          intro vs2w mL hs2w
          have hm2w := hs2w.mem
          sym =>
           fsteps_nogrp
           ftactic =>
            clear hm2w
            refine elimVars_occ_init_wp Γ F hF F0 F_cur hp h0 h2 vs0 vs2w R mL Q X _ hs2w ?_
            intro _ws2' mA hs2a
            let h2a := h2.set_ant_sz 1#64
            refine wp_while_state (ts := [i64, i64])
              (α := BitVec 64 × BitVec 64 × ArrVals) (fun s => (s.1, s.2.1, ()))
              (fun s => h0.cur_vars.toNat - s.2.1.toNat)
              (ElimVarsPushScanInv F F0 F_cur hp h0 h2a vs0 R) ?_ ?_
            · intro _ hJ
              exact hJ (0#64, 0#64, _) mA ⟨Nat.zero_le _, Nat.zero_le _, hs2a⟩
            rintro _ ⟨hlp, ii, vsp⟩ mp ⟨_hii_le, hhlp_le, hsp⟩ hJp
            rw [Blocks.get_here]; dsimp only
            sym =>
             fsteps_nogrp
             · ftactic =>
                have hii_lt : ii.toNat < h0.cur_vars.toNat := by rw [← hcv2]; assumption
                have hinc := elimVars_bv_inc hii_lt (by omega)
                exact elimVars_push_iter_wp Γ F hPush F0 F_cur hp hlp ii h0 h2a vs0 vsp R mp
                  Q X _ hsp hii_lt hhlp_le fun hlp' vsp' mp' hhlp' hsp' =>
                    hJp (hlp', ii + 1#64, vsp') mp' (by dsimp only; omega)
                      ⟨by omega, hhlp', hsp'⟩
             · ftactic =>
                have hmp_m := hsp.mem
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  clear hmp_m
                  refine wp_join_state1 (t := i32) (α := BitVec 32) id
                    (fun hidx_el m' => hidx_el.toNat = bveHeapIdx h2 ∧ m' = mp) ?_ ?_
                  rotate_left 1
                  · intro _ _
                    have hmp_m := hsp.mem
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                        have hge : 16384 ≤ h2.scratch_cap.toNat := by assumption
                        exact ⟨by unfold bveHeapIdx; simp [hge], rfl⟩
                     · ftactic =>
                        have hlt : ¬ 16384 ≤ h2.scratch_cap.toNat := by assumption
                        exact ⟨by unfold bveHeapIdx; simp [hlt], rfl⟩
                  rintro _ hidx_el mp1 ⟨hhidx_eq, rfl⟩
                  rw [Blocks.get_here]; dsimp only [id]
                  refine wp_join_state0 (α := ArrVals)
                    (ElimVarsArrJoinInv F F0 F_cur hp h0 h2a vs0 R) ?_ ?_
                  rotate_left 1
                  · intro _ hJwr0
                    exact elimVars_store_hlen_wp Γ F F0 F_cur hp h2a.scratch_buf hlp hidx_el
                      h0 h2a vs0 vsp R mp1 Q X _ hsp rfl hhidx_eq hhlp_le
                      fun vsp' mp' hsp' _ => hJwr0 vsp' mp' hsp'
                  rintro _ vsp0 mp0 hsp0
                  rw [Blocks.get_here]
                  refine wp_join_state (ts := [.bool, i64, .bool])
                    (α := Bool × BitVec 64 × Bool × FullHdr × ArrVals)
                    (fun s => (s.1, s.2.1, s.2.2.1, ()))
                    (ElimVarsInBrInv F F0 F_cur hp h0 vs0 R) ?_ ?_
                  · rintro _ ⟨hl1, hln1, re1, h3, vs3⟩ m3 hs3
                    rw [Blocks.get_here]; dsimp only
                    refine elimVars_inbr_wp Γ F hF hFlL hCol F0 F_cur hp res_lim h0 h3 vs0
                      vs3 R fc1 hl1 hln1 re1 rd m3 Q X _ _ ?_ ?_ hs3
                    · exact fun fc2 h4 vs4 m4 hs4 => hOutBr (fc2, hl1, hln1, rd, h4, vs4) m4 hs4
                    · intro fc2 h4 vs4 m4 hs4
                      have hrd_inc := elimVars_bv_inc hrd_lt (by omega)
                      exact hJout (fc2, hl1, hln1, rd + 1#64, h4, vs4) m4
                        (by dsimp only; omega) ⟨by omega, hs4⟩
                  intro _ hInBr
                  refine wp_while_state (ts := [i64, .bool])
                    (α := BitVec 64 × Bool × FullHdr × ArrVals) (fun s => (s.1, s.2.1, ()))
                    (fun s => s.2.2.1.fuel.toNat * (h0.cur_vars.toNat + 1) + s.1.toNat)
                    (ElimVarsInLoopInv F F0 F_cur hp h0 vs0 R) ?_ ?_
                  · intro _ hJin
                    exact hJin (hlp, false, h2a, vsp0) mp0 ⟨hhlp_le, hsp0⟩
                  rintro _ ⟨hli, rei, hi, vsi⟩ mi ⟨hhli_le, hsi⟩ hJin
                  rw [Blocks.get_here]; dsimp only
                  have hmi := hsi.mem
                  have hcvi : hi.cur_vars = h0.cur_vars := hsi.frame.cur_vars
                  have hmvi : hi.max_vars = h0.max_vars :=
                    congrArg FullHdrCfg.max_vars hsi.frame.cfg
                  have hsci : hi.scratch_cap = h2.scratch_cap :=
                    (congrArg FullHdrCfg.scratch_cap hsi.frame.cfg).trans hsc2.symm
                  have hscr_i : hi.scratch_buf = h2.scratch_buf :=
                    (congrArg FullHdrCfg.scratch_buf hsi.frame.cfg).trans
                      (congrArg FullHdrCfg.scratch_buf hs2.frame.cfg).symm
                  have hhidx_i : hidx_el.toNat = bveHeapIdx hi := by
                    rw [hhidx_eq]; simp only [bveHeapIdx, hsci]
                  sym =>
                   fsteps_nogrp
                   · ftactic => exact hInBr (true, hli, rei, hi, vsi) mi hsi
                   · ftactic =>
                      have hhli_pos : 0 < hli.toNat := by
                        have h1 : (0#64).toNat < hli.toNat := by assumption
                        simpa only [BitVec.toNat_ofNat] using h1
                      have hfu_pos : 0 < hi.fuel.toNat := by
                        have h1 : (0#64).toNat < hi.fuel.toNat := by assumption
                        simpa only [BitVec.toNat_ofNat] using h1
                      have hhli_dec := elimVars_bv_dec hhli_pos
                      clear hmi
                      refine elimVars_call_pop hPop hsi ?_
                      intro v vsp1 mp1 hsp1
                      refine wp_join_state0 (α := ArrVals)
                        (ElimVarsStoreHlenJoinInv F F0 F_cur hp h0 hi vs0 R) ?_ ?_
                      rotate_left 1
                      · intro _ hJwr1
                        exact elimVars_store_hlen_wp Γ F F0 F_cur hp h2a.scratch_buf
                          (hli - 1#64) hidx_el h0 hi vs0 vsp1 R mp1 Q X _ hsp1 hscr_i hhidx_i
                          (by omega) fun vsp2 mp2 hsp2 hhi2 => hJwr1 vsp2 mp2 ⟨hsp2, hhi2⟩
                      rintro _ vsp2 mp2 ⟨hsp2, hhi2⟩
                      rw [Blocks.get_here]
                      have hfl_i : hi.flags = h0.flags :=
                        congrArg FullHdrCfg.flags hsi.frame.cfg
                      have hval_i : hi.values = h0.values :=
                        congrArg FullHdrCfg.values hsi.frame.cfg
                      have hmp2_fv := elimVars_carve_fv hsp2
                      rw [hfl_i, hval_i] at hmp2_fv
                      have hfll2 : vsp2.flags.length = h0.max_vars.toNat := by
                        rw [← hmvi]; exact hsp2.lens .flags (by decide)
                      have hvall2 : vsp2.values.length = 2 * h0.max_vars.toNat := by
                        rw [← hmvi]; exact hsp2.lens .values (by decide)
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                           exact hJin (hli - 1#64, rei, hi, vsp2) mp2
                             (by dsimp only; omega) ⟨by omega, hsp2⟩
                       · ftactic =>
                           exact hJin (hli - 1#64, rei, hi, vsp2) mp2
                             (by dsimp only; omega) ⟨by omega, hsp2⟩
                       · ftactic =>
                           exact hJin (hli - 1#64, rei, hi, vsp2) mp2
                             (by dsimp only; omega) ⟨by omega, hsp2⟩
                       · ftactic =>
                           exact hJin (hli - 1#64, rei, hi, vsp2) mp2
                             (by dsimp only; omega) ⟨by omega, hsp2⟩
                       · ftactic =>
                          rename_i pk _ hpk_len _ mpf hmpf
                          have hv_lt : v.toNat < hi.cur_vars.toNat := by omega
                          have hval0_v : vsp2.values[2 * v.toNat]?.getD 0#8 = 0#8 := by
                            have h2v_lt : 2 * v.toNat < vsp2.values.length := by
                              rw [hvall2]; rw [hcvi] at hv_lt; omega
                            have hraw : BitVec.signExtend 32
                                (vsp2.values[2 * v.toNat]'h2v_lt) = 0#32 := by assumption
                            rw [List.getElem?_eq_getElem h2v_lt, Option.getD_some]
                            exact elimVars_bv8_eq_zero_of_sext32 hraw
                          have hfu_dec := elimVars_bv_dec hfu_pos
                          rw [← hfl_i, ← hval_i] at hmpf
                          have hspf := elimVars_update_flags_fuel hF hsp2
                            (by rw [hmvi]; exact hpk_len.trans hfll2) (by omega) hmpf
                          clear hmp2_fv hmpf
                          refine elimVars_call_elimVar hVar hspf hv_lt hval0_v hhi2 ?_
                          intro st hv_h vsv mv hsv hhi_v hunsv hfu_v
                          have hsc_v : hv_h.scratch_cap = hi.scratch_cap :=
                            congrArg FullHdrCfg.scratch_cap hsv.frame.cfg |>.trans
                              (congrArg FullHdrCfg.scratch_cap hsi.frame.cfg).symm
                          have hscr_v : hv_h.scratch_buf = h2.scratch_buf :=
                            (congrArg FullHdrCfg.scratch_buf hsv.frame.cfg).trans
                              (congrArg FullHdrCfg.scratch_buf hs2.frame.cfg).symm
                          have hhidx_v : hidx_el.toNat = bveHeapIdx hv_h := by
                            rw [hhidx_i]; simp only [bveHeapIdx, hsc_v]
                          refine elimVars_post_elimVar_wp Γ F hF hFl F0 F_cur hp
                            h2.scratch_buf hidx_el h0 hv_h vs0 vsv R st _ _ hl rei mv Q X
                            _ _ hQ ?_ ?_ hscr_v hhidx_v ?_ hhi_v hunsv hsv
                          · exact fun hln_v hsv' => hInBr (hl, hln_v, rei, hv_h, vsv) mv hsv'
                          · intro hln_v re_e hf_h vsf_v mf_v hhln_v hfu_fl hsf_v
                            have hfu_le' : hf_h.fuel.toNat + 1 ≤ hi.fuel.toNat := by
                              change hv_h.fuel.toNat ≤ (hi.fuel - 1#64).toNat at hfu_v
                              rw [hfu_fl]; omega
                            exact hJin (hln_v, re_e, hf_h, vsf_v) mf_v
                              (elimVars_lex_dec hfu_le' hhln_v) ⟨hhln_v, hsf_v⟩
                          · change (hli - 1#64).toNat ≤ _; omega
                   · ftactic => exact hInBr (hl, hli, rei, hi, vsi) mi hsi
                   · ftactic => exact hInBr (hl, hli, rei, hi, vsi) mi hsi
                   · ftactic => exact hInBr (hl, hli, rei, hi, vsi) mi hsi
                   · ftactic => exact hInBr (hl, hli, rei, hi, vsi) mi hsi
       · ftactic =>
           exact elimVars_finish hQ hs2 20#64 (Or.inr rfl) (fun _ => huns1 (by assumption))
   · ftactic => exact hOutBr (fc, hl, hln, rd, hr, vsr) mr hsr
   · ftactic => exact hOutBr (fc, hl, hln, rd, hr, vsr) mr hsr
   · ftactic => exact hOutBr (fc, hl, hln, rd, hr, vsr) mr hsr
   · ftactic => exact hOutBr (fc, hl, hln, rd, hr, vsr) mr hsr
   · ftactic => exact hOutBr (fc, hl, hln, rd, hr, vsr) mr hsr

/-- Framed FrameCalc WP soundness proof for `kissat_eliminate_variables`. -/
private theorem kissat_eliminate_variables_wp_framed (Γ : Env) (F : ElimExtraFrame)
    (hF : ElimFrameOk F)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith F))
    (hFl : Γ.Has "kissat_bve_flush_units_while_connected"
      (bveFlushUnitsWhileConnectedSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hPop : Γ.Has "kissat_elim_heap_pop" elimHeapPopSpec)
    (hVar : Γ.Has "kissat_eliminate_variable" (eliminateVariableSpecWith F))
    (hFlL : Γ.Has "kissat_flush_large_connected" (flushLargeConnectedSpecWith F))
    (hCol : Γ.Has "kissat_dense_collect" (denseCollectSpecWith F)) :
    ∀ a m Q X, eliminateVariablesSpecWith F a m Q X →
      Func.wp Γ kissat_eliminate_variables_body a m Q X := by
  rintro ⟨hp, res_lim, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hl0, hw0, hlm0, htmk0, hnd0, hll0, hfrok0, hcl0, hdm0, hm0,
      hQ⟩
  have hs0 : ElimVarsInv F F0 F_cur hp h0 vs0 R h0 vs0 m :=
    ⟨ElimVarsFrame.refl hcap0.elim.extend_len_le hcap0.elim.tmp_len_le hcl0,
     hb0, hcap0, hl0, hw0, hlm0, htmk0, hnd0, hll0, hfrok0, hdm0, rfl, hm0⟩
  have hm0_hdr : (Eq (h0.At hp) ⋆ (ArrSet h0 elimVarsArrs vs0 ⋆ F hp h0 ⋆ R)) m := by
    simpa only [sep_assoc] using hm0
  unfold Func.wp
  fsplit_wp (elimVars_hdr_loads_wp hm0_hdr)
  clear hm0_hdr
  refine elimVars_mclr_init_wp Γ F F0 F_cur hp h0 vs0 R m Q X _ hs0 ?_
  intro vs1 m1 hs1
  have hm1_init := hs1.mem
  sym =>
   fsteps_nogrp
   ftactic =>
      rename_i m1a hm1a
      let h1 := (h0.set_res_sz 0#64).set_ant_sz 0#64
      have hs1a := elimVars_set_scalar (h' := h1) hF hs1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl hm1a
      clear hm1_init hm1a
      refine wp_join_state (ts := [.bool, .bool, i64, i64])
        (α := Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals)
        (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
        (ElimVarsOutBrInv F F0 F_cur hp h0 vs0 R) ?_ ?_
      · rintro _ ⟨fc, hl, hln, rd, hb, vsb⟩ mb hsb
        exact elimVars_post_loop_wp Γ F hF F0 F_cur hp res_lim h0 hb vs0 vsb R
          fc hl hln rd mb Q X hQ hsb
      intro JoutBr hOutBr
      refine wp_while_state (ts := [.bool, .bool, i64, i64])
        (α := Bool × Bool × BitVec 64 × BitVec 64 × FullHdr × ArrVals)
        (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
        (fun s => 2 - s.2.2.2.1.toNat)
        (ElimVarsOutLoopInv F F0 F_cur hp h0 vs0 R) ?_ ?_
      · intro _ hJout
        exact hJout (decide (h0.ant_sz ≠ 0#64), false, 0#64, 0#64, h1, vs1) m1a ⟨by decide, hs1a⟩
      rintro Jout ⟨fc, hl, hln, rd, hr, vsr⟩ mr ⟨_hrd_le, hsr⟩ hJout
      rw [Blocks.get_here]
      exact elimVars_outer_iter_wp hF hFwd hFl hPush hPop hVar hFlL hCol hsr hOutBr hJout hQ

/-- Canonical FrameCalc WP soundness proof for `kissat_eliminate_variables`. -/
public theorem kissat_eliminate_variables_wp (Γ : Env)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination" forwardSubsumeDuringEliminationSpec)
    (hFl : Γ.Has "kissat_bve_flush_units_while_connected" bveFlushUnitsWhileConnectedSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hPop : Γ.Has "kissat_elim_heap_pop" elimHeapPopSpec)
    (hVar : Γ.Has "kissat_eliminate_variable" eliminateVariableSpec)
    (hFlL : Γ.Has "kissat_flush_large_connected" flushLargeConnectedSpec)
    (hCol : Γ.Has "kissat_dense_collect" denseCollectSpec) :
    ∀ a m Q X, eliminateVariablesSpec a m Q X →
      Func.wp Γ kissat_eliminate_variables_body a m Q X := by
  rintro ⟨hp, res_lim, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, htmk, hnd, hll, hfrok, hcl, hdm, hm, hQ⟩
  exact kissat_eliminate_variables_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (forwardSubsumeDuringEliminationSpecWith_emp_of_spec hFwd)
    (bveFlushUnitsWhileConnectedSpecWith_emp_of_spec hFl) hPush hPop
    (eliminateVariableSpecWith_emp_of_spec hVar)
    (flushLargeConnectedSpecWith_emp_of_spec hFlL)
    (denseCollectSpecWith_emp_of_spec hCol)
    (hp, res_lim, ()) m Q X
    ⟨h, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, htmk, hnd, hll, hfrok, hcl, hdm,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hll' hfrok' hr huns hgu23' hm' =>
        hQ r h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hll' hfrok' hr huns hgu23'
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
