/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReduceLitInv
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# Post-Loop Compaction & Unit-Assignment Proof for `kissat_transitive_reduce_literal`
(`Proofs.Transitive.ReduceLitPost`)

Defines `trLitPostExpr` (watch compaction, sentinel tail fill, `wvec`/`wusable`/`num_binary`
update, and `kissat_assign_unit` tail) and proves `tr_lit_post_wp` via FrameCalc
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` module-wide `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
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
    (Expr.group (fun (Js_2 : Tup L [[i64]]) => Blocks.cons (fun (p_34 : Tup V [i64]) =>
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
    { sig := [i64, i64],
      code := OpCode.sub i64,
      args := (Arg.var p_29.fst, Arg.var p_19.fst, ()) }
    fun (p_42 : Tup V [i64]) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.sub i64,
      args := (Arg.var p_42.fst, Arg.var p_30.snd.fst, ()) }
    fun (p_43 : Tup V [i64]) => Expr.let_
    { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_43.fst, ()) } fun (p_44 : Tup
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

private theorem tr_post_tail_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hAu : Γ.Has "kissat_assign_unit" (assignUnitCtxSpec Ctx))
    {hp : BitVec 64} {src : BitVec 32} {failed : Bool}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_f : FullHdr} {vs0 vs_f : ArrVals}
    {R_ctx R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m_f : Mem 64}
    (hw_f : CoreWitnessInv F0 F_cur h_f vs_f) (hwat_f : DenseWatchLargeOk h_f vs_f)
    (hb_f : DenseHdrBounds h_f)
    (hl_f : ArrLensOk h_f transLitArrs vs_f) (hst_f : TransLitHdrStep h0 h_f)
    (hdm0 : h0.dense_mode = 0#64) (hcl0 : h0.cur_level = 0#64)
    (hcv_f : h_f.cur_vars = h0.cur_vars) (har_f : vs_f.arena = vs0.arena)
    (hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat)
    (hfail : failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hcx_f : Ctx hp h_f vs_f R_ctx) (hm_f : LitMem hp h_f vs_f R_ctx R m_f)
    (hQ : ∀ ok h' vs' R_ctx' m', TransLitFrame h0 h' → vs'.arena = vs0.arena →
      DenseHdrBounds h' → ArrLensOk h' transLitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      (ok = false → F0.Unsat) → Ctx hp h' vs' R_ctx' →
      (Eq (h'.At hp) ⋆ ArrSet h' transLitArrs vs' ⋆ R_ctx' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (Expr.jnz (Arg.imm failed)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.imm hp, Arg.imm 1048, ()) }
        fun p_32 => Expr.load i64 (Arg.var p_32.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ()) }
          fun p_33 => Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.imm hp, Arg.imm 1048, ()) } fun p_34 =>
          Expr.store (Arg.var p_33.fst) (Arg.var p_34.fst)
            (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
              (Arg.imm hp, Arg.imm src, ()) fun p => Expr.ret (Arg.var p.fst, ())))
      (Expr.ret (Arg.imm true, ()))) m_f := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        let h_t := h_f.set_trans_cnt (h_f.trans_cnt + 1#64)
        have hst_t : TransLitHdrStep h0 h_t :=
          transLitHdrStep_trans hst_f (by cases h_f; rfl)
        have hcx_t := hCtx.hdr_step (h' := h_t) (by cases h_f; rfl) hcx_f
        have hfr_t := transLitFrame_of_hdrStep hst_t hdm0 hcl0
        have hw_t : CoreWitnessInv F0 F_cur h_t vs_f :=
          coreWitnessInv_congr_hdr hw_f rfl rfl rfl rfl rfl rfl fun h => h
        have hwat_t : DenseWatchLargeOk h_t vs_f :=
          Proofs.Dense.denseWatchLargeOk_congr hwat_f rfl rfl rfl rfl rfl rfl rfl
        have hb_t : DenseHdrBounds h_t :=
          denseHdrBounds_of_transLitHdrStep (by cases h_f; rfl) hb_f
        have hl_t := arrLensOk_congr_hdr (h' := h_t) (by cases h_f; rfl) hl_f
        have h_ar_eq : (Eq (h_t.At hp) ⋆ ArrSet h_t transLitArrs vs_f ⋆ R_ctx ⋆ R) =
            (Eq (h_t.toBytes.At hp) ⋆ array (t := i8) h_f.values vs_f.values ⋆
              array (t := i32) h_f.flags vs_f.flags ⋆ array (t := i32) h_f.trail vs_f.trail ⋆
              array (t := i32) h_f.watch_vec vs_f.watch_vec ⋆
              array (t := i32) h_f.watch_stk vs_f.watch_stk ⋆
              ArrSet h_f transLitRestArrs vs_f ⋆ R_ctx ⋆ R) := by
          rw [← litMem_eq_arrSet]; unfold LitMem
          have hr : ArrSet h_t transLitRestArrs vs_f = ArrSet h_f transLitRestArrs vs_f := by
            cases h_f; rfl
          rw [hr]; rfl
        apply wp_call_of_spec
        refine hAu (hp, src, ()) _ _ _
          ⟨h_t, F0, F_cur, vs_f, R_ctx, R,
           hb_t, hl_t, hw_t, hwat_t, (by rw [hfr_t.dense_mode]),
           (fun _ => hfail (by assumption)), hcx_t, (by rw [h_ar_eq]; framecalc), ?_⟩
        intro ok h' vs' R_ctx' m' hfr' har' hb' hl' hw' hwat' huns hcx' hm'
        sym =>
          fsteps
          ftactic =>
            exact hQ ok h' vs' R_ctx' m' (hfr_t.trans hfr') (har'.trans har_f) hb' hl' hw' hwat'
              (fun h => huns (hcv_f ▸ hsrc_lt) h) hcx' hm'
    · ftactic =>
        exact hQ true h_f vs_f R_ctx m_f (transLitFrame_of_hdrStep hst_f hdm0 hcl0) har_f
          hb_f hl_f hw_f hwat_f (fun h => by cases h) hcx_f (by rw [← litMem_eq_arrSet]; exact hm_f)

private theorem litMem_set_watch_stk (hp : BitVec 64) (h h_c : FullHdr)
    (heq : h.watch_stk = h_c.watch_stk) (vs : ArrVals) (ws' : List (BitVec 32))
    (R_ctx R : Mem 64 → Prop) :
    (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values (vs.set .watch_stk ws').values ⋆
        array (t := i32) h.flags (vs.set .watch_stk ws').flags ⋆
        array (t := i32) h.trail (vs.set .watch_stk ws').trail ⋆
        array (t := i32) h.watch_vec (vs.set .watch_stk ws').watch_vec ⋆
        array (t := i32) h.watch_stk (vs.set .watch_stk ws').watch_stk ⋆
        ArrSet h transLitRestArrs (vs.set .watch_stk ws') ⋆ R_ctx ⋆ R) =
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.trail vs.trail ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h_c.watch_stk ws' ⋆
        ArrSet h transLitRestArrs vs ⋆ R_ctx ⋆ R) := by
  have h0 : ArrSet h transLitRestArrs (vs.set .watch_stk ws') = ArrSet h transLitRestArrs vs :=
    ArrSet.set_of_not_mem (h := h) (as := transLitRestArrs) (vs := vs) (a := .watch_stk)
      (by decide) ws'
  erw [h0]; rw [heq]; rfl

private theorem litMem_set_wu_nb_wv (hp : BitVec 64) (h h_c : FullHdr) (wu' nb' : BitVec 64)
    (heq : h.watch_vec = h_c.watch_vec) (vs : ArrVals) (wv' : List (BitVec 32))
    (R_ctx R : Mem 64 → Prop) :
    (let h' := (h.set_wusable wu').set_num_binary nb'
     let vs' := vs.set .watch_vec wv'
     Eq (h'.toBytes.At hp) ⋆ array (t := i8) h'.values vs'.values ⋆
       array (t := i32) h'.flags vs'.flags ⋆ array (t := i32) h'.trail vs'.trail ⋆
       array (t := i32) h'.watch_vec vs'.watch_vec ⋆
       array (t := i32) h'.watch_stk vs'.watch_stk ⋆
       ArrSet h' transLitRestArrs vs' ⋆ R_ctx ⋆ R) =
      (Eq (((h.set_wusable wu').set_num_binary nb').toBytes.At hp) ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.trail vs.trail ⋆ array (t := i32) h_c.watch_vec wv' ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        ArrSet h transLitRestArrs vs ⋆ R_ctx ⋆ R) := by
  have h0 : ArrSet ((h.set_wusable wu').set_num_binary nb') transLitRestArrs
      (vs.set .watch_vec wv') = ArrSet h transLitRestArrs vs := by
    erw [ArrSet.set_of_not_mem (h := (h.set_wusable wu').set_num_binary nb')
      (as := transLitRestArrs) (vs := vs) (a := .watch_vec) (by decide) wv']
  have h1 : ((h.set_wusable wu').set_num_binary nb').watch_vec = h_c.watch_vec := by
    rw [← heq]; rfl
  dsimp only
  erw [h0]; rw [h1]; cases h; rfl

/-- FrameCalc WP lemma for `trLitPostExpr` (watch compaction + optional unit assignment). -/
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
  have hb_c := hto_c.base
  have hwvc := hb_c.bounds.wcap_lt
  have hwvl := hb_c.bounds.wlen_le
  have hwend_le := hb_c.end_le_wlen
  have hcv_c := hb_c.cur_vars_eq
  have hmv_c := hb_c.bounds.max_vars_lt
  have hcv_le := hb_c.bounds.cur_vars_le
  unfold dimacsBound at hwvc hmv_c
  have hend_u64 : end_v < 2 ^ 64 := by omega
  have hoff_u64 : off < 2 ^ 64 := by have := hb_c.off_le_end; omega
  refine wp_join_state (α := Val i64 × FullHdr × ArrVals) (fun (qv, _, _) => (qv, ()))
    (fun (qv, h_f, vs_f) m_au => TransLitHdrStep h0 h_f ∧ DenseHdrBounds h_f ∧
      ArrLensOk h_f transLitArrs vs_f ∧ CoreWitnessInv F0 F_cur h_f vs_f ∧
      DenseWatchLargeOk h_f vs_f ∧ vs_f.arena = vs0.arena ∧ Ctx hp h_f vs_f R_ctx ∧
      LitMem hp h_f vs_f R_ctx R m_au)
    (fun _ (qv, h_f, vs_f) m_au ⟨hst_f, hb_f, hl_f, hw_f, hwat_f, har_f, hcx_f, hm_au⟩ => by
      rw [Blocks.get_here]
      exact tr_post_tail_wp hCtx hAu hw_f hwat_f hb_f hl_f hst_f hdm0 hcl0
        (by rw [hst_f]; rfl) har_f hsrc_lt hfail_c hcx_f hm_au hQ)
    (fun Js hJs => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hred_pos : 0 < red := Nat.pos_of_ne_zero fun hr0 => by
              subst hr0
              exact absurd (by assumption : (BitVec.ofNat 64 0) > 0#64) (by decide)
            refine wp_while_state (ts := [i64, i64])
              (α := Nat × Nat × FullHdr × ArrVals)
              (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
              (fun st => end_v - st.1)
              (fun (p_c, q_c, h_ci, vs_ci) mc =>
                TransCompactInv F0 F_cur h0 vs0 src.toNat off q_c p_c end_v red h_ci vs_ci ∧
                Ctx hp h_ci vs_ci R_ctx ∧ LitMem hp h_ci vs_ci R_ctx R mc)
              ?_ ?_
            · intro Jc hJc
              sym =>
                fsteps
                ftactic =>
                  have hpo : w0_64 = BitVec.ofNat 64 off :=
                    BitVec.eq_of_toNat_eq (by rw [hw0_to, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt hoff_u64])
                  exact hpo ▸ hJc (off, off, h_c, vs_c) mb
                    ⟨TransCompactInv.init hto_c, hcx_c, hmb⟩
            · intro Jc ⟨p_c, q_c, h_ci, vs_ci⟩ mc ⟨hci, hcx_ci, hmc⟩ ihc
              rw [Blocks.get_here]
              have hqr := hci.q_range
              have hpc_bv : (BitVec.ofNat 64 p_c).toNat = p_c := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hqc_bv : (BitVec.ofNat 64 q_c).toNat = q_c := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hp_lt : p_c < end_v := by
                      have h1 : (BitVec.ofNat 64 p_c).toNat < wend_64.toNat := by assumption
                      omega
                    have hsrc_ci : src.toNat < 2 * h_ci.cur_vars.toNat := by
                      rw [hci.base.cur_vars_eq]; exact hsrc_lt
                    have hp_wlen : p_c < vs_ci.watch_stk.length := by
                      rw [hci.base.wstk_len]; have := hci.base.end_le_wlen
                      have := hci.base.bounds.wlen_le; omega
                    have hq_wlen : q_c < vs_ci.watch_stk.length := by
                      rw [hci.base.wstk_len]; have := hci.base.end_le_wlen
                      have := hci.base.bounds.wlen_le; omega
                    let w := vs_ci.watch_stk[p_c]'hp_wlen
                    have hw_get : vs_ci.watch_stk[p_c]? = some w := List.getElem?_eq_getElem hp_wlen
                    have h_wstk_eq : h_ci.watch_stk = h_c.watch_stk := by
                      rw [hci.base.hdr_step, hb_c.hdr_step]; rfl
                    have hw_idx : p_c % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = p_c := by omega
                    have hw_is_ld : ∀ (pf),
                        vs_ci.watch_stk[p_c % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'pf = w :=
                      fun pf => Option.some.inj
                        ((List.getElem?_eq_getElem pf).symm.trans (by rw [hw_idx]; exact hw_get))
                    rw [h_wstk_eq] at hmc
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [← h_wstk_eq] at hmc
                        refine wp_join_state (ts := [i64, i64])
                          (α := Nat × Nat × FullHdr × ArrVals)
                          (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
                          (fun (p2, q2, h2, vs2) mn => end_v - p2 < end_v - p_c ∧
                            TransCompactInv F0 F_cur h0 vs0 src.toNat off q2 p2 end_v red h2 vs2 ∧
                            Ctx hp h2 vs2 R_ctx ∧ LitMem hp h2 vs2 R_ctx R mn)
                          (fun _ st mn ⟨hdec, hci2, hcx2, hmn⟩ => by
                            rw [Blocks.get_here]
                            exact ihc st mn hdec ⟨hci2, hcx2, hmn⟩)
                          (fun Jc1 hJc1 => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have htomb : w = 0xFFFFFFFF#32 :=
                                  (hw_is_ld _).symm.trans (by assumption)
                                have hp1 : BitVec.ofNat 64 p_c + (1 : BitVec 64) =
                                    BitVec.ofNat 64 (p_c + 1) := by bv_omega
                                rw [hp1]
                                exact hJc1 (p_c + 1, q_c, h_ci, vs_ci) mc
                                  ⟨by omega, hci.step_tomb hp_lt hw_get htomb, hcx_ci, hmc⟩
                            · ftactic =>
                                have hne_tomb : w ≠ 0xFFFFFFFF#32 := by
                                  intro h
                                  have h1 := (hw_is_ld (by rw [hw_idx]; exact hp_wlen)).trans h
                                  exact absurd h1 (by assumption)
                                refine wp_join_state (ts := [i64, i64])
                                  (α := Nat × Nat × FullHdr × ArrVals)
                                  (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
                                  (fun (p2, q2, h2, vs2) mn => end_v - p2 < end_v - p_c ∧
                                    TransCompactInv F0 F_cur h0 vs0 src.toNat off q2 p2 end_v red
                                      h2 vs2 ∧
                                    Ctx hp h2 vs2 R_ctx ∧ LitMem hp h2 vs2 R_ctx R mn)
                                  (fun _ st mn h => by rw [Blocks.get_here]; exact hJc1 st mn h)
                                  (fun Jc2 hJc2 => by
                                  rw [h_wstk_eq] at hmc
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rename_i pk hpk _ hm_cur
                                        rw [← h_wstk_eq] at hmc
                                        have hfl : (w &&& 0x80000000#32) ≠ 0#32 := by
                                          intro h
                                          have h1 : vs_ci.watch_stk[p_c % 2 ^ 64 * (4 % 2 ^ 64) %
                                              2 ^ 64 / 4]'(by rw [hw_idx]; exact hp_wlen) &&&
                                              0x80000000#32 = 0#32 := by
                                            rw [hw_is_ld _]; exact h
                                          exact absurd h1 (by assumption)
                                        have hci' := hci.step_bin hp_lt hsrc_ci hw_get hne_tomb hfl
                                        have hcx' := hCtx.set_watch_stk
                                          (ws' := vs_ci.watch_stk.set q_c w) List.length_set hcx_ci
                                        have hp1 : BitVec.ofNat 64 p_c + (1 : BitVec 64) =
                                            BitVec.ofNat 64 (p_c + 1) := by bv_omega
                                        have hq1 : BitVec.ofNat 64 q_c + (1 : BitVec 64) =
                                            BitVec.ofNat 64 (q_c + 1) := by bv_omega
                                        have hq_idx :
                                            (BitVec.ofNat 64 q_c * 4#64).toNat / 4 = q_c := by
                                          bv_omega
                                        have hp_idx :
                                            (BitVec.ofNat 64 p_c * 4#64).toNat / 4 = p_c := by
                                          bv_omega
                                        have hpk_fin : pk = vs_ci.watch_stk.set q_c w := by
                                          rw [hpk, hq_idx]; congr 1; dsimp only [w]
                                          exact Option.some.inj
                                            ((List.getElem?_eq_getElem _).symm.trans
                                              (by rw [hp_idx]; exact hw_get))
                                        rw [hpk_fin] at hm_cur
                                        rw [hp1, hq1]
                                        exact hJc2 (p_c + 1, q_c + 1, h_ci,
                                          vs_ci.set .watch_stk (vs_ci.watch_stk.set q_c w)) _
                                          ⟨by omega, hci', hcx', by
                                            rw [litMem_set_watch_stk hp h_ci h_c h_wstk_eq]
                                            framecalc⟩
                                    · ftactic =>
                                        rw [← h_wstk_eq] at hmc
                                        have hfl0 : (w &&& 0x80000000#32) = 0#32 := by
                                          rw [← hw_is_ld _]; assumption
                                        obtain ⟨hp1_lt, w1, hw1_get, hstep_lg⟩ :=
                                          hci.step_large hp_lt hsrc_ci hw_get hfl0
                                        have hp1_wlen : p_c + 1 < vs_ci.watch_stk.length := by
                                          rw [hci.base.wstk_len]; have := hci.base.end_le_wlen
                                          have := hci.base.bounds.wlen_le; omega
                                        have hq1_wlen : q_c + 1 < vs_ci.watch_stk.length := by
                                          rw [hci.base.wstk_len]; have := hci.base.end_le_wlen
                                          have := hci.base.bounds.wlen_le; omega
                                        have hw1_eq : vs_ci.watch_stk[p_c + 1]'hp1_wlen = w1 :=
                                          Option.some.inj
                                            ((List.getElem?_eq_getElem hp1_wlen).symm.trans hw1_get)
                                        refine wp_join_state (ts := [i64, i64])
                                          (α := Nat × Nat × FullHdr × ArrVals)
                                          (fun st => (BitVec.ofNat 64 st.1,
                                            BitVec.ofNat 64 st.2.1, ()))
                                          (fun (p2, q2, h2, vs2) mn => end_v - p2 < end_v - p_c ∧
                                            TransCompactInv F0 F_cur h0 vs0 src.toNat off q2 p2
                                              end_v red h2 vs2 ∧
                                            Ctx hp h2 vs2 R_ctx ∧ LitMem hp h2 vs2 R_ctx R mn)
                                          (fun _ st mn h => by
                                            rw [Blocks.get_here]; exact hJc2 st mn h)
                                          (fun Jc3 hJc3 => by
                                          rw [h_wstk_eq] at hmc
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                rename_i pk1 hpk1 _ _ _ pk2 hpk2 _ hm_cur
                                                rw [← h_wstk_eq] at hmc
                                                have hcx' := hCtx.set_watch_stk
                                                  (ws' := (vs_ci.watch_stk.set q_c w).set
                                                    (q_c + 1) w1)
                                                  (by rw [List.length_set, List.length_set])
                                                  hcx_ci
                                                have hp2 : BitVec.ofNat 64 p_c + (2 : BitVec 64) =
                                                    BitVec.ofNat 64 (p_c + 2) := by bv_omega
                                                have hq2 : BitVec.ofNat 64 q_c + (2 : BitVec 64) =
                                                    BitVec.ofNat 64 (q_c + 2) := by bv_omega
                                                have hq_idx :
                                                    (BitVec.ofNat 64 q_c * 4#64).toNat / 4 =
                                                      q_c := by bv_omega
                                                have hp_idx :
                                                    (BitVec.ofNat 64 p_c * 4#64).toNat / 4 =
                                                      p_c := by bv_omega
                                                have hq1_idx :
                                                    ((BitVec.ofNat 64 q_c + 1#64) * 4#64).toNat /
                                                      4 = q_c + 1 := by bv_omega
                                                have hp1_idx :
                                                    ((BitVec.ofNat 64 p_c + 1#64) * 4#64).toNat /
                                                      4 = p_c + 1 := by bv_omega
                                                have hpk1_eq : pk1 = vs_ci.watch_stk.set q_c w := by
                                                  rw [hpk1, hq_idx]; congr 1; dsimp only [w]
                                                  exact Option.some.inj
                                                    ((List.getElem?_eq_getElem _).symm.trans
                                                      (by rw [hp_idx]; exact hw_get))
                                                have hpk2_eq : pk2 = (vs_ci.watch_stk.set q_c w).set
                                                    (q_c + 1) w1 := by
                                                  rw [hpk2]; subst hpk1_eq; rw [hq1_idx]; congr 1
                                                  exact Option.some.inj
                                                    ((List.getElem?_eq_getElem _).symm.trans
                                                      (by rw [hp1_idx, List.getElem?_set_ne
                                                        (by omega)]; exact hw1_get))
                                                rw [hpk2_eq] at hm_cur
                                                rw [hp2, hq2]
                                                exact hJc3 (p_c + 2, q_c + 2, h_ci,
                                                  vs_ci.set .watch_stk
                                                    ((vs_ci.watch_stk.set q_c w).set (q_c + 1) w1))
                                                  _ ⟨by omega, hstep_lg, hcx', by
                                                    rw [litMem_set_watch_stk hp h_ci h_c h_wstk_eq]
                                                    framecalc⟩)))
                · ftactic =>
                    have hp_eq : p_c = end_v := by
                      have h1 : ¬ (BitVec.ofNat 64 p_c).toNat < wend_64.toNat := by assumption
                      omega
                    subst p_c
                    obtain ⟨hq_eq, hq_ge, hq_le, hsl_c, hpeq_c⟩ := hci.at_end
                    subst hq_eq
                    refine wp_while_state1 (t := i64)
                      (α := Nat × FullHdr × ArrVals)
                      (fun st => BitVec.ofNat 64 st.1)
                      (fun st => end_v - st.1)
                      (fun (q_s, h_s, vs_s) ms => end_v - red ≤ q_s ∧ q_s ≤ end_v ∧
                        TransOuterBase F0 F_cur h0 vs0 src.toNat off end_v h_s vs_s ∧
                        WatchSliceOk F_cur h_s.cur_vars.toNat h_s.arena_len.toNat vs_s.arena
                          vs_s.watch_stk src.toNat off (end_v - off - red) ∧
                        arenaWatchLargePairs vs_s.watch_stk off (end_v - off - red) =
                          arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src.toNat)
                            (watchSize vs0.watch_vec src.toNat) ∧
                        Ctx hp h_s vs_s R_ctx ∧ LitMem hp h_s vs_s R_ctx R ms)
                      ?_ ?_
                    · intro Jq hJq
                      sym =>
                        fsteps
                        ftactic =>
                          exact hJq (end_v - red, h_ci, vs_ci) mc
                            ⟨Nat.le_refl _, hq_le, hci.base, hsl_c, hpeq_c, hcx_ci, hmc⟩
                    · intro Jq ⟨q_s, h_s, vs_s⟩ ms ⟨hq_ge2, hq_le2, hb_s, hsl_s, hpeq_s, hcx_s, hms⟩ ihq
                      rw [Blocks.get_here]
                      have hqs_bv : (BitVec.ofNat 64 q_s).toNat = q_s := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hsrc_s : src.toNat < 2 * h_s.cur_vars.toNat := by
                        rw [hb_s.cur_vars_eq]; exact hsrc_lt
                      have h_s_stk : h_s.watch_stk = h_c.watch_stk := by
                        rw [hb_s.hdr_step, hb_c.hdr_step]; rfl
                      have h_s_wv : h_s.watch_vec = h_c.watch_vec := by
                        rw [hb_s.hdr_step, hb_c.hdr_step]; rfl
                      unfold LitMem at hms
                      rw [h_s_stk] at hms
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rw [← h_s_stk] at hms
                            have hq_lt : q_s < end_v := by
                              have h1 : (BitVec.ofNat 64 q_s).toNat < wend_64.toNat := by assumption
                              omega
                            have hq_wlen : q_s < vs_s.watch_stk.length := by
                              rw [hb_s.wstk_len]; have := hb_s.end_le_wlen
                              have := hb_s.bounds.wlen_le; omega
                            obtain ⟨hb_s', hsl_s', hp_s'⟩ := hb_s.sentinel_fill_step hsrc_s
                              ⟨by have := hb_s.off_le_end; omega, hq_ge2, hq_lt⟩
                              (by rwa [Nat.sub_right_comm] at hsl_s)
                            have hcx_s' := hCtx.set_watch_stk
                              (ws' := vs_s.watch_stk.set q_s 0xFFFFFFFF#32)
                              List.length_set hcx_s
                            have hq1_bv : BitVec.ofNat 64 q_s + (1 : BitVec 64) =
                                BitVec.ofNat 64 (q_s + 1) := by bv_omega
                            have hq_idx :
                                (BitVec.ofNat 64 q_s * 4#64).toNat / 4 = q_s := by bv_omega
                            have hq_idx_lt : (BitVec.ofNat 64 q_s * 4#64).toNat / 4 <
                                vs_s.watch_stk.length := by rw [hq_idx]; exact hq_wlen
                            rw [h_s_stk] at hms
                            dsimp only
                            sym =>
                              fsteps
                              ftactic =>
                                rename_i pk hpk _ hm_cur
                                rw [← h_s_stk] at hms
                                have hpk_fin : pk = vs_s.watch_stk.set q_s 0xFFFFFFFF#32 := by
                                  rw [hpk, hq_idx]
                                rw [hpk_fin] at hm_cur
                                rw [hq1_bv]
                                exact ihq (q_s + 1, h_s, vs_s.set .watch_stk
                                  (vs_s.watch_stk.set q_s 0xFFFFFFFF#32)) _
                                  (by dsimp only; omega)
                                  ⟨by omega, by omega, hb_s', by rwa [Nat.sub_right_comm],
                                    by have hsub_rc : end_v - off - red = end_v - red - off := by omega
                                       have hp_s'' : arenaWatchLargePairs
                                           (vs_s.watch_stk.set q_s 0xFFFFFFFF#32) off
                                           (end_v - red - off) =
                                         arenaWatchLargePairs vs_s.watch_stk off (end_v - red - off) :=
                                         hp_s'
                                       change arenaWatchLargePairs (vs_s.watch_stk.set q_s 0xFFFFFFFF#32)
                                         off (end_v - off - red) = _
                                       rw [hsub_rc, hp_s'', ← hsub_rc]; exact hpeq_s,
                                    hcx_s', by
                                      rw [litMem_set_watch_stk hp h_s h_c h_s_stk]
                                      framecalc⟩
                        · ftactic =>
                            rw [← h_s_stk] at hms
                            have hws1_idx : ((BitVec.setWidth 64 src <<< (1 : Nat) + 1#64).toNat) =
                                2 * src.toNat + 1 := by bv_omega
                            have hwv_len_s : 2 * src.toNat + 1 < vs_s.watch_vec.length := by
                              change 2 * src.toNat + 1 < (vs_s.get .watch_vec).length
                              rw [hb_s.lens .watch_vec (by decide)]; simp only [expectedArrLen]
                              have hcv_le_s := hb_s.bounds.cur_vars_le
                              rw [hb_s.cur_vars_eq] at hcv_le_s; omega
                            have hsz_fin :
                                BitVec.setWidth 32 (wend_64 - w0_64 - BitVec.ofNat 64 red) =
                                  BitVec.ofNat 32 (end_v - off - red) := by
                              apply BitVec.eq_of_toNat_eq
                              have := hb_s.off_le_end
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                                BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_sub,
                                BitVec.toNat_ofNat, hw0_to, hwend_to, Nat.mod_eq_of_lt (by omega),
                                Nat.mod_eq_of_lt (by omega : red < 2 ^ 64)]
                              omega
                            rw [h_s_wv] at hms
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i pk hpk _ _ _ _
                                have hidx4 :
                                    ((BitVec.setWidth 64 src <<< 1 + 1#64) * 4#64).toNat / 4 =
                                      2 * src.toNat + 1 := by bv_omega
                                have hpk_fin : pk = vs_s.watch_vec.set (2 * src.toNat + 1)
                                    (BitVec.ofNat 32 (end_v - off - red)) := by
                                  rw [hpk, hidx4, hsz_fin]
                                subst pk
                                rw [← h_s_wv] at hms
                                refine wp_join0 (fun mn => ∃ nb' : BitVec 64,
                                  let h_fin := (h_s.set_wusable
                                    (h_s.wusable + BitVec.ofNat 64 red)).set_num_binary nb'
                                  let vs_fin := vs_s.set .watch_vec (vs_s.watch_vec.set
                                    (2 * src.toNat + 1) (BitVec.ofNat 32 (end_v - off - red)))
                                  Ctx hp h_fin vs_fin R_ctx ∧
                                  LitMem hp h_fin vs_fin R_ctx R mn) ?_ ?_
                                · intro Jnb mn ⟨nb', hcx_fin, hmn⟩
                                  rw [Blocks.get_here]
                                  obtain ⟨hst_fin, hb_fin, hl_fin, hw_fin, hwat_fin⟩ :=
                                    hb_s.of_compact_done hw0 hwat0 hdm0 hcl0 hsrc_s hred_le hsl_s
                                      hpeq_s (wu' := h_s.wusable + BitVec.ofNat 64 red) (nb' := nb')
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      exact hJs (BitVec.ofNat 64 end_v,
                                        h_s.set_wusable _ |>.set_num_binary nb',
                                        vs_s.set .watch_vec _) mn
                                        ⟨hst_fin, hb_fin, hl_fin, hw_fin, hwat_fin, hb_s.arena_eq,
                                         hcx_fin, hmn⟩
                                · intro Jnb hJnb
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rename_i pk_nb hpk_nb _ hm_cur
                                        rw [hpk_nb, hpk_fin] at hm_cur
                                        have hcx_wv := hCtx.set_watch_vec
                                          (wv' := vs_s.watch_vec.set (2 * src.toNat + 1)
                                            (BitVec.ofNat 32 (end_v - off - red)))
                                          List.length_set hcx_s
                                        have hcx_fin := hCtx.hdr_step (h' := (h_s.set_wusable
                                          (h_s.wusable + BitVec.ofNat 64 red)).set_num_binary
                                          (h_s.num_binary - BitVec.ofNat 64 red))
                                          (by cases h_s; rfl) hcx_wv
                                        exact ⟨h_s.num_binary - BitVec.ofNat 64 red, hcx_fin, by
                                          rw [litMem_set_wu_nb_wv hp h_s h_c _ _ h_s_wv]
                                          framecalc⟩
                                    · ftactic =>
                                        rename_i hc_nb hm_cur
                                        rw [hpk_fin] at hm_cur
                                        have hcx_wv := hCtx.set_watch_vec
                                          (wv' := vs_s.watch_vec.set (2 * src.toNat + 1)
                                            (BitVec.ofNat 32 (end_v - off - red)))
                                          List.length_set hcx_s
                                        have hcx_fin := hCtx.hdr_step (h' := (h_s.set_wusable
                                          (h_s.wusable + BitVec.ofNat 64 red)).set_num_binary
                                          h_s.num_binary)
                                          (by cases h_s; rfl) hcx_wv
                                        exact ⟨h_s.num_binary, hcx_fin, by
                                          rw [litMem_set_wu_nb_wv hp h_s h_c _ _ h_s_wv]
                                          framecalc⟩
        · ftactic =>
            have hr0 : red = 0 := Classical.byContradiction fun hne => by
              have hpos : 0 < (BitVec.ofNat 64 red).toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              exact absurd hpos (by assumption)
            subst hr0
            obtain ⟨hw_c, hwat_c⟩ := hto_c.of_reduced0 hw0 hwat0 hdm0 hcl0 hsrc_lt
            exact hJs (p_fin, h_c, vs_c) mb
              ⟨hb_c.hdr_step, hb_c.bounds, hb_c.lens, hw_c, hwat_c, hb_c.arena_eq, hcx_c, hmb⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
