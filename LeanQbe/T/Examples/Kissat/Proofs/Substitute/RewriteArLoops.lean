/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteArHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# Factored Inner-Loop WP Proofs for `kissat_substitute_clauses`
(`Proofs.Substitute.RewriteArLoops`)

Factors the `chg = true` clause-rewrite body of `kissat_substitute_clauses` into three standalone
theorems (`ra_garb_body`, `ra_post_clear`, `ra_rewrite_clause`) so each proof stays concise and
well within default heartbeats (`set_option framecalc.check true`, zero `Proof.*` imports,
zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Compact AST Abbreviations & Call Helper -/

public abbrev raOp1 {t u : Ty} (c : OpCode [t] [u]) (a : Arg Val t) : Op Val [u] :=
  { sig := [t], code := c, args := (a, ()) }

public abbrev raOp2 {t u : Ty} (c : OpCode [t, t] [u]) (a b : Arg Val t) : Op Val [u] :=
  { sig := [t, t], code := c, args := (a, b, ()) }

private theorem ra_wp_call' {Γ : Env} {rs ps rets : List Ty} {Q : Post rs} {X : XPost}
    {f : String} {args : Tup (Arg Val) ps} {k : Tup Val rets → Expr Val Cont rs}
    {m : Mem 64} {S : Spec ps rets}
    (hf : Γ.Has f S) (hcall : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hf (vals args) m _ X hcall,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem ra_close_mem_inc {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h0 h_out h4 : FullHdr} (hfr0 : DenseHdrFrame h0 h_out)
    (heq4 : RaHdrEq h_out h4) {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RaScanMem0 F hp h0 h_out (h4.set_inconsistent 1#64) vs R m) :
    (SubstMem hp (h4.set_inconsistent 1#64) substClausesArrs vs ⋆
      F hp (h4.set_inconsistent 1#64) ⋆ R) m := by
  let h1 := h4.set_inconsistent 1#64
  have hfr4 : DenseHdrFrame h_out h4 := raHdrEq_denseFrame heq4
  have hfr : DenseHdrFrame h_out h1 :=
    DenseHdrFrame.trans hfr4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hF hp h_out h1 hfr]
  have h1a : h1.arena = h0.arena :=
    (congrArg FullHdrCfg.arena hfr.cfg).trans (congrArg FullHdrCfg.arena hfr0.cfg)
  have h1r : h1.repr = h0.repr :=
    (congrArg FullHdrCfg.repr hfr.cfg).trans (congrArg FullHdrCfg.repr hfr0.cfg)
  have h1l : h1.lit_mark = h0.lit_mark :=
    (congrArg FullHdrCfg.lit_mark hfr.cfg).trans (congrArg FullHdrCfg.lit_mark hfr0.cfg)
  have h1v : h1.values = h0.values :=
    (congrArg FullHdrCfg.values hfr.cfg).trans (congrArg FullHdrCfg.values hfr0.cfg)
  have h1w : h1.work_stk1 = h0.work_stk1 :=
    (congrArg FullHdrCfg.work_stk1 hfr.cfg).trans (congrArg FullHdrCfg.work_stk1 hfr0.cfg)
  have h1t : h1.tarjan_mark = h0.tarjan_mark :=
    (congrArg FullHdrCfg.tarjan_mark hfr.cfg).trans (congrArg FullHdrCfg.tarjan_mark hfr0.cfg)
  have h1f : h1.flags = h0.flags :=
    (congrArg FullHdrCfg.flags hfr.cfg).trans (congrArg FullHdrCfg.flags hfr0.cfg)
  have h1s : h1.scratch_buf = h0.scratch_buf :=
    (congrArg FullHdrCfg.scratch_buf hfr.cfg).trans (congrArg FullHdrCfg.scratch_buf hfr0.cfg)
  have hr : ArrSet h_out raScanRest vs = ArrSet h1 (substClausesArrs.filter (· ∉ raScanArrs)) vs :=
    ArrSet.congr_hdr hfr.cfg
  have hm1 : (SubstMem hp h1 raScanArrs vs ⋆ ArrSet h_out raScanRest vs ⋆ (F hp h_out ⋆ R)) m := by
    simp only [SubstMem, raScanArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
      h1a, h1r, h1l, h1v, h1w, h1t, h1f, h1s]
    unfold RaScanMem0 at hm; framecalc using hm
  rw [hr] at hm1
  have hm2 := substMem_merge_sub substClausesArrs_nodup (sub := raScanArrs) (by decide) (by decide)
    hp rfl (vs := vs) (vs' := vs) hm1
  have hvs : mergeArrVals raScanArrs vs vs = vs := by cases vs; rfl
  rw [hvs] at hm2; framecalc using hm2

/-! ## 2. Garbage / Unit / Binary Post-Clear Branch (`raGarbBodyAst` & `ra_garb_body`) -/

/-- Counter decrement tail of `raGarbBodyAst` (`PH_RED != 0 ? num_redundant-- : num_irred--`). -/
public abbrev raGarbCntAst (Js_cnt : Cont []) (hp : BitVec 64) (hdr : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.let_ (raOp2 (.and i32) (.var hdr) (.imm 4194304)) fun p_42 =>
  Expr.let_ (raOp2 (.cmp .ne i32 .bool (by decide)) (.var p_42.fst) (.imm 0)) fun p_43 =>
  Expr.jnz (.var p_43.fst) (
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.jump Js_cnt ()) Blocks.nil)
    (fun Js_r =>
      Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 496)) fun p_44 =>
      Expr.load i64 (.var p_44.fst) fun ld_r =>
      Expr.let_ (raOp2 (.cmp .ugt i64 .bool (by decide)) (.var ld_r) (.imm 0)) fun p_45 =>
      Expr.jnz (.var p_45.fst) (
        Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 496)) fun p_46 =>
        Expr.load i64 (.var p_46.fst) fun ld_r1 =>
        Expr.let_ (raOp2 (.sub i64) (.var ld_r1) (.imm 1)) fun p_47 =>
        Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 496)) fun p_r2 =>
        Expr.store (t := i64) (.var p_47.fst) (.var p_r2.fst) (Expr.jump Js_r.fst ()))
      (Expr.jump Js_r.fst ())))
    (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.jump Js_cnt ()) Blocks.nil)
    (fun Js_i =>
      Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 488)) fun p_44 =>
      Expr.load i64 (.var p_44.fst) fun ld_i =>
      Expr.let_ (raOp2 (.cmp .ugt i64 .bool (by decide)) (.var ld_i) (.imm 0)) fun p_45 =>
      Expr.jnz (.var p_45.fst) (
        Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 488)) fun p_46 =>
        Expr.load i64 (.var p_46.fst) fun ld_i1 =>
        Expr.let_ (raOp2 (.sub i64) (.var ld_i1) (.imm 1)) fun p_47 =>
        Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 488)) fun p_i2 =>
        Expr.store (t := i64) (.var p_47.fst) (.var p_i2.fst) (Expr.jump Js_i.fst ()))
      (Expr.jump Js_i.fst ())))

/-- AST for the `if ((hdr & PH_RED) == 0u) { ... }` FL_ELIM_C marking loop in `raGarbBodyAst`. -/
public abbrev raMarkOrigAst (ar_ptr vals_ptr fl_ptr lvl_ptr orig_ptr cv p : BitVec 64)
    (hdr sz : BitVec 32) (saved : Bool) (k : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => k) Blocks.nil)
    (fun Jm =>
      Expr.let_ (raOp2 (.and i32) (.var hdr) (.imm 4194304)) fun p_r =>
      Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var p_r.fst) (.imm 0)) fun p_eq =>
      Expr.jnz (.var p_eq.fst)
        (Expr.group (sig := [[i32]])
          (fun Jlp => Blocks.cons (fun p_oi =>
            Expr.let_ (raOp2 (.cmp .ult i32 .bool (by decide)) (.var p_oi.fst) (.var sz))
              fun p_lt =>
            Expr.jnz (.var p_lt.fst)
              (Expr.group (sig := [[i32]])
                (fun _ => Blocks.cons (fun p_ol =>
                  Expr.let_ (raOp2 (.lshr i32) (.var p_ol.fst) (.imm 1)) fun p_ov =>
                  Expr.group (sig := [[]])
                    (fun _ => Blocks.cons (fun _ =>
                      Expr.let_ (raOp2 (.add i32) (.var p_oi.fst) (.imm 1)) fun p_n =>
                      Expr.jump Jlp.fst (.var p_n.fst, ())) Blocks.nil)
                    (fun Jn =>
                      Expr.let_ (raOp1 (.zext 32 64) (.var p_ov.fst)) fun p_ov64 =>
                      Expr.let_ (raOp2 (.cmp .ult i64 .bool (by decide))
                          (.var p_ov64.fst) (.var cv))
                        fun p_cv =>
                      Expr.jnz (.var p_cv.fst)
                        (Expr.group (sig := [[]])
                          (fun _ => Blocks.cons (fun _ =>
                            Expr.let_ (raOp1 (.zext 32 64) (.var p_ov.fst)) fun p_f1 =>
                            Expr.let_ (raOp2 (.mul i64) (.var p_f1.fst) (.imm 4)) fun p_fo1 =>
                            Expr.let_ (raOp2 (.add i64) (.var fl_ptr) (.var p_fo1.fst)) fun p_fp1 =>
                            Expr.let_ (raOp1 (.zext 32 64) (.var p_ov.fst)) fun p_f2 =>
                            Expr.let_ (raOp2 (.mul i64) (.var p_f2.fst) (.imm 4)) fun p_fo2 =>
                            Expr.let_ (raOp2 (.add i64) (.var fl_ptr) (.var p_fo2.fst)) fun p_fp2 =>
                            Expr.load i32 (.var p_fp2.fst) fun ld_f =>
                            Expr.let_ (raOp2 (.or i32) (.var ld_f) (.imm 16)) fun p_fn =>
                            Expr.store (t := i32) (.var p_fn.fst) (.var p_fp1.fst)
                              (Expr.jump Jn.fst ())) Blocks.nil)
                          (fun Jb =>
                            Expr.let_ (raOp1 (.zext 32 64) (.var p_ol.fst)) fun p_ol64 =>
                            Expr.let_ (raOp2 (.add i64) (.var vals_ptr) (.var p_ol64.fst))
                              fun p_vp =>
                            Expr.load i8 (.var p_vp.fst) fun ld_v =>
                            Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_z8 =>
                            Expr.let_ (raOp1 (.sext 8 32) (.var ld_v)) fun p_v32 =>
                            Expr.let_ (raOp1 (.sext 8 32) (.var p_z8.fst)) fun p_z32 =>
                            Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var p_v32.fst)
                              (.var p_z32.fst)) fun p_veq =>
                            Expr.jnz (.var p_veq.fst) (Expr.jump Jb.fst ())
                              (Expr.let_ (raOp1 (.zext 32 64) (.var p_ov.fst)) fun p_l1 =>
                              Expr.let_ (raOp2 (.mul i64) (.var p_l1.fst) (.imm 4)) fun p_lo =>
                              Expr.let_ (raOp2 (.add i64) (.var lvl_ptr) (.var p_lo.fst))
                                fun p_lp =>
                              Expr.load i32 (.var p_lp.fst) fun ld_lv =>
                              Expr.let_ (raOp2 (.cmp .ne i32 .bool (by decide)) (.var ld_lv)
                                (.imm 0)) fun p_lne =>
                              Expr.jnz (.var p_lne.fst) (Expr.jump Jb.fst ())
                                (Expr.jump Jn.fst ()))))
                        (Expr.jump Jn.fst ()))) Blocks.nil)
                (fun Jol =>
                  Expr.jnz (.var saved)
                    (Expr.let_ (raOp1 (.zext 32 64) (.var p_oi.fst)) fun p_s1 =>
                    Expr.let_ (raOp2 (.mul i64) (.var p_s1.fst) (.imm 4)) fun p_so =>
                    Expr.let_ (raOp2 (.add i64) (.var orig_ptr) (.var p_so.fst)) fun p_sp =>
                    Expr.load i32 (.var p_sp.fst) fun ld_o =>
                    Expr.jump Jol.fst (.var ld_o, ()))
                    (Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_a1 =>
                    Expr.let_ (raOp1 (.zext 32 64) (.var p_oi.fst)) fun p_a2 =>
                    Expr.let_ (raOp2 (.add i64) (.var p_a1.fst) (.var p_a2.fst)) fun p_a3 =>
                    Expr.let_ (raOp2 (.mul i64) (.var p_a3.fst) (.imm 4)) fun p_ao =>
                    Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_ao.fst)) fun p_ap =>
                    Expr.load i32 (.var p_ap.fst) fun ld_a =>
                    Expr.jump Jol.fst (.var ld_a, ()))))
              (Expr.jump Jm.fst ())) Blocks.nil)
          (fun Jlp => Expr.jump Jlp.fst (.imm 0, ())))
        (Expr.jump Jm.fst ()))

/-- AST for the `!taut && nsz == 0` early-UNSAT block inside `raGarbBodyAst`. -/
public abbrev raGarbNsz0Ast (Js_zero : Cont [])
    (hp ustk_ptr tmk_ptr un : BitVec 64) (taut : Bool) (nsz : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.jnz (.var taut) (Expr.jump Js_zero ()) (
  Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var nsz) (.imm 0)) fun p_43 =>
  Expr.jnz (.var p_43.fst) (
    Expr.group (sig := [[i64]]) (fun Js_zk => Blocks.cons (fun p_44 =>
      Expr.let_ (raOp2 (.cmp .ult i64 .bool (by decide)) (.var p_44.fst) (.var un)) fun p_45 =>
      Expr.jnz (.var p_45.fst) (
        Expr.let_ (raOp2 (.mul i64) (.var p_44.fst) (.imm 4)) fun p_z1 =>
        Expr.let_ (raOp2 (.add i64) (.var ustk_ptr) (.var p_z1.fst)) fun p_z2 =>
        Expr.load i32 (.var p_z2.fst) fun ld_z =>
        Expr.let_ (raOp2 (.lshr i32) (.var ld_z) (.imm 1)) fun p_z3 =>
        Expr.let_ (raOp1 (.zext 32 64) (.var p_z3.fst)) fun p_z4 =>
        Expr.let_ (raOp2 (.mul i64) (.var p_z4.fst) (.imm 4)) fun p_z5 =>
        Expr.let_ (raOp2 (.add i64) (.var tmk_ptr) (.var p_z5.fst)) fun p_z6 =>
        Expr.store (t := i32) (.imm 0) (.var p_z6.fst) (
        Expr.let_ (raOp2 (.add i64) (.var p_44.fst) (.imm 1)) fun p_z7 =>
        Expr.jump Js_zk.fst (.var p_z7.fst, ()))) (
      Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 1024)) fun p_inc =>
      Expr.store (t := i64) (.imm 1) (.var p_inc.fst) (
      Expr.ret (.imm false, ())))) Blocks.nil)
    (fun Js_zk => Expr.jump Js_zk.fst (.imm 0, ())))
  (Expr.jump Js_zero ()))

/-- AST for the `if (taut || nsz <= 2)` block of `kissat_substitute_clauses`. -/
public abbrev raGarbBodyAst (Js_done : Cont [i64])
    (hp ar_ptr vals_ptr fl_ptr lvl_ptr orig_ptr cv ustk_ptr tmk_ptr p un ucap : BitVec 64)
    (hdr sz : BitVec 32) (saved taut : Bool) (nsz : BitVec 32) : Expr Val Cont [.bool] :=
  raMarkOrigAst ar_ptr vals_ptr fl_ptr lvl_ptr orig_ptr cv p hdr sz saved (
  Expr.let_ (raOp2 (.mul i64) (.var p) (.imm 4)) fun p_34 =>
  Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_34.fst)) fun p_35 =>
  Expr.let_ (raOp2 (.or i32) (.var hdr) (.imm 524288)) fun p_36 =>
  Expr.store (t := i32) (.var p_36.fst) (.var p_35.fst) (
  Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 472)) fun p_37 =>
  Expr.load i64 (.var p_37.fst) fun ld_11 =>
  Expr.let_ (raOp2 (.add i64) (.var ld_11) (.imm 3)) fun p_38 =>
  Expr.let_ (raOp1 (.zext 32 64) (.var sz)) fun p_39 =>
  Expr.let_ (raOp2 (.add i64) (.var p_38.fst) (.var p_39.fst)) fun p_40 =>
  Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 472)) fun p_41 =>
  Expr.store (t := i64) (.var p_40.fst) (.var p_41.fst) (
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_44 =>
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          Expr.jump Js_done (.var p_44.fst, ())) Blocks.nil)
        (fun Js_bin =>
          Expr.jnz (.var taut) (Expr.jump Js_bin.fst ()) (
          Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var nsz) (.imm 2)) fun p_45 =>
          Expr.jnz (.var p_45.fst) (
            Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_46 =>
            Expr.let_ (raOp2 (.mul i64) (.var p_46.fst) (.imm 4)) fun p_47 =>
            Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_47.fst)) fun p_48 =>
            Expr.load i32 (.var p_48.fst) fun ld_12 =>
            Expr.let_ (raOp2 (.add i64) (.var p) (.imm 4)) fun p_49 =>
            Expr.let_ (raOp2 (.mul i64) (.var p_49.fst) (.imm 4)) fun p_50 =>
            Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_50.fst)) fun p_51 =>
            Expr.load i32 (.var p_51.fst) fun ld_b =>
            Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause_raw"
              (.var hp, .var ld_12, .var ld_b, ()) fun p_52 =>
            Expr.let_ (raOp2 (.cmp .eq i64 .bool (by decide)) (.var p_52.fst) (.imm 20))
              fun p_53 =>
            Expr.jnz (.var p_53.fst) (Expr.ret (.imm false, ())) (
            Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 760)) fun p_o =>
              Expr.store (t := i64) (.imm 1) (.var p_o.fst) (
              Expr.ret (.imm true, ()))) Blocks.nil)
            (fun Js_oom =>
              Expr.let_ (raOp2 (.cmp .eq i64 .bool (by decide)) (.var p_52.fst) (.imm 2))
                fun p_54 =>
              Expr.jnz (.var p_54.fst) (Expr.jump Js_oom.fst ()) (
              Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 760)) fun p_o1 =>
              Expr.load i64 (.var p_o1.fst) fun ld_o =>
              Expr.let_ (raOp2 (.cmp .ne i64 .bool (by decide)) (.var ld_o) (.imm 0)) fun p_nz =>
              Expr.jnz (.var p_nz.fst) (Expr.jump Js_oom.fst ())
                (Expr.jump Js_bin.fst ())))))
          (Expr.jump Js_bin.fst ())))) Blocks.nil)
      (fun Js_unit =>
        Expr.jnz (.var taut) (Expr.jump Js_unit.fst (.var un, ())) (
        Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var nsz) (.imm 1)) fun p_44 =>
        Expr.jnz (.var p_44.fst) (
          Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_45 =>
          Expr.let_ (raOp2 (.mul i64) (.var p_45.fst) (.imm 4)) fun p_46 =>
          Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_46.fst)) fun p_47 =>
          Expr.load i32 (.var p_47.fst) fun ld_u =>
          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_48 =>
            Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_ret =>
              Expr.jump Js_unit.fst (.var p_ret.fst, ())) Blocks.nil)
            (fun Js_u =>
              Expr.let_ (raOp2 (.lshr i32) (.var ld_u) (.imm 1)) fun p_49 =>
              Expr.let_ (raOp1 (.zext 32 64) (.var p_49.fst)) fun p_50 =>
              Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 768)) fun p_mv =>
              Expr.load i64 (.var p_mv.fst) fun ld_12 =>
              Expr.let_ (raOp2 (.cmp .ult i64 .bool (by decide)) (.var p_50.fst) (.var ld_12))
                fun p_cv =>
              Expr.jnz (.var p_cv.fst) (
                Expr.let_ (raOp2 (.lshr i32) (.var ld_u) (.imm 1)) fun p_v1 =>
                Expr.let_ (raOp1 (.zext 32 64) (.var p_v1.fst)) fun p_v2 =>
                Expr.let_ (raOp2 (.mul i64) (.var p_v2.fst) (.imm 4)) fun p_v3 =>
                Expr.let_ (raOp2 (.add i64) (.var tmk_ptr) (.var p_v3.fst)) fun p_v4 =>
                Expr.load i32 (.var p_v4.fst) fun ld_13 =>
                Expr.let_ (raOp2 (.and i32) (.var ld_13) (.var p_48.fst)) fun p_ab =>
                Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var p_ab.fst) (.imm 0))
                  fun p_z =>
                Expr.jnz (.var p_z.fst) (
                  Expr.let_ (raOp2 (.cmp .ult i64 .bool (by decide)) (.var un) (.var ucap))
                    fun p_uc =>
                  Expr.jnz (.var p_uc.fst) (
                    Expr.let_ (raOp2 (.lshr i32) (.var ld_u) (.imm 1)) fun p_t1 =>
                    Expr.let_ (raOp1 (.zext 32 64) (.var p_t1.fst)) fun p_t2 =>
                    Expr.let_ (raOp2 (.mul i64) (.var p_t2.fst) (.imm 4)) fun p_t3 =>
                    Expr.let_ (raOp2 (.add i64) (.var tmk_ptr) (.var p_t3.fst)) fun p_t4 =>
                    Expr.let_ (raOp2 (.lshr i32) (.var ld_u) (.imm 1)) fun p_51 =>
                    Expr.let_ (raOp1 (.zext 32 64) (.var p_51.fst)) fun p_52 =>
                    Expr.let_ (raOp2 (.mul i64) (.var p_52.fst) (.imm 4)) fun p_53 =>
                    Expr.let_ (raOp2 (.add i64) (.var tmk_ptr) (.var p_53.fst)) fun p_54 =>
                    Expr.load i32 (.var p_54.fst) fun ld_14 =>
                    Expr.let_ (raOp2 (.or i32) (.var ld_14) (.var p_48.fst)) fun p_55 =>
                    Expr.store (t := i32) (.var p_55.fst) (.var p_t4.fst) (
                    Expr.let_ (raOp2 (.mul i64) (.var un) (.imm 4)) fun p_s1 =>
                    Expr.let_ (raOp2 (.add i64) (.var ustk_ptr) (.var p_s1.fst)) fun p_s2 =>
                    Expr.store (t := i32) (.var ld_u) (.var p_s2.fst) (
                    Expr.let_ (raOp2 (.add i64) (.var un) (.imm 1)) fun p_u1 =>
                    Expr.jump Js_u.fst (.var p_u1.fst, ()))))
                  (Expr.jump Js_u.fst (.var un, ())))
                (Expr.jump Js_u.fst (.var un, ())))
              (Expr.jump Js_u.fst (.var un, ())))) Blocks.nil)
          (fun Js_bit =>
            Expr.let_ (raOp2 (.and i32) (.var ld_u) (.imm 1)) fun p_b1 =>
            Expr.let_ (raOp2 (.cmp .ne i32 .bool (by decide)) (.var p_b1.fst) (.imm 0)) fun p_b2 =>
            Expr.jnz (.var p_b2.fst) (Expr.jump Js_bit.fst (.imm 2, ()))
              (Expr.jump Js_bit.fst (.imm 1, ()))))
        (Expr.jump Js_unit.fst (.var un, ()))))) Blocks.nil)
    (fun Js_zero =>
      raGarbNsz0Ast Js_zero.fst hp ustk_ptr tmk_ptr un taut nsz)) Blocks.nil)
  (fun Js_cnt => raGarbCntAst Js_cnt.fst hp hdr))))

private theorem ra_set_num_irred_self (h : FullHdr) : h.set_num_irred h.num_irred = h := by
  cases h; rfl

private theorem ra_set_num_redundant_self (h : FullHdr) :
    h.set_num_redundant h.num_redundant = h := by
  cases h; rfl

private theorem ra_garb_cnt {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp p un : BitVec 64} {hdr sz : BitVec 32}
    {nsz : Nat} {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals}
    {R : Mem 64 → Prop} {m_ag : Mem 64} {Js_cnt : Cont []}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hclr : RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz nsz)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (har3_out : ∀ i, i < p.toNat + 3 ∨ p.toNat + 3 + sz.toNat ≤ i →
      vs3.arena[i]? = vs_out.arena[i]?)
    (hm_ag : RaScanMem0 F hp h0 h_out
      (h_out.set_arena_garbage (h_out.arena_garbage + 3#64 + BitVec.setWidth 64 sz))
      { vs3 with arena := vs3.arena.set p.toNat (hdr ||| 524288#32) } R m_ag)
    (hJcnt : ∀ m' : Mem 64,
      (∃ nr4 ni4,
        let h4 := ((h_out.set_arena_garbage
          (h_out.arena_garbage + 3#64 + BitVec.setWidth 64 sz)).set_num_redundant
            nr4).set_num_irred ni4
        let vs4 := { vs3 with arena := vs3.arena.set p.toNat (hdr ||| 524288#32) }
        RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un.toNat ∧
        RaScanMem0 F hp h0 h_out h4 vs4 R m') →
      Js_cnt () m') :
    wp Γ Q X (raGarbCntAst Js_cnt hp hdr) m_ag := by
  let ag4 : BitVec 64 := h_out.arena_garbage + 3#64 + BitVec.setWidth 64 sz
  let h_ag : FullHdr := h_out.set_arena_garbage ag4
  let vs4 : ArrVals := { vs3 with arena := vs3.arena.set p.toNat (hdr ||| 524288#32) }
  change RaScanMem0 F hp h0 h_out h_ag vs4 R m_ag at hm_ag
  have hm_ag' : (Eq (h_ag.toBytes.At hp) ⋆ array (t := i32) h0.arena vs4.arena ⋆
      array (t := i32) h0.repr vs4.repr ⋆ array (t := i8) h0.lit_mark vs4.lit_mark ⋆
      array (t := i8) h0.values vs4.values ⋆ array (t := i32) h0.work_stk1 vs4.work_stk1 ⋆
      array (t := i32) h0.tarjan_mark vs4.tarjan_mark ⋆
      array (t := i32) h0.flags vs4.flags ⋆ array (t := i32) h0.scratch_buf vs4.scratch_buf ⋆
      ArrSet h_out raScanRest vs4 ⋆ F hp h_out ⋆ R) m_ag := by
    unfold RaScanMem0 at hm_ag; framecalc using hm_ag
  clear hm_ag; simp only [sep_assoc] at hm_ag'
  unfold raGarbCntAst
  sym =>
    fsteps_nogrp
    · ftactic =>
        -- PH_RED != 0: decrement num_redundant
        refine wp_join0
          (fun mr => ∃ nr4, RaScanMem0 F hp h0 h_out (h_ag.set_num_redundant nr4) vs4 R mr)
          (fun _ mr ⟨nr4, hmr⟩ => by
            rw [Blocks.get_here]
            obtain ⟨_, _, hd4⟩ := ra_garb_step (nr4 := nr4) (ni4 := h_out.num_irred)
              ho hp_ref hsz_eq hhdr_eq hclr hlm3_zero har3_out
            refine hJcnt mr ⟨nr4, h_out.num_irred, hd4, ?_⟩
            change RaScanMem0 F hp h0 h_out _ vs4 R mr
            have h_eq : ((h_out.set_arena_garbage ag4).set_num_redundant nr4).set_num_irred
                h_out.num_irred = h_ag.set_num_redundant nr4 := by
              rw [show h_out.num_irred = (h_ag.set_num_redundant nr4).num_irred from rfl]
              exact ra_set_num_irred_self (h_ag.set_num_redundant nr4)
            rw [h_eq]; exact hmr)
          (fun _ hJr => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i mr hm_r
              refine ⟨h_ag.num_redundant - 1#64, ?_⟩
              framecalc using hm_r
          · ftactic =>
              refine ⟨h_ag.num_redundant, ?_⟩
              rw [ra_set_num_redundant_self]; framecalc using hm_ag'
    · ftactic =>
        -- PH_RED == 0: decrement num_irred
        refine wp_join0
          (fun mi => ∃ ni4, RaScanMem0 F hp h0 h_out (h_ag.set_num_irred ni4) vs4 R mi)
          (fun _ mi ⟨ni4, hmi⟩ => by
            rw [Blocks.get_here]
            obtain ⟨_, _, hd4⟩ := ra_garb_step (nr4 := h_out.num_redundant) (ni4 := ni4)
              ho hp_ref hsz_eq hhdr_eq hclr hlm3_zero har3_out
            refine hJcnt mi ⟨h_out.num_redundant, ni4, hd4, ?_⟩
            change RaScanMem0 F hp h0 h_out _ vs4 R mi
            have h_eq : ((h_out.set_arena_garbage ag4).set_num_redundant
                h_out.num_redundant).set_num_irred ni4 = h_ag.set_num_irred ni4 := by
              rw [show h_out.num_redundant = h_ag.num_redundant from rfl,
                ra_set_num_redundant_self]
            rw [h_eq]; exact hmi)
          (fun _ hJi => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i mi hm_i
              refine ⟨h_ag.num_irred - 1#64, ?_⟩
              framecalc using hm_i
          · ftactic =>
              refine ⟨h_ag.num_irred, ?_⟩
              rw [ra_set_num_irred_self]; framecalc using hm_ag'

private theorem ra_mark_orig_wp {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp p : BitVec 64} {hdr sz : BitVec 32} {saved : Bool}
    {h0 h_out : FullHdr} {vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {k : Expr Val Cont [.bool]}
    (hfr0 : DenseHdrFrame h0 h_out) (hb : SubstHdrBounds h_out)
    (hlen3 : ArrLensOk h_out substClausesArrs vs3)
    (hp_blk : p.toNat + 3 + sz.toNat ≤ vs3.arena.length)
    (hsaved : saved = true → sz.toNat ≤ vs3.scratch_buf.length)
    (hm3 : RaScanMem0 F hp h0 h_out h_out vs3 R m3)
    (hk : ∀ fl' m', fl'.length = vs3.flags.length →
      RaScanMem0 F hp h0 h_out h_out { vs3 with flags := fl' } R m' → wp Γ Q X k m') :
    wp Γ Q X (raMarkOrigAst h0.arena h0.values h0.flags h0.level h0.scratch_buf h0.cur_vars
      p hdr sz saved k) m3 := by
  have hcv_out : h_out.cur_vars = h0.cur_vars := hfr0.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
  have hlv_ptr : h_out.level = h0.level := congrArg FullHdrCfg.level hfr0.cfg
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcv_out, ← hmv_out]; exact hb.dense.cur_vars_le
  have _hmx0 : h0.max_vars.toNat < 2 * 2 ^ 28 := by
    rw [← hmv_out]; have := hb.dense.max_vars_lt; unfold dimacsBound at this; exact this
  have hac0 : h_out.arena_cap.toNat < 2 * 2 ^ 28 := by
    have := hb.dense.arena_cap_lt; unfold dimacsBound at this; exact this
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hlen3 .arena (by decide)
  have hval3 : vs3.values.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_out]; exact hlen3 .values (by decide)
  have hlvl3 : vs3.level.length = h0.max_vars.toNat := by
    rw [← hmv_out]; exact hlen3 .level (by decide)
  have hfl3 : vs3.flags.length = h0.max_vars.toNat := by
    rw [← hmv_out]; exact hlen3 .flags (by decide)
  have hrest_carve : ∀ fl',
      ArrSet h_out raScanRest { vs3 with flags := fl' } =
        (array (t := i32) h0.level vs3.level ⋆ ArrSet h_out raScanRest.tail vs3) := by
    intro fl'
    have hsplit : raScanRest = .level :: raScanRest.tail := by decide
    have htail : ArrSet h_out raScanRest.tail { vs3 with flags := fl' } =
        ArrSet h_out raScanRest.tail vs3 :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .flags := fun h => by subst h; exact absurd ha (by decide)
        cases a <;> first | exact False.elim (hne rfl) | rfl
    rw [hsplit, ArrSet.cons, htail]
    simp only [arrAtom, hlv_ptr]
    rfl
  let Rest := Eq (h_out.At hp) ⋆ array (t := i32) h0.repr vs3.repr ⋆
    array (t := i8) h0.lit_mark vs3.lit_mark ⋆ array (t := i32) h0.work_stk1 vs3.work_stk1 ⋆
    array (t := i32) h0.tarjan_mark vs3.tarjan_mark ⋆
    ArrSet h_out raScanRest.tail vs3 ⋆ F hp h_out ⋆ R
  have hm3_c : (array (t := i32) h0.arena vs3.arena ⋆ array (t := i8) h0.values vs3.values ⋆
      array (t := i32) h0.level vs3.level ⋆ array (t := i32) h0.scratch_buf vs3.scratch_buf ⋆
      array (t := i32) h0.flags vs3.flags ⋆ Rest) m3 := by
    unfold RaScanMem0 at hm3
    have hr0 := hrest_carve vs3.flags
    have hv0 : ({ vs3 with flags := vs3.flags } : ArrVals) = vs3 := by cases vs3; rfl
    rw [hv0] at hr0; rw [hr0] at hm3; dsimp only [Rest]; framecalc using hm3
  clear hm3
  have hclose : ∀ fl' m',
      (array (t := i32) h0.arena vs3.arena ⋆ array (t := i8) h0.values vs3.values ⋆
        array (t := i32) h0.level vs3.level ⋆ array (t := i32) h0.scratch_buf vs3.scratch_buf ⋆
        array (t := i32) h0.flags fl' ⋆ Rest) m' →
      RaScanMem0 F hp h0 h_out h_out { vs3 with flags := fl' } R m' := by
    intro fl' m' hm'
    unfold RaScanMem0; rw [hrest_carve fl']; dsimp only [Rest] at hm'; framecalc using hm'
  unfold raMarkOrigAst
  refine wp_join0 (fun m' => ∃ fl', fl'.length = vs3.flags.length ∧
    (array (t := i32) h0.arena vs3.arena ⋆ array (t := i8) h0.values vs3.values ⋆
      array (t := i32) h0.level vs3.level ⋆ array (t := i32) h0.scratch_buf vs3.scratch_buf ⋆
      array (t := i32) h0.flags fl' ⋆ Rest) m') ?_ ?_
  · rintro _ m' ⟨fl', hfl', hm'⟩
    rw [Blocks.get_here]
    exact hk fl' m' hfl' (hclose fl' m' hm')
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic =>
          let MInv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun st mM =>
            st.1.toNat ≤ sz.toNat ∧ st.2.length = vs3.flags.length ∧
            (array (t := i32) h0.arena vs3.arena ⋆ array (t := i8) h0.values vs3.values ⋆
              array (t := i32) h0.level vs3.level ⋆
              array (t := i32) h0.scratch_buf vs3.scratch_buf ⋆
              array (t := i32) h0.flags st.2 ⋆ Rest) mM
          refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
            (fun st => st.1) (fun st => sz.toNat - st.1.toNat) MInv ?_ ?_
          · intro _ hMLoop
            sym =>
              fsteps_nogrp
              ftactic => exact hMLoop (0#32, vs3.flags) m3 ⟨Nat.zero_le _, rfl, hm3_c⟩
          · rintro _ ⟨oi, flM⟩ mM ⟨hoi_le, hflM, hmM⟩ hMLoop
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hoi_lt : oi.toNat < sz.toNat := by assumption
                  have hoi1 : (oi + 1#32).toNat = oi.toNat + 1 :=
                    ra_bv32_add1_toNat (by have := sz.isLt; omega)
                  refine wp_join_group (ts := [i32]) (fun _ m_ol => m_ol = mM) ?_ ?_
                  · rintro _ ⟨ol, ⟨⟩⟩ m_ol rfl
                    rw [Blocks.get_here]; dsimp only
                    refine wp_join0 (fun mJ => ∃ flJ, flJ.length = vs3.flags.length ∧
                      (array (t := i32) h0.arena vs3.arena ⋆ array (t := i8) h0.values vs3.values ⋆
                        array (t := i32) h0.level vs3.level ⋆
                        array (t := i32) h0.scratch_buf vs3.scratch_buf ⋆
                        array (t := i32) h0.flags flJ ⋆ Rest) mJ) ?_ ?_
                    · rintro _ mJ ⟨flJ, hflJ, hmJ⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hMLoop (oi + 1#32, flJ) mJ
                            (by change sz.toNat - (oi + 1#32).toNat < sz.toNat - oi.toNat
                                rw [hoi1]; omega)
                            ⟨by rw [hoi1]; omega, hflJ, hmJ⟩
                    · intro _ _
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hov_lt : (ol >>> 1#32).toNat < h0.cur_vars.toNat := by
                              have h1 : (ol >>> 1#32).toNat % 2 ^ 64 < h0.cur_vars.toNat := by
                                simpa [lift2] using (by assumption :
                                  BitVec.toNat (lift2 (fun {n} x y => x >>> (y.toNat % n))
                                    (fun x _ => x) (Ty.bits 32) ol 1) % 2 ^ 64 <
                                    h0.cur_vars.toNat)
                              rw [Nat.mod_eq_of_lt (by have := (ol >>> 1#32).isLt; omega)] at h1
                              exact h1
                            have hov_mv : (ol >>> 1#32).toNat < h0.max_vars.toNat := by omega
                            have hol_lt_va : ol.toNat < vs3.values.length := by
                              have hsh : (ol >>> 1#32).toNat = ol.toNat / 2 := by
                                simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                              rw [hval3]; omega
                            have hov_fl : (ol >>> 1#32).toNat < flM.length := by
                              rw [show flM.length = vs3.flags.length from hflM, hfl3]; exact hov_mv
                            have hov_lv : (ol >>> 1#32).toNat < vs3.level.length := by
                              rw [hlvl3]; exact hov_mv
                            refine wp_join0 (fun m_b => m_b = m_ol) ?_ ?_
                            · rintro _ m_b rfl
                              rw [Blocks.get_here]
                              dsimp only [lift2, Arg.val]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ⟨_, ?_, by framecalc⟩
                                  exact Eq.trans (by assumption) hflM
                            · intro _ _
                              dsimp only [lift2, Arg.val]
                              sym =>
                                fsteps_nogrp
                                · ftactic => rfl
                                · ftactic => rfl
                                · ftactic => exact ⟨flM, hflM, hmM⟩
                        · ftactic => exact ⟨flM, hflM, hmM⟩
                  · intro _ _
                    cases hs : saved
                    · sym => fsteps_nogrp; ftactic => rfl
                    · have hoi_sb : oi.toNat < vs3.scratch_buf.length :=
                        Nat.lt_of_lt_of_le hoi_lt (hsaved hs)
                      sym => fsteps_nogrp; ftactic => rfl
              · ftactic => exact ⟨flM, hflM, hmM⟩
      · ftactic => exact ⟨vs3.flags, rfl, hm3_c⟩

/-- Soundness proof for `raGarbNsz0Ast` (`!taut && nsz == 0` early-UNSAT exit). -/
private theorem ra_garb_nsz0_wp {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p un : BitVec 64} {sz nsz : BitVec 32} {taut : Bool}
    {h0 h_out h4 : FullHdr} {vs0 vs_out vs3 vs4 : ArrVals} {R : Mem 64 → Prop} {m4 : Mem 64}
    {Js_zero : Cont []}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (heq4 : RaHdrEq h_out h4) (hmv4 : h4.max_vars = h_out.max_vars)
    (hd4 : RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (harl_o : vs_out.arena.length = h_out.arena_cap.toNat)
    (htmkl3 : vs3.tarjan_mark.length = 2 * h_out.max_vars.toNat)
    (htmk_eq : vs4.tarjan_mark = vs3.tarjan_mark)
    (hcov3 : taut = false → ∀ j < sz.toNat,
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(vs_out.arena[p.toNat + 3 + j]?.getD 0#32).toNat ^^^ 1]) ∨
      ∃ m < nsz.toNat,
        LitEquiv (cnfOfClauses F_cur) (vs_out.arena[p.toNat + 3 + j]?.getD 0#32).toNat
          (vs3.arena[p.toNat + 3 + m]?.getD 0#32).toNat)
    (hm4_open : RaScanMem0 F hp h0 h_out h4 vs4 R m4)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
      RaNoLargePres h0 h' vs0 vs' →
      h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (ok = false → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hJz : Js_zero () m4) :
    wp Γ Q X (raGarbNsz0Ast Js_zero hp h0.work_stk1 h0.tarjan_mark un taut nsz) m4 := by
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * 2 ^ 28 := by
    rw [← hmv_out]; have := ho.hb.dense.max_vars_lt; unfold dimacsBound at this; exact this
  have hale_o := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  unfold raGarbNsz0Ast
  cases ht : taut
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hnsz0_bv : nsz = 0#32 := by assumption
          have hnsz0 : nsz.toNat = 0 := by rw [hnsz0_bv]; rfl
          have ⟨hcur_unsat, hf0_unsat⟩ := ra_nsz0_unsat ho.inv.core.witness hp_ref hng
            (by rw [harl_o]; omega) hsz_eq
            (fun j hj => by simpa [hnsz0] using hcov3 ht j hj)
          refine wp_loop_inv (ts := [i64])
            (fun (zk, ()) mz => ∃ tmk',
              tmk'.length = 2 * h4.max_vars.toNat ∧
              zk.toNat ≤ un.toNat ∧
              RaScanMem0 F hp h0 h_out h4 { vs4 with tarjan_mark := tmk' } R mz)
            (fun (zk, ()) _ => un.toNat - zk.toNat) ?_ ?_
          · intro _ hLzk
            sym =>
              fsteps_nogrp
              ftactic =>
                refine ⟨vs4.tarjan_mark, ?_, Nat.zero_le _, by simpa using hm4_open⟩
                rw [htmk_eq, htmkl3, hmv4]
          rintro _ ⟨zk, ⟨⟩⟩ mz ⟨tmk', htmk'_len, hzk_le, hmz_open⟩ hLzk
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hzk_lt : zk.toNat < un.toNat := by assumption
                obtain ⟨hzk_ws1, hshr_tmk, htmk''_len⟩ := ra_nsz0_tmk_step hd4.hb
                  hd4.len hd4.ustk_ok hd4.un_le hzk_lt htmk'_len
                have hun_mv : un.toNat ≤ 2 * h4.max_vars.toNat := hd4.un_le
                have hzk1 : (zk + 1).toNat = zk.toNat + 1 := by
                  have h2 := hmx0; rw [hmv4, hmv_out] at hun_mv
                  rw [BitVec.toNat_add]
                  simp [Nat.mod_eq_of_lt (by omega : zk.toNat + 1 < 2 ^ 64)]
                have hzk_div : (zk * 4#64).toNat / 4 = zk.toNat := by
                  have h2 := hmx0; rw [hmv4, hmv_out] at hun_mv
                  exact bv64_mul4_div4 zk (by omega)
                have hzk_ws1' : (zk * 4#64).toNat / 4 < vs4.work_stk1.length := by
                  rw [hzk_div]; exact hzk_ws1
                have htmk_idx' :
                    ((BitVec.setWidth 64
                      ((vs4.work_stk1[(zk * 4#64).toNat / 4]'hzk_ws1') >>>
                      1#32)) * 4#64).toNat / 4 < tmk'.length := by
                  have hu_eq : vs4.work_stk1[(zk * 4#64).toNat / 4]'hzk_ws1' =
                      vs4.work_stk1[zk.toNat]?.getD 0#32 := by
                    rw [getElem_congr_idx _ _ hzk_div, List.getElem?_eq_getElem hzk_ws1,
                      Option.getD_some]
                  rw [hu_eq, show ((BitVec.setWidth 64
                      (vs4.work_stk1[zk.toNat]?.getD 0#32 >>>
                    1#32)) * 4#64).toNat / 4 =
                    (BitVec.setWidth 64 (vs4.work_stk1[zk.toNat]?.getD 0#32 >>>
                      1#32)).toNat by grind]
                  exact hshr_tmk
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hzk1]; omega
                  · ftactic =>
                      rename_i mz' tmk'' htmk''_h _ hm_z'
                      have htmk''_len' : tmk''.length = 2 * h4.max_vars.toNat := by
                        rw [htmk''_h, List.length_set]; exact htmk'_len
                      have hm_z_sr :
                          (Eq (h4.At hp) ⋆ array (t := i32) h0.arena vs4.arena ⋆
                            array (t := i32) h0.repr vs4.repr ⋆
                            array (t := i8) h0.lit_mark vs4.lit_mark ⋆
                            array (t := i8) h0.values vs4.values ⋆
                            array (t := i32) h0.work_stk1 vs4.work_stk1 ⋆
                            array (t := i32) h0.tarjan_mark tmk'' ⋆
                            array (t := i32) h0.flags vs4.flags ⋆
                            array (t := i32) h0.scratch_buf vs4.scratch_buf ⋆
                            ArrSet h_out raScanRest { vs4 with tarjan_mark := tmk' } ⋆
                            F hp h_out ⋆ R) mz' := by
                        simpa only [sep_assoc] using hm_z'
                      rw [ra_scanRest_eq] at hm_z_sr
                      refine ⟨tmk'', htmk''_len', by rw [hzk1]; omega, ?_⟩
                      change RaScanMem0 F hp h0 h_out h4 { vs4 with tarjan_mark := tmk'' }
                        R mz'
                      unfold RaScanMem0; rw [ra_scanRest_eq]; framecalc using hm_z_sr
            · ftactic =>
                rename_i m_inc hm_inc_raw
                have hm_inc_raw' :
                    (Eq ((h4.set_inconsistent 1#64).At hp) ⋆
                      array (t := i32) h0.arena vs4.arena ⋆
                      array (t := i32) h0.repr vs4.repr ⋆
                      array (t := i8) h0.lit_mark vs4.lit_mark ⋆
                      array (t := i8) h0.values vs4.values ⋆
                      array (t := i32) h0.work_stk1 vs4.work_stk1 ⋆
                      array (t := i32) h0.tarjan_mark tmk' ⋆
                      array (t := i32) h0.flags vs4.flags ⋆
                      array (t := i32) h0.scratch_buf vs4.scratch_buf ⋆
                      ArrSet h_out raScanRest { vs4 with tarjan_mark := tmk' } ⋆
                      F hp h_out ⋆ R) m_inc := by
                  simpa only [sep_assoc] using hm_inc_raw
                have hm_inc_open : RaScanMem0 F hp h0 h_out (h4.set_inconsistent 1#64)
                    { vs4 with tarjan_mark := tmk' } R m_inc := by
                  unfold RaScanMem0; framecalc using hm_inc_raw'
                have hm_inc_closed := ra_close_mem_inc hF ho.fr heq4 hm_inc_open
                obtain ⟨_, hfr0_inc, hb_inc, hlen_t, hinv_t, hwat_t, hnol_t, hfl_inc,
                  hal_inc, hrefs_t⟩ := ra_nsz0_fail_done ho hd4 tmk' htmk'_len hcur_unsat
                exact hQ false (h4.set_inconsistent 1#64) { vs4 with tarjan_mark := tmk' }
                  m_inc hfr0_inc hb_inc hlen_t hinv_t hwat_t hnol_t hfl_inc hal_inc hrefs_t
                  (fun _ => hf0_unsat) (hd4.gu_eq.trans ho.gu_eq) hm_inc_closed
  · sym =>
      fsteps_nogrp

/-- Soundness proof for `raGarbBodyAst`. -/
public theorem ra_garb_body {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p un ucap : BitVec 64} {hdr sz nsz : BitVec 32} {saved taut : Bool}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3_0 : ArrVals} {R : Mem 64 → Prop} {m3_0 : Mem 64}
    {Js_done : Cont [i64]}
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" (addBinRawSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (hucap : ucap.toNat = 2 * h_out.max_vars.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hsaved : saved = true → sz.toNat ≤ h_out.scratch_cap.toNat)
    (hbrk : RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat taut nsz.toNat)
    (hclr_0 : RaClear3Pure h_out vs_out vs2 vs3_0 p.toNat nsz.toNat nsz.toNat)
    (hm3_0 : RaScanMem0 F hp h0 h_out h_out vs3_0 R m3_0)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
      RaNoLargePres h0 h' vs0 vs' →
      h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (ok = false → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hDone : ∀ un' : BitVec 64, ∀ h5 vs5 m5,
      RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → Js_done (un', ()) m5) :
    wp Γ Q X (raGarbBodyAst Js_done hp h0.arena h0.values h0.flags h0.level h0.scratch_buf
      h0.cur_vars h0.work_stk1 h0.tarjan_mark p un ucap hdr sz saved taut nsz) m3_0 := by
  have harl3_0 : vs3_0.arena.length = h_out.arena_cap.toNat := hclr_0.len .arena (by decide)
  have hwf0 := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hale_0 := ho.hb.dense.arena_len_le
  have hsb_len : vs3_0.scratch_buf.length = h_out.scratch_cap.toNat :=
    hclr_0.len .scratch_buf (by decide)
  unfold raGarbBodyAst
  refine ra_mark_orig_wp ho.fr ho.hb hclr_0.len (by rw [harl3_0, hsz_eq]; omega)
    (fun hs => by rw [hsb_len]; exact hsaved hs) hm3_0 ?_
  intro fl' m3 hfl'_len hm3
  let vs3 : ArrVals := { vs3_0 with flags := fl' }
  have hclr : RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat nsz.toNat :=
    ra_clear3_set_flags hclr_0 hfl'_len
  clear hm3_0 hclr_0
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv_out]; exact ho.hb.dense.max_vars_lt
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := by
    rw [← hac_out]; exact ho.hb.dense.arena_cap_lt
  have hale_o := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hsz3 : 3 ≤ sz.toNat := by rw [hsz_eq]; exact hwf.2.1
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hclr.len .arena (by decide)
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have htmkl3 : vs3.tarjan_mark.length = 2 * h_out.max_vars.toNat :=
    hclr.len .tarjan_mark (by decide)
  have hws1l3 : vs3.work_stk1.length = 2 * h_out.max_vars.toNat :=
    hclr.len .work_stk1 (by decide)
  unfold dimacsBound at hmx0 hac0
  obtain ⟨hlm3_zero, har3_lt, _, har3_out, _, hcov3⟩ := ra_clear3_done hbrk hclr (Nat.lt_irrefl _)
  let ag4 : BitVec 64 := h_out.arena_garbage + 3#64 + BitVec.setWidth 64 sz
  have hp_div : (p * 4#64).toNat / 4 = p.toNat :=
    bv64_mul4_div4 p (by rw [hac_out] at hale_o; omega)
  have hp_lt3 : p.toNat < vs3.arena.length := by rw [harl3]; omega
  have hp_ar3' : (p * 4#64).toNat / 4 < vs3.arena.length := by rw [hp_div]; exact hp_lt3
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pk pk_h _ _ m_ag hm_ag_raw
      let vs4 : ArrVals := { vs3 with arena := vs3.arena.set p.toNat (hdr ||| 0x00080000#32) }
      have hpk_eq : pk = vs4.arena := by dsimp only [vs4]; rw [pk_h, hp_div]
      let h_ag := h_out.set_arena_garbage ag4
      have heq_ag : RaHdrEq h_out h_ag := raHdrEq_set_ag (raHdrEq_refl h_out) ag4
      have hm_ag : RaScanMem0 F hp h0 h_out h_ag vs4 R m_ag := by
        unfold RaScanMem0; dsimp only [vs4, h_ag, ag4]; rw [ra_scanRest_eq]
        rw [hpk_eq] at hm_ag_raw; framecalc using hm_ag_raw
      clear hm_ag_raw
      -- Join 0 (`Js_cnt`): after `num_redundant` / `num_irred` decrement
      refine wp_join0
        (fun m4 => ∃ nr4 ni4,
          let h4 := ((h_out.set_arena_garbage ag4).set_num_redundant nr4).set_num_irred ni4
          RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un.toNat ∧
          RaScanMem0 F hp h0 h_out h4 vs4 R m4)
        (fun _ m4 ⟨nr4, ni4, hd4, hm4_open⟩ => ?_) (fun _ hJcnt => ?_)
      · rw [Blocks.get_here]
        let h4 := ((h_out.set_arena_garbage ag4).set_num_redundant nr4).set_num_irred ni4
        have heq4 : RaHdrEq h_out h4 :=
          raHdrEq_set_num_irred (raHdrEq_set_num_redundant heq_ag nr4) ni4
        have hm4_closed : (SubstMem hp h4 substClausesArrs vs4 ⋆ F hp h4 ⋆ R) m4 :=
          ra_close_mem0 hF ho.fr heq4 hm4_open
        -- Join 1 (`Js_zero`): after `!taut && nsz == 0`
        refine wp_join0 (fun mz => mz = m4)
          (fun _ mz hmz => ?_) (fun _ hJz => ?_)
        · subst hmz; rw [Blocks.get_here]
          -- Join 2 (`Js_unit`, `sig := [[i64]]`): after `!taut && nsz == 1`
          refine wp_join_group (ts := [i64])
            (fun (un', ()) mu => ∃ vs5,
              RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs5 un'.toNat ∧
              (taut = false ∧ nsz.toNat = 2 → un' = un ∧ vs5 = vs4 ∧ mu = mz) ∧
              RaScanMem0 F hp h0 h_out h4 vs5 R mu)
            (fun _ ⟨un', ⟨⟩⟩ mu ⟨vs5, hd5, h5_eq4, hmu_open⟩ => ?_) (fun _ hJu => ?_)
          · rw [Blocks.get_here]; dsimp only
            -- Join 3 (`Js_bin`): after `!taut && nsz == 2`
            refine wp_join0
              (fun mb => ∃ h6 vs6, RaDonePure F0 F_cur h0 h_out h6 vs0 vs_out vs6 un'.toNat ∧
                (SubstMem hp h6 substClausesArrs vs6 ⋆ F hp h6 ⋆ R) mb)
              (fun _ mb ⟨h6, vs6, hd6, hmb⟩ => by
                rw [Blocks.get_here]; exact hDone un' h6 vs6 mb hd6 hmb)
              (fun _ hJb => ?_)
            cases ht : taut
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have hnsz2_bv : nsz = 2#32 := by assumption
                    have hnsz2 : nsz.toNat = 2 := by rw [hnsz2_bv]; rfl
                    obtain ⟨rfl, rfl, rfl⟩ := h5_eq4 ⟨ht, hnsz2⟩
                    obtain ⟨hp3_lt4, hp4_lt4, hent_bin⟩ := ra_addbin_prep ho hp_ref hng hsz_eq harl3
                      (vs5 := vs4) rfl rfl (by rw [← hnsz2]; exact hcov3 ht)
                    have hp3_div : ((p + 3#64) * 4#64).toNat / 4 = p.toNat + 3 := by grind
                    have hp4_div : ((p + 4#64) * 4#64).toNat / 4 = p.toNat + 4 := by grind
                    have hp3_ar' : ((p + 3#64) * 4#64).toNat / 4 < vs4.arena.length := by
                      rw [hp3_div]; exact hp3_lt4
                    have hp4_ar' : ((p + 4#64) * 4#64).toNat / 4 < vs4.arena.length := by
                      rw [hp4_div]; exact hp4_lt4
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hla_eq : vs4.arena[((p + 3#64) * 4#64).toNat / 4]'hp3_ar' =
                            vs4.arena[p.toNat + 3]?.getD 0#32 := by
                          rw [getElem_congr_idx _ _ hp3_div, List.getElem?_eq_getElem hp3_lt4,
                            Option.getD_some]
                        have hlb_eq : vs4.arena[((p + 4#64) * 4#64).toNat / 4]'hp4_ar' =
                            vs4.arena[p.toNat + 4]?.getD 0#32 := by
                          rw [getElem_congr_idx _ _ hp4_div, List.getElem?_eq_getElem hp4_lt4,
                            Option.getD_some]
                        have hmw4 : ModeWatchesInv F_cur h4.cur_vars.toNat h4.arena_len.toNat
                            h4.wlen.toNat h4.dense_mode vs4.arena vs4.watch_vec vs4.watch_stk :=
                          hd4.inv.core.witness.watches
                        have hlay4 : WatchStackLayout h4.cur_vars.toNat h4.wlen.toNat
                            vs4.watch_vec vs4.watch_stk := by
                          have hmw := hmw4; unfold ModeWatchesInv at hmw
                          have hdm4 : h4.dense_mode = 0#64 := hd4.inv.core.dense_zero
                          simp only [hdm4, ↓reduceIte] at hmw
                          exact hmw.layout
                        refine ra_wp_call' hAddBin ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨F_cur, h4, vs4, R, hd4.hb, hd4.len, ⟨F_cur, h4.arena_len.toNat,
                          vs4.arena, hmw4⟩, hlay4,
                          fun _ _ => by rw [hla_eq, hlb_eq]; exact hent_bin, hm4_closed, ?_⟩
                        intro br h6 vs6 m6 hfr6 hb6 hlen6 hpost6 hhdr6 hpres6 hm6
                        have hd6 := ra_after_binRaw hd4 hfr6 hb6 hlen6 hpost6 hhdr6 hpres6
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hbr20 : br = 20#64 := by assumption
                              rcases hpost6.ret with rfl | rfl | rfl <;> cases hbr20
                          · ftactic =>
                              refine wp_join0
                                (fun mo => (SubstMem hp h6 substClausesArrs vs6 ⋆ F hp h6 ⋆ R) mo)
                                (fun _ mo hmo => ?_) (fun _ hJoom => ?_)
                              · rw [Blocks.get_here]
                                have hmo' : (Eq (h6.At hp) ⋆ ArrSet h6 substClausesArrs vs6 ⋆
                                    F hp h6 ⋆ R) mo := by
                                  unfold SubstMem at hmo; framecalc using hmo
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i mo' hmo_s
                                    obtain ⟨hfr_o, hb_o, hlen_o, hinv_o⟩ :=
                                      ra_set_oom_inv hd6.hb hd6.len hd6.inv 1#64
                                    have hnol_o : RaNoLargePres h0 (h6.set_oom 1#64) vs0 vs6 :=
                                      raNoLargePres_trans hd6.nol
                                        (raNoLargePres_congr_wv_ws (raNoLargePres_refl h6 vs6)
                                          rfl rfl rfl)
                                    have hmo_f := ra_set_oom_mem (h := h6) (vs := vs6) (m := mo')
                                      hF 1#64 (by framecalc using hmo_s)
                                    exact hQ true (h6.set_oom 1#64) vs6 mo'
                                      (DenseHdrFrame.trans hd6.fr hfr_o) hb_o hlen_o hinv_o
                                      (denseWatchLargeOk_set_oom_congr hd6.wat rfl rfl rfl rfl rfl)
                                      hnol_o hd6.fuel_eq hd6.alen_eq (hd6.refs_eq.trans ho.refs_eq)
                                      (fun h => by cases h) (hd6.gu_eq.trans ho.gu_eq) hmo_f
                              · have hm6' : (Eq (h6.At hp) ⋆ ArrSet h6 substClausesArrs vs6 ⋆
                                    F hp h6 ⋆ R) m6 := by
                                  unfold SubstMem at hm6; framecalc using hm6
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact hm6
                                  · ftactic => exact hm6
                                  · ftactic => exact ⟨h6, vs6, hd6, hm6⟩
                · ftactic =>
                    exact ⟨h4, vs5, hd5, ra_close_mem0 hF ho.fr heq4 hmu_open⟩
            · sym =>
                fsteps_nogrp
                ftactic => exact ⟨h4, vs5, hd5, ra_close_mem0 hF ho.fr heq4 hmu_open⟩
          · -- Entry of Join 2 (`!taut && nsz == 1`)
            cases ht : taut
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have hnsz1_bv : nsz = 1#32 := by assumption
                    have hnsz1 : nsz.toNat = 1 := by rw [hnsz1_bv]; rfl
                    obtain ⟨hp3_lt4, hlit_lt4, hent_u⟩ := ra_unit_entails ho hd4 hp_ref hng hsz_eq
                      harl3 rfl har3_lt (fun j hj => by simpa [hnsz1] using hcov3 ht j hj)
                    have hp3_div : ((p + 3#64) * 4#64).toNat / 4 = p.toNat + 3 := by grind
                    have hp3_ar' : ((p + 3#64) * 4#64).toNat / 4 < vs4.arena.length := by
                      rw [hp3_div]; exact hp3_lt4
                    let ul := vs4.arena[((p + 3#64) * 4#64).toNat / 4]'hp3_ar'
                    have hul_eq : vs4.arena[p.toNat + 3]?.getD 0#32 = ul := by
                      dsimp only [ul]; rw [getElem_congr_idx _ _ hp3_div,
                        List.getElem?_eq_getElem hp3_lt4, Option.getD_some]
                    have hul_lt4 : ul.toNat < 2 * h4.cur_vars.toNat := by
                      rw [← hul_eq]; exact hlit_lt4
                    have hul_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [ul.toNat]) := by
                      rw [← hul_eq]; exact hent_u
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [i32])
                          (fun (_bit, ()) m_b => m_b = mz)
                          (fun _ ⟨bit, ⟨⟩⟩ m_b hm_b => ?_) (fun _ hJbit => ?_)
                        · subst hm_b; rw [Blocks.get_here]; dsimp only
                          refine wp_join_group (ts := [i64])
                            (fun (un', ()) m_u => ∃ vs5,
                              RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs5 un'.toNat ∧
                              RaScanMem0 F hp h0 h_out h4 vs5 R m_u)
                            (fun _ ⟨un', ⟨⟩⟩ m_u ⟨vs5, hd5, hm_u⟩ => by
                              rw [Blocks.get_here]; dsimp only [vals, Arg.val]
                              exact hJu (un', ()) m_u ⟨vs5, hd5, fun h => by omega, hm_u⟩)
                            (fun _ hJu2 => ?_)
                          have hmv4 : h4.max_vars = h_out.max_vars := rfl
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                -- (ul >> 1) < max_vars, tmk[...] & bit == 0, un < ucap
                                have hun_lt_ucap : un.toNat < ucap.toNat := by assumption
                                have hun_lt_mv : un.toNat < 2 * h4.max_vars.toNat := by
                                  rw [hmv4, ← hucap]; exact hun_lt_ucap
                                have hv_lt : (BitVec.setWidth 64 (ul >>> 1#32)).toNat <
                                    vs4.tarjan_mark.length := by
                                  have hcv4 : h4.cur_vars = h_out.cur_vars := rfl
                                  have hle : h4.cur_vars.toNat ≤ h4.max_vars.toNat :=
                                    hd4.hb.dense.cur_vars_le
                                  have hul_mv : ul.toNat < 2 * h4.max_vars.toNat := by
                                    rw [hcv4] at hul_lt4 hle; omega
                                  have hshr : (BitVec.setWidth 64 (ul >>> 1#32)).toNat =
                                      ul.toNat / 2 := by grind
                                  rw [hshr]; change ul.toNat / 2 < vs3.tarjan_mark.length
                                  rw [htmkl3, ← hmv4]; omega
                                have hun_lt_ws1 : un.toNat < vs4.work_stk1.length := by
                                  change un.toNat < vs3.work_stk1.length
                                  rw [hws1l3]; exact hucap ▸ hun_lt_ucap
                                have hun1_eq : (un + 1).toNat = un.toNat + 1 := by
                                  have := hmx0; rw [hmv4, hmv_out] at hun_lt_mv
                                  rw [BitVec.toNat_add]
                                  simp [Nat.mod_eq_of_lt (by omega : un.toNat + 1 < 2 ^ 64)]
                                have hun_div : (un * 4#64).toNat / 4 = un.toNat := by
                                  have := hmx0; rw [hmv4, hmv_out] at hun_lt_mv
                                  exact bv64_mul4_div4 un (by omega)
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i tmk' htmk_h _ _ m' ws1' hws1_h _ hm_u'
                                    have htmk_len : tmk'.length = 2 * h4.max_vars.toNat := by
                                      rw [htmk_h, List.length_set]
                                      change vs3.tarjan_mark.length = _
                                      rw [htmkl3, hmv4]
                                    have hws1_eq : ws1' = vs4.work_stk1.set un.toNat ul := by
                                      dsimp only [ul, vs4] at hws1_h ⊢
                                      rw [hun_div] at hws1_h; exact hws1_h
                                    have hd5 := ra_push_unit_step hd4 hun_lt_mv hul_lt4
                                      hul_ent tmk' htmk_len
                                    refine ⟨{ vs4 with
                                        tarjan_mark := tmk',
                                        work_stk1 := vs4.work_stk1.set un.toNat ul },
                                      by rw [hun1_eq]; exact hd5, ?_⟩
                                    change RaScanMem0 F hp h0 h_out h4 _ R m'
                                    unfold RaScanMem0
                                    rw [ra_scanRest_eq, ← hws1_eq]
                                    framecalc using hm_u'
                            · ftactic => exact ⟨vs4, hd4, hm4_open⟩
                            · ftactic => exact ⟨vs4, hd4, hm4_open⟩
                            · ftactic => exact ⟨vs4, hd4, hm4_open⟩
                        · sym =>
                            fsteps_nogrp
                            · ftactic => rfl
                            · ftactic => rfl
                · ftactic => exact ⟨vs4, hd4, fun _ => ⟨rfl, rfl, rfl⟩, hm4_open⟩
            · sym =>
                fsteps_nogrp
                ftactic => exact ⟨vs4, hd4, (fun h => by rw [ht] at h; cases h.1), hm4_open⟩
        · -- Entry of Join 1 (`!taut && nsz == 0`)
          exact ra_garb_nsz0_wp hF ho heq4 rfl hd4 hp_ref hng hsz_eq harl_o htmkl3 rfl
            hcov3 hm4_open hQ (hJz m4 rfl)
      · -- Entry of Join 0 (`Js_cnt`: decrement `num_redundant` / `num_irred`)
        have hm_ag_open : RaScanMem0 F hp h0 h_out h_ag vs4 R m_ag := by
          unfold RaScanMem0; framecalc using hm_ag
        exact ra_garb_cnt ho hp_ref hsz_eq hhdr_eq hclr hlm3_zero har3_out hm_ag_open
          (fun _ ⟨nr4, ni4, hd4, hmr⟩ => hJcnt _ ⟨nr4, ni4, hd4, hmr⟩)

/-! ## 3. Post-Clear Branch: Garbage vs In-Place Shrink (`raPostClearAst` & `ra_post_clear`) -/

/-- AST after Loop 3 (`lit_mark` clear): `if (taut || nsz <= 2) ... else if (nsz < sz) ...`. -/
public abbrev raPostClearAst (J : Cont [i64, i64])
    (hp ar_ptr vals_ptr fl_ptr lvl_ptr orig_ptr cv ustk_ptr tmk_ptr p un ucap : BitVec 64)
    (hdr sz : BitVec 32) (np : BitVec 64) (saved taut : Bool) (nsz : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun un' =>
    Expr.jump J (.var un'.fst, .var np, ())) Blocks.nil)
  (fun Js_done =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      raGarbBodyAst Js_done.fst hp ar_ptr vals_ptr fl_ptr lvl_ptr orig_ptr cv ustk_ptr tmk_ptr
        p un ucap hdr sz saved taut nsz) Blocks.nil)
    (fun Js_garb =>
      Expr.jnz (.var taut) (Expr.jump Js_garb.fst ()) (
      Expr.let_ (raOp2 (.cmp .ule i32 .bool (by decide)) (.var nsz) (.imm 2)) fun p_4 =>
      Expr.jnz (.var p_4.fst) (Expr.jump Js_garb.fst ()) (
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        Expr.jump Js_done.fst (.var un, ())) Blocks.nil)
      (fun Js_shd =>
        Expr.let_ (raOp2 (.cmp .ult i32 .bool (by decide)) (.var nsz) (.var sz)) fun p_5 =>
        Expr.jnz (.var p_5.fst) (
          Expr.let_ (raOp2 (.add i64) (.var p) (.imm 2)) fun p_6 =>
          Expr.let_ (raOp2 (.mul i64) (.var p_6.fst) (.imm 4)) fun p_7 =>
          Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_7.fst)) fun p_8 =>
          Expr.store (t := i32) (.var nsz) (.var p_8.fst) (
          Expr.let_ (raOp2 (.add i64) (.var p) (.imm 1)) fun p_9 =>
          Expr.let_ (raOp2 (.mul i64) (.var p_9.fst) (.imm 4)) fun p_10 =>
          Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_10.fst)) fun p_11 =>
          Expr.store (t := i32) (.imm 2) (.var p_11.fst) (
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.jump Js_shd.fst ()) Blocks.nil)
          (fun Js_shrk =>
            Expr.let_ (raOp2 (.and i32) (.var hdr) (.imm 8388608)) fun p_12 =>
            Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var p_12.fst) (.imm 0)) fun p_13 =>
            Expr.jnz (.var p_13.fst) (
              Expr.let_ (raOp2 (.mul i64) (.var p) (.imm 4)) fun p_14 =>
              Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_14.fst)) fun p_15 =>
              Expr.let_ (raOp2 (.or i32) (.var hdr) (.imm 8388608)) fun p_16 =>
              Expr.store (t := i32) (.var p_16.fst) (.var p_15.fst) (
              Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_17 =>
              Expr.let_ (raOp1 (.zext 32 64) (.var sz)) fun p_sz =>
              Expr.let_ (raOp2 (.add i64) (.var p_17.fst) (.var p_sz.fst)) fun p_e1 =>
              Expr.let_ (raOp2 (.sub i64) (.var p_e1.fst) (.imm 1)) fun p_e2 =>
              Expr.let_ (raOp2 (.mul i64) (.var p_e2.fst) (.imm 4)) fun p_e3 =>
              Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_e3.fst)) fun p_e4 =>
              Expr.store (t := i32) (.imm 4294967295) (.var p_e4.fst)
                (Expr.jump Js_shrk.fst ())))
            (Expr.jump Js_shrk.fst ())))))
        (Expr.jump Js_shd.fst ()))))))

/-- Soundness proof for `raPostClearAst`. -/
public theorem ra_post_clear {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p un ucap np : BitVec 64} {hdr sz nsz : BitVec 32} {saved taut : Bool}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {J : Cont [i64, i64]}
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" (addBinRawSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (hucap : ucap.toNat = 2 * h_out.max_vars.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hp2_get : vs_out.arena[p.toNat + 2]? = some sz)
    (hsaved : saved = true → sz.toNat ≤ h_out.scratch_cap.toNat)
    (hbrk : RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat taut nsz.toNat)
    (hclr : RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat nsz.toNat)
    (hm3 : RaScanMem0 F hp h0 h_out h_out vs3 R m3)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
      RaNoLargePres h0 h' vs0 vs' →
      h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (ok = false → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hNext : ∀ un' : BitVec 64, ∀ h5 vs5 m5,
      RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → J (un', np, ()) m5) :
    wp Γ Q X (raPostClearAst J hp h0.arena h0.values h0.flags h0.level h0.scratch_buf
      h0.cur_vars h0.work_stk1 h0.tarjan_mark p un ucap hdr sz np saved taut nsz) m3 := by
  have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := by
    rw [← hac_out]; exact ho.hb.dense.arena_cap_lt
  have hale_o := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hsz3 : 3 ≤ sz.toNat := by rw [hsz_eq]; exact hwf.2.1
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hclr.len .arena (by decide)
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  unfold dimacsBound at hac0
  obtain ⟨hlm3_zero, har3_lt, har3_pw, har3_out, har3_pad, hcov3⟩ :=
    ra_clear3_done hbrk hclr (Nat.lt_irrefl _)
  unfold raPostClearAst
  -- Outer join `Js_done`: jumps `J (un', np, ())`
  refine wp_join_group (ts := [i64])
    (fun (un', ()) md => ∃ h5 vs5, RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat ∧
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) md)
    (fun _ ⟨un', ⟨⟩⟩ md ⟨h5, vs5, hd5, hmd⟩ => by
      rw [Blocks.get_here]; dsimp only; exact hNext un' h5 vs5 md hd5 hmd)
    (fun _ hJdone => ?_)
  -- Join `Js_garb`: executes `raGarbBodyAst`
  refine wp_join0 (fun mg => mg = m3)
    (fun _ mg hmg => by
      subst hmg; rw [Blocks.get_here]
      exact ra_garb_body hF hAddBin ho hucap hp_ref hng hhdr_eq hsz_eq hsaved hbrk hclr hm3 hQ
        (fun un' h5 vs5 m5 hd5 hm5 => hJdone (un', ()) m5 ⟨h5, vs5, hd5, hm5⟩))
    (fun _ hJgarb => ?_)
  cases ht : taut
  · sym =>
      fsteps_nogrp
      · ftactic => rfl
      · ftactic =>
          have hnsz_gt2 : ¬ nsz.toNat ≤ 2 := by assumption
          have hnsz3 : 3 ≤ nsz.toNat := by omega
          have hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
              ((List.range nsz.toNat).map fun j =>
                (vs3.arena[p.toNat + 3 + j]?.getD 0#32).toNat)) := by
            refine ra_cov_entails_slice (by rw [harl_o]; omega)
              (ho.inv.core.witness.arena.entails p.toNat hp_ref hng) hsz_eq (fun j hj => ?_)
            simpa only [← hclr.ar_eq] using hcov3 ht j hj
          -- Join `Js_shd`: jumps `Js_done (un, ())`
          refine wp_join0
            (fun ms => ∃ vs4, RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out vs4 un.toNat ∧
              (SubstMem hp h_out substClausesArrs vs4 ⋆ F hp h_out ⋆ R) ms)
            (fun _ ms ⟨vs4, hd4, hms⟩ => by
              rw [Blocks.get_here]; exact hJdone (un, ()) ms ⟨h_out, vs4, hd4, hms⟩)
            (fun _ hJshd => ?_)
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i pk1 pk1_h _ _ m4a pk2 pk2_h _ hm4a_raw
                have hnsz_lt : nsz.toNat < sz.toNat := by assumption
                have hp2_div : ((p + 2#64) * 4#64).toNat / 4 = p.toNat + 2 := by grind
                have hp1_div : ((p + 1#64) * 4#64).toNat / 4 = p.toNat + 1 := by grind
                let ar4a := (vs3.arena.set (p.toNat + 2) nsz).set (p.toNat + 1) 2#32
                have hpk2_eq : pk2 = ar4a := by
                  dsimp only [ar4a]; rw [pk2_h, pk1_h, hp2_div, hp1_div]
                have hm4a_open :
                    RaScanMem0 F hp h0 h_out h_out { vs3 with arena := ar4a } R m4a := by
                  unfold RaScanMem0; rw [ra_scanRest_eq]; rw [hpk2_eq] at hm4a_raw
                  framecalc using hm4a_raw
                clear hm4a_raw
                have har4a_len : ar4a.length = h_out.arena_cap.toNat := by
                  dsimp only [ar4a]; simp [harl3]
                refine wp_join0
                  (fun ms => ∃ vs4, RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out vs4 un.toNat ∧
                    (SubstMem hp h_out substClausesArrs vs4 ⋆ F hp h_out ⋆ R) ms)
                  (fun _ ms ⟨vs4, hd4, hms⟩ => by
                    rw [Blocks.get_here]; exact hJshd ms ⟨vs4, hd4, hms⟩)
                  (fun _ hJshrk => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i pk3 pk3_h _ _ m4b pk4 pk4_h _ hm4b_raw
                      have hshrk_z : (hdr &&& 0x00800000#32) = 0#32 := by assumption
                      have hp_div : (p * 4#64).toNat / 4 = p.toNat :=
                        bv64_mul4_div4 p (by rw [hac_out] at hale_o; omega)
                      have hlast_div :
                          ((p + 3#64 + BitVec.setWidth 64 sz - 1#64) * 4#64).toNat / 4 =
                          p.toNat + 3 + sz.toNat - 1 := by grind
                      let ar4b := (ar4a.set p.toNat (hdr ||| 0x00800000#32)).set
                        (p.toNat + 3 + sz.toNat - 1) 0xFFFFFFFF#32
                      have hpk4_eq : pk4 = ar4b := by
                        dsimp only [ar4b]; rw [pk4_h, pk3_h, hp_div, hlast_div]
                      have hm4b_open : RaScanMem0 F hp h0 h_out h_out
                          { vs3 with arena := ar4b } R m4b := by
                        unfold RaScanMem0; rw [ra_scanRest_eq]
                        rw [hpk4_eq, ra_scanRest_eq] at hm4b_raw
                        framecalc using hm4b_raw
                      have hd4b := ra_shrink_lt_shrk0_step ho hp_ref hng hsz_eq hhdr_eq
                        hnsz3 hnsz_lt hshrk_z hclr hlm3_zero har3_pad har3_out har3_lt
                        har3_pw hent_n
                      exact ⟨{ vs3 with arena := ar4b }, hd4b,
                        ra_close_mem0 hF ho.fr (raHdrEq_refl h_out) hm4b_open⟩
                  · ftactic =>
                      have hshrk_ne : (hdr &&& 0x00800000#32) ≠ 0#32 := by assumption
                      have hd4a := ra_shrink_lt_shrk1_step ho hp_ref hng hsz_eq hhdr_eq
                        hnsz3 hnsz_lt hshrk_ne hclr hlm3_zero har3_pad har3_out har3_lt
                        har3_pw hent_n
                      exact ⟨{ vs3 with arena := ar4a }, hd4a,
                        ra_close_mem0 hF ho.fr (raHdrEq_refl h_out) hm4a_open⟩
            · ftactic =>
                have hnsz_ge : ¬ nsz.toNat < sz.toNat := by assumption
                have hnsz_eq : nsz.toNat = sz.toNat := by have := hbrk.core.nsz_le; omega
                have hd3 := ra_shrink_eq_step ho hp_ref hng hsz_eq hp2_get hnsz3 hnsz_eq hclr
                  hlm3_zero har3_pad har3_out har3_lt har3_pw hent_n
                exact ⟨vs3, hd3, ra_close_mem0 hF ho.fr (raHdrEq_refl h_out) hm3⟩
  · sym =>
      fsteps_nogrp
      ftactic => rfl

/-! ## 4. Full Clause-Rewrite Body (`raRewriteAst` & `ra_rewrite_clause`) -/

/-- AST for the `chg = true` clause-rewrite body (Loop 2 value/dedup/taut + Loop 3 + post-clear). -/
public abbrev raRewriteAst (J : Cont [i64, i64])
    (hp ar_ptr rp_ptr lm_ptr vals_ptr fl_ptr lvl_ptr orig_ptr cv ustk_ptr tmk_ptr
      p un ucap : BitVec 64)
    (hdr sz : BitVec 32) (np : BitVec 64) (saved : Bool) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, .bool, i32]]) (fun _ => Blocks.cons (fun p_1 =>
    Expr.group (sig := [[i32]]) (fun Js_c => Blocks.cons (fun p_2 =>
      Expr.let_ (raOp2 (.cmp .ult i32 .bool (by decide)) (.var p_2.fst) (.var p_1.snd.snd.fst))
        fun p_3 =>
      Expr.jnz (.var p_3.fst) (
        Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_c1 =>
        Expr.let_ (raOp1 (.zext 32 64) (.var p_2.fst)) fun p_c2 =>
        Expr.let_ (raOp2 (.add i64) (.var p_c1.fst) (.var p_c2.fst)) fun p_c3 =>
        Expr.let_ (raOp2 (.mul i64) (.var p_c3.fst) (.imm 4)) fun p_c4 =>
        Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_c4.fst)) fun p_c5 =>
        Expr.load i32 (.var p_c5.fst) fun ld =>
        Expr.let_ (raOp1 (.zext 32 64) (.var ld)) fun p_c6 =>
        Expr.let_ (raOp2 (.add i64) (.var lm_ptr) (.var p_c6.fst)) fun p_c7 =>
        Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_z8 =>
        Expr.store (t := i8) (.var p_z8.fst) (.var p_c7.fst) (
        Expr.let_ (raOp2 (.add i32) (.var p_2.fst) (.imm 1)) fun p_k1 =>
        Expr.jump Js_c.fst (.var p_k1.fst, ())))
      (raPostClearAst J hp ar_ptr vals_ptr fl_ptr lvl_ptr orig_ptr cv ustk_ptr tmk_ptr
        p un ucap hdr sz np saved p_1.snd.fst p_1.snd.snd.fst)) Blocks.nil)
    (fun Js_c => Expr.jump Js_c.fst (.imm 0, ()))) Blocks.nil)
  (fun Js_brk =>
    Expr.group (sig := [[i32, i32]]) (fun Js_lp => Blocks.cons (fun p_1 =>
      Expr.let_ (raOp2 (.cmp .ult i32 .bool (by decide)) (.var p_1.fst) (.var sz)) fun p_2 =>
      Expr.jnz (.var p_2.fst) (
        Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_3 =>
        Expr.let_ (raOp1 (.zext 32 64) (.var p_1.fst)) fun p_4 =>
        Expr.let_ (raOp2 (.add i64) (.var p_3.fst) (.var p_4.fst)) fun p_5 =>
        Expr.let_ (raOp2 (.mul i64) (.var p_5.fst) (.imm 4)) fun p_6 =>
        Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_6.fst)) fun p_7 =>
        Expr.load i32 (.var p_7.fst) fun ld =>
        Expr.let_ (raOp1 (.zext 32 64) (.var ld)) fun p_8 =>
        Expr.let_ (raOp2 (.mul i64) (.var p_8.fst) (.imm 4)) fun p_9 =>
        Expr.let_ (raOp2 (.add i64) (.var rp_ptr) (.var p_9.fst)) fun p_10 =>
        Expr.load i32 (.var p_10.fst) fun ld_r =>
        Expr.let_ (raOp1 (.zext 32 64) (.var ld_r)) fun p_39 =>
        Expr.let_ (raOp2 (.add i64) (.var vals_ptr) (.var p_39.fst)) fun p_40 =>
        Expr.load i8 (.var p_40.fst) fun ld_13 =>
        Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_41 =>
        Expr.let_ (raOp1 (.sext 8 32) (.var ld_13)) fun p_42 =>
        Expr.let_ (raOp1 (.sext 8 32) (.var p_41.fst)) fun p_43 =>
        Expr.let_ (raOp2 (.cmp .sgt i32 .bool (by decide)) (.var p_42.fst) (.var p_43.fst))
          fun p_44 =>
        Expr.jnz (.var p_44.fst)
          (Expr.jump Js_brk.fst (.var p_1.fst, .imm true, .var p_1.snd.fst, ())) (
        Expr.let_ (raOp2 (.xor i32) (.var ld_r) (.imm 1)) fun p_11 =>
        Expr.let_ (raOp1 (.zext 32 64) (.var p_11.fst)) fun p_12 =>
        Expr.let_ (raOp2 (.add i64) (.var lm_ptr) (.var p_12.fst)) fun p_13 =>
        Expr.load i8 (.var p_13.fst) fun ld_1 =>
        Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_14 =>
        Expr.let_ (raOp1 (.zext 8 32) (.var ld_1)) fun p_15 =>
        Expr.let_ (raOp1 (.zext 8 32) (.var p_14.fst)) fun p_16 =>
        Expr.let_ (raOp2 (.cmp .ne i32 .bool (by decide)) (.var p_15.fst) (.var p_16.fst))
          fun p_17 =>
        Expr.jnz (.var p_17.fst)
          (Expr.jump Js_brk.fst (.var p_1.fst, .imm true, .var p_1.snd.fst, ())) (
        Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_n =>
          Expr.let_ (raOp2 (.add i32) (.var p_1.fst) (.imm 1)) fun p_18 =>
          Expr.jump Js_lp.fst (.var p_18.fst, .var p_n.fst, ())) Blocks.nil)
        (fun Js_jn =>
          Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_52 =>
          Expr.let_ (raOp1 (.sext 8 32) (.var ld_13)) fun p_53 =>
          Expr.let_ (raOp1 (.sext 8 32) (.var p_52.fst)) fun p_54 =>
          Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var p_53.fst) (.var p_54.fst))
            fun p_55 =>
          Expr.jnz (.var p_55.fst) (
            Expr.let_ (raOp1 (.zext 32 64) (.var ld_r)) fun p_18 =>
            Expr.let_ (raOp2 (.add i64) (.var lm_ptr) (.var p_18.fst)) fun p_19 =>
            Expr.load i8 (.var p_19.fst) fun ld_2 =>
            Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_20 =>
            Expr.let_ (raOp1 (.zext 8 32) (.var ld_2)) fun p_21 =>
            Expr.let_ (raOp1 (.zext 8 32) (.var p_20.fst)) fun p_22 =>
            Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var p_21.fst) (.var p_22.fst))
              fun p_23 =>
            Expr.jnz (.var p_23.fst) (
              Expr.let_ (raOp1 (.zext 32 64) (.var ld_r)) fun p_24 =>
              Expr.let_ (raOp2 (.add i64) (.var lm_ptr) (.var p_24.fst)) fun p_25 =>
              Expr.let_ (raOp1 (.trunc 32 8) (.imm 1)) fun p_26 =>
              Expr.store (t := i8) (.var p_26.fst) (.var p_25.fst) (
              Expr.let_ (raOp2 (.add i64) (.var p) (.imm 3)) fun p_w1 =>
              Expr.let_ (raOp1 (.zext 32 64) (.var p_1.snd.fst)) fun p_27 =>
              Expr.let_ (raOp2 (.add i64) (.var p_w1.fst) (.var p_27.fst)) fun p_w2 =>
              Expr.let_ (raOp2 (.mul i64) (.var p_w2.fst) (.imm 4)) fun p_w3 =>
              Expr.let_ (raOp2 (.add i64) (.var ar_ptr) (.var p_w3.fst)) fun p_w4 =>
              Expr.store (t := i32) (.var ld_r) (.var p_w4.fst) (
              Expr.let_ (raOp2 (.add i32) (.var p_1.snd.fst) (.imm 1)) fun p_n1 =>
              Expr.jump Js_jn.fst (.var p_n1.fst, ()))))
            (Expr.jump Js_jn.fst (.var p_1.snd.fst, ())))
          (Expr.jump Js_jn.fst (.var p_1.snd.fst, ()))))))
      (Expr.jump Js_brk.fst (.var p_1.fst, .imm false, .var p_1.snd.fst, ()))) Blocks.nil)
    (fun Js_lp => Expr.jump Js_lp.fst (.imm 0, .imm 0, ())))

/-- Soundness proof for `raRewriteAst`. -/
public theorem ra_rewrite_clause {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p un ucap np : BitVec 64} {hdr sz : BitVec 32} {saved : Bool}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {R : Mem 64 → Prop} {ml : Mem 64}
    {J : Cont [i64, i64]}
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" (addBinRawSpecWith substClausesArrs F))
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat)
    (hucap : ucap.toNat = 2 * h_out.max_vars.toNat)
    (hrepr0 : ReprEquiv F_cur h0.cur_vars.toNat vs0.repr)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p.toNat = false)
    (hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr)
    (hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat)
    (hp2_get : vs_out.arena[p.toNat + 2]? = some sz)
    (hsaved : saved = true → sz.toNat ≤ h_out.scratch_cap.toNat)
    (hml_open : RaScanMem0 F hp h0 h_out h_out vs_out R ml)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
      RaNoLargePres h0 h' vs0 vs' →
      h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (ok = false → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hNext : ∀ un' : BitVec 64, ∀ h5 vs5 m5,
      RaDonePure F0 F_cur h0 h_out h5 vs0 vs_out vs5 un'.toNat →
      (SubstMem hp h5 substClausesArrs vs5 ⋆ F hp h5 ⋆ R) m5 → J (un', np, ()) m5) :
    wp Γ Q X (raRewriteAst J hp h0.arena h0.repr h0.lit_mark h0.values
      h0.flags h0.level h0.scratch_buf h0.cur_vars
      h0.work_stk1 h0.tarjan_mark p un ucap hdr sz np saved) ml := by
  have hcv_out : h_out.cur_vars = h0.cur_vars := ho.fr.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv_out]; exact ho.hb.dense.max_vars_lt
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := by
    rw [← hac_out]; exact ho.hb.dense.arena_cap_lt
  have hale_o := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
  have hp_blk : p.toNat + 3 + sz.toNat ≤ h_out.arena_cap.toNat := by rw [hsz_eq]; omega
  have hsz3 : 3 ≤ sz.toNat := by rw [hsz_eq]; exact hwf.2.1
  have hrepr_o : ReprEquiv F_cur h_out.cur_vars.toNat vs_out.repr := by
    rw [hcv_out, ho.repr_eq]; exact hrepr0
  unfold dimacsBound at hmx0 hac0
  unfold raRewriteAst
  -- Outer join `Js_brk`: receives `(k_end, taut, nsz, ())` after Loop 2
  refine wp_join_group (ts := [i32, .bool, i32])
    (fun (_, taut, nsz, ()) m2 => ∃ vs2,
      RaLoop2Brk F_cur h_out vs_out vs2 p.toNat sz.toNat taut nsz.toNat ∧
      RaScanMem0 F hp h0 h_out h_out vs2 R m2)
    (fun _ ⟨_, taut, nsz, ⟨⟩⟩ m2 ⟨vs2, hbrk, hm2⟩ => ?_)
    (fun _ hBrk => ?_)
  · -- Body of `Js_brk`: Loop 3 (`lit_mark` clear) + `ra_post_clear`
    rw [Blocks.get_here]; dsimp only
    refine wp_loop_inv (ts := [i32])
      (fun (k3, ()) m3 => ∃ vs3,
        RaClear3Pure h_out vs_out vs2 vs3 p.toNat nsz.toNat k3.toNat ∧
        RaScanMem0 F hp h0 h_out h_out vs3 R m3)
      (fun (k3, ()) _ => nsz.toNat - k3.toNat) ?_ ?_
    · intro _ hLc
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨vs2, ra_clear3_init hbrk, hm2⟩
    rintro _ ⟨k3, ⟨⟩⟩ m3 ⟨vs3, hc3, hm3⟩ hLc
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk3_lt : k3.toNat < nsz.toNat := by assumption
          have hnsz_le := hbrk.core.nsz_le
          obtain ⟨hp3k_lt, hl_lt_lm, hc3'⟩ := ra_clear3_step ho.hb hbrk hc3 hk3_lt hp_blk
          have hk3_1 : (k3 + 1).toNat = k3.toNat + 1 :=
            ra_bv32_add1_toNat (by have := sz.isLt; omega)
          have hoff3_div : ((p + 3#64 + BitVec.setWidth 64 k3) * 4#64).toNat / 4 =
              p.toNat + 3 + k3.toNat := by grind
          have hoff3_ar' :
              ((p + 3#64 + BitVec.setWidth 64 k3) * 4#64).toNat / 4 < vs3.arena.length := by
            rw [hoff3_div]; exact hp3k_lt
          let l3 := vs3.arena[((p + 3#64 + BitVec.setWidth 64 k3) * 4#64).toNat / 4]'hoff3_ar'
          have hl3_eq : vs3.arena[p.toNat + 3 + k3.toNat]?.getD 0#32 = l3 := by
            dsimp only [l3]; rw [getElem_congr_idx _ _ hoff3_div,
              List.getElem?_eq_getElem hp3k_lt, Option.getD_some]
          have hl3_lt_lm : (BitVec.setWidth 64 l3).toNat < vs3.lit_mark.length := by grind
          sym =>
            fsteps_nogrp
            · ftactic => rw [hk3_1]; omega
            · ftactic =>
                rename_i m3' pk pk_h _ hm3'_raw
                have hpk_eq : pk = vs3.lit_mark.set
                    (vs3.arena[p.toNat + 3 + k3.toNat]?.getD 0#32).toNat 0#8 := by
                  rw [pk_h, hl3_eq]
                refine ⟨{ vs3 with lit_mark :=
                    vs3.lit_mark.set (vs3.arena[p.toNat + 3 + k3.toNat]?.getD 0#32).toNat 0#8 },
                  by rw [hk3_1]; exact hc3', ?_⟩
                change RaScanMem0 F hp h0 h_out h_out _ R m3'
                unfold RaScanMem0; rw [ra_scanRest_eq]; rw [hpk_eq] at hm3'_raw
                framecalc using hm3'_raw
      · ftactic =>
          have hk3_ge : ¬ k3.toNat < nsz.toNat := by assumption
          have hk3_eq : k3.toNat = nsz.toNat := by have := hc3.k3_le; omega
          rw [hk3_eq] at hc3
          exact ra_post_clear hF hAddBin ho hucap hp_ref hng hhdr_eq hsz_eq hp2_get hsaved hbrk hc3
            hm3 hQ hNext
  · -- Entry of `Js_brk`: Loop 2 (`while (k < sz)`)
    refine wp_loop_inv (ts := [i32, i32])
      (fun (k, nsz, ()) m2 => ∃ vs2,
        RaLoop2Inv F_cur h_out vs_out vs2 p.toNat sz.toNat k.toNat nsz.toNat ∧
        RaScanMem0 F hp h0 h_out h_out vs2 R m2)
      (fun (k, _, ()) _ => sz.toNat - k.toNat) ?_ ?_
    · intro _ hLp
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vs_out, ra_loop2_init ho hp_ref hng hsz_eq, hml_open⟩
    rintro _ ⟨k, nsz, ⟨⟩⟩ m2 ⟨vs2, hi, hm2⟩ hLp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < sz.toNat := by assumption
          have hnsz_k := hi.nsz_k
          obtain ⟨hp3k_lt, hl2_lt, hl2_rp, hrl2_lt, hrl2_eqv, hneg_lt_lm, hrl2_lt_lm, hrl2_lt_va⟩ :=
            ra_loop2_lit_prep ho.hb hrepr_o hi hk_lt hp_blk
          have hk1 : (k + 1).toNat = k.toNat + 1 :=
            ra_bv32_add1_toNat (by have := sz.isLt; omega)
          have hnsz1 : (nsz + 1).toNat = nsz.toNat + 1 :=
            ra_bv32_add1_toNat (by have := sz.isLt; omega)
          have hoff3_div : ((p + 3#64 + BitVec.setWidth 64 k) * 4#64).toNat / 4 =
              p.toNat + 3 + k.toNat := by grind
          have hoff3_ar' :
              ((p + 3#64 + BitVec.setWidth 64 k) * 4#64).toNat / 4 < vs2.arena.length := by
            rw [hoff3_div]; exact hp3k_lt
          let l2 := vs2.arena[((p + 3#64 + BitVec.setWidth 64 k) * 4#64).toNat / 4]'hoff3_ar'
          have hl2_eq : vs2.arena[p.toNat + 3 + k.toNat]?.getD 0#32 = l2 := by
            dsimp only [l2]; rw [getElem_congr_idx _ _ hoff3_div,
              List.getElem?_eq_getElem hp3k_lt, Option.getD_some]
          have hl2_orig : vs2.arena[p.toNat + 3 + k.toNat]? = some l2 := by
            dsimp only [l2]; rw [getElem_congr_idx _ _ hoff3_div, List.getElem?_eq_getElem hp3k_lt]
          have hl2_div : (BitVec.setWidth 64 l2 * 4#64).toNat / 4 = l2.toNat := by grind
          have hl2_rp' : (BitVec.setWidth 64 l2 * 4#64).toNat / 4 < vs2.repr.length := by
            rw [hl2_div, ← hl2_eq]; exact hl2_rp
          let rl2 := vs2.repr[(BitVec.setWidth 64 l2 * 4#64).toNat / 4]'hl2_rp'
          have hrl2_eq : vs2.repr[l2.toNat]?.getD 0#32 = rl2 := by
            dsimp only [rl2]; rw [getElem_congr_idx _ _ hl2_div,
              List.getElem?_eq_getElem (by rw [← hl2_eq]; exact hl2_rp), Option.getD_some]
          have hrl2_lt' : rl2.toNat < 2 * h_out.cur_vars.toNat := by
            rw [← hrl2_eq, ← hl2_eq]; exact hrl2_lt
          have hrl2_eqv' : LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat := by
            rw [← hrl2_eq, ← hl2_eq]; exact hrl2_eqv
          have hneg_64 : (BitVec.setWidth 64 (rl2 ^^^ 1#32)).toNat = (rl2 ^^^ 1#32).toNat :=
            FC.bv32_setWidth64_toNat _
          have hneg_lm' : (BitVec.setWidth 64 (rl2 ^^^ 1#32)).toNat < vs2.lit_mark.length := by
            rw [hneg_64, ← hrl2_eq, ← hl2_eq]; exact hneg_lt_lm
          have hrl2_64 : (BitVec.setWidth 64 rl2).toNat = rl2.toNat := FC.bv32_setWidth64_toNat rl2
          have hrl2_lm' : (BitVec.setWidth 64 rl2).toNat < vs2.lit_mark.length := by
            rw [hrl2_64, ← hrl2_eq, ← hl2_eq]; exact hrl2_lt_lm
          have hrl2_va' : (BitVec.setWidth 64 rl2).toNat < vs2.values.length := by
            rw [hrl2_64, ← hrl2_eq, ← hl2_eq]; exact hrl2_lt_va
          have hrl2_at : vs2.repr[l2.toNat]'(by rw [← hl2_eq]; exact hl2_rp) = rl2 := by
            dsimp only [rl2]; exact (getElem_congr_idx _ _ hl2_div).symm
          have hidx_ar : (p.toNat + 3 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              p.toNat + 3 + k.toNat := by grind
          have hl2_at :
              vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                rw [hidx_ar]; exact hp3k_lt) = l2 := by
            dsimp only [l2]; exact getElem_congr_idx _ _ (hidx_ar.trans hoff3_div.symm)
          have hrl2_hc :
              vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                  rw [hl2_at, ← hl2_eq]; exact hl2_rp) = rl2 :=
            (getElem_congr_idx _ _ (congrArg BitVec.toNat hl2_at)).trans hrl2_at
          have hva_hc :
              vs2.values[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                  rw [hl2_at, ← hl2_eq]; exact hl2_rp)).toNat]'(by
                    rw [hrl2_hc, ← hrl2_64]; exact hrl2_va') =
              vs2.values[rl2.toNat]'(by rw [← hrl2_64]; exact hrl2_va') :=
            getElem_congr_idx _ _ (congrArg BitVec.toNat hrl2_hc)
          have hlm_neg_hc :
              vs2.lit_mark[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                  rw [hl2_at, ← hl2_eq]; exact hl2_rp) ^^^ 1#32).toNat]'(by
                    rw [hrl2_hc, ← hneg_64]; exact hneg_lm') =
              vs2.lit_mark[(rl2 ^^^ 1#32).toNat]'(by rw [← hneg_64]; exact hneg_lm') :=
            getElem_congr_idx _ _ (congrArg (fun x => (x ^^^ 1#32).toNat) hrl2_hc)
          have hlm_pos_hc :
              vs2.lit_mark[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                  rw [hl2_at, ← hl2_eq]; exact hl2_rp)).toNat]'(by
                    rw [hrl2_hc, ← hrl2_64]; exact hrl2_lm') =
              vs2.lit_mark[rl2.toNat]'(by rw [← hrl2_64]; exact hrl2_lm') :=
            getElem_congr_idx _ _ (congrArg BitVec.toNat hrl2_hc)
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- vals[rl2] > 0 -> taut = true
                exact ⟨vs2, ⟨hi.core, fun h => by cases h⟩, hm2⟩
            · ftactic =>
                -- ¬ (vals[rl2] > 0) ∧ lm[rl2 ^ 1] != 0 -> taut = true
                exact ⟨vs2, ⟨hi.core, fun h => by cases h⟩, hm2⟩
            · ftactic =>
                -- ¬ (vals[rl2] > 0) ∧ lm[rl2 ^ 1] == 0
                have hnsgt : ¬ BitVec.slt 0#32
                    (BitVec.signExtend 32 (vs2.values[rl2.toNat]?.getD 0#8)) := by
                  have hc_raw : (0#32).slt
                      (BitVec.signExtend 32
                        (vs2.values[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                          (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                            rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                              rw [hl2_at, ← hl2_eq]; exact hl2_rp)).toNat]'(by
                                rw [hrl2_hc, ← hrl2_64]; exact hrl2_va'))) = false := by
                    assumption
                  rw [hva_hc] at hc_raw
                  rw [List.getElem?_eq_getElem (by rw [← hrl2_64]; exact hrl2_va'),
                    Option.getD_some, hc_raw]
                  decide
                have hneg_z8 : vs2.lit_mark[rl2.toNat ^^^ 1]?.getD 0#8 = 0#8 := by
                  have hc_raw : BitVec.setWidth 32
                      (vs2.lit_mark[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                          rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                            rw [hl2_at, ← hl2_eq]; exact hl2_rp) ^^^ 1#32).toNat]'(by
                              rw [hrl2_hc, ← hneg_64]; exact hneg_lm')) =
                      BitVec.setWidth 32 (BitVec.setWidth 8 0#32) := by assumption
                  rw [hlm_neg_hc] at hc_raw
                  have h0 : BitVec.setWidth 32 (BitVec.setWidth 8 0#32) = 0#32 := by decide
                  have hc_z8 := ra_bv8_setWidth32_eq_zero (h0 ▸ hc_raw)
                  rw [getElem_congr_idx _ _ (ra_bv32_xor1_toNat rl2)] at hc_z8
                  rw [List.getElem?_eq_getElem (by
                    rw [← ra_bv32_xor1_toNat, ← hneg_64]; exact hneg_lm'), Option.getD_some]
                  exact hc_z8
                -- Inner join `Js_jn`: receives updated `nsz'`
                refine wp_join_group (ts := [i32])
                  (fun (nsz', ()) m2' => ∃ vs2',
                    RaLoop2Inv F_cur h_out vs_out vs2' p.toNat sz.toNat (k.toNat + 1)
                      nsz'.toNat ∧
                    RaScanMem0 F hp h0 h_out h_out vs2' R m2')
                  (fun _ ⟨nsz', ⟨⟩⟩ m2' ⟨vs2', hi', hm2'⟩ => by
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hk1]; omega
                      · ftactic => exact ⟨vs2', by rw [hk1]; exact hi', hm2'⟩)
                  (fun _ hJn => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      -- vals[rl2] == 0 ∧ lm[rl2] == 0: push rl2
                      have hpos_z8 : vs2.lit_mark[rl2.toNat]?.getD 0#8 = 0#8 := by
                        have hc_raw : BitVec.setWidth 32
                            (vs2.lit_mark[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) %
                              2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                                  rw [hl2_at, ← hl2_eq]; exact hl2_rp)).toNat]'(by
                                    rw [hrl2_hc, ← hrl2_64]; exact hrl2_lm')) =
                            BitVec.setWidth 32 (BitVec.setWidth 8 0#32) := by
                          assumption
                        rw [hlm_pos_hc] at hc_raw
                        have h0 : BitVec.setWidth 32 (BitVec.setWidth 8 0#32) =
                            0#32 := by decide
                        have hc_z8 := ra_bv8_setWidth32_eq_zero (h0 ▸ hc_raw)
                        rw [List.getElem?_eq_getElem (by
                          rw [← hrl2_64]; exact hrl2_lm'), Option.getD_some]
                        exact hc_z8
                      have hoff_n_div :
                          ((p + 3#64 + BitVec.setWidth 64 nsz) * 4#64).toNat / 4 =
                          p.toNat + 3 + nsz.toNat := by grind
                      have harl2 : vs2.arena.length = h_out.arena_cap.toNat :=
                        hi.core.len .arena (by decide)
                      have hoff_n_ar' :
                          ((p + 3#64 + BitVec.setWidth 64 nsz) * 4#64).toNat / 4 <
                          vs2.arena.length := by
                        rw [hoff_n_div, harl2]; omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i pklm pklm_h _ _ m2' pkar pkar_h _ hm2'_raw
                          let vs2' : ArrVals :=
                            { vs2 with
                              lit_mark := vs2.lit_mark.set rl2.toNat 1#8
                              arena := vs2.arena.set (p.toNat + 3 + nsz.toNat) rl2 }
                          have hpklm_eq : pklm = vs2'.lit_mark := by
                            dsimp only [vs2']; rw [pklm_h]
                            exact congrArg (fun x : BitVec 32 =>
                              vs2.lit_mark.set x.toNat 1#8) hrl2_at
                          have hpkar_eq : pkar = vs2'.arena := by
                            dsimp only [vs2']; rw [pkar_h, hoff_n_div]
                            exact congrArg (vs2.arena.set (p.toNat + 3 + nsz.toNat))
                              hrl2_at
                          have hi' := ra_push_step ho.hb hk_lt hi hp_blk hl2_orig
                            hrl2_lt' hrl2_eqv' hneg_z8 hpos_z8
                          refine ⟨vs2', by rw [hnsz1]; exact hi', ?_⟩
                          change RaScanMem0 F hp h0 h_out h_out vs2' R m2'
                          unfold RaScanMem0; dsimp only [vs2']; rw [ra_scanRest_eq]
                          rw [hpklm_eq, hpkar_eq] at hm2'_raw; framecalc using hm2'_raw
                  · ftactic =>
                      -- vals[rl2] == 0 ∧ lm[rl2] != 0: duplicate literal, skip
                      have hpos_nz8 : vs2.lit_mark[rl2.toNat]?.getD 0#8 ≠ 0#8 := by
                        have hc_raw : BitVec.setWidth 32
                            (vs2.lit_mark[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) %
                              2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                                  rw [hl2_at, ← hl2_eq]; exact hl2_rp)).toNat]'(by
                                    rw [hrl2_hc, ← hrl2_64]; exact hrl2_lm')) ≠
                            BitVec.setWidth 32 (BitVec.setWidth 8 0#32) := by
                          assumption
                        rw [hlm_pos_hc] at hc_raw
                        intro hz
                        have h0 : BitVec.setWidth 32 (BitVec.setWidth 8 0#32) =
                            0#32 := by decide
                        rw [h0] at hc_raw; apply hc_raw
                        rw [List.getElem?_eq_getElem (by
                          rw [← hrl2_64]; exact hrl2_lm'), Option.getD_some] at hz
                        rw [hz]; rfl
                      exact ⟨vs2, ra_loop2_dup_step ho.hb hi hk_lt hrl2_lt' hl2_orig
                        hrl2_eqv' hpos_nz8, hm2⟩
                  · ftactic =>
                      -- vals[rl2] < 0 (neither > 0 nor == 0): drop false literal
                      have hne0 : BitVec.signExtend 32 (vs2.values[rl2.toNat]?.getD 0#8) ≠
                          0#32 := by
                        have hc_raw : BitVec.signExtend 32
                            (vs2.values[(vs2.repr[(vs2.arena[(p.toNat + 3 + k.toNat) % 2 ^ 64 *
                              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                rw [hidx_ar]; exact hp3k_lt)).toNat]'(by
                                  rw [hl2_at, ← hl2_eq]; exact hl2_rp)).toNat]'(by
                                    rw [hrl2_hc, ← hrl2_64]; exact hrl2_va')) ≠
                            BitVec.signExtend 32 (BitVec.setWidth 8 0#32) := by assumption
                        rw [hva_hc,
                          show BitVec.signExtend 32 (BitVec.setWidth 8 0#32) = 0#32 from rfl]
                          at hc_raw
                        rwa [List.getElem?_eq_getElem (by rw [← hrl2_64]; exact hrl2_va'),
                          Option.getD_some]
                      exact ⟨vs2, ra_loop2_false_step ho.inv.core.witness
                        ho.inv.core.cur_level_zero hi hk_lt hrl2_lt' hl2_orig hrl2_eqv'
                        hnsgt hne0, hm2⟩
      · ftactic =>
          -- Loop 2 normal exit: k == sz, taut = false
          have hk_ge : ¬ k.toNat < sz.toNat := by assumption
          have hk_eq : k.toNat = sz.toNat := by have := hi.k_le; omega
          exact ⟨vs2, ⟨hi.core, fun _ j hj => hi.cov j (by omega)⟩, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
