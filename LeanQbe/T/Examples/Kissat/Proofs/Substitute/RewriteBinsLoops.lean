/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteBinsHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# Factored Loop & Branch WP Proofs for `kissat_substitute_binaries`
(`Proofs.Substitute.RewriteBinsLoops`)

Splits the binary-watch rewrite branch (`rb_bin_step`), the post-scan clear/trim/commit phase
(`rb_post_scan`), and the emit loop (`rb_emit_loop`) into standalone theorems so every declaration
remains compact and well within default Lean heartbeat limits (`set_option framecalc.check true`,
zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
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
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. `h0`-Anchored Spatial View & Common Helpers -/

/-- `6`-array + `rbScanRest` spatial predicate with `h0`-anchored array pointers so every array
step inside the scan/clear/trim loops matches syntactically without pointer chasing. -/
public abbrev RbScanMem0 (F : SubstExtraFrame) (hp : BitVec 64) (h0 h_out h1 : FullHdr)
    (vs1 : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ array (t := i8) h0.lit_mark vs1.lit_mark ⋆
  array (t := i32) h0.watch_vec vs1.watch_vec ⋆ array (t := i32) h0.repr vs1.repr ⋆
  array (t := i32) h0.watch_stk vs1.watch_stk ⋆ array (t := i32) h0.work_stk1 vs1.work_stk1 ⋆
  array (t := i32) h0.work_stk2 vs1.work_stk2 ⋆ ArrSet h_out rbScanRest vs1 ⋆ F hp h_out ⋆ R

public theorem rb_open_mem0 {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h0 h_out h1 : FullHdr} (hfr0 : DenseHdrFrame h0 h_out)
    (heq : RbHdrEq h_out h1) {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h1 substBinsArrs vs ⋆ F hp h1 ⋆ R) m) :
    RbScanMem0 F hp h0 h_out h1 vs R m := by
  have hm1 := rb_open_scan hF heq hm
  have hlm : h_out.lit_mark = h0.lit_mark := congrArg FullHdrCfg.lit_mark hfr0.cfg
  have hwv : h_out.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfr0.cfg
  have hrp : h_out.repr = h0.repr := congrArg FullHdrCfg.repr hfr0.cfg
  have hws : h_out.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfr0.cfg
  have hw1 : h_out.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr0.cfg
  have hw2 : h_out.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr0.cfg
  unfold RbScanOpen at hm1; unfold RbScanMem0
  rw [hlm, hwv, hrp, hws, hw1, hw2] at hm1; exact hm1

public theorem rb_close_mem0 {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h0 h_out h1 : FullHdr} (hfr0 : DenseHdrFrame h0 h_out)
    (heq : RbHdrEq h_out h1) {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RbScanMem0 F hp h0 h_out h1 vs R m) :
    (SubstMem hp h1 substBinsArrs vs ⋆ F hp h1 ⋆ R) m := by
  have hlm : h_out.lit_mark = h0.lit_mark := congrArg FullHdrCfg.lit_mark hfr0.cfg
  have hwv : h_out.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfr0.cfg
  have hrp : h_out.repr = h0.repr := congrArg FullHdrCfg.repr hfr0.cfg
  have hws : h_out.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfr0.cfg
  have hw1 : h_out.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr0.cfg
  have hw2 : h_out.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr0.cfg
  unfold RbScanMem0 at hm
  rw [← hlm, ← hwv, ← hrp, ← hws, ← hw1, ← hw2] at hm
  have hm1 := rb_close_scan hF heq hm
  exact hm1

private theorem rb_scanRest_eq {h_out : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {wv rp ws w1 w2 : List (BitVec 32)} :
    ArrSet h_out rbScanRest
      { vs with
        lit_mark := lm, watch_vec := wv, repr := rp, watch_stk := ws,
        work_stk1 := w1, work_stk2 := w2 } =
    ArrSet h_out rbScanRest vs :=
  rb_arrSet_scanRest_congr fun a _ hnot => by
    cases a <;> first | rfl | exact absurd (by decide) hnot

private theorem rb_wp_call {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost}
    {f : String} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    (P : Post bs) (hcall : Γ f as bs (vals args) m P X)
    (hcont : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (Expr.call f args k) m :=
  ⟨P, X, hcall, hcont, fun _ _ _ _ h => h⟩

private theorem rb_set_oom_inv {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hb : SubstHdrBounds h) (hlen : ArrLensOk h substBinsArrs vs)
    (hinv : SubstRewriteInvW F0 F_cur h vs) (oom : BitVec 64) :
    let h' := h.set_oom oom
    DenseHdrFrame h h' ∧ SubstHdrBounds h' ∧ ArrLensOk h' substBinsArrs vs ∧
    SubstRewriteInvW F0 F_cur h' vs := by
  have hfr : DenseHdrFrame h (h.set_oom oom) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb' : SubstHdrBounds (h.set_oom oom) :=
    substHdrBounds_of_denseFrame hfr { hb.dense with } hb
  have hlen' : ArrLensOk (h.set_oom oom) substBinsArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := h) (h' := h.set_oom oom) rfl]; exact hlen a ha
  have hinv' : SubstRewriteInvW F0 F_cur (h.set_oom oom) vs :=
    { core :=
        { witness := coreWitnessInv_congr_hdr (h₁ := h) (h₂ := h.set_oom oom)
            rfl rfl rfl rfl rfl rfl rfl hinv.core.witness
          cur_level_zero := hinv.core.cur_level_zero
          arena_nodup := hinv.core.arena_nodup
          dense_zero := hinv.core.dense_zero }
      lit_mark_zero := hinv.lit_mark_zero }
  exact ⟨hfr, hb', hlen', hinv'⟩

private theorem rb_set_oom_mem {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (oom : BitVec 64)
    (hm : (Eq ((h.set_oom oom).At hp) ⋆ ArrSet h substBinsArrs vs ⋆ F hp h ⋆ R) m) :
    (SubstMem hp (h.set_oom oom) substBinsArrs vs ⋆ F hp (h.set_oom oom) ⋆ R) m := by
  have hfr : DenseHdrFrame h (h.set_oom oom) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ha : ArrSet h substBinsArrs vs = ArrSet (h.set_oom oom) substBinsArrs vs :=
    ArrSet.congr_hdr rfl
  rw [ha, hF hp h (h.set_oom oom) hfr] at hm
  unfold SubstMem; framecalc using hm

/-! ## 2. Compact AST Abbreviations -/

public abbrev rOp1 {t u : Ty} (c : OpCode [t] [u]) (a : Arg Val t) : Op Val [u] :=
  { sig := [t], code := c, args := (a, ()) }

public abbrev rOp2 {t u : Ty} (c : OpCode [t, t] [u]) (a b : Arg Val t) : Op Val [u] :=
  { sig := [t, t], code := c, args := (a, b, ()) }

/-- Exact AST of the binary-watch branch (`(w0 & PW_BIN_FLAG) != 0u`) inside the inner scan loop. -/
public abbrev rbBinStepAst (hp nlits l p1 q pn : BitVec 64) (ovf : Bool)
    (rl w0 ot : BitVec 32) (p_rp p_lm p_ws p_w1 p_w2 : BitVec 64)
    (J1 : Cont [i64, .bool, i64, i64]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]])
    (fun _ => Blocks.cons (fun p_1 =>
      Expr.group (sig := [[i64, .bool, i64]])
        (fun _ => Blocks.cons (fun p_2 =>
          Expr.jump J1 (Arg.var p_2.1, Arg.var p_2.2.1, Arg.var p1, Arg.var p_2.2.2.1, ()))
          Blocks.nil)
        fun Js =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[i64, .bool]])
              (fun _ => Blocks.cons (fun p =>
                Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, Arg.var q, ())) Blocks.nil)
              fun Js =>
              Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p =>
              Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var l) (Arg.var p.1)) fun p =>
              Expr.jnz (Arg.var p.1)
                (Expr.group (sig := [[]])
                  (fun _ => Blocks.cons (fun _ =>
                    Expr.group (sig := [[i64, .bool]])
                      (fun _ => Blocks.cons (fun p =>
                        Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil)
                      fun Js =>
                      Expr.let_ (rOp2 (.xor i32) (Arg.var p_1.1) (Arg.imm 1)) fun p =>
                      Expr.let_ (rOp2 (.cmp .ne i32) (Arg.var rl) (Arg.var p.1)) fun p =>
                      Expr.jnz (Arg.var p.1)
                        (Expr.group (sig := [[i64, .bool]])
                          (fun _ => Blocks.cons (fun p =>
                            Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil)
                          fun Js =>
                          Expr.let_ (rOp1 (.zext 32 64) (Arg.var p_1.1)) fun p =>
                          Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p.1) (Arg.var nlits)) fun p =>
                          Expr.jnz (Arg.var p.1)
                            (Expr.group (sig := [[i64, .bool]])
                              (fun _ => Blocks.cons (fun p =>
                                Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil)
                              fun Js =>
                              Expr.let_ (rOp1 (.zext 32 64) (Arg.var p_1.1)) fun p =>
                              Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p.1)) fun p =>
                              Expr.load i8 (Arg.var p.1) fun ld =>
                              Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 2)) fun p =>
                              Expr.let_ (rOp1 (.zext 8 32) (Arg.var ld)) fun p_3 =>
                              Expr.let_ (rOp1 (.zext 8 32) (Arg.var p.1)) fun p =>
                              Expr.let_ (rOp2 (.and i32) (Arg.var p_3.1) (Arg.var p.1)) fun p =>
                              Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p_4 =>
                              Expr.let_ (rOp1 (.zext 8 32) (Arg.var p_4.1)) fun p_5 =>
                              Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var p.1) (Arg.var p_5.1)) fun p =>
                              Expr.jnz (Arg.var p.1)
                                (Expr.group (sig := [[i64, .bool]])
                                  (fun _ => Blocks.cons (fun p =>
                                    Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil)
                                  fun Js =>
                                  Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var pn) (Arg.var nlits))
                                    fun p =>
                                  Expr.jnz (Arg.var p.1)
                                    (Expr.let_ (rOp1 (.zext 32 64) (Arg.var p_1.1)) fun p =>
                                    Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p.1))
                                      fun p =>
                                    Expr.let_ (rOp1 (.zext 32 64) (Arg.var p_1.1)) fun p_6 =>
                                    Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p_6.1))
                                      fun p_7 =>
                                    Expr.load i8 (Arg.var p_7.1) fun ld =>
                                    Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 2)) fun p_8 =>
                                    Expr.let_ (rOp1 (.zext 8 32) (Arg.var ld)) fun p_9 =>
                                    Expr.let_ (rOp1 (.zext 8 32) (Arg.var p_8.1)) fun p_10 =>
                                    Expr.let_ (rOp2 (.or i32) (Arg.var p_9.1) (Arg.var p_10.1))
                                      fun p_11 =>
                                    Expr.let_ (rOp1 (.trunc 32 8) (Arg.var p_11.1)) fun p_12 =>
                                    Expr.store (Arg.var p_12.1) (Arg.var p.1)
                                      (Expr.let_ (rOp2 (.mul i64) (Arg.var pn) (Arg.imm 4))
                                        fun p =>
                                      Expr.let_ (rOp2 (.add i64) (Arg.var p_w1) (Arg.var p.1))
                                        fun p =>
                                      Expr.store (t := i32) (Arg.var rl) (Arg.var p.1)
                                        (Expr.let_ (rOp2 (.mul i64) (Arg.var pn) (Arg.imm 4))
                                          fun p =>
                                        Expr.let_ (rOp2 (.add i64) (Arg.var p_w2) (Arg.var p.1))
                                          fun p =>
                                        Expr.store (Arg.var p_1.1) (Arg.var p.1)
                                          (Expr.let_ (rOp2 (.add i64) (Arg.var pn) (Arg.imm 1))
                                            fun p =>
                                          Expr.jump Js.1 (Arg.var p.1, Arg.var ovf, ())))))
                                    (Expr.jump Js.1 (Arg.var pn, Arg.imm true, ())))
                                (Expr.jump Js.1 (Arg.var pn, Arg.var ovf, ())))
                            (Expr.jump Js.1 (Arg.var pn, Arg.imm true, ())))
                        (Expr.jump Js.1 (Arg.var pn, Arg.var ovf, ()))) Blocks.nil)
                  fun Js =>
                  Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p =>
                  Expr.load i64 (Arg.var p.1) fun ld =>
                  Expr.let_ (rOp2 (.cmp .ugt i64) (Arg.var ld) (Arg.imm 0)) fun p =>
                  Expr.jnz (Arg.var p.1)
                    (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p =>
                    Expr.load i64 (Arg.var p.1) fun ld =>
                    Expr.let_ (rOp2 (.sub i64) (Arg.var ld) (Arg.imm 1)) fun p =>
                    Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p_3 =>
                    Expr.store (Arg.var p.1) (Arg.var p_3.1) (Expr.jump Js.1 ()))
                    (Expr.jump Js.1 ()))
                (Expr.jump Js.1 (Arg.var pn, Arg.var ovf, ()))) Blocks.nil)
          fun Js_1 =>
          Expr.let_ (rOp1 (.trunc 64 32) (Arg.var l)) fun p_2 =>
          Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var rl) (Arg.var p_2.1)) fun p_3 =>
          Expr.jnz (Arg.var p_3.1)
            (Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var p_1.1) (Arg.var ot)) fun p_4 =>
            Expr.jnz (Arg.var p_4.1)
              (Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun p =>
                  Expr.jump Js.1 (Arg.var pn, Arg.var ovf, Arg.var p.1, ())) Blocks.nil)
                fun Js =>
                Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p_5 =>
                Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p_5.1)) fun p_6 =>
                Expr.load i8 (Arg.var p_6.1) fun ld =>
                Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 1)) fun p_7 =>
                Expr.let_ (rOp1 (.zext 8 32) (Arg.var ld)) fun p_8 =>
                Expr.let_ (rOp1 (.zext 8 32) (Arg.var p_7.1)) fun p_9 =>
                Expr.let_ (rOp2 (.and i32) (Arg.var p_8.1) (Arg.var p_9.1)) fun p_10 =>
                Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p_11 =>
                Expr.let_ (rOp1 (.zext 8 32) (Arg.var p_11.1)) fun p_12 =>
                Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var p_10.1) (Arg.var p_12.1)) fun p_13 =>
                Expr.jnz (Arg.var p_13.1)
                  (Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p_14 =>
                  Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p_14.1)) fun p_15 =>
                  Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p_16 =>
                  Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p_16.1)) fun p_17 =>
                  Expr.load i8 (Arg.var p_17.1) fun ld =>
                  Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 1)) fun p_18 =>
                  Expr.let_ (rOp1 (.zext 8 32) (Arg.var ld)) fun p_19 =>
                  Expr.let_ (rOp1 (.zext 8 32) (Arg.var p_18.1)) fun p_20 =>
                  Expr.let_ (rOp2 (.or i32) (Arg.var p_19.1) (Arg.var p_20.1)) fun p_21 =>
                  Expr.let_ (rOp1 (.trunc 32 8) (Arg.var p_21.1)) fun p_22 =>
                  Expr.store (Arg.var p_22.1) (Arg.var p_15.1)
                    (Expr.let_ (rOp2 (.mul i64) (Arg.var q) (Arg.imm 4)) fun p_23 =>
                    Expr.let_ (rOp2 (.add i64) (Arg.var p_ws) (Arg.var p_23.1)) fun p_24 =>
                    Expr.store (t := i32) (Arg.var w0) (Arg.var p_24.1)
                      (Expr.let_ (rOp2 (.add i64) (Arg.var q) (Arg.imm 1)) fun p =>
                      Expr.jump Js.1 (Arg.var p.1, ()))))
                  (Expr.group (sig := [[]])
                    (fun _ => Blocks.cons (fun _ => Expr.jump Js.1 (Arg.var q, ())) Blocks.nil)
                    fun Js =>
                    Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p =>
                    Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var l) (Arg.var p.1)) fun p =>
                    Expr.jnz (Arg.var p.1)
                      (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p =>
                      Expr.load i64 (Arg.var p.1) fun ld =>
                      Expr.let_ (rOp2 (.cmp .ugt i64) (Arg.var ld) (Arg.imm 0)) fun p =>
                      Expr.jnz (Arg.var p.1)
                        (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p =>
                        Expr.load i64 (Arg.var p.1) fun ld =>
                        Expr.let_ (rOp2 (.sub i64) (Arg.var ld) (Arg.imm 1)) fun p =>
                        Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p_14 =>
                        Expr.store (Arg.var p.1) (Arg.var p_14.1) (Expr.jump Js.1 ()))
                        (Expr.jump Js.1 ()))
                      (Expr.jump Js.1 ())))
              (Expr.jump Js_1.1 ()))
            (Expr.jump Js_1.1 ())) Blocks.nil)
    fun Js =>
    Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p_1 =>
    Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p_1.1) (Arg.var nlits)) fun p_2 =>
    Expr.jnz (Arg.var p_2.1)
      (Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p =>
      Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
      Expr.let_ (rOp2 (.add i64) (Arg.var p_rp) (Arg.var p.1)) fun p =>
      Expr.load i32 (Arg.var p.1) fun ld => Expr.jump Js.1 (Arg.var ld, ()))
      (Expr.jump Js.1 (Arg.var ot, ()))

/-- Exact AST of the `c < pn` emit loop (assigning rewritten units and adding rewritten binaries)
at the end of each outer watch-slice rewrite iteration. -/
public abbrev rbEmitLoopAst (hp l pn p_w1 p_w2 : BitVec 64) (J : Cont [i64]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun p =>
      Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p.1) (Arg.var pn)) fun p_7 =>
      Expr.jnz (Arg.var p_7.1)
        (Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            Expr.let_ (rOp2 (.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
            Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil)
          fun Js =>
          Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p_8 =>
          Expr.let_ (rOp2 (.add i64) (Arg.var p_w1) (Arg.var p_8.1)) fun p_9 =>
          Expr.load i32 (Arg.var p_9.1) fun ld =>
          Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p_10 =>
          Expr.let_ (rOp2 (.add i64) (Arg.var p_w2) (Arg.var p_10.1)) fun p_11 =>
          Expr.load i32 (Arg.var p_11.1) fun ld_1 =>
          Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var ld) (Arg.var ld_1)) fun p_12 =>
          Expr.jnz (Arg.var p_12.1)
            (Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
            Expr.let_ (rOp2 (.add i64) (Arg.var p_w1) (Arg.var p.1)) fun p =>
            Expr.load i32 (Arg.var p.1) fun ld =>
            Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
              (Arg.var hp, Arg.var ld, ()) fun p =>
            Expr.jnz (Arg.var p.1) (Expr.jump Js.1 ()) (Expr.ret (Arg.imm false, ())))
            (Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p_13 =>
            Expr.let_ (rOp2 (.add i64) (Arg.var p_w1) (Arg.var p_13.1)) fun p_14 =>
            Expr.load i32 (Arg.var p_14.1) fun ld =>
            Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
            Expr.let_ (rOp2 (.add i64) (Arg.var p_w2) (Arg.var p.1)) fun p =>
            Expr.load i32 (Arg.var p.1) fun ld_2 =>
            Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
              (Arg.var hp, Arg.var ld, Arg.var ld_2, ()) fun p =>
            Expr.let_ (rOp2 (.cmp .eq i64) (Arg.var p.1) (Arg.imm 20)) fun p_15 =>
            Expr.jnz (Arg.var p_15.1) (Expr.ret (Arg.imm false, ()))
              (Expr.group (sig := [[]])
                (fun _ => Blocks.cons (fun _ =>
                  Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p =>
                  Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1)
                    (Expr.ret (Arg.imm true, ()))) Blocks.nil)
                fun Js_1 =>
                Expr.let_ (rOp2 (.cmp .eq i64) (Arg.var p.1) (Arg.imm 2)) fun p =>
                Expr.jnz (Arg.var p.1) (Expr.jump Js_1.1 ())
                  (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p =>
                  Expr.load i64 (Arg.var p.1) fun ld =>
                  Expr.let_ (rOp2 (.cmp .ne i64) (Arg.var ld) (Arg.imm 0)) fun p =>
                  Expr.jnz (Arg.var p.1) (Expr.jump Js_1.1 ()) (Expr.jump Js.1 ())))))
        (Expr.let_ (rOp2 (.add i64) (Arg.var l) (Arg.imm 1)) fun p =>
        Expr.jump J (Arg.var p.1, ()))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, ())

/-- Exact AST of the post-scan phase (`p >= end`): clear1, clear2, trim, watch-size/wusable
commit, `ovf` OOM check, and `rbEmitLoopAst`. -/
public abbrev rbPostScanAst (hp l off_bv end_bv q pn : BitVec 64) (ovf : Bool)
    (p_lm p_wv p_ws p_w1 p_w2 : BitVec 64) (J : Cont [i64]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun p =>
      Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p.1) (Arg.var q)) fun p_1 =>
      Expr.jnz (Arg.var p_1.1)
        (Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            Expr.let_ (rOp2 (.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
            Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil)
          fun Js =>
          Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p_2 =>
          Expr.let_ (rOp2 (.add i64) (Arg.var p_ws) (Arg.var p_2.1)) fun p_3 =>
          Expr.load i32 (Arg.var p_3.1) fun ld =>
          Expr.let_ (rOp2 (.and i32) (Arg.var ld) (Arg.imm 2147483648)) fun p_4 =>
          Expr.let_ (rOp2 (.cmp .ne i32) (Arg.var p_4.1) (Arg.imm 0)) fun p_5 =>
          Expr.jnz (Arg.var p_5.1)
            (Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
            Expr.let_ (rOp2 (.add i64) (Arg.var p_ws) (Arg.var p.1)) fun p =>
            Expr.load i32 (Arg.var p.1) fun ld =>
            Expr.let_ (rOp2 (.and i32) (Arg.var ld) (Arg.imm 2147483647)) fun p =>
            Expr.let_ (rOp1 (.zext 32 64) (Arg.var p.1)) fun p =>
            Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p.1)) fun p =>
            Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p_6 =>
            Expr.store (Arg.var p_6.1) (Arg.var p.1) (Expr.jump Js.1 ()))
            (Expr.jump Js.1 ()))
        (Expr.group (sig := [[i64]])
          (fun Js => Blocks.cons (fun p =>
            Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p.1) (Arg.var pn)) fun p_2 =>
            Expr.jnz (Arg.var p_2.1)
              (Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p_3 =>
              Expr.let_ (rOp2 (.add i64) (Arg.var p_w2) (Arg.var p_3.1)) fun p_4 =>
              Expr.load i32 (Arg.var p_4.1) fun ld =>
              Expr.let_ (rOp1 (.zext 32 64) (Arg.var ld)) fun p_5 =>
              Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p_5.1)) fun p_6 =>
              Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p_7 =>
              Expr.store (Arg.var p_7.1) (Arg.var p_6.1)
                (Expr.let_ (rOp2 (.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
                Expr.jump Js.1 (Arg.var p.1, ())))
              (Expr.group (sig := [[i64]])
                (fun Js => Blocks.cons (fun p =>
                  Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p.1) (Arg.var end_bv)) fun p_3 =>
                  Expr.jnz (Arg.var p_3.1)
                    (Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p_4 =>
                    Expr.let_ (rOp2 (.add i64) (Arg.var p_ws) (Arg.var p_4.1)) fun p_5 =>
                    Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_5.1)
                      (Expr.let_ (rOp2 (.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
                      Expr.jump Js.1 (Arg.var p.1, ())))
                    (Expr.let_ (rOp1 (.sext 32 64) (Arg.imm 1)) fun p =>
                    Expr.let_ (rOp2 (.shl i64) (Arg.var l) (Arg.var p.1)) fun p =>
                    Expr.let_ (rOp2 (.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
                    Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
                    Expr.let_ (rOp2 (.add i64) (Arg.var p_wv) (Arg.var p.1)) fun p =>
                    Expr.let_ (rOp2 (.sub i64) (Arg.var q) (Arg.var off_bv)) fun p_4 =>
                    Expr.let_ (rOp1 (.trunc 64 32) (Arg.var p_4.1)) fun p_5 =>
                    Expr.store (Arg.var p_5.1) (Arg.var p.1)
                      (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 464)) fun p =>
                      Expr.load i64 (Arg.var p.1) fun ld =>
                      Expr.let_ (rOp2 (.sub i64) (Arg.var end_bv) (Arg.var q)) fun p =>
                      Expr.let_ (rOp2 (.add i64) (Arg.var ld) (Arg.var p.1)) fun p =>
                      Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 464)) fun p_6 =>
                      Expr.store (Arg.var p.1) (Arg.var p_6.1)
                        (Expr.jnz (Arg.var ovf)
                          (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p =>
                          Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1)
                            (Expr.ret (Arg.imm true, ())))
                          (rbEmitLoopAst hp l pn p_w1 p_w2 J))))) Blocks.nil)
                fun Js => Expr.jump Js.1 (Arg.var q, ()))) Blocks.nil)
          fun Js => Expr.jump Js.1 (Arg.imm 0, ()))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.var off_bv, ())

/-! ## 3. Binary-Watch Branch WP Proof (`rb_bin_step`) -/

/-- WP proof for the binary-watch case (`(w0 & PW_BIN_FLAG) != 0u`) inside the inner scan loop. -/
public theorem rb_bin_step {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp l p q pn : BitVec 64} {ovf : Bool}
    {rl w0 : BitVec 32} {h0 h_out h1 : FullHdr} {vs0 vs_out vs1 : ArrVals}
    {R : Mem 64 → Prop} {m1 : Mem 64} {J1 : Cont [i64, .bool, i64, i64]}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l.toNat)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l.toNat (watchOff vs_out.watch_vec l.toNat)
      (watchSize vs_out.watch_vec l.toNat) pn.toNat p.toNat q.toNat)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat)
    (hp_lt : p.toNat < watchOff vs_out.watch_vec l.toNat + watchSize vs_out.watch_vec l.toNat)
    (hend_le : watchOff vs_out.watch_vec l.toNat + watchSize vs_out.watch_vec l.toNat ≤
      h_out.wcap.toNat)
    (hrl_eq : vs_out.repr[l.toNat]?.getD 0#32 = rl)
    (hw0_eq : vs_out.watch_stk[p.toNat]? = some w0)
    (hfl_ne : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hm1 : RbScanMem0 F hp h0 h_out h1 vs1 R m1)
    (hJ1 : ∀ pn' ovf' q' m2,
      (∃ h2 vs2,
        RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat (watchOff vs_out.watch_vec l.toNat)
          (watchSize vs_out.watch_vec l.toNat) pn'.toNat (p + 1).toNat q'.toNat ∧
        RbScanMem0 F hp h0 h_out h2 vs2 R m2) →
      J1 (pn', ovf', p + 1, q', ()) m2) :
    wp Γ Q X (rbBinStepAst hp (h0.cur_vars <<< (1 : Nat)) l (p + 1) q pn ovf rl w0
      (w0 &&& 0x7FFFFFFF#32) h0.repr h0.lit_mark h0.watch_stk h0.work_stk1 h0.work_stk2 J1) m1 := by
  have hcv_out : h_out.cur_vars = h0.cur_vars := ho.fr.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv_out]; exact ho.hb.dense.max_vars_lt
  have hwc_out : h_out.wcap.toNat < 2 * dimacsBound := ho.hb.dense.wcap_lt
  have hcv_le_o : h_out.cur_vars.toNat ≤ h_out.max_vars.toNat := ho.hb.dense.cur_vars_le
  unfold dimacsBound at hmx0 hwc_out
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcv_out, ← hmv_out]; exact hcv_le_o
  have hnlits : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
    rb_u64_shl1_toNat h0.cur_vars (by omega)
  have hl_lt_o : l.toNat < 2 * h_out.cur_vars.toNat := by rw [hcv_out]; exact hl_lt
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have hwsl1 : vs1.watch_stk.length = h_out.wcap.toNat := by
    rw [← hwc1]; exact hin.len .watch_stk (by decide)
  have hlml1 : vs1.lit_mark.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .lit_mark (by decide)
  have hrpl1 : vs1.repr.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .repr (by decide)
  have hws1l1 : vs1.work_stk1.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .work_stk1 (by decide)
  have hws2l1 : vs1.work_stk2.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .work_stk2 (by decide)
  have hq_lo := hin.q_lo; have hqp := hin.qp
  have hp_wcap : p.toNat < h_out.wcap.toNat := Nat.lt_of_lt_of_le hp_lt hend_le
  have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat (by omega)
  obtain ⟨hne_ff, hot_lt, hrot_lt, hrl_lt, hent_bin, hent_sub, hrem_p1⟩ :=
    rb_bin_prep ho hin hl_lt_o hp_lt hw0_eq hfl_ne
  let ot := w0 &&& 0x7FFFFFFF#32
  have hot_rp : ot.toNat < vs1.repr.length := by rw [hrpl1]; dsimp only [ot]; omega
  have hot_lm : ot.toNat < vs1.lit_mark.length := by rw [hlml1]; dsimp only [ot]; omega
  have hot_zext : (BitVec.setWidth 64 ot).toNat = ot.toNat := FC.bv32_setWidth64_toNat ot
  have hot_div : (BitVec.setWidth 64 ot * 4#64).toNat / 4 = ot.toNat := by
    rw [bv64_mul4_div4 _ (by rw [hot_zext]; omega), hot_zext]
  let rot := vs1.repr[ot.toNat]'hot_rp
  have hrot_get : vs1.repr[ot.toNat]?.getD 0#32 = rot := by
    rw [List.getElem?_eq_getElem hot_rp, Option.getD_some]
  rw [hrot_get] at hrot_lt hent_sub
  rw [hrl_eq] at hrl_lt hent_sub
  have hrot_lm : rot.toNat < vs1.lit_mark.length := by rw [hlml1]; omega
  have hrot_zext : (BitVec.setWidth 64 rot).toNat = rot.toNat := FC.bv32_setWidth64_toNat rot
  unfold rbBinStepAst
  refine wp_join_group (ts := [i32])
    (fun (rot_v, ()) m_r => rot_v = rot ∧ RbScanMem0 F hp h0 h_out h1 vs1 R m_r)
    (fun _ ⟨rot_v, ⟨⟩⟩ m_r ⟨hrot_v, hm_r⟩ => ?_)
    (fun _ hJrot => ?_)
  · subst hrot_v
    rw [Blocks.get_here]; dsimp only
    refine wp_join_group (ts := [i64, .bool, i64])
      (fun (pn', ovf', q', ()) m2 => ∃ h2 vs2,
        RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat (watchOff vs_out.watch_vec l.toNat)
          (watchSize vs_out.watch_vec l.toNat) pn'.toNat (p + 1).toNat q'.toNat ∧
        RbScanMem0 F hp h0 h_out h2 vs2 R m2)
      (fun _ ⟨pn', ovf', q', ⟨⟩⟩ m2 hpost => by
        rw [Blocks.get_here]; dsimp only
        sym => fsteps_nogrp; ftactic => exact hpost)
      (fun _ hBin => ?_)
    refine wp_join0 (fun m_e => RbScanMem0 F hp h0 h_out h1 vs1 R m_e)
      (fun _ m_e hm_e => ?_) (fun _ hElse => ?_)
    · -- Else branch: rl != l || rot != ot
      rw [Blocks.get_here]; dsimp only
      refine wp_join_group (ts := [i64, .bool])
        (fun (pn', ovf', ()) m2 => ∃ h2 vs2,
          RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat (watchOff vs_out.watch_vec l.toNat)
            (watchSize vs_out.watch_vec l.toNat) pn'.toNat (p + 1).toNat q.toNat ∧
          RbScanMem0 F hp h0 h_out h2 vs2 R m2)
        (fun _ ⟨pn', ovf', ⟨⟩⟩ m2 hpost => by
          rw [Blocks.get_here]; dsimp only
          sym => fsteps_nogrp; ftactic => exact hpost)
        (fun _ hLc => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join0
              (fun m_nb => ∃ nb' : BitVec 64,
                RbScanMem0 F hp h0 h_out (h1.set_num_binary nb') vs1 R m_nb)
              (fun _ m_nb ⟨nb', hm_nb⟩ => ?_) (fun _ hNb => ?_)
            · rw [Blocks.get_here]; dsimp only
              have hin2 : RbInner1Pure F_cur h_out (h1.set_num_binary nb') vs_out vs1 l.toNat
                  (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                  pn.toNat (p + 1).toNat q.toNat := by
                rw [hp1]; exact rb_bin_nb_step hin hp_lt hrem_p1
              refine wp_join_group (ts := [i64, .bool])
                (fun (pn', ovf', ()) m2 => ∃ h2 vs2,
                  RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat
                    (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                    pn'.toNat (p + 1).toNat q.toNat ∧ RbScanMem0 F hp h0 h_out h2 vs2 R m2)
                (fun _ ⟨pn', ovf', ⟨⟩⟩ m2 hpost => by
                  rw [Blocks.get_here]; dsimp only
                  sym => fsteps_nogrp; ftactic => exact hpost)
                (fun _ hSc => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_group (ts := [i64, .bool])
                      (fun (pn', ovf', ()) m2 => ∃ h2 vs2,
                        RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat
                          (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                          pn'.toNat (p + 1).toNat q.toNat ∧ RbScanMem0 F hp h0 h_out h2 vs2 R m2)
                      (fun _ ⟨pn', ovf', ⟨⟩⟩ m2 hpost => by
                        rw [Blocks.get_here]; dsimp only
                        sym => fsteps_nogrp; ftactic => exact hpost)
                      (fun _ hRot2 => ?_)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [i64, .bool])
                          (fun (pn', ovf', ()) m2 => ∃ h2 vs2,
                            RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat
                              (watchOff vs_out.watch_vec l.toNat)
                              (watchSize vs_out.watch_vec l.toNat)
                              pn'.toNat (p + 1).toNat q.toNat ∧
                            RbScanMem0 F hp h0 h_out h2 vs2 R m2)
                          (fun _ ⟨pn', ovf', ⟨⟩⟩ m2 hpost => by
                            rw [Blocks.get_here]; dsimp only
                            sym => fsteps_nogrp; ftactic => exact hpost)
                          (fun _ hLm => ?_)
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_join_group (ts := [i64, .bool])
                                (fun (pn', ovf', ()) m2 => ∃ h2 vs2,
                                  RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat
                                    (watchOff vs_out.watch_vec l.toNat)
                                    (watchSize vs_out.watch_vec l.toNat)
                                    pn'.toNat (p + 1).toNat q.toNat ∧
                                  RbScanMem0 F hp h0 h_out h2 vs2 R m2)
                                (fun _ ⟨pn', ovf', ⟨⟩⟩ m2 hpost => by
                                  rw [Blocks.get_here]; dsimp only
                                  sym => fsteps_nogrp; ftactic => exact hpost)
                                (fun _ hPn => ?_)
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hpn_lt_bv :
                                        pn.toNat < (h0.cur_vars <<< (1 : Nat)).toNat := by
                                      assumption
                                    have hpn_lt : pn.toNat < 2 * h_out.cur_vars.toNat := by
                                      rw [hnlits] at hpn_lt_bv; rw [hcv_out]; exact hpn_lt_bv
                                    have hpn1 : (pn + 1).toNat = pn.toNat + 1 :=
                                      bv64_add1_toNat (by rw [hcv_out] at hpn_lt; omega)
                                    have hpn_w1 : pn.toNat < vs1.work_stk1.length := by
                                      rw [hws1l1]; omega
                                    have hpn_w2 : pn.toNat < vs1.work_stk2.length := by
                                      rw [hws2l1]; omega
                                    have hpn_div : (pn * 4#64).toNat / 4 = pn.toNat :=
                                      bv64_mul4_div4 pn (by rw [hcv_out] at hpn_lt; omega)
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        rename_i pk1 pk1_h _ _ _ pk2 pk2_h _ _ _ pk3 pk3_h _ hm_push
                                        have hlm_or :
                                            BitVec.setWidth 8 (BitVec.setWidth 32
                                              (vs1.lit_mark[rot.toNat]'hrot_lm) ||| 2#32) =
                                            vs1.lit_mark[rot.toNat]?.getD 0#8 ||| 2#8 := by
                                          rw [List.getElem?_eq_getElem hrot_lm, Option.getD_some,
                                            rb_bv8_trunc_or2]
                                        let lm' := vs1.lit_mark.set rot.toNat
                                          (vs1.lit_mark[rot.toNat]?.getD 0#8 ||| 2#8)
                                        let ws1' := vs1.work_stk1.set pn.toNat rl
                                        let ws2' := vs1.work_stk2.set pn.toNat rot
                                        refine ⟨h1.set_num_binary nb',
                                          { vs1 with
                                            lit_mark := lm', work_stk1 := ws1', work_stk2 := ws2' },
                                          ?_, ?_⟩
                                        · rw [hpn1, hp1]
                                          exact rb_bin_push_step ho.hb hin hp_lt hpn_lt hrl_lt
                                            hrot_lt hent_sub hrem_p1
                                        · rw [pk1_h, pk2_h, pk3_h, hpn_div] at hm_push
                                          rw [rb_scanRest_eq]
                                          dsimp only [lm', ws1', ws2']
                                          rw [← hlm_or]; dsimp only [rot, ot]
                                          framecalc using hm_push
                                · ftactic => exact ⟨_, vs1, hin2, hm_nb⟩
                          · ftactic => exact ⟨_, vs1, hin2, hm_nb⟩
                · ftactic => exact ⟨_, vs1, hin2, hm_nb⟩
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hm_nb'
                    exact ⟨h1.num_binary - 1#64, by framecalc using hm_nb'⟩
                · ftactic =>
                    exact ⟨h1.num_binary, by
                      have : h1.set_num_binary h1.num_binary = h1 := by cases h1; rfl
                      rw [this]; exact hm_e⟩
        · ftactic =>
            exact ⟨h1.set_num_binary h1.num_binary, vs1, by
              rw [hp1]; exact rb_bin_nb_step hin hp_lt hrem_p1, by
                have : h1.set_num_binary h1.num_binary = h1 := by cases h1; rfl
                rw [this]; exact hm_e⟩
    · -- Then branch: rl == l && rot == ot
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_group (ts := [i64])
              (fun (q', ()) m2 => ∃ h2 vs2,
                RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat
                  (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                  pn.toNat (p + 1).toNat q'.toNat ∧ RbScanMem0 F hp h0 h_out h2 vs2 R m2)
              (fun _ ⟨q', ⟨⟩⟩ m2 hpost => by
                rw [Blocks.get_here]; dsimp only
                sym => fsteps_nogrp; ftactic => exact hpost)
              (fun _ hTh => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hq1 : (q + 1).toNat = q.toNat + 1 := bv64_add1_toNat (by omega)
                  have hq_wstk : q.toNat < vs1.watch_stk.length := by rw [hwsl1]; omega
                  have hq_div : (q * 4#64).toNat / 4 = q.toNat := bv64_mul4_div4 q (by omega)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i pk1 pk1_h _ _ _ pk2 pk2_h _ hm_keep
                      have hlm_or1 : BitVec.setWidth 8 (BitVec.setWidth 32
                          (vs1.lit_mark[ot.toNat]'hot_lm) ||| 1#32) =
                          vs1.lit_mark[ot.toNat]?.getD 0#8 ||| 1#8 := by
                        rw [List.getElem?_eq_getElem hot_lm, Option.getD_some, rb_bv8_trunc_or1]
                      let lm' := vs1.lit_mark.set ot.toNat
                        (vs1.lit_mark[ot.toNat]?.getD 0#8 ||| 1#8)
                      let ws' := vs1.watch_stk.set q.toNat w0
                      refine ⟨h1, { vs1 with lit_mark := lm', watch_stk := ws' }, ?_, ?_⟩
                      · rw [hp1, hq1]
                        exact rb_bin_keep_step ho.hb hin rfl hp_lt hend_le hfl_ne hne_ff hot_lt
                          hent_bin hrem_p1
                      · rw [pk1_h, pk2_h, hq_div] at hm_keep
                        rw [rb_scanRest_eq]
                        dsimp only [lm', ws']; rw [← hlm_or1]; dsimp only [ot]
                        framecalc using hm_keep
              · ftactic =>
                  refine wp_join0
                    (fun m_nb => ∃ nb' : BitVec 64,
                      RbScanMem0 F hp h0 h_out (h1.set_num_binary nb') vs1 R m_nb)
                    (fun _ m_nb ⟨nb', hm_nb⟩ => by
                      rw [Blocks.get_here]; dsimp only
                      sym => fsteps_nogrp
                             ftactic =>
                               exact ⟨h1.set_num_binary nb', vs1, by
                                 rw [hp1]; exact rb_bin_nb_step hin hp_lt hrem_p1, hm_nb⟩)
                    (fun _ hT3 => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i hm_nb'
                            exact ⟨h1.num_binary - 1#64, by framecalc using hm_nb'⟩
                        · ftactic =>
                            exact ⟨h1.num_binary, by
                              have : h1.set_num_binary h1.num_binary = h1 := by cases h1; rfl
                              rw [this]; exact hm_r⟩
                        · ftactic =>
                            exact ⟨h1.num_binary, by
                              have : h1.set_num_binary h1.num_binary = h1 := by cases h1; rfl
                              rw [this]; exact hm_r⟩)
        · ftactic => exact hm_r
        · ftactic => exact hm_r
  · -- Join provider for rot
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨rfl, hm1⟩

/-! ## 4. Emit Loop WP Proof (`rb_emit_loop`) -/

/-- WP proof for the `c < pn` emit loop calling `kissat_assign_unit` and
`kissat_new_binary_clause`. -/
public theorem rb_emit_loop {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost}
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substBinsArrs F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinSpecWith substBinsArrs F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp l pn : BitVec 64}
    {h0 h_out h4 : FullHdr} {vs0 vs_out vs4 : ArrVals} {R : Mem 64 → Prop} {m4 : Mem 64}
    {J : Cont [i64]}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l.toNat)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat)
    (hpn_le : pn.toNat ≤ 2 * h_out.cur_vars.toNat)
    (hpa4 : RbPaOk F_cur h_out vs4 pn.toNat)
    (he0 : RbEmitPure F0 F_cur h0 h4 vs0 vs4 vs4 pn.toNat 0)
    (hm4 : (SubstMem hp h4 substBinsArrs vs4 ⋆ F hp h4 ⋆ R) m4)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substBinsArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      vs'.arena = vs0.arena → ReprEquiv F_cur h'.cur_vars.toNat vs'.repr →
      (ok = false → F0.Unsat) → (SubstMem hp h' substBinsArrs vs' ⋆ F hp h' ⋆ R) m' →
      Q (ok, ()) m')
    (hJ : ∀ h5 vs5 m5,
      RbOuterPure F0 F_cur h0 h5 vs0 vs5 (l + 1).toNat →
      (SubstMem hp h5 substBinsArrs vs5 ⋆ F hp h5 ⋆ R) m5 →
      J (l + 1, ()) m5) :
    wp Γ Q X (rbEmitLoopAst hp l pn h0.work_stk1 h0.work_stk2 J) m4 := by
  have hcv_out : h_out.cur_vars = h0.cur_vars := ho.fr.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv_out]; exact ho.hb.dense.max_vars_lt
  have hcv_le_o : h_out.cur_vars.toNat ≤ h_out.max_vars.toNat := ho.hb.dense.cur_vars_le
  unfold dimacsBound at hmx0
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcv_out, ← hmv_out]; exact hcv_le_o
  have hcv_o_lt : h_out.cur_vars.toNat < 2 * 2 ^ 28 := by rw [hcv_out]; omega
  have hl1 : (l + 1).toNat = l.toNat + 1 := bv64_add1_toNat (by omega)
  unfold rbEmitLoopAst
  refine wp_loop_inv (ts := [i64])
    (fun (ci4, ()) m5 => ∃ h5 vs5,
      RbEmitPure F0 F_cur h0 h5 vs0 vs4 vs5 pn.toNat ci4.toNat ∧
      (SubstMem hp h5 substBinsArrs vs5 ⋆ F hp h5 ⋆ R) m5)
    (fun (ci4, ()) _ => pn.toNat - ci4.toNat) ?_ ?_
  · intro _ hJ4
    sym => fsteps_nogrp; ftactic => exact ⟨h4, vs4, he0, hm4⟩
  rintro _ ⟨ci4, ⟨⟩⟩ m5 ⟨h5, vs5, he, hm5⟩ hJ4
  have hcv5 : h5.cur_vars = h0.cur_vars := he.fr.cur_vars
  have hmv5 : h5.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars he.fr.cfg
  have hw1_p5 : h5.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 he.fr.cfg
  have hw2_p5 : h5.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 he.fr.cfg
  have hws1l5 : vs5.work_stk1.length = 2 * h0.max_vars.toNat := by
    rw [← hmv5]; exact he.len .work_stk1 (by decide)
  have hws2l5 : vs5.work_stk2.length = 2 * h0.max_vars.toNat := by
    rw [← hmv5]; exact he.len .work_stk2 (by decide)
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hci_lt : ci4.toNat < pn.toNat := by assumption
        have hci1 : (ci4 + 1).toNat = ci4.toNat + 1 := bv64_add1_toNat (by omega)
        have hci_div : (ci4 * 4#64).toNat / 4 = ci4.toNat := bv64_mul4_div4 ci4 (by omega)
        have hci_w1 : ci4.toNat < vs5.work_stk1.length := by rw [hws1l5, ← hmv_out]; omega
        have hci_w2 : ci4.toNat < vs5.work_stk2.length := by rw [hws2l5, ← hmv_out]; omega
        have hm5_o := rb_carve_emit hm5
        rw [hw1_p5, hw2_p5] at hm5_o
        refine wp_join0
          (fun m6 => ∃ h6 vs6,
            RbEmitPure F0 F_cur h0 h6 vs0 vs4 vs6 pn.toNat (ci4 + 1).toNat ∧
            (SubstMem hp h6 substBinsArrs vs6 ⋆ F hp h6 ⋆ R) m6)
          (fun _ m6 ⟨h6, vs6, he6, hm6⟩ => by
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => rw [hci1]; omega
              · ftactic => exact ⟨h6, vs6, he6, hm6⟩)
          (fun _ hJ4s => ?_)
        have ⟨hpa_lt, hpb_lt, hpa_ent⟩ := hpa4 ci4.toNat hci_lt
        have hpa_get : vs5.work_stk1[ci4.toNat]'hci_w1 = vs4.work_stk1[ci4.toNat]?.getD 0#32 := by
          rw [← Option.getD_some (a := vs5.work_stk1[ci4.toNat]'hci_w1) (b := 0#32),
            ← List.getElem?_eq_getElem hci_w1, he.ws1_eq]
        have hpb_get : vs5.work_stk2[ci4.toNat]'hci_w2 = vs4.work_stk2[ci4.toNat]?.getD 0#32 := by
          rw [← Option.getD_some (a := vs5.work_stk2[ci4.toNat]'hci_w2) (b := 0#32),
            ← List.getElem?_eq_getElem hci_w2, he.ws2_eq]
        sym =>
          fsteps_nogrp
          · ftactic =>
              -- Unit case: pa[c] == pb[c]
              have heq_ab :
                  vs5.work_stk1[(ci4 * 4#64).toNat / 4]'(by rw [hci_div]; exact hci_w1) =
                  vs5.work_stk2[(ci4 * 4#64).toNat / 4]'(by rw [hci_div]; exact hci_w2) := by
                assumption
              have hpa_i : vs5.work_stk1[(ci4 * 4#64).toNat / 4]'(by rw [hci_div]; exact hci_w1) =
                  vs4.work_stk1[ci4.toNat]?.getD 0#32 :=
                (getElem_congr_idx _ _ hci_div).trans hpa_get
              have hpb_i : vs5.work_stk2[(ci4 * 4#64).toNat / 4]'(by rw [hci_div]; exact hci_w2) =
                  vs4.work_stk2[ci4.toNat]?.getD 0#32 :=
                (getElem_congr_idx _ _ hci_div).trans hpb_get
              have hab_eq : (vs4.work_stk1[ci4.toNat]?.getD 0#32).toNat =
                  (vs4.work_stk2[ci4.toNat]?.getD 0#32).toNat := by
                rw [← hpa_i, ← hpb_i, heq_ab]
              have hent_u : (cnfOfClauses F_cur).EntailsClause
                  (cnfClause [(vs4.work_stk1[ci4.toNat]?.getD 0#32).toNat]) :=
                entails_unit_of_dup (hab_eq ▸ hpa_ent)
              refine rb_wp_call
                (fun (ok1, ()) m6 => ∃ h6 vs6,
                  RbEmitPure F0 F_cur h0 h6 vs0 vs4 vs6 pn.toNat ci4.toNat ∧
                  (ok1 = false → F0.Unsat) ∧
                  (SubstMem hp h6 substBinsArrs vs6 ⋆ F hp h6 ⋆ R) m6)
                (hAddUnit _ _ _ _ ?_)
                (fun ⟨ok1, ⟨⟩⟩ m6 ⟨h6, vs6, he6, hfail6, hm6⟩ => ?_)
              · dsimp only [vals, Arg.val]
                refine ⟨F0, F_cur, h5, vs5, R, he.hb, he.len, he.inv.core.witness,
                  he.inv.core.cur_level_zero, he.inv.core.dense_zero,
                  fun _ => by rw [hpa_i]; exact hent_u, hm5, ?_⟩
                intro ok1 h6 vs6 m6 hfr6 hb6 hlen6 hw6 hl06 hdm6 hfl6 hal6 har6 hpres6 hfail6 hm6
                have hpa_lt5 :
                    (vs5.work_stk1[(ci4 * 4#64).toNat / 4]'(by rw [hci_div]; exact hci_w1)).toNat <
                    2 * h5.cur_vars.toNat := by
                  rw [hpa_i, hcv5, ← hcv_out]; exact hpa_lt
                exact ⟨h6, vs6,
                  rb_emit_after_unit he hfr6 hb6 hlen6 hw6 hl06 hdm6 hfl6 hal6 har6 hpres6,
                  fun hf => (hfail6 hpa_lt5 hf).1, hm6⟩
              · sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ⟨h6, vs6, ⟨he6.fr, he6.hb, he6.len, he6.inv, he6.fuel_eq,
                        he6.alen_eq, he6.ar_eq, he6.repr_ok, he6.ws1_eq, he6.ws2_eq,
                        by rw [hci1]; omega⟩, hm6⟩
                  · ftactic =>
                      exact hQ false h6 vs6 m6 he6.fr he6.hb he6.len he6.inv he6.fuel_eq
                        he6.alen_eq he6.ar_eq he6.repr_ok
                        (fun _ => hfail6 (by
                          cases ok1 <;> first | rfl | exact absurd (by assumption) (by decide)))
                        hm6
          · ftactic =>
              -- Binary case: pa[c] != pb[c]
              have hpa_i : vs5.work_stk1[(ci4 * 4#64).toNat / 4]'(by rw [hci_div]; exact hci_w1) =
                  vs4.work_stk1[ci4.toNat]?.getD 0#32 :=
                (getElem_congr_idx _ _ hci_div).trans hpa_get
              have hpb_i : vs5.work_stk2[(ci4 * 4#64).toNat / 4]'(by rw [hci_div]; exact hci_w2) =
                  vs4.work_stk2[ci4.toNat]?.getD 0#32 :=
                (getElem_congr_idx _ _ hci_div).trans hpb_get
              refine rb_wp_call
                (fun (br, ()) m6 => ∃ h6 vs6,
                  RbEmitPure F0 F_cur h0 h6 vs0 vs4 vs6 pn.toNat ci4.toNat ∧
                  (br = 20#64 → F0.Unsat) ∧
                  (SubstMem hp h6 substBinsArrs vs6 ⋆ F hp h6 ⋆ R) m6)
                (hAddBin _ _ _ _ ?_)
                (fun ⟨br, ⟨⟩⟩ m6 ⟨h6, vs6, he6, hfail6, hm6⟩ => ?_)
              · dsimp only [vals, Arg.val]
                refine ⟨F0, F_cur, h5, vs5, R, he.hb, he.len, he.inv.core.witness,
                  he.inv.core.cur_level_zero, he.inv.core.dense_zero,
                  fun _ _ => by rw [hpa_i, hpb_i]; exact hpa_ent, hm5, ?_⟩
                intro br h6 vs6 m6 hfr6 hb6 hlen6 hw6 hl06 hdm6 hfl6 hal6 har6 hpres6 _ hr20 _ hm6
                exact ⟨h6, vs6,
                  rb_emit_after_bin he hfr6 hb6 hlen6 hw6 hl06 hdm6 hfl6 hal6 har6 hpres6,
                  fun h20 => (hr20 h20).1, hm6⟩
              · sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h20 : br = 20#64 := by assumption
                      exact hQ false h6 vs6 m6 he6.fr he6.hb he6.len he6.inv he6.fuel_eq
                        he6.alen_eq he6.ar_eq he6.repr_ok (fun _ => hfail6 h20) hm6
                  · ftactic =>
                      have hm6_o :
                          (Eq (h6.At hp) ⋆ ArrSet h6 substBinsArrs vs6 ⋆ F hp h6 ⋆ R) m6 := by
                        unfold SubstMem at hm6; framecalc using hm6
                      refine wp_join0
                        (fun m6' => (Eq (h6.At hp) ⋆ ArrSet h6 substBinsArrs vs6 ⋆ F hp h6 ⋆ R) m6')
                        (fun _ m6' hm6' => by
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i hm_oom
                              obtain ⟨hfr_o, hb_o, hlen_o, hinv_o⟩ :=
                                rb_set_oom_inv he6.hb he6.len he6.inv 1#64
                              exact hQ true (h6.set_oom 1#64) vs6 _
                                (DenseHdrFrame.trans he6.fr hfr_o) hb_o hlen_o hinv_o
                                he6.fuel_eq he6.alen_eq he6.ar_eq he6.repr_ok
                                (fun h => by cases h)
                                (rb_set_oom_mem hF 1#64 (by framecalc using hm_oom)))
                        (fun _ hOom => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hm6_o
                            · ftactic => exact hm6_o
                            · ftactic =>
                                exact ⟨h6, vs6, ⟨he6.fr, he6.hb, he6.len, he6.inv,
                                  he6.fuel_eq, he6.alen_eq, he6.ar_eq, he6.repr_ok, he6.ws1_eq,
                                  he6.ws2_eq, by rw [hci1]; omega⟩, hm6⟩)
    · ftactic =>
        exact hJ h5 vs5 m5 ⟨he.fr, he.hb, he.len, he.inv, he.fuel_eq, he.alen_eq, he.ar_eq,
          he.repr_ok, by rw [hl1]; omega⟩ hm5

/-! ## 5. Post-Scan Phase WP Proof (`rb_post_scan`) -/

/-- WP proof for the post-scan phase (`p >= end`): clear1, clear2, trim, watch-slice commit,
`ovf` OOM check, and `rb_emit_loop`. -/
public theorem rb_post_scan {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost}
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substBinsArrs F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinSpecWith substBinsArrs F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp l off_bv end_bv p q pn : BitVec 64} {ovf : Bool}
    {h0 h_out h1 : FullHdr} {vs0 vs_out vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    {J : Cont [i64]}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l.toNat)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l.toNat (watchOff vs_out.watch_vec l.toNat)
      (watchSize vs_out.watch_vec l.toNat) pn.toNat p.toNat q.toNat)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat)
    (hoff_bv : off_bv.toNat = watchOff vs_out.watch_vec l.toNat)
    (hend_bv : end_bv.toNat =
      watchOff vs_out.watch_vec l.toNat + watchSize vs_out.watch_vec l.toNat)
    (hend_le : watchOff vs_out.watch_vec l.toNat + watchSize vs_out.watch_vec l.toNat ≤
      h_out.wcap.toNat)
    (hm1 : RbScanMem0 F hp h0 h_out h1 vs1 R m1)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrFrame h0 h' → SubstHdrBounds h' → ArrLensOk h' substBinsArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      vs'.arena = vs0.arena → ReprEquiv F_cur h'.cur_vars.toNat vs'.repr →
      (ok = false → F0.Unsat) → (SubstMem hp h' substBinsArrs vs' ⋆ F hp h' ⋆ R) m' →
      Q (ok, ()) m')
    (hJ : ∀ h5 vs5 m5,
      RbOuterPure F0 F_cur h0 h5 vs0 vs5 (l + 1).toNat →
      (SubstMem hp h5 substBinsArrs vs5 ⋆ F hp h5 ⋆ R) m5 →
      J (l + 1, ()) m5) :
    wp Γ Q X (rbPostScanAst hp l off_bv end_bv q pn ovf h0.lit_mark h0.watch_vec h0.watch_stk
      h0.work_stk1 h0.work_stk2 J) m1 := by
  let off := watchOff vs_out.watch_vec l.toNat
  let sz := watchSize vs_out.watch_vec l.toNat
  have hcv_out : h_out.cur_vars = h0.cur_vars := ho.fr.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv_out]; exact ho.hb.dense.max_vars_lt
  have hwc_out : h_out.wcap.toNat < 2 * dimacsBound := ho.hb.dense.wcap_lt
  have hcv_le_o : h_out.cur_vars.toNat ≤ h_out.max_vars.toNat := ho.hb.dense.cur_vars_le
  unfold dimacsBound at hmx0 hwc_out
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcv_out, ← hmv_out]; exact hcv_le_o
  have hcv_o_lt : h_out.cur_vars.toNat < 2 * 2 ^ 28 := by rw [hcv_out]; omega
  have hl_lt_o : l.toNat < 2 * h_out.cur_vars.toNat := by rw [hcv_out]; exact hl_lt
  have hq_lo := hin.q_lo; have hqp := hin.qp; have hp_hi := hin.p_hi; have hpn_le := hin.pn_le
  have hq_hi : q.toNat ≤ off + sz := Nat.le_trans hqp hp_hi
  unfold rbPostScanAst
  -- Loop 1: Clear lit_mark for kept binary watches in [off, q)
  refine wp_loop_inv (ts := [i64])
    (fun (ci, ()) m2 => ∃ vs2,
      RbClear1Pure h_out h1 h1 vs_out vs1 vs2 off q.toNat pn.toNat ci.toNat ∧
      RbScanMem0 F hp h0 h_out h1 vs2 R m2)
    (fun (ci, ()) _ => q.toNat - ci.toNat) ?_ ?_
  · intro _ hJ2
    sym => fsteps_nogrp; ftactic => exact ⟨vs1, by rw [hoff_bv]; exact rb_inner1_to_clear1 hin, hm1⟩
  rintro _ ⟨ci, ⟨⟩⟩ m2 ⟨vs2, hc2, hm2⟩ hJ2
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have hwsl2 : vs2.watch_stk.length = h_out.wcap.toNat := by
    rw [← hwc1]; exact hc2.len .watch_stk (by decide)
  have hlml2 : vs2.lit_mark.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hc2.len .lit_mark (by decide)
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hci_lt : ci.toNat < q.toNat := by assumption
        have hci1 : (ci + 1).toNat = ci.toNat + 1 := bv64_add1_toNat (by omega)
        have hci_div : (ci * 4#64).toNat / 4 = ci.toNat := bv64_mul4_div4 ci (by omega)
        have hci_w : ci.toNat < vs2.watch_stk.length := by rw [hwsl2]; omega
        refine wp_join0
          (fun m2' => ∃ vs2',
            RbClear1Pure h_out h1 h1 vs_out vs1 vs2' off q.toNat pn.toNat (ci + 1).toNat ∧
            RbScanMem0 F hp h0 h_out h1 vs2' R m2')
          (fun _ m2' ⟨vs2', hc2', hm2'⟩ => by
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => rw [hci1]; omega
              · ftactic => exact ⟨vs2', hc2', hm2'⟩)
          (fun _ hC => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hfl_ne :
                  (vs2.watch_stk[(ci * 4#64).toNat / 4]'(by rw [hci_div]; exact hci_w) &&&
                    0x80000000#32) ≠ 0#32 := by assumption
              have hfl_ne' : (vs2.watch_stk[ci.toNat]'hci_w &&& 0x80000000#32) ≠ 0#32 := by
                rwa [getElem_congr_idx _ _ hci_div] at hfl_ne
              have hfl_opt : (vs2.watch_stk[ci.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
                rw [List.getElem?_eq_getElem hci_w, Option.getD_some]; exact hfl_ne'
              obtain ⟨hbl_lt, hc2'⟩ :=
                rb_clear1_bin_step ho.hb hin.kept hc2 hci_lt hfl_opt
              let lit := vs2.watch_stk[ci.toNat]'hci_w &&& 0x7FFFFFFF#32
              have hbl_eq : lit.toNat =
                  (vs2.watch_stk[ci.toNat]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat := by
                rw [List.getElem?_eq_getElem hci_w, Option.getD_some]
              have hlit_lm : lit.toNat < vs2.lit_mark.length := by rw [hlml2, hbl_eq]; omega
              have hlit_zext : (BitVec.setWidth 64 lit).toNat = lit.toNat :=
                FC.bv32_setWidth64_toNat lit
              have hlit_congr :
                  vs2.watch_stk[(ci * 4#64).toNat / 4]'(by rw [hci_div]; exact hci_w) &&&
                    0x7FFFFFFF#32 = lit :=
                congrArg (· &&& 0x7FFFFFFF#32) (getElem_congr_idx _ _ hci_div)
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pk pk_h _ hm2'
                  let lm' := vs2.lit_mark.set
                    (vs2.watch_stk[ci.toNat]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat 0#8
                  refine ⟨{ vs2 with lit_mark := lm' }, by rw [hci1]; exact hc2', ?_⟩
                  rw [pk_h] at hm2'
                  rw [rb_scanRest_eq]
                  dsimp only [lm']; rw [← hbl_eq, ← hlit_congr]; framecalc using hm2'
          · ftactic =>
              have hfl0 :
                  (vs2.watch_stk[(ci * 4#64).toNat / 4]'(by rw [hci_div]; exact hci_w) &&&
                    0x80000000#32) = 0#32 := by assumption
              have hfl0' : (vs2.watch_stk[ci.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
                rw [List.getElem?_eq_getElem hci_w, Option.getD_some,
                  ← getElem_congr_idx _ _ hci_div]
                exact hfl0
              exact ⟨vs2, by rw [hci1]; exact rb_clear1_nonbin_step hc2 hci_lt hfl0', hm2⟩
    · ftactic =>
        have hci_ge : ¬ ci.toNat < q.toNat := by assumption
        -- Loop 2: Clear lit_mark for pushed work_stk2 entries in [0, pn)
        refine wp_loop_inv (ts := [i64])
          (fun (ci2, ()) m2b => ∃ vs2b,
            RbClear2Pure h_out h1 h1 vs_out vs1 vs2b pn.toNat ci2.toNat ∧
            RbScanMem0 F hp h0 h_out h1 vs2b R m2b)
          (fun (ci2, ()) _ => pn.toNat - ci2.toNat) ?_ ?_
        · intro _ hJ2b
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨vs2, rb_clear1_to_clear2 hc2 (by omega), hm2⟩
        rintro _ ⟨ci2, ⟨⟩⟩ m2b ⟨vs2b, hc2b, hm2b⟩ hJ2b
        have hlml2b : vs2b.lit_mark.length = 2 * h_out.max_vars.toNat := by
          rw [← hmv1]; exact hc2b.len .lit_mark (by decide)
        have hws2l2b : vs2b.work_stk2.length = 2 * h_out.max_vars.toNat := by
          rw [← hmv1]; exact hc2b.len .work_stk2 (by decide)
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hci2_lt : ci2.toNat < pn.toNat := by assumption
              have hci2_1 : (ci2 + 1).toNat = ci2.toNat + 1 := bv64_add1_toNat (by omega)
              have hci2_div : (ci2 * 4#64).toNat / 4 = ci2.toNat := bv64_mul4_div4 ci2 (by omega)
              have hci2_w2 : ci2.toNat < vs2b.work_stk2.length := by
                rw [hws2l2b]; omega
              obtain ⟨hpb_lt, hc2b'⟩ := rb_clear2_step ho.hb hin.pa hc2b hci2_lt
              let pbv := vs2b.work_stk2[ci2.toNat]'hci2_w2
              have hpb_eq : pbv.toNat = (vs2b.work_stk2[ci2.toNat]?.getD 0#32).toNat := by
                rw [List.getElem?_eq_getElem hci2_w2, Option.getD_some]
              have hpb_lm : pbv.toNat < vs2b.lit_mark.length := by rw [hlml2b, hpb_eq]; omega
              have hpb_zext : (BitVec.setWidth 64 pbv).toNat = pbv.toNat :=
                FC.bv32_setWidth64_toNat pbv
              have hpb_congr :
                  vs2b.work_stk2[(ci2 * 4#64).toNat / 4]'(by rw [hci2_div]; exact hci2_w2) = pbv :=
                getElem_congr_idx _ _ hci2_div
              sym =>
                fsteps_nogrp
                · ftactic => rw [hci2_1]; omega
                · ftactic =>
                    rename_i pk pk_h _ hm2b'
                    let lm' := vs2b.lit_mark.set
                      (vs2b.work_stk2[ci2.toNat]?.getD 0#32).toNat 0#8
                    refine ⟨{ vs2b with lit_mark := lm' }, by rw [hci2_1]; exact hc2b', ?_⟩
                    rw [pk_h] at hm2b'
                    rw [rb_scanRest_eq]
                    dsimp only [lm']; rw [← hpb_eq, ← hpb_congr]; framecalc using hm2b'
          · ftactic =>
              have hci2_ge : ¬ ci2.toNat < pn.toNat := by assumption
              obtain ⟨hlm_zero, ht_init⟩ := rb_clear2_to_trim hc2b hq_hi (by omega)
              -- Loop 3: Trim watch_stk[q .. end) with 0xFFFFFFFF
              refine wp_loop_inv (ts := [i64])
                (fun (ci3, ()) m3 => ∃ vs3,
                  RbTrimPure h_out h1 h1 vs_out vs1 vs2b vs3 q.toNat off sz ci3.toNat ∧
                  RbScanMem0 F hp h0 h_out h1 vs3 R m3)
                (fun (ci3, ()) _ => off + sz - ci3.toNat) ?_ ?_
              · intro _ hJ3
                sym => fsteps_nogrp; ftactic => exact ⟨vs2b, ht_init, hm2b⟩
              rintro _ ⟨ci3, ⟨⟩⟩ m3 ⟨vs3, ht, hm3⟩ hJ3
              have hwsl3 : vs3.watch_stk.length = h_out.wcap.toNat := by
                rw [← hwc1]; exact ht.len .watch_stk (by decide)
              have hwvl3 : vs3.watch_vec.length = 4 * h_out.max_vars.toNat := by
                rw [← hmv1]; exact ht.len .watch_vec (by decide)
              have h2l_toNat : (l <<< (1 : Nat)).toNat = 2 * l.toNat :=
                rb_u64_shl1_toNat l (by omega)
              have h2l1_toNat : ((l <<< (1 : Nat)) + 1#64).toNat = 2 * l.toNat + 1 := by
                rw [BitVec.toNat_add, h2l_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have h2l1_div :
                  (((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 = 2 * l.toNat + 1 := by
                rw [bv64_mul4_div4 _ (by rw [h2l1_toNat]; omega), h2l1_toNat]
              have hqoff_bv :
                  BitVec.setWidth 32 (q - off_bv) = BitVec.ofNat 32 (q.toNat - off) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, hoff_bv]
                have hq_lt32 : q.toNat < 2 ^ 32 := by omega
                have hsub : (2 ^ 64 - off + q.toNat) % 2 ^ 64 = q.toNat - off := by omega
                rw [hsub, Nat.mod_eq_of_lt (by omega)]
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hci3_lt : ci3.toNat < off + sz := by
                      have hc : ci3.toNat < end_bv.toNat := by assumption
                      rwa [hend_bv] at hc
                    have hci3_1 : (ci3 + 1).toNat = ci3.toNat + 1 := bv64_add1_toNat (by omega)
                    rw [hci3_1]; omega
                · ftactic =>
                    have hci3_lt : ci3.toNat < off + sz := by
                      have hc : ci3.toNat < end_bv.toNat := by assumption
                      rwa [hend_bv] at hc
                    have hci3_1 : (ci3 + 1).toNat = ci3.toNat + 1 := bv64_add1_toNat (by omega)
                    have hci3_div : (ci3 * 4#64).toNat / 4 = ci3.toNat :=
                      bv64_mul4_div4 ci3 (by omega)
                    rename_i pk pk_h _ hm3'
                    rw [pk_h] at hm3'
                    let ws3' := vs3.watch_stk.set ci3.toNat 0xFFFFFFFF#32
                    refine ⟨{ vs3 with watch_stk := ws3' },
                      by rw [hci3_1]; exact rb_trim_step ht hci3_lt, ?_⟩
                    dsimp only [ws3']; rw [rb_scanRest_eq, ← hci3_div]
                    framecalc using hm3'
                · ftactic =>
                    -- ovf = true: commit wvec/wusable + h->oom = 1; return true
                    rename_i pk pk_h _ _ _ _ m_ovf hm_ovf
                    let wu4 := h1.wusable + (end_bv - q)
                    obtain ⟨heq4, hfr4, hb4, hlen4, hinv4, hfl4, hal4, har4, hrepr4, _, _⟩ :=
                      rb_finish_slice ho hin ht hlm_zero hl_lt_o hq_hi (wu4 := wu4)
                    let h4 := h1.set_wusable wu4
                    let wv4 :=
                      vs3.watch_vec.set (2 * l.toNat + 1) (BitVec.ofNat 32 (q.toNat - off))
                    let vs4 : ArrVals := { vs3 with watch_vec := wv4 }
                    have hm4_scan : RbScanMem0 F hp h0 h_out (h4.set_oom 1#64) vs4 R m_ovf := by
                      rw [pk_h, h2l1_div, hqoff_bv] at hm_ovf
                      dsimp only [h4, wu4, vs4, wv4]; unfold RbScanMem0; rw [rb_scanRest_eq]
                      framecalc using hm_ovf
                    have hm4_closed :=
                      rb_close_mem0 hF ho.fr (rbHdrEq_set_oom heq4 1#64) hm4_scan
                    obtain ⟨hfr_o, hb_o, hlen_o, hinv_o⟩ :=
                      rb_set_oom_inv hb4 hlen4 hinv4 1#64
                    exact hQ true (h4.set_oom 1#64) vs4 m_ovf (DenseHdrFrame.trans hfr4 hfr_o)
                      hb_o hlen_o hinv_o hfl4 hal4 har4 hrepr4 (fun h => by cases h)
                      hm4_closed
                · ftactic =>
                    -- ovf = false: close scan, enter rb_emit_loop
                    rename_i pk pk_h _ _ m_noovf hm_noovf
                    let wu4 := h1.wusable + (end_bv - q)
                    obtain ⟨heq4, _, _, _, _, _, _, _, _, hpa4, he4⟩ :=
                      rb_finish_slice ho hin ht hlm_zero hl_lt_o hq_hi (wu4 := wu4)
                    let h4 := h1.set_wusable wu4
                    let wv4 :=
                      vs3.watch_vec.set (2 * l.toNat + 1) (BitVec.ofNat 32 (q.toNat - off))
                    let vs4 : ArrVals := { vs3 with watch_vec := wv4 }
                    have hm4_scan : RbScanMem0 F hp h0 h_out h4 vs4 R m_noovf := by
                      rw [pk_h, h2l1_div, hqoff_bv] at hm_noovf
                      dsimp only [h4, wu4, vs4, wv4]; unfold RbScanMem0; rw [rb_scanRest_eq]
                      framecalc using hm_noovf
                    have hm4_closed := rb_close_mem0 hF ho.fr heq4 hm4_scan
                    exact rb_emit_loop hF hAddUnit hAddBin ho hl_lt hpn_le hpa4 he4
                      hm4_closed hQ hJ

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
