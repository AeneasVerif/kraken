/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_extract_and_solve
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcCallees
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcExtractInit
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcExtractSolve
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcExtractLoop
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_def_kitten_extract_and_solve`
(`Proofs.Definition.kissat_def_kitten_extract_and_solve`)

Proves:
- `kissat_def_kitten_extract_and_solve_wp_framed`: framed over an arbitrary extra frame predicate
  `F` with `DefExtractFrameOps F`, factored via continuation-abstracted `fc_extract_prologue_wp`,
  `fc_side_switch_wp`, and `fc_extract_outer_wp` to keep kernel elaboration fast.
- `kissat_def_kitten_extract_and_solve_wp`: canonical unframed specialization certifying
  `Spec.Definition.defKittenExtractAndSolveSpec`.

Zero `FullMem`, zero `Proof.*` imports, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Continuation-Abstracted Prologue & Side-Switch Helpers -/

private noncomputable def fcExtractPrologueExpr (hp : BitVec 64) (mode : BitVec 32)
    (K : BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 32 → BitVec 32 → Bool → Bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var mode, Arg.imm 1, ())) fun p_m1 =>
  Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p_m1.fst, Arg.imm 0, ())) fun p_flip =>
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var mode, Arg.imm 2, ())) fun p_m2 =>
  Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p_m2.fst, Arg.imm 0, ())) fun p_sec =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 928, ())) fun p_1 =>
  Expr.load i64 (Arg.var p_1.fst) fun ld =>
  Expr.call (as := [i64]) (bs := [i64]) "kissat_def_kitten_max_vars" (Arg.var ld, ()) fun p_2 =>
  Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var p_2.fst, ())) fun p_3 =>
  Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_3.fst, Arg.imm 0, ())) fun p_4 =>
  Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
    (Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var p_3.fst, Arg.imm 2, ())) fun p_5 =>
    Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var p_3.fst, Arg.imm 1, ())) fun p_6 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_3.fst, ())) fun p_7 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 2, Arg.var p_3.fst, ())) fun p_8 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_8.fst, ())) fun p_9 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 3, Arg.var p_3.fst, ())) fun p_10 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_10.fst, ())) fun p_11 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 4, Arg.var p_3.fst, ())) fun p_12 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_12.fst, ())) fun p_13 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 6, Arg.var p_3.fst, ())) fun p_14 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_14.fst, ())) fun p_15 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 9, Arg.var p_3.fst, ())) fun p_16 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_16.fst, ())) fun p_17 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 11, Arg.var p_3.fst, ())) fun p_18 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_18.fst, ())) fun p_19 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 29, Arg.var p_3.fst, ())) fun p_20 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_20.fst, ())) fun p_21 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 33, Arg.var p_3.fst, ())) fun p_22 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_22.fst, ())) fun p_23 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 37, Arg.var p_3.fst, ())) fun p_24 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_24.fst, ())) fun p_25 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 41, Arg.var p_3.fst, ())) fun p_26 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_26.fst, ())) fun p_27 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 45, Arg.var p_3.fst, ())) fun p_28 =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_28.fst, ())) fun p_29 =>
    Expr.let_ (Op.mk (OpCode.mul i32) (Arg.imm 47, Arg.var p_3.fst, ())) fun p_28b =>
    Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p_28b.fst, ())) fun p_29b =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 920, ())) fun p_30 =>
    Expr.load i64 (Arg.var p_30.fst) fun ld_scr =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 112, ())) fun p_31 =>
    Expr.load i64 (Arg.var p_31.fst) fun ld_ar =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 864, ())) fun p_33 =>
    Expr.load i64 (Arg.var p_33.fst) fun ld_tmk =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 408, ())) fun p_34 =>
    Expr.load i64 (Arg.var p_34.fst) fun ld_exp =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 136, ())) fun p_35 =>
    Expr.load i64 (Arg.var p_35.fst) fun ld_tmp =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 928, ())) fun p_36 =>
    Expr.load i64 (Arg.var p_36.fst) fun ld_cap =>
    Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_29b.fst, ())) fun p_37 =>
    Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var ld_cap, Arg.var p_37.fst, ())) fun p_38 =>
    Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var p_38.fst, ())) fun p_39 =>
    Expr.group (fun _ : Tup Cont [[i32]] =>
      Blocks.cons (fun p_mc : Tup Val [i32] =>
        K p_3.fst p_5.fst p_6.fst
          p_7.fst p_9.fst p_11.fst p_13.fst p_15.fst p_17.fst p_19.fst
          p_21.fst p_23.fst p_25.fst p_27.fst p_29.fst p_29b.fst
          ld_scr ld_ar ld_tmk ld_exp ld_tmp p_39.fst p_mc.fst p_flip.fst p_sec.fst)
      Blocks.nil)
    fun Js =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 768, ())) fun p_40 =>
    Expr.load i64 (Arg.var p_40.fst) fun ld_mv =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i64 .bool rfl) (Arg.var ld_mv, Arg.imm 65535, ()))
      fun p_41 =>
    Expr.jnz (Arg.var p_41.fst)
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 768, ())) fun p_42 =>
      Expr.load i64 (Arg.var p_42.fst) fun ld_mv2 =>
      Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var ld_mv2, ())) fun p_43 =>
      Expr.jump Js.fst (Arg.var p_43.fst, ()))
      (Expr.jump Js.fst (Arg.imm 65535, ())))

private noncomputable def fcSideSwitchExpr (np nn pl nl v_st : BitVec 32) (flip_sides : Bool)
    (K : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (fun _ : Tup Cont [[i32]] =>
    Blocks.cons (fun p_sd : Tup Val [i32] =>
      Expr.group (fun _ : Tup Cont [[i32]] =>
        Blocks.cons (fun p_cn : Tup Val [i32] =>
          Expr.group (fun _ : Tup Cont [[i32]] =>
            Blocks.cons (fun p_of : Tup Val [i32] =>
              Expr.group (fun _ : Tup Cont [[i32]] =>
                Blocks.cons (fun p_mb : Tup Val [i32] =>
                  Expr.group (fun _ : Tup Cont [[i32]] =>
                    Blocks.cons (fun p_lt : Tup Val [i32] =>
                      K p_sd.fst p_cn.fst p_of.fst p_mb.fst p_lt.fst)
                    Blocks.nil)
                  fun Js_l =>
                  Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_sd.fst, Arg.imm 0, ()))
                    fun p_e =>
                  Expr.jnz (Arg.var p_e.fst)
                    (Expr.jump Js_l.fst (Arg.var pl, ()))
                    (Expr.jump Js_l.fst (Arg.var nl, ())))
                Blocks.nil)
              fun Js_m =>
              Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_sd.fst, Arg.imm 0, ()))
                fun p_e =>
              Expr.jnz (Arg.var p_e.fst)
                (Expr.jump Js_m.fst (Arg.imm 4002, ()))
                (Expr.jump Js_m.fst (Arg.imm 4066, ())))
            Blocks.nil)
          fun Js_o =>
          Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_sd.fst, Arg.imm 0, ()))
            fun p_e =>
          Expr.jnz (Arg.var p_e.fst)
            (Expr.jump Js_o.fst (Arg.imm 0, ()))
            (Expr.jump Js_o.fst (Arg.imm 2001, ())))
        Blocks.nil)
      fun Js_c =>
      Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_sd.fst, Arg.imm 0, ())) fun p_e =>
      Expr.jnz (Arg.var p_e.fst)
        (Expr.jump Js_c.fst (Arg.var np, ()))
        (Expr.jump Js_c.fst (Arg.var nn, ())))
    Blocks.nil)
  fun Js_s =>
  Expr.jnz (Arg.var flip_sides)
    (Expr.let_ (Op.mk (OpCode.sub i32) (Arg.imm 1, Arg.var v_st, ())) fun p_1 =>
    Expr.jump Js_s.fst (Arg.var p_1.fst, ()))
    (Expr.jump Js_s.fst (Arg.var v_st, ()))

private noncomputable def fcExtractOuterExpr
    (hp scrPtr arPtr tmkPtr expPtr tmpPtr : BitVec 64)
    (mv_s mv4 mv2 o_rsn o_qprev o_qnext o_qst o_flags o_vals o_whead
      o_cl_off o_cl_meta o_cl_aux o_cl_units o_wtail o_arena acap_s max_csz
      v np nn tick_lim : BitVec 32) (flip_sides second_pass : Bool) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var v, Arg.imm 1, ())) fun p_pl =>
  Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p_pl.fst, Arg.imm 1, ())) fun p_nl =>
  Expr.group (fun L_out : Tup Cont [[i32, i32, i32, i32, i32, Ty.bool, i32]] =>
    Blocks.cons (fun p3 : Tup Val [i32, i32, i32, i32, i32, Ty.bool, i32] =>
      let v_nv := p3.fst; let v_nc := p3.snd.fst; let v_al := p3.snd.snd.fst
      let v_nu := p3.snd.snd.snd.fst; let v_tv := p3.snd.snd.snd.snd.fst
      let v_ab := p3.snd.snd.snd.snd.snd.fst; let v_st := p3.snd.snd.snd.snd.snd.snd.fst
      Expr.group (fun _ : Tup Cont [[]] =>
        Blocks.cons (fun _ : Tup Val [] =>
          fcTmkClearExpr expPtr tmkPtr v_nv
            (Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl)
              (Arg.var v_tv, Arg.imm 4294967295, ())) fun p_73 =>
            Expr.jnz (Arg.var p_73.fst) (fcTrivUnitExpr scrPtr v_tv)
              (Expr.jnz (Arg.var v_ab) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var v_nv, Arg.imm 0, ()))
                  fun p_74 =>
                Expr.jnz (Arg.var p_74.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                  (Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var v_nc, Arg.imm 2, ()))
                    fun p_75 =>
                  Expr.jnz (Arg.var p_75.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                    (fcScalarsExpr scrPtr mv_s mv4 mv2 acap_s v_nv v_nc v_al v_nu tick_lim
                      (fcInitVarsExpr scrPtr v_nv o_rsn o_qprev o_qnext o_qst o_flags
                        (fcInitLitsExpr scrPtr v_nv o_vals o_whead o_wtail
                          (fcWatchSolveExpr hp scrPtr v_nc tick_lim
                            o_cl_off o_cl_meta o_cl_aux o_arena)))))))))
        Blocks.nil)
      fun Js_exit =>
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var v_st, Arg.imm 2, ())) fun p_4 =>
      Expr.jnz (Arg.var p_4.fst)
        (Expr.jnz (Arg.var v_ab) (Expr.jump Js_exit.fst ())
          (Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl)
            (Arg.var v_tv, Arg.imm 4294967295, ())) fun p_5 =>
          Expr.jnz (Arg.var p_5.fst)
            (fcSideSwitchExpr np nn p_pl.fst p_nl.fst v_st flip_sides
              (fun side cnt off_s mb lit_c =>
                Expr.group (fun _ : Tup Cont [[i32, i32, i32, i32, i32, Ty.bool, i32]] =>
                  Blocks.cons (fun q : Tup Val [i32, i32, i32, i32, i32, Ty.bool, i32] =>
                    Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v_st, Arg.imm 1, ())) fun p_st1 =>
                    Expr.jump L_out.fst (Arg.var q.fst, Arg.var q.snd.fst, Arg.var q.snd.snd.fst,
                      Arg.var q.snd.snd.snd.fst, Arg.var q.snd.snd.snd.snd.fst,
                      Arg.var q.snd.snd.snd.snd.snd.fst, Arg.var p_st1.fst, ()))
                  Blocks.nil)
                fun K284 =>
                fcInnerLoopExpr hp tmpPtr arPtr expPtr tmkPtr scrPtr
                  mv_s mv2 acap_s max_csz o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
                  v_nv v_nc v_al v_nu v_tv v_ab side cnt off_s mb lit_c second_pass K284.fst))
            (Expr.jump Js_exit.fst ())))
        (Expr.jump Js_exit.fst ()))
    Blocks.nil)
  fun L_out =>
  Expr.jump L_out.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0,
    Arg.imm 4294967295, Arg.imm false, Arg.imm 0, ())

private theorem fc_side_setup {ar scr : List (BitVec 32)} {cv : Nat}
    {np nn side cnt off mask_off : BitVec 32}
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hside : side = 0#32 ∨ side = 1#32)
    (hpos : ∀ i < np.toNat, GateEntryOk ar cv (scr[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat, GateEntryOk ar cv (scr[m8NegOff + j]?.getD 0#32))
    (hcnt : (side = 0#32 → cnt = np) ∧ (side ≠ 0#32 → cnt = nn))
    (hoff : (side = 0#32 → off = 0#32) ∧ (side ≠ 0#32 → off = 2001#32))
    (hmb : (side = 0#32 → mask_off = 4002#32) ∧ (side ≠ 0#32 → mask_off = 4066#32)) :
    cnt.toNat ≤ m8NegOff ∧
    ((side = 0#32 ∧ off = 0#32 ∧ mask_off = 4002#32) ∨
      (side = 1#32 ∧ off = 2001#32 ∧ mask_off = 4066#32)) ∧
    ∀ k < cnt.toNat, GateEntryOk ar cv (scr[off.toNat + k]?.getD 0#32) := by
  rcases hside with rfl | rfl
  · refine ⟨by rw [hcnt.1 rfl]; exact hnp, Or.inl ⟨rfl, hoff.1 rfl, hmb.1 rfl⟩, fun k hk => ?_⟩
    rw [hcnt.1 rfl] at hk
    rw [hoff.1 rfl, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_add]
    exact hpos k hk
  · have hne : (1#32 : BitVec 32) ≠ 0#32 := by decide
    refine ⟨by rw [hcnt.2 hne]; exact hnn, Or.inr ⟨rfl, hoff.2 hne, hmb.2 hne⟩, fun k hk => ?_⟩
    rw [hcnt.2 hne] at hk
    rw [hoff.2 hne, show (2001#32 : BitVec 32).toNat = 2001 from rfl]
    exact hneg k hk

private theorem fc_extract_prologue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMv : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec)
    {hp : BitVec 64} {h : FullHdr} {mode : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {K : BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 32 → BitVec 32 → Bool → Bool → Expr Val Cont [i64]}
    (hb : DefHdrBounds h) (h16k : m8MinCap ≤ h.scratch_cap.toNat)
    (hm : (Eq (h.At hp) ⋆ R) m)
    (hK : ∀ (mv_s mv4 mv2 o1 o2 o3 o4 o6 o9 o11 o29 o33 o37 o41 o45 o47 acap_s max_csz :
        BitVec 32) (flip_sides second_pass : Bool),
      256 ≤ mv_s.toNat → mv_s.toNat ≤ 8192 → mv2.toNat = 2 * mv_s.toNat →
      4224 + 47 * mv_s.toNat + acap_s.toNat ≤ h.scratch_cap.toNat →
      max_csz.toNat ≤ h.max_vars.toNat ∧ max_csz.toNat ≤ 65535 →
      o1 = 4224#32 + mv_s → o2 = 4224#32 + 2#32 * mv_s → o3 = 4224#32 + 3#32 * mv_s →
      o4 = 4224#32 + 4#32 * mv_s → o6 = 4224#32 + 6#32 * mv_s → o9 = 4224#32 + 9#32 * mv_s →
      o11 = 4224#32 + 11#32 * mv_s → o29 = 4224#32 + 29#32 * mv_s →
      o33 = 4224#32 + 33#32 * mv_s → o37 = 4224#32 + 37#32 * mv_s →
      o41 = 4224#32 + 41#32 * mv_s → o45 = 4224#32 + 45#32 * mv_s →
      o47 = 4224#32 + 47#32 * mv_s →
      wp Γ Q X (K mv_s mv4 mv2 o1 o2 o3 o4 o6 o9 o11 o29 o33 o37 o41 o45 o47
        h.scratch_buf h.arena h.tarjan_mark h.wsort h.tmp_lits
        acap_s max_csz flip_sides second_pass) m) :
    wp Γ Q X (fcExtractPrologueExpr hp mode K) m := by
  unfold fcExtractPrologueExpr
  have hmv_lt := hb.max_vars_lt
  have hsc_lt := hb.scratch_cap_lt
  have hdb : Ref.dimacsBound = 2 ^ 28 := rfl
  have hmv_lo0 : 256 ≤ fidK6MaxV h.scratch_cap.toNat := fidK6MaxV_ge_256 h16k
  have hmv_hi0 : fidK6MaxV h.scratch_cap.toNat ≤ 8192 := fidK6MaxV_le_8192 _
  have hmv_fit0 : 4224 + 47 * fidK6MaxV h.scratch_cap.toNat ≤ h.scratch_cap.toNat :=
    fidK6MaxV_fit h16k
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMv _ _ _ X ?_)
      dsimp only [defKittenMaxVarsSpec, vals, Arg.val]
      generalize hmv64_def : BitVec.ofNat 64 (fidK6MaxV h.scratch_cap.toNat) = mv64
      have hmv_eq0 : (BitVec.setWidth 32 mv64).toNat = fidK6MaxV h.scratch_cap.toNat := by
        rw [← hmv64_def]; exact fc_trunc_ofNat64_toNat (by omega)
      clear hmv64_def
      have hmv_lo : 256 ≤ (BitVec.setWidth 32 mv64).toNat := by rw [hmv_eq0]; exact hmv_lo0
      have hmv_hi : (BitVec.setWidth 32 mv64).toNat ≤ 8192 := by rw [hmv_eq0]; exact hmv_hi0
      have hmv_le_cap : 4224 + 47 * (BitVec.setWidth 32 mv64).toNat ≤ h.scratch_cap.toNat := by
        rw [hmv_eq0]; exact hmv_fit0
      have hmv_ne : BitVec.setWidth 32 mv64 ≠ 0#32 := fun heq => by
        have := congrArg BitVec.toNat heq; rw [show (0#32 : BitVec 32).toNat = 0 from rfl] at this
        omega
      sym =>
        fsteps_nogrp
        ftactic =>
          generalize hmv_def : BitVec.setWidth 32 mv64 = mv_s at *
          clear hmv_def hmv_eq0 hmv_ne
          have hmv2 : (mv_s <<< (1 : BitVec 32)).toNat = 2 * mv_s.toNat := by
            have := fc_shl_bv32 (k := 1) (x := mv_s) (by decide) (by omega)
            simpa [Nat.mul_comm] using this
          have hacap : (BitVec.setWidth 32
              (h.scratch_cap - BitVec.setWidth 64 (4224#32 + 47#32 * mv_s))).toNat =
              h.scratch_cap.toNat - (4224 + 47 * mv_s.toNat) := by
            have h47 : (4224#32 + 47#32 * mv_s).toNat = 4224 + 47 * mv_s.toNat :=
              fc_off_mul hmv_hi (by decide)
            grind
          refine wp_join_group (ts := [i32])
            (fun p m1 => p.fst.toNat ≤ h.max_vars.toNat ∧ p.fst.toNat ≤ 65535 ∧ m1 = m) ?_ ?_
          · intro _ p_mc m1 ⟨hmc1, hmc2, hm1⟩
            cases hm1; rw [Blocks.get_here]
            exact hK mv_s (mv_s <<< 2#32) (mv_s <<< 1#32)
              (4224#32 + mv_s) (4224#32 + 2#32 * mv_s) (4224#32 + 3#32 * mv_s)
              (4224#32 + 4#32 * mv_s) (4224#32 + 6#32 * mv_s) (4224#32 + 9#32 * mv_s)
              (4224#32 + 11#32 * mv_s) (4224#32 + 29#32 * mv_s) (4224#32 + 33#32 * mv_s)
              (4224#32 + 37#32 * mv_s) (4224#32 + 41#32 * mv_s) (4224#32 + 45#32 * mv_s)
              (4224#32 + 47#32 * mv_s)
              (BitVec.setWidth 32 (h.scratch_cap - BitVec.setWidth 64 (4224#32 + 47#32 * mv_s)))
              p_mc.fst ((mode &&& 1#32) != 0#32) ((mode &&& 2#32) != 0#32)
              hmv_lo hmv_hi hmv2 (by rw [hacap]; omega) ⟨hmc1, hmc2⟩
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          · intro _ hJm
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt : h.max_vars.toNat < 65535 := by assumption
                  have htr : (BitVec.setWidth 32 h.max_vars).toNat = h.max_vars.toNat := by grind
                  exact ⟨by rw [htr]; exact Nat.le_refl _, by rw [htr]; omega, rfl⟩
              · ftactic =>
                  have hge : ¬ h.max_vars.toNat < 65535 := by assumption
                  have h65 : (65535#32 : BitVec 32).toNat = 65535 := rfl
                  exact ⟨by change (65535#32).toNat ≤ h.max_vars.toNat; rw [h65]; omega,
                    by change (65535#32).toNat ≤ 65535; rw [h65]; omega, rfl⟩

private theorem fc_side_switch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {np nn pl nl v_st : BitVec 32} {flip_sides : Bool}
    {K : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [i64]}
    (hst_lt : v_st.toNat < 2)
    (hK : ∀ side cnt off_s mb lit_c : BitVec 32,
      (side = 0#32 ∨ side = 1#32) →
      ((side = 0#32 → cnt = np) ∧ (side ≠ 0#32 → cnt = nn)) →
      ((side = 0#32 → off_s = 0#32) ∧ (side ≠ 0#32 → off_s = 2001#32)) →
      ((side = 0#32 → mb = 4002#32) ∧ (side ≠ 0#32 → mb = 4066#32)) →
      ((side = 0#32 → lit_c = pl) ∧ (side ≠ 0#32 → lit_c = nl)) →
      wp Γ Q X (K side cnt off_s mb lit_c) m) :
    wp Γ Q X (fcSideSwitchExpr np nn pl nl v_st flip_sides K) m := by
  unfold fcSideSwitchExpr
  refine wp_join_group (ts := [i32])
    (fun p m_a => (p.fst = 0#32 ∨ p.fst = 1#32) ∧ m_a = m) ?_ ?_
  · intro _ p_sd m_a ⟨hside, hma⟩
    cases hma; rw [Blocks.get_here]
    refine wp_join_group (ts := [i32])
      (fun p m_b => (p_sd.fst = 0#32 → p.fst = np) ∧
        (p_sd.fst ≠ 0#32 → p.fst = nn) ∧ m_b = m) ?_ ?_
    · intro _ p_cn m_b ⟨hcnt0, hcnt1, hmb⟩
      cases hmb; rw [Blocks.get_here]
      refine wp_join_group (ts := [i32])
        (fun p m_c => (p_sd.fst = 0#32 → p.fst = 0#32) ∧
          (p_sd.fst ≠ 0#32 → p.fst = 2001#32) ∧ m_c = m) ?_ ?_
      · intro _ p_of m_c ⟨hoff0, hoff1, hmc⟩
        cases hmc; rw [Blocks.get_here]
        refine wp_join_group (ts := [i32])
          (fun p m_d => (p_sd.fst = 0#32 → p.fst = 4002#32) ∧
            (p_sd.fst ≠ 0#32 → p.fst = 4066#32) ∧ m_d = m) ?_ ?_
        · intro _ p_mb m_d ⟨hmb0, hmb1, hmd⟩
          cases hmd; rw [Blocks.get_here]
          refine wp_join_group (ts := [i32])
            (fun p m_e => (p_sd.fst = 0#32 → p.fst = pl) ∧
              (p_sd.fst ≠ 0#32 → p.fst = nl) ∧ m_e = m) ?_ ?_
          · intro _ p_lt m_e ⟨hlt0, hlt1, hme⟩
            cases hme; rw [Blocks.get_here]
            exact hK p_sd.fst p_cn.fst p_of.fst p_mb.fst p_lt.fst
              hside ⟨hcnt0, hcnt1⟩ ⟨hoff0, hoff1⟩ ⟨hmb0, hmb1⟩ ⟨hlt0, hlt1⟩
          · intro _ hJl
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨fun _ => rfl, fun hn => absurd (by assumption) hn, rfl⟩
              · ftactic => exact ⟨fun he => absurd he (by assumption), fun _ => rfl, rfl⟩
        · intro _ hJm
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨fun _ => rfl, fun hn => absurd (by assumption) hn, rfl⟩
            · ftactic => exact ⟨fun he => absurd he (by assumption), fun _ => rfl, rfl⟩
      · intro _ hJo
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨fun _ => rfl, fun hn => absurd (by assumption) hn, rfl⟩
          · ftactic => exact ⟨fun he => absurd he (by assumption), fun _ => rfl, rfl⟩
    · intro _ hJc
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨fun _ => rfl, fun hn => absurd (by assumption) hn, rfl⟩
        · ftactic => exact ⟨fun he => absurd he (by assumption), fun _ => rfl, rfl⟩
  · intro _ hJs
    cases flip_sides
    · sym =>
        fsteps_nogrp
        ftactic => exact ⟨by grind, rfl⟩
    · sym =>
        fsteps_nogrp
        ftactic => exact ⟨by grind, rfl⟩

/-! ## 2. Outer Extraction Loop WP Lemma -/

private theorem fc_extract_outer_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hOps : DefExtractFrameOps F)
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchCallSpecWith F))
    (hSolve : Γ.Has "kissat_def_kitten_solve" (defKittenSolveCallSpecWith F))
    (hCore : Γ.Has "kissat_def_kitten_core" (defKittenCoreCallSpecWith F))
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m0 : Mem 64}
    {mv_s mv4 mv2 o_rsn o_qprev o_qnext o_qst o_flags o_vals o_whead
      o_cl_off o_cl_meta o_cl_aux o_cl_units o_wtail o_arena acap_s max_csz
      v np nn tick_lim : BitVec 32} {flip_sides second_pass : Bool}
    (hb : DefHdrBounds h) (hlen : DefArrLensOk h defExtractArrs vs)
    (htmk0 : TmkZeroArr vs.tarjan_mark h.cur_vars.toNat)
    (h16k : m8MinCap ≤ h.scratch_cap.toNat)
    (hv : v.toNat < h.cur_vars.toNat)
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hpos : ∀ i < np.toNat, GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[m8NegOff + j]?.getD 0#32))
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hmv2 : mv2.toNat = 2 * mv_s.toNat)
    (hcap_eq : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ h.scratch_cap.toNat)
    (hmax_csz : max_csz.toNat ≤ h.max_vars.toNat ∧ max_csz.toNat ≤ 65535)
    (ho1 : o_rsn = 4224#32 + mv_s) (ho2 : o_qprev = 4224#32 + 2#32 * mv_s)
    (ho3 : o_qnext = 4224#32 + 3#32 * mv_s) (ho4 : o_qst = 4224#32 + 4#32 * mv_s)
    (ho6 : o_flags = 4224#32 + 6#32 * mv_s) (ho9 : o_vals = 4224#32 + 9#32 * mv_s)
    (ho11 : o_whead = 4224#32 + 11#32 * mv_s) (ho29 : o_cl_off = 4224#32 + 29#32 * mv_s)
    (ho33 : o_cl_meta = 4224#32 + 33#32 * mv_s) (ho37 : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (ho41 : o_cl_units = 4224#32 + 41#32 * mv_s) (ho45 : o_wtail = 4224#32 + 45#32 * mv_s)
    (ho47 : o_arena = 4224#32 + 47#32 * mv_s)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs ⋆ F hp h vs ⋆ R) m0)
    (hQ : ∀ (r : BitVec 64) (fuel' : BitVec 64)
      (tmp' wsort' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
      let h' := h.set_fuel fuel'
      let vs' :=
        { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' }
      DefArrLensOk h' defExtractArrs vs' → TmkZeroArr tmk' h.cur_vars.toNat →
      fuel'.toNat ≤ h.fuel.toNat →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
      (r = 1#64 →
        let mv := (scr'[fkhMaxV]?.getD 0#32).toNat
        FidK6BufOk scr' ∧
        0 < (scr'[fkhNv]?.getD 0#32).toNat ∧
        (scr'[fkhNv]?.getD 0#32).toNat ≤ mv ∧
        (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * mv ∧
        (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat ∧
        DefK6Inv scr' ∧ DefK6CoreUnsat scr' ∧ DefK6MaskCoversCore scr' ∧
        ∃ exp : Nat → Nat,
          DefK6OrigMapped vs.arena vs.scratch_buf v.toNat np.toNat nn.toNat exp scr') →
      (r = 2#64 → DefK6TrivOk vs.arena vs.scratch_buf scr' v.toNat np.toNat nn.toNat) →
      (∀ i < m8PosMask, scr'[i]? = vs.scratch_buf[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = vs.scratch_buf[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defExtractArrs vs' ⋆ F hp h' vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fcExtractOuterExpr hp h.scratch_buf h.arena h.tarjan_mark h.wsort h.tmp_lits
      mv_s mv4 mv2 o_rsn o_qprev o_qnext o_qst o_flags o_vals o_whead
      o_cl_off o_cl_meta o_cl_aux o_cl_units o_wtail o_arena acap_s max_csz
      v np nn tick_lim flip_sides second_pass) m0 := by
  unfold fcExtractOuterExpr
  have hcur_le := hb.cur_vars_le
  have hmv_lt := hb.max_vars_lt
  have hdb : Ref.dimacsBound = 2 ^ 28 := rfl
  have hpl_nl := fc_shl1_add1_lt hv (by omega)
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hexp_len : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hm0_u : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ F hp h vs ⋆ R) m0 := by
    rw [arrSet_defExtract_unfold] at hm0; framecalc
  sym =>
    fstep; fstep
    ftactic =>
      refine wp_loop_inv
        (Inv := fun (p : Tup Val [i32, i32, i32, i32, i32, Ty.bool, i32]) m1 =>
          ∃ tmp1 exp1 tmk1 scr1 : List (BitVec 32),
            p.2.2.2.2.2.2.1.toNat ≤ 2 ∧
            p.1.toNat ≤ mv_s.toNat ∧ p.1.toNat ≤ 2 * h.cur_vars.toNat ∧
            p.2.1.toNat ≤ 2 * mv_s.toNat ∧ p.2.2.1.toNat ≤ acap_s.toNat ∧
            p.2.2.2.1.toNat ≤ p.2.1.toNat ∧
            FcTrivOk vs.arena vs.scratch_buf v.toNat np.toNat nn.toNat p.2.2.2.2.1 ∧
            tmp1.length = h.max_vars.toNat ∧ exp1.length = 2 * h.max_vars.toNat ∧
            tmk1.length = 2 * h.max_vars.toNat ∧ scr1.length = h.scratch_cap.toNat ∧
            FcTmkReg p.1.toNat h.cur_vars.toNat exp1 tmk1 ∧
            FcClsOk mv_s.toNat p.2.1.toNat p.2.2.1.toNat p.2.2.2.1.toNat scr1 ∧
            FcSemClsOk vs.arena vs.scratch_buf v.toNat np.toNat nn.toNat mv_s.toNat
              p.1.toNat p.2.1.toNat p.2.2.2.1.toNat exp1 scr1 ∧
            (∀ i < m8PosMask, scr1[i]? = vs.scratch_buf[i]?) ∧
            (∀ i, 4132 ≤ i → i < fidK6Base → scr1[i]? = vs.scratch_buf[i]?) ∧
            (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
              array (t := i32) h.tmp_lits tmp1 ⋆ array (t := i32) h.arena vs.arena ⋆
              array (t := i32) h.wsort exp1 ⋆ array (t := i32) h.tarjan_mark tmk1 ⋆
              array (t := i32) h.scratch_buf scr1 ⋆ F hp h vs ⋆ R) m1)
        (μ := fun p _ => 2 - p.2.2.2.2.2.2.1.toNat) ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨vs.tmp_lits, vs.wsort, vs.tarjan_mark, vs.scratch_buf,
              by decide, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by decide,
              fc_trivOk_init _ _ _ _ _, htmp_len, hexp_len, htmk_len, hscr_len,
              fc_tmkReg_init h.cur_vars.toNat _ _ htmk0, fc_clsOk_empty _ _,
              fc_semClsOk_empty _ _ _ _ _ _ _ _ _,
              fun _ _ => rfl, fun _ _ _ => rfl, hm0_u⟩
      · intro J ⟨v_nv, v_nc, v_al, v_nu, v_tv, v_ab, v_st, ⟨⟩⟩ m1
          ⟨tmp1, exp1, tmk1, scr1, hst_le, h1, h2, h3, h4, h5, htv,
            htp1, hex1, htm1, hs1, hr1, hc1, hsm1, hp0, hp1, hm1⟩ hcont
        rw [Blocks.get_here]
        let K284Inv : Tup Val [i32, i32, i32, i32, i32, Ty.bool, i32] → Mem 64 → Prop :=
          fun q m' =>
            ∃ tmp' exp' tmk' scr' : List (BitVec 32),
              tmp'.length = h.max_vars.toNat ∧ exp'.length = 2 * h.max_vars.toNat ∧
              tmk'.length = 2 * h.max_vars.toNat ∧ scr'.length = h.scratch_cap.toNat ∧
              q.1.toNat ≤ mv_s.toNat ∧ q.1.toNat ≤ 2 * h.cur_vars.toNat ∧
              q.2.1.toNat ≤ 2 * mv_s.toNat ∧ q.2.2.1.toNat ≤ acap_s.toNat ∧
              q.2.2.2.1.toNat ≤ q.2.1.toNat ∧
              FcTrivOk vs.arena vs.scratch_buf v.toNat np.toNat nn.toNat q.2.2.2.2.1 ∧
              FcTmkReg q.1.toNat h.cur_vars.toNat exp' tmk' ∧
              FcClsOk mv_s.toNat q.2.1.toNat q.2.2.1.toNat q.2.2.2.1.toNat scr' ∧
              FcSemClsOk vs.arena vs.scratch_buf v.toNat np.toNat nn.toNat mv_s.toNat
                q.1.toNat q.2.1.toNat q.2.2.2.1.toNat exp' scr' ∧
              (∀ i < m8PosMask, scr'[i]? = vs.scratch_buf[i]?) ∧
              (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = vs.scratch_buf[i]?) ∧
              (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena vs.arena ⋆
                array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
                array (t := i32) h.scratch_buf scr' ⋆ F hp h vs ⋆ R) m'
        refine wp_join_group (ts := []) (fun _ m_e => m_e = m1) ?_ ?_
        · intro _ _ m_e hme
          cases hme; rw [Blocks.get_here]
          exact fc_init_solve_wp hOps hWatch hSolve hCore hb hlen h16k
            hmv_lo hmv_hi hcap_eq ho1 ho2 ho3 ho4 ho6 ho9 ho11 ho29 ho33 ho37 ho45 ho47
            htp1 hex1 htm1 hs1 h1 h3 h4 hr1 htv hc1 hsm1 hp0 hp1 hm1 hQ
        · intro _ hExit
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic =>
                have hst_lt : v_st.toNat < 2 := by assumption
                have hst1 : (v_st + 1#32).toNat = v_st.toNat + 1 :=
                  fc_add1_toNat hst_lt (by decide)
                refine fc_side_switch_wp
                  (K := fun side cnt off_s mb lit_c =>
                    Expr.group (fun _ : Tup Cont [[i32, i32, i32, i32, i32, Ty.bool, i32]] =>
                      Blocks.cons (fun q : Tup Val [i32, i32, i32, i32, i32, Ty.bool, i32] =>
                        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var v_st, Arg.imm 1, ()))
                          fun p_st1 =>
                        Expr.jump (ts := [i32, i32, i32, i32, i32, Ty.bool, i32]) J
                          (Arg.var q.fst, Arg.var q.snd.fst, Arg.var q.snd.snd.fst,
                            Arg.var q.snd.snd.snd.fst, Arg.var q.snd.snd.snd.snd.fst,
                            Arg.var q.snd.snd.snd.snd.snd.fst, Arg.var p_st1.fst, ()))
                      Blocks.nil)
                    fun K284 =>
                    fcInnerLoopExpr hp h.tmp_lits h.arena h.wsort h.tarjan_mark
                      h.scratch_buf mv_s mv2 acap_s max_csz
                      o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
                      v_nv v_nc v_al v_nu v_tv v_ab side cnt off_s mb lit_c second_pass K284.fst)
                  hst_lt ?_
                intro side cnt off_s mb lit_c hside hcnt_eq hoff_eq hmb_eq hlit_eq
                obtain ⟨hcnt_le, hoff_val, hent⟩ :=
                  fc_side_setup hnp hnn hside hpos hneg hcnt_eq hoff_eq hmb_eq
                have hcnt_side : (side = 0#32 → cnt.toNat = np.toNat) ∧
                    (side = 1#32 → cnt.toNat = nn.toNat) :=
                  ⟨fun h0 => by rw [hcnt_eq.1 h0],
                   fun h1 => by rw [hcnt_eq.2 (by rw [h1]; decide)]⟩
                have hlit_side : lit_c.toNat =
                    if side = 0#32 then 2 * v.toNat else 2 * v.toNat + 1 := by
                  rcases hside with rfl | rfl
                  · rw [hlit_eq.1 rfl, ite_eq_left rfl]; exact hpl_nl.1
                  · have hne : (1#32 : BitVec 32) ≠ 0#32 := by decide
                    rw [hlit_eq.2 hne, ite_eq_right hne]; exact hpl_nl.2
                refine wp_join_group
                  (ts := [i32, i32, i32, i32, i32, Ty.bool, i32]) K284Inv ?_ ?_
                · intro _ q m'
                    ⟨tmp', exp', tmk', scr', ht', hw', htm', hs',
                      ha, hb2, hd, he, hf, hg, hr, hc', hsm', p0, p1, hm'⟩
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change 2 - (v_st + 1#32).toNat < 2 - v_st.toNat; rw [hst1]; omega
                    · ftactic =>
                        refine ⟨tmp', exp', tmk', scr', ?_,
                          ha, hb2, hd, he, hf, hg, ht', hw', htm', hs', hr, hc', hsm', p0, p1, hm'⟩
                        change (v_st + 1#32).toNat ≤ 2; rw [hst1]; omega
                · intro _ hK284
                  exact fc_inner_loop_wp (R := array (t := i8) h.values vs.values ⋆ F hp h vs ⋆ R)
                    hb htp1 har_len hex1 htm1
                    hs1 hmv_lo hmv_hi hmv2 hcap_eq hmax_csz ho29 ho33 ho37 ho41 ho47
                    h1 h2 h3 h4 h5 htv hside hcnt_le hoff_val hcnt_side hlit_side hent
                    hr1 hc1 hsm1 hp0 hp1 (by framecalc)
                    (fun a b d e f g j t' ex' tk' s' m'
                      hta hwa hma hsa ha hb2 hd he hf hg hr hc' hsm' p0 p1 hm' =>
                      hK284 (a, b, d, e, f, g, j, ()) m'
                        ⟨t', ex', tk', s', hta, hwa, hma, hsa,
                          ha, hb2, hd, he, hf, hg, hr, hc', hsm', p0, p1, by framecalc⟩)
            · ftactic => rfl
            · ftactic => rfl

/-! ## 3. Framed & Canonical WP Theorems for `kissat_def_kitten_extract_and_solve` -/

/-- Framed FrameCalc WP proof for `kissat_def_kitten_extract_and_solve`. -/
private theorem kissat_def_kitten_extract_and_solve_wp_framed (Γ : Env)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hOps : DefExtractFrameOps F)
    (hMv : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchCallSpecWith F))
    (hSolve : Γ.Has "kissat_def_kitten_solve" (defKittenSolveCallSpecWith F))
    (hCore : Γ.Has "kissat_def_kitten_core" (defKittenCoreCallSpecWith F)) :
    ∀ a m Q X, defKittenExtractAndSolveSpecWith F a m Q X →
      Func.wp Γ kissat_def_kitten_extract_and_solve_body a m Q X := by
  rintro ⟨hp, v, np, nn, mode, tick_lim, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hlen, htmk0, h16k, hv, hnp, hnn, hpos, hneg, hm0, hQ⟩
  unfold Func.wp kissat_def_kitten_extract_and_solve_body
  dsimp only
  have hm0_p : (Eq (h.At hp) ⋆ (ArrSet h defExtractArrs vs ⋆ F hp h vs ⋆ R)) m0 := by
    simpa only [sep_assoc] using hm0
  refine fc_extract_prologue_wp
    (K := fun mv_s mv4 mv2 o1 o2 o3 o4 o6 o9 o11 o29 o33 o37 o41 o45 o47
        scrPtr arPtr tmkPtr expPtr tmpPtr acap_s max_csz flip_sides second_pass =>
      fcExtractOuterExpr hp scrPtr arPtr tmkPtr expPtr tmpPtr
        mv_s mv4 mv2 o1 o2 o3 o4 o6 o9 o11 o29 o33 o37 o41 o45 o47 acap_s max_csz
        v np nn tick_lim flip_sides second_pass)
    hMv hb h16k hm0_p ?_
  intro mv_s mv4 mv2 o1 o2 o3 o4 o6 o9 o11 o29 o33 o37 o41 o45 o47 acap_s max_csz
    flip_sides second_pass
    hmv_lo hmv_hi hmv2 hcap_eq hmax_csz ho1 ho2 ho3 ho4 ho6 ho9 ho11 ho29 ho33 ho37 ho41 ho45 ho47
  exact fc_extract_outer_wp hOps hWatch hSolve hCore hb hlen htmk0 h16k hv hnp hnn hpos hneg
    hmv_lo hmv_hi hmv2 hcap_eq hmax_csz ho1 ho2 ho3 ho4 ho6 ho9 ho11 ho29 ho33 ho37 ho41 ho45 ho47
    hm0 hQ

/-- Canonical unframed FrameCalc WP proof for `kissat_def_kitten_extract_and_solve`,
certifying `Spec.Definition.defKittenExtractAndSolveSpec`. -/
public theorem kissat_def_kitten_extract_and_solve_wp (Γ : Env)
    (hMv : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec)
    (hSolve : Γ.Has "kissat_def_kitten_solve" defKittenSolveSpec)
    (hCore : Γ.Has "kissat_def_kitten_core" defKittenCoreSpec) :
    ∀ a m Q X, defKittenExtractAndSolveSpec a m Q X →
      Func.wp Γ kissat_def_kitten_extract_and_solve_body a m Q X := by
  rintro ⟨hp, v, np, nn, mode, tick_lim, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, htmk0, h16k, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine kissat_def_kitten_extract_and_solve_wp_framed Γ defExtractEmpFrame_ops hMv
    (adapt_watch_emp hWatch) (adapt_solve_emp hSolve) (adapt_core_emp hCore)
    (hp, v, np, nn, mode, tick_lim, ()) m Q X
    ⟨h, vs, R, hb, hlen, htmk0, h16k, hv, hnp, hnn, hpos, hneg, ?_, ?_⟩
  · unfold defGatesEmpFrame; simpa only [emp_sep, sep_assoc] using hm
  · intro r fuel' tmp' wsort' tmk' scr' m'
    dsimp only
    intro hlen' htmk' hfuel' hr_eq hr1 hr2 hp0' hp1' hm'
    refine hQ r fuel' tmp' wsort' tmk' scr' m' hlen' htmk' hfuel' hr_eq hr1 hr2 hp0' hp1' ?_
    unfold defGatesEmpFrame at hm'; simpa only [emp_sep, sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Definition
