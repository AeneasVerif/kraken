/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_equivalence_classes
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_solve
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_partition_stack
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_apply_core
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_substitute_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_save_core_to_top
public import LeanQbe.T.Examples.Kissat.Spec.Lib.KittenFull
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_raw
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ClassesHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# Merge, Partition Update, & `apply_bin_pair` Proofs (`Proofs.Sweep.ClassesMerge`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Kitten
open LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. C0 AST Shorthands -/

@[expose] public noncomputable def swClsMux32Ast
    (gl go a b : Val i32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p => k p.1) Blocks.nil) fun J =>
  swC32 .ult (Arg.var gl) (Arg.var go) fun c => Expr.jnz (Arg.var c.1)
    (Expr.jump J.1 (Arg.var a, ())) (Expr.jump J.1 (Arg.var b, ()))

@[expose] public noncomputable def swClsValActiveAst
    (svals sfl : Val i64) (repr_lit elim_lit : Val i32)
    (k_yes k_no : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swZ32 (Arg.var repr_lit) fun p1 => swA64 (Arg.var svals) (Arg.var p1.1) fun p2 =>
  Expr.load i8 (Arg.var p2.1) fun v1 => swTr8 (Arg.imm 0) fun t1 =>
  swSx8 (Arg.var v1) fun s1 => swSx8 (Arg.var t1.1) fun s2 =>
  swC32 .eq (Arg.var s1.1) (Arg.var s2.1) fun c1 => Expr.jnz (Arg.var c1.1)
    (swZ32 (Arg.var elim_lit) fun p3 => swA64 (Arg.var svals) (Arg.var p3.1) fun p4 =>
      Expr.load i8 (Arg.var p4.1) fun v2 => swTr8 (Arg.imm 0) fun t2 =>
      swSx8 (Arg.var v2) fun s3 => swSx8 (Arg.var t2.1) fun s4 =>
      swC32 .eq (Arg.var s3.1) (Arg.var s4.1) fun c2 => Expr.jnz (Arg.var c2.1)
        (swLshr32 (Arg.var repr_lit) (Arg.imm 1) fun vr =>
          swLoad32 (Arg.var sfl) (Arg.var vr.1) fun fl1 =>
          swN32 (Arg.var fl1) (Arg.imm 1) fun a1 =>
          swC32 .ne (Arg.var a1.1) (Arg.imm 0) fun c3 => Expr.jnz (Arg.var c3.1)
            (swLshr32 (Arg.var elim_lit) (Arg.imm 1) fun ve =>
              swLoad32 (Arg.var sfl) (Arg.var ve.1) fun fl2 =>
              swN32 (Arg.var fl2) (Arg.imm 1) fun a2 =>
              swC32 .ne (Arg.var a2.1) (Arg.imm 0) fun c4 => Expr.jnz (Arg.var c4.1)
                k_yes k_no)
            k_no)
        k_no)
    k_no

@[expose] public noncomputable def swClsMergeSubPartAst (hp k eqb svals sfl : Val i64)
    (part_n' neq repr_lit elim_lit : Val i32) (J_after : Cont [i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pn =>
      swA64 (Arg.var hp) (Arg.imm 1080) fun psc =>
      Expr.load i64 (Arg.var psc.1) fun sc =>
      swA64 (Arg.var sc) (Arg.imm 1) fun sc1 =>
      swA64 (Arg.var hp) (Arg.imm 1080) fun psc2 =>
      Expr.store (t := i64) (Arg.var sc1.1) (Arg.var psc2.1)
        (Expr.jump J_after (Arg.var part_n', Arg.var pn.1, ()))) Blocks.nil) fun Jc =>
    swZ32 (Arg.var neq) fun nqz =>
    swA64 (Arg.var hp) (Arg.imm 776) fun pcv =>
    Expr.load i64 (Arg.var pcv.1) fun cv =>
    swC64 .ult (Arg.var nqz.1) (Arg.var cv) fun c => Expr.jnz (Arg.var c.1)
      (swShl32 (Arg.var neq) (Arg.imm 1) fun e2 =>
        swZ32 (Arg.var e2.1) fun e2z => swM64 (Arg.var e2z.1) (Arg.imm 4) fun e2o =>
        swA64 (Arg.var eqb) (Arg.var e2o.1) fun ep0 =>
        Expr.store (t := i32) (Arg.var repr_lit) (Arg.var ep0.1)
          (swShl32 (Arg.var neq) (Arg.imm 1) fun e2b =>
            swA32 (Arg.var e2b.1) (Arg.imm 1) fun e21 =>
            swZ32 (Arg.var e21.1) fun e21z =>
            swM64 (Arg.var e21z.1) (Arg.imm 4) fun e21o =>
            swA64 (Arg.var eqb) (Arg.var e21o.1) fun ep1 =>
            Expr.store (t := i32) (Arg.var elim_lit) (Arg.var ep1.1)
              (swA32 (Arg.var neq) (Arg.imm 1) fun nq1 =>
                swOff4 (Arg.var k) (Arg.imm 24) fun pk24 =>
                Expr.store (t := i32) (Arg.var nq1.1) (Arg.var pk24.1)
                  (Expr.jump Jc.1 (Arg.var nq1.1, ())))))
      (Expr.jump Jc.1 (Arg.var neq, ()))) Blocks.nil) fun Jeqb =>
    swClsValActiveAst svals sfl repr_lit elim_lit
      (Expr.call (as := [i64, i32, i32]) (bs := [.bool])
        "kissat_sweep_substitute_literal"
        (Arg.var hp, Arg.var elim_lit, Arg.var repr_lit, ()) fun ok1 =>
        Expr.jnz (Arg.var ok1.1)
          (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.jump Jeqb.1 ()) Blocks.nil) fun Js10 =>
            swClsValActiveAst svals sfl repr_lit elim_lit
              (swX32 (Arg.var elim_lit) (Arg.imm 1) fun e1 =>
                swX32 (Arg.var repr_lit) (Arg.imm 1) fun r1 =>
                Expr.call (as := [i64, i32, i32]) (bs := [.bool])
                  "kissat_sweep_substitute_literal"
                  (Arg.var hp, Arg.var e1.1, Arg.var r1.1, ()) fun ok2 =>
                  Expr.jnz (Arg.var ok2.1)
                    (Expr.jump Js10.1 ()) (Expr.ret (Arg.imm 20, ())))
              (Expr.jump Js10.1 ()))
          (Expr.ret (Arg.imm 20, ())))
      (Expr.jump Jeqb.1 ())

@[expose] public noncomputable def swClsMergePostPartAst
    (hp k eqb : Val i64) (part_n' neq : Val i32)
    (repr_lit elim_lit : Val i32) (J_after : Cont [i32, i32]) : Expr Val Cont [i64] :=
  swA64 (Arg.var hp) (Arg.imm 816) fun pr => Expr.load i64 (Arg.var pr.1) fun srepr =>
  swA64 (Arg.var hp) (Arg.imm 64) fun pv => Expr.load i64 (Arg.var pv.1) fun svals =>
  swA64 (Arg.var hp) (Arg.imm 800) fun pf => Expr.load i64 (Arg.var pf.1) fun sfl =>
  swOff4 (Arg.var srepr) (Arg.var elim_lit) fun pa1 =>
  Expr.store (t := i32) (Arg.var repr_lit) (Arg.var pa1.1)
    (swX32 (Arg.var elim_lit) (Arg.imm 1) fun ex =>
      swOff4 (Arg.var srepr) (Arg.var ex.1) fun pa2 =>
      swX32 (Arg.var repr_lit) (Arg.imm 1) fun rx =>
      Expr.store (t := i32) (Arg.var rx.1) (Arg.var pa2.1)
        (swLshr32 (Arg.var elim_lit) (Arg.imm 1) fun ev1 =>
          swOff4 (Arg.var sfl) (Arg.var ev1.1) fun fpa =>
          swLshr32 (Arg.var elim_lit) (Arg.imm 1) fun ev2 =>
          swLoad32 (Arg.var sfl) (Arg.var ev2.1) fun flv =>
          swO32 (Arg.imm 1024) (Arg.imm 1073741824) fun m1 =>
          swO32 (Arg.var m1.1) (Arg.imm 536870912) fun m2 =>
          swNot32 (Arg.var m2.1) fun nm =>
          swN32 (Arg.var flv) (Arg.var nm.1) fun nflv =>
          Expr.store (t := i32) (Arg.var nflv.1) (Arg.var fpa.1)
            (swClsMergeSubPartAst hp k eqb svals sfl part_n' neq repr_lit elim_lit J_after)))

@[expose] public noncomputable def swClsMergeAst (hp k part eqb cone_elim : Val i64)
    (part_n neq _steps1 third lit other gl go : Val i32)
    (J_after : Cont [i32, i32]) : Expr Val Cont [i64] :=
  swClsMux32Ast gl go gl go fun repr_lit =>
  swClsMux32Ast gl go go gl fun elim_lit =>
  swClsMux32Ast gl go lit other fun keep_c =>
  swClsMux32Ast gl go other lit fun elim_c =>
  swLshr32 (Arg.var elim_c) (Arg.imm 1) fun ec =>
  swOff4 (Arg.var cone_elim) (Arg.var ec.1) fun pce =>
  Expr.store (t := i32) (Arg.imm 1) (Arg.var pce.1)
    (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pn =>
      swClsMergePostPartAst hp k eqb pn.1 neq repr_lit elim_lit J_after) Blocks.nil) fun Jp =>
      swC32 .eq (Arg.var third) (Arg.imm 0xFFFFFFFF#32) fun c3 => Expr.jnz (Arg.var c3.1)
        (swS32 (Arg.var part_n) (Arg.imm 3) fun pn3 => Expr.jump Jp.1 (Arg.var pn3.1, ()))
        (swS32 (Arg.var part_n) (Arg.imm 3) fun pn3 =>
          swOff4 (Arg.var part) (Arg.var pn3.1) fun pp3 =>
          Expr.store (t := i32) (Arg.var keep_c) (Arg.var pp3.1)
            (swS32 (Arg.var part_n) (Arg.imm 2) fun pn2 =>
              swOff4 (Arg.var part) (Arg.var pn2.1) fun pp2 =>
              Expr.store (t := i32) (Arg.imm 0xFFFFFFFF#32) (Arg.var pp2.1)
                (swS32 (Arg.var part_n) (Arg.imm 1) fun pn1 =>
                  Expr.jump Jp.1 (Arg.var pn1.1, ())))))

@[expose] public noncomputable def swClsApplyBinPairAst (hp k part eqb cone_elim : Val i64)
    (part_n neq steps1 third lit other gl go c0_off c0_cnt c1_off c1_cnt : Val i32)
    (J_after : Cont [i32, i32]) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_apply_core"
    (Arg.var hp, Arg.var c0_off, Arg.var c0_cnt, ()) fun ok1 =>
    Expr.jnz (Arg.var ok1.1)
      (swX32 (Arg.var go) (Arg.imm 1) fun go1 =>
        Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause_raw"
          (Arg.var hp, Arg.var gl, Arg.var go1.1, ()) fun ab1 =>
          swC64 .eq (Arg.var ab1.1) (Arg.imm 20) fun c20 => Expr.jnz (Arg.var c20.1)
            (Expr.ret (Arg.imm 20, ()))
            (swC64 .eq (Arg.var ab1.1) (Arg.imm 2) fun c2 => Expr.jnz (Arg.var c2.1)
              (swA64 (Arg.var hp) (Arg.imm 760) fun po =>
                Expr.store (t := i64) (Arg.imm 1) (Arg.var po.1) (Expr.ret (Arg.imm 1, ())))
              (Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_apply_core"
                (Arg.var hp, Arg.var c1_off, Arg.var c1_cnt, ()) fun ok2 =>
                Expr.jnz (Arg.var ok2.1)
                  (swX32 (Arg.var gl) (Arg.imm 1) fun gl1 =>
                    Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause_raw"
                      (Arg.var hp, Arg.var gl1.1, Arg.var go, ()) fun ab2 =>
                      swC64 .eq (Arg.var ab2.1) (Arg.imm 20) fun c20b => Expr.jnz (Arg.var c20b.1)
                        (Expr.ret (Arg.imm 20, ()))
                        (swC64 .eq (Arg.var ab2.1) (Arg.imm 2) fun c2b => Expr.jnz (Arg.var c2b.1)
                          (swA64 (Arg.var hp) (Arg.imm 760) fun po =>
                            Expr.store (t := i64) (Arg.imm 1) (Arg.var po.1)
                              (Expr.ret (Arg.imm 1, ())))
                          (swClsMergeAst hp k part eqb cone_elim part_n neq steps1 third lit
                            other gl go J_after)))
                  (Expr.ret (Arg.imm 20, ())))))
      (Expr.ret (Arg.imm 20, ()))

/-! ## 2. Merge, Partition Update, & `apply_bin_pair` Proofs -/

private theorem classes_mux32_wp {Γ Q X gl go a b m} (k : Val i32 → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if gl.toNat < go.toNat then a else b)) m) :
    wp Γ Q X (swClsMux32Ast gl go a b k) m := by
  unfold swClsMux32Ast
  refine wp_join_group (fun (p : Tup Val [i32]) m' =>
      p.1 = (if gl.toNat < go.toNat then a else b) ∧ m' = m) ?_ ?_
  · rintro J ⟨v, ⟨⟩⟩ m' ⟨rfl, rfl⟩; rw [Blocks.get_here]; exact hk
  · intro J hJ; dsimp only [swC32]
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨by simp [show gl.toNat < go.toNat by assumption], rfl⟩
      · ftactic => exact ⟨by simp [show ¬(gl.toNat < go.toNat) by assumption], rfl⟩

private theorem classes_valActive_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {h : FullHdr}
    {vals : List (BitVec 8)} {fls : List (BitVec 32)} {rl el : BitVec 32}
    {R_rem : Mem 64 → Prop} {m : Mem 64}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvl : vals.length = 2 * h.max_vars.toNat) (hfl : fls.length = h.max_vars.toNat)
    (hrl : rl.toNat < 2 * h.cur_vars.toNat) (hel : el.toNat < 2 * h.cur_vars.toNat)
    (hm : (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fls ⋆ R_rem) m)
    (ky kn : Expr Val Cont [i64]) (hky : wp Γ Q X ky m) (hkn : wp Γ Q X kn m) :
    wp Γ Q X (swClsValActiveAst h.values h.flags rl el ky kn) m := by
  unfold swClsValActiveAst
  have hrl_bd : (BitVec.setWidth 64 rl).toNat < vals.length := by
    rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat]; omega
  have hel_bd : (BitVec.setWidth 64 el).toNat < vals.length := by
    rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat]; omega
  have hrv_bd : (BitVec.setWidth 64 (rl >>> 1#32)).toNat < fls.length := by
    rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, classes_bv32_lshr1_toNat]; omega
  have hev_bd : (BitVec.setWidth 64 (el >>> 1#32)).toNat < fls.length := by
    rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, classes_bv32_lshr1_toNat]; omega
  dsimp only [swZ32, swA64, swTr8, swSx8, swC32, swLshr32, swLoad32, swOff4, swM64, swN32]
  sym =>
    fsteps_nogrp <;> ftactic => first | exact hky | exact hkn

set_option framecalc.foldPk false in
private theorem classes_merge_subPart_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n' neq rl el : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n' neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hrl_lt : rl.toNat < 2 * h.cur_vars.toNat) (hel_lt : el.toNat < 2 * h.cur_vars.toNat)
    (hdiv : rl.toNat / 2 ≠ el.toNat / 2) (heq : LitEquiv (cnfOfClauses F_cur) rl.toNat el.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_after : Cont [i32, i32])
    (hJ_after : ∀ h' vs' neq' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_after (part_n', neq', ()) m') :
    wp Γ Q X (swClsMergeSubPartAst hp k h.work_stk2 h.values h.flags part_n' neq rl el
      J_after) m := by
  unfold swClsMergeSubPartAst
  have hcv_mv := hu.bounds.dense.cur_vars_le
  refine wp_join_group (fun (_ : Tup Val []) m2 => ∃ h2 vs2,
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h2 vs2 part_n' neq ∧
    ClassesPtrs h₀ h2 vs₀ k assump k_ext ∧
    (Eq (h2.At hp) ⋆ ArrSet h2 sweepClassesArrs vs2 ⋆ R) m2) ?_ ?_
  · rintro Jeqb ⟨⟩ m2 ⟨h2, vs2, hu2, hpt2, hm2⟩
    rw [Blocks.get_here]
    refine wp_join_group (fun (pn : Tup Val [i32]) m3 => ∃ h3 vs3,
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h3 vs3 part_n' pn.1 ∧
      ClassesPtrs h₀ h3 vs₀ k assump k_ext ∧
      (Eq (h3.At hp) ⋆ ArrSet h3 sweepClassesArrs vs3 ⋆ R) m3) ?_ ?_
    · rintro Jc ⟨nq', ⟨⟩⟩ m3 ⟨h3, vs3, hu3, hpt3, hm3⟩
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          let h3' := h3.set_sweep_cnt (h3.sweep_cnt + 1#64)
          have hcfg3 : h3.CfgEq h3' := rfl
          have hb3' : SweepHdrBounds h3' :=
            { dense := ⟨hu3.bounds.dense.max_vars_lt, hu3.bounds.dense.arena_cap_lt,
                hu3.bounds.dense.wcap_lt, hu3.bounds.dense.cur_vars_le,
                hu3.bounds.dense.arena_len_le, hu3.bounds.dense.wlen_le,
                hu3.bounds.dense.trail_end_le, hu3.bounds.dense.propagated_le⟩
              scratch_cap_lt := hu3.bounds.scratch_cap_lt
              tmp_len_le := hu3.bounds.tmp_len_le
              min_clr_len_le := hu3.bounds.min_clr_len_le }
          have hu3' : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h3' vs3 part_n' nq' :=
            { hu3 with
              fr := hu3.fr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
                hu3.dense.cur_level_zero⟩
              bounds := hb3'
              khdr := sweepKittenHdr_of_frame hu3.khdr hb3' hcfg3
              lens := arrLensOk_congr_hdr hcfg3 hu3.lens
              dense := sweepDenseInvW_congr hu3.dense rfl rfl rfl rfl hu3.dense.cur_level_zero rfl
                hu3.dense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
                hu3.dense.lit_marks_clear
              cone := sweepConeOk_congr hu3.cone rfl rfl rfl (fun _ _ => rfl) hu3.cone.inv rfl }
          exact hJ_after h3' vs3 nq' _ hu3' (classesPtrs_congr hpt3 hcfg3)
            (by rw [← ArrSet.congr_hdr hcfg3]; framecalc)
    · intro Jc hJc
      have hk_eq := hpt2.k_eq
      have hscr_ge := hu2.cone.scr_ge
      have hcap_lt := hu2.bounds.scratch_cap_lt
      have hscr_len : vs2.scratch_buf.length = h2.scratch_cap.toNat :=
        hu2.lens .scratch_buf (by decide)
      have hws2_len : vs2.work_stk2.length = 2 * h2.max_vars.toNat :=
        hu2.lens .work_stk2 (by decide)
      have hL := kittenLayoutOfCap_valid hscr_ge hcap_lt
      have hL_scr := kittenLayoutOfCap_scrLen hscr_ge
      obtain ⟨hkb_le, hscr_L, hkb32⟩ := classes_k6Base_lt hscr_ge hcap_lt
      have hmv2 := hu2.bounds.dense.max_vars_lt
      have hcv2 := hu2.bounds.dense.cur_vars_le
      dsimp only [swZ32, swA64, swC64]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt_cv : neq.toNat < h2.cur_vars.toNat := by
              have hc : neq.toNat % 2 ^ 64 < h2.cur_vars.toNat := by assumption
              rwa [Nat.mod_eq_of_lt (Nat.lt_trans neq.isLt (by decide : 2 ^ 32 < 2 ^ 64))] at hc
            have hshl2 : (neq <<< 1#32 : BitVec 32).toNat = 2 * neq.toNat :=
              bv32_shl1_0 (by unfold dimacsBound at hmv2; omega)
            have he2_bd : (BitVec.setWidth 64 (neq <<< 1#32)).toNat < vs2.work_stk2.length := by
              rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, hshl2, hws2_len]; omega
            have he21_bd : (BitVec.setWidth 64 ((neq <<< 1#32) + 1#32)).toNat <
                (vs2.work_stk2.set (2 * neq.toNat) rl).length := by
              rw [List.length_set, FC.C0Stepper.normIdx_bv32_setWidth64_toNat, BitVec.toNat_add,
                hshl2, hws2_len]
              simp only [BitVec.toNat_ofNat]; omega
            have h24_lt : (kittenLayoutOfCap h2.scratch_cap.toNat).k6Base + 24 <
                vs2.scratch_buf.length :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 24 < 32) _)
                ((hscr_L.trans hscr_len.symm) ▸ hkb_le)
            have he24 : (BitVec.setWidth 64 (BitVec.ofNat 32
                ((kittenLayoutOfCap h2.scratch_cap.toNat).k6Base + 24))).toNat =
                (kittenLayoutOfCap h2.scratch_cap.toNat).k6Base + 24 := by
              have : (kittenLayoutOfCap h2.scratch_cap.toNat).k6Base + 24 < 2 ^ 32 :=
                Nat.lt_trans (Nat.add_lt_add_left (by decide : 24 < 32) _) hkb32
              rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt this]
            have h24_bd : (BitVec.setWidth 64 (BitVec.ofNat 32
                ((kittenLayoutOfCap h2.scratch_cap.toNat).k6Base + 24))).toNat <
                vs2.scratch_buf.length := by
              rw [he24]; exact h24_lt
            have hcfg2 : h.CfgEq h2 :=
              Eq.trans (hu2.fr.hdr.cfg : h2.cfg = h₀.cfg) (hu.fr.hdr.cfg : h.cfg = h₀.cfg).symm
            rw [sweepClasses_carve_ws2Scr h2 vs2] at hm2
            rw [show h.work_stk2 = h2.work_stk2 from (congrArg FullHdrCfg.work_stk2 hcfg2).symm]
            dsimp only [swShl32, swM64, swA32, swOff4]
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i hws1_eq _ _ _ ws2' hws2_eq _ _ m4 _ hscr_eq _ hm4
                let L2 := kittenLayoutOfCap h2.scratch_cap.toNat
                let ws4 := (vs2.work_stk2.set (2 * neq.toNat) rl).set (2 * neq.toNat + 1) el
                have hws_eq : ws2' = ws4 := by rw [hws2_eq, hws1_eq]
                rw [hws_eq, hscr_eq] at hm4
                obtain ⟨hscr4_len, hscr4_pre, hks4⟩ := kittenStateOfScratch_set_neq hL
                  (hscr_len.trans hL_scr.symm) hu2.cone.inv (neq + 1#32)
                have hinv4 : KittenInv L2 (ConeModelSet F_cur (sweepKExt L2 vs2.scratch_buf)
                    (kittenStateOfScratch L2 vs2.scratch_buf).nv.toNat)
                    (kittenStateOfScratch L2 (vs2.scratch_buf.set (L2.k6Base + 24)
                      (neq + 1#32))) := by
                  rw [hks4]; exact kittenInv_set_neq (neq + 1#32) hu2.cone.inv
                have htail4 : kittenTailEq L2 (kittenStateOfScratch L2 vs2.scratch_buf)
                    (kittenStateOfScratch L2 (vs2.scratch_buf.set (L2.k6Base + 24)
                      (neq + 1#32))) := by
                  rw [hks4]; exact ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl⟩⟩
                have hhwm4 := sweepHwmOk_of_tailEq hu2.hwm rfl htail4 (by rw [hks4])
                let scr4 := vs2.scratch_buf.set (L2.k6Base + 24) (neq + 1#32)
                let vs_s := vs2.set .scratch_buf scr4
                let vs4 := vs_s.set .work_stk2 ws4
                have hvs4_scr : vs4.scratch_buf = scr4 := rfl
                have hks4_u : kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
                    vs4.scratch_buf =
                    { kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat) vs2.scratch_buf
                      with neq := neq + 1#32 } := hvs4_scr ▸ hks4
                have hws4_len : ws4.length = 2 * h2.max_vars.toNat :=
                  (List.length_set ..).trans ((List.length_set ..).trans hws2_len)
                have hcv2_eq : h2.cur_vars = h.cur_vars := hu2.cv.trans hu.cv.symm
                have heqb4 := sweepEqBufOk_push hu2.eqb_ok hlt_cv
                  (by rw [hws2_len]; omega) (by rw [hws2_len]; omega)
                  (hcv2_eq ▸ hrl_lt) (hcv2_eq ▸ hel_lt) heq
                have hu4 : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h2 vs4 part_n' (neq + 1#32) :=
                  { hu2 with
                    dense := sweepDenseInvW_congr hu2.dense rfl rfl rfl rfl
                      hu2.dense.cur_level_zero rfl hu2.dense.witness.inconsistent_sound
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl hu2.dense.lit_marks_clear
                    lens := arrLensOk_set (arrLensOk_set hu2.lens .scratch_buf scr4
                      (hscr4_len.trans hL_scr)) .work_stk2 ws4 hws4_len
                    out := fun a ha => by
                      dsimp only [vs4, vs_s]
                      rw [ArrVals.get_set_ne vs_s (a := .work_stk2) (b := a)
                          (fun he => ha (by subst he; decide)) ws4,
                        ArrVals.get_set_ne vs2 (a := .scratch_buf) (b := a)
                          (fun he => ha (by subst he; decide)) scr4]
                      exact hu2.out a ha
                    cone := sweepConeOk_congr hu2.cone rfl rfl rfl hscr4_pre hinv4
                      (by rw [hks4_u])
                    hwm := hhwm4
                    mv_eq := (show (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
                      vs4.scratch_buf).max_v = (kittenStateOfScratch (kittenLayoutOfCap
                      h2.scratch_cap.toNat) vs2.scratch_buf).max_v from by
                      rw [hks4_u]).trans hu2.mv_eq
                    nv_eq := (show (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
                      vs4.scratch_buf).nv = (kittenStateOfScratch (kittenLayoutOfCap
                      h2.scratch_cap.toNat) vs2.scratch_buf).nv from by
                      rw [hks4_u]).trans hu2.nv_eq
                    neq_eq := by rw [hks4_u]
                    eqb_ok := by
                      change SweepEqBufOk F_cur h2.cur_vars.toNat ws4 (neq + 1#32).toNat
                      have hnq1 : (neq + 1#32).toNat = neq.toNat + 1 := by
                        unfold dimacsBound at hmv2
                        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      rw [hnq1]; exact hcv2_eq ▸ heqb4
                    part_ok := by
                      change SweepPartStackOk (kittenStateOfScratch
                        (kittenLayoutOfCap h2.scratch_cap.toNat) vs4.scratch_buf).nv.toNat
                        h2.max_vars.toNat part_n'.toNat vs2.sim_sig
                      rw [hks4_u]; exact hu2.part_ok }
                have hrest4 : ArrSet h2 (sweepClassesArrs.filter (· ∉ [.work_stk2, .scratch_buf]))
                    vs4 = ArrSet h2 (sweepClassesArrs.filter (· ∉ [.work_stk2, .scratch_buf]))
                    vs2 :=
                  ArrSet.congr_vals fun a ha => by
                    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
                      not_or, decide_eq_true_eq] at ha
                    dsimp only [vs4, vs_s]
                    rw [ArrVals.get_set_ne vs_s (a := .work_stk2) (b := a)
                        (fun he => ha.2.1 he) ws4,
                      ArrVals.get_set_ne vs2 (a := .scratch_buf) (b := a)
                        (fun he => ha.2.2 he) scr4]
                have hm4' : (Eq (h2.At hp) ⋆ ArrSet h2 sweepClassesArrs vs4 ⋆ R) m4 := by
                  rw [sweepClasses_carve_ws2Scr h2 vs4, hrest4]
                  dsimp only [FullHdr.At, vs4, vs_s, scr4]
                  exact sep_cast hm4 (by ac_rfl)
                exact ⟨h2, vs4, hu4, hpt2, hm4'⟩
        · ftactic => exact ⟨h2, vs2, hu2, hpt2, hm2⟩
  · intro Jeqb hJeqb
    have hact1 : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.values, .flags])) vs ⋆
          R)) m := by
      rw [sweepClasses_carve_valsFlags h vs] at hm; exact sep_cast hm (by ac_rfl)
    refine classes_valActive_wp hcv_mv (hu.lens .values (by decide)) (hu.lens .flags (by decide))
      hrl_lt hel_lt hact1 _ _ ?_ (hJeqb () m ⟨h, vs, hu, hpt, hm⟩)
    clear hact1
    refine classes_subLit_wp E.hSubLit hu hel_lt hrl_lt (Ne.symm hdiv) (litEquiv_symm heq) hm _
      fun ok1 h2 vs2 m2 hu2 hfail1 hm2 => ?_
    dsimp only
    cases ok1
    · sym => fsteps_nogrp; ftactic =>
        exact E.hQ 20#64 h2 vs2 m2 hu2.fr hu2.cv hu2.fuel hu2.bounds hu2.dense hu2.lens hu2.out
          hu2.ws1 hu2.refs hu2.repr_ok (fun i hi h2a h3a h24a h25a _ =>
            hu2.gu_other i hi h2a h3a h24a h25a)
          hu2.hwm.1 (Or.inr rfl) (fun c => absurd c (by decide)) (fun _ => hfail1 rfl) hm2
    · sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun (_ : Tup Val []) m3 => ∃ h3 vs3,
            ClassesStateInv F0 F_cur h₀ hp nv vs₀ h3 vs3 part_n' neq ∧
            ClassesPtrs h₀ h3 vs₀ k assump k_ext ∧
            (Eq (h3.At hp) ⋆ ArrSet h3 sweepClassesArrs vs3 ⋆ R) m3) ?_ ?_
          · rintro Js10 ⟨⟩ m3 ⟨h3, vs3, hu3, hpt3, hm3⟩
            rw [Blocks.get_here]; exact hJeqb () m3 ⟨h3, vs3, hu3, hpt3, hm3⟩
          · intro Js10 hJs10
            have hcfg2 : h.CfgEq h2 :=
              Eq.trans (hu2.fr.hdr.cfg : h2.cfg = h₀.cfg) (hu.fr.hdr.cfg : h.cfg = h₀.cfg).symm
            have hpt2 := classesPtrs_congr hpt hcfg2
            have hcv2 := hu2.bounds.dense.cur_vars_le
            have hact2 : (array (t := i8) h2.values vs2.values ⋆ array (t := i32) h2.flags
                vs2.flags ⋆ (Eq (h2.At hp) ⋆
                  ArrSet h2 (sweepClassesArrs.filter (· ∉ [.values, .flags])) vs2 ⋆ R)) m2 := by
              rw [sweepClasses_carve_valsFlags h2 vs2] at hm2; exact sep_cast hm2 (by ac_rfl)
            rw [show h.values = h2.values from (congrArg FullHdrCfg.values hcfg2).symm,
              show h.flags = h2.flags from (congrArg FullHdrCfg.flags hcfg2).symm]
            have hcv2_eq : h2.cur_vars = h.cur_vars := hu2.cv.trans hu.cv.symm
            refine classes_valActive_wp hcv2 (hu2.lens .values (by decide))
              (hu2.lens .flags (by decide)) (hcv2_eq ▸ hrl_lt) (hcv2_eq ▸ hel_lt) hact2 _ _ ?_
              (hJs10 () m2 ⟨h2, vs2, hu2, hpt2, hm2⟩)
            clear hact2
            have he1_lt : (el ^^^ 1#32).toNat < 2 * h2.cur_vars.toNat :=
              classes_xor1_lt (hcv2_eq ▸ hel_lt)
            have hr1_lt : (rl ^^^ 1#32).toNat < 2 * h2.cur_vars.toNat :=
              classes_xor1_lt (hcv2_eq ▸ hrl_lt)
            have hne1 : (el ^^^ 1#32).toNat / 2 ≠ (rl ^^^ 1#32).toNat / 2 := by
              rw [bv32_lit_xor1, bv32_lit_xor1, ← Nat.div_add_mod el.toNat 2,
                nat_xor1_lit2 (el.toNat / 2) (el.toNat % 2) (Nat.mod_lt _ (by decide)),
                ← Nat.div_add_mod rl.toNat 2,
                nat_xor1_lit2 (rl.toNat / 2) (rl.toNat % 2) (Nat.mod_lt _ (by decide))]
              omega
            have heq1 : LitEquiv (cnfOfClauses F_cur) (el ^^^ 1#32).toNat (rl ^^^ 1#32).toNat := by
              rw [bv32_lit_xor1, bv32_lit_xor1]; exact litEquiv_xor1 (litEquiv_symm heq)
            refine classes_subLit_wp E.hSubLit hu2 he1_lt hr1_lt hne1 heq1 hm2 _
              fun ok2 h3 vs3 m3 hu3 hfail2 hm3 => ?_
            dsimp only
            cases ok2
            · sym => fsteps_nogrp; ftactic =>
                exact E.hQ 20#64 h3 vs3 m3 hu3.fr hu3.cv hu3.fuel hu3.bounds hu3.dense hu3.lens
                  hu3.out hu3.ws1 hu3.refs hu3.repr_ok (fun i hi h2a h3a h24a h25a _ =>
                    hu3.gu_other i hi h2a h3a h24a h25a)
                  hu3.hwm.1 (Or.inr rfl) (fun c => absurd c (by decide)) (fun _ => hfail2 rfl) hm3
            · sym => fsteps_nogrp; ftactic =>
                exact ⟨h3, vs3, hu3, classesPtrs_congr hpt2
                  (Eq.trans (hu3.fr.hdr.cfg : h3.cfg = h₀.cfg)
                    (hu2.fr.hdr.cfg : h2.cfg = h₀.cfg).symm), hm3⟩

set_option framecalc.foldPk false in
private theorem classes_merge_postPart_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n' neq rl el : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n' neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hrl_lt : rl.toNat < 2 * h.cur_vars.toNat) (hel_lt : el.toNat < 2 * h.cur_vars.toNat)
    (hlt_re : rl.toNat < el.toNat) (hdiv : rl.toNat / 2 ≠ el.toNat / 2)
    (heq : LitEquiv (cnfOfClauses F_cur) rl.toNat el.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_after : Cont [i32, i32])
    (hJ_after : ∀ h' vs' neq' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_after (part_n', neq', ()) m') :
    wp Γ Q X (swClsMergePostPartAst hp k h.work_stk2 part_n' neq rl el J_after) m := by
  unfold swClsMergePostPartAst
  have hmv_lt := hu.bounds.dense.max_vars_lt
  have hcv_mv := hu.bounds.dense.cur_vars_le
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hu.lens .repr (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hu.lens .flags (by decide)
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hu.lens .values (by decide)
  have hel_bd : (BitVec.setWidth 64 el).toNat < vs.repr.length := by
    rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat]; omega
  have hx1_bd : (BitVec.setWidth 64 (el ^^^ 1#32)).toNat <
      (vs.repr.set el.toNat rl).length := by
    rw [List.length_set, hrp_len, FC.C0Stepper.normIdx_bv32_setWidth64_toNat]
    exact classes_xor1_lt (by omega)
  have hev_bd : (BitVec.setWidth 64 (el >>> 1#32)).toNat < vs.flags.length := by
    rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, classes_bv32_lshr1_toNat]; omega
  have hm_rf : (Eq (h.At hp) ⋆ array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.flags vs.flags ⋆
      ArrSet h (sweepClassesArrs.filter (· ∉ [.repr, .flags])) vs ⋆ R) m := by
    rw [sweepClasses_carve_reprFlags h vs] at hm; exact sep_cast hm (by ac_rfl)
  clear hm
  dsimp only [swA64, swOff4, swZ32, swM64, swX32, swLshr32, swLoad32, swO32, swNot32, swN32]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 rp1 hrp1 hlen1 hm1
      clear hm_rf
      have hx1_bd1 : (BitVec.setWidth 64 (el ^^^ 1#32)).toNat < rp1.length := by
        rw [hlen1, hrp_len, FC.C0Stepper.normIdx_bv32_setWidth64_toNat]
        exact classes_xor1_lt (by omega)
      have hx1_a : (el ^^^ 1#32).toNat < rp1.length := by
        rw [hlen1, hrp_len]; exact classes_xor1_lt (by omega)
      have hx1_b : el.toNat ^^^ 1 < rp1.length := by
        simpa only [bv32_lit_xor1] using hx1_a
      have hev_a : (el >>> 1#32).toNat < vs.flags.length := by
        rw [classes_bv32_lshr1_toNat]; omega
      have hev_b : el.toNat / 2 < vs.flags.length := by omega
      dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m2 rp2 hrp2 _ hm2 m3 fl' hfl' _ hm3
          have hrp' : rp2 = (vs.repr.set el.toNat rl).set (el ^^^ 1#32).toNat (rl ^^^ 1#32) := by
            rw [hrp2, hrp1]
          have hcv_even : (2 * h.cur_vars.toNat) % 2 = 0 := by omega
          obtain ⟨hrp_len', hrepr'⟩ := congReprInv_merge_pair hu.repr_ok hcv_even hrl_lt
            hel_lt hlt_re hdiv heq
          have hrp2_len : rp2.length = 2 * h.max_vars.toNat := by
            rw [hrp']; exact hrp_len'.trans hrp_len
          have hfl_len' : fl'.length = h.max_vars.toNat := by
            rw [hfl', List.length_set, hfl_len]
          let vs_r := vs.set .repr rp2
          let vs1 := vs_r.set .flags fl'
          have hrest : ArrSet h (sweepClassesArrs.filter (· ∉ [.repr, .flags])) vs1 =
              ArrSet h (sweepClassesArrs.filter (· ∉ [.repr, .flags])) vs :=
            ArrSet.congr_vals fun a ha => by
              simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, not_or,
                decide_eq_true_eq] at ha
              rw [ArrVals.get_set_ne vs_r (a := .flags) (b := a) (fun he => ha.2.2 he) fl',
                ArrVals.get_set_ne vs (a := .repr) (b := a) (fun he => ha.2.1 he) rp2]
          have hm1' : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs1 ⋆ R) m3 := by
            rw [sweepClasses_carve_reprFlags h vs1, hrest]
            exact sep_cast hm3 (by dsimp only [vs1, vs_r]; ac_rfl)
          have hu1 : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs1 part_n' neq :=
            { hu with
              dense := sweepDenseInvW_set_flags (vs := vs_r)
                (sweepDenseInvW_congr hu.dense rfl rfl rfl rfl hu.dense.cur_level_zero rfl
                  hu.dense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  hu.dense.lit_marks_clear) fl'
              lens := arrLensOk_set (arrLensOk_set hu.lens .repr rp2 hrp2_len) .flags fl'
                hfl_len'
              out := fun a ha => by
                rw [ArrVals.get_set_ne vs_r (a := .flags) (b := a)
                    (fun he => ha (by subst he; decide)) fl',
                  ArrVals.get_set_ne vs (a := .repr) (b := a)
                    (fun he => ha (by subst he; decide)) rp2]
                exact hu.out a ha
              repr_ok := show CongReprInv F_cur (2 * h.cur_vars.toNat) rp2 from hrp' ▸ hrepr'
              cone := sweepConeOk_congr hu.cone rfl rfl rfl (fun _ _ => rfl) hu.cone.inv rfl }
          clear hm1 hm2 hm3
          exact classes_merge_subPart_wp E hu1 hpt hrl_lt hel_lt hdiv heq hm1' J_after hJ_after

set_option framecalc.foldPk false in
private theorem classes_merge_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 third lit other gl go : BitVec 32} {vs₀ vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hpart3 : 3 ≤ part_n.toNat)
    (hlit : lit = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 3]?.getD 0#32)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hgl : gl.toNat < 2 * h.cur_vars.toNat) (hgo : go.toNat < 2 * h.cur_vars.toNat)
    (hdiv : gl.toNat / 2 ≠ go.toNat / 2)
    (heq : LitEquiv (cnfOfClauses F_cur) gl.toNat go.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_after : Cont [i32, i32])
    (hJ_after : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_after (part_n', neq', ()) m') :
    wp Γ Q X (swClsMergeAst hp k h.sim_sig h.work_stk2 h.min_clr
      part_n neq steps1 third lit other gl go J_after) m := by
  unfold swClsMergeAst
  refine classes_mux32_wp _ ?_; refine classes_mux32_wp _ ?_
  refine classes_mux32_wp _ ?_; refine classes_mux32_wp _ ?_
  let repr_lit := if gl.toNat < go.toNat then gl else go
  let elim_lit := if gl.toNat < go.toNat then go else gl
  let keep_c := if gl.toNat < go.toNat then lit else other
  let elim_c := if gl.toNat < go.toNat then other else lit
  have hne : gl ≠ go := fun c => hdiv (by rw [c])
  have hlt_re : repr_lit.toNat < elim_lit.toNat := by
    dsimp only [repr_lit, elim_lit]
    split
    · exact ‹_›
    · exact Nat.lt_of_le_of_ne (by omega) (fun c => hne (BitVec.eq_of_toNat_eq c).symm)
  have hrl_lt : repr_lit.toNat < 2 * h.cur_vars.toNat := by
    dsimp only [repr_lit]; split <;> assumption
  have hel_lt : elim_lit.toNat < 2 * h.cur_vars.toNat := by
    dsimp only [elim_lit]; split <;> assumption
  have hdiv_re : repr_lit.toNat / 2 ≠ elim_lit.toNat / 2 := by
    dsimp only [repr_lit, elim_lit]; split; exact hdiv; exact Ne.symm hdiv
  have heq_re : LitEquiv (cnfOfClauses F_cur) repr_lit.toNat elim_lit.toNat := by
    dsimp only [repr_lit, elim_lit]; split; exact heq; exact litEquiv_symm heq
  have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  have hpn_le := hp_u32.1
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
  have hmcl_len : vs.min_clr.length = h.max_vars.toNat := hu.lens .min_clr (by decide)
  have hlast_ff := hp_u32.2.2.1 (by omega)
  have hlit_ne : lit ≠ 0xFFFFFFFF#32 := by
    rw [hlit]; exact (hp_u32.2.2.2.1 hpart3 _ (by omega) hlast_ff).2.2
  have hoth_ne : other ≠ 0xFFFFFFFF#32 := by
    rw [hoth]; exact (hp_u32.2.2.2.1 hpart3 _ (by omega) hlast_ff).2.1
  have helim_lt : elim_c.toNat < 2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).nv.toNat := by
    dsimp only [elim_c]; split
    · rw [hoth]
      exact (hp_u32.2.1 (part_n.toNat - 2) (by omega)).elim (fun c => absurd (hoth ▸ c) hoth_ne) id
    · rw [hlit]
      exact (hp_u32.2.1 (part_n.toNat - 3) (by omega)).elim (fun c => absurd (hlit ▸ c) hlit_ne) id
  have hec_bd : (BitVec.setWidth 64 (elim_c >>> 1#32)).toNat < vs.min_clr.length := by
    rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, classes_bv32_lshr1_toNat, hmcl_len]
    have := hu.cone.ks_nv_le_cv; have := hu.bounds.dense.cur_vars_le; omega
  have hm_mc : (array (t := i32) h.min_clr vs.min_clr ⋆ Eq (h.At hp) ⋆
      ArrSet h (sweepClassesArrs.filter (· ∉ [.min_clr])) vs ⋆ R) m := by
    rw [sweepClasses_carve_minClr h vs] at hm; exact sep_cast hm (by ac_rfl)
  dsimp only [swLshr32, swOff4, swZ32, swM64, swA64]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 mcl1 hmcl1 hlen1 hm1
      let vs1 := vs.set .min_clr mcl1
      have hrest1 : ArrSet h (sweepClassesArrs.filter (· ∉ [.min_clr])) vs1 =
          ArrSet h (sweepClassesArrs.filter (· ∉ [.min_clr])) vs :=
        ArrSet.congr_vals fun a ha => by
          simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
            decide_eq_true_eq] at ha
          exact ArrVals.get_set_ne vs (a := .min_clr) (b := a) ha.2 mcl1
      have hu1 : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs1 part_n neq :=
        { hu with
          dense := sweepDenseInvW_congr hu.dense rfl rfl rfl rfl hu.dense.cur_level_zero rfl
            hu.dense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hu.dense.lit_marks_clear
          lens := arrLensOk_set hu.lens .min_clr mcl1 (hlen1.trans hmcl_len)
          out := fun a ha => by
            rw [ArrVals.get_set_ne vs (a := .min_clr) (b := a)
              (fun he => ha (by subst he; decide)) mcl1]
            exact hu.out a ha
          cone := sweepConeOk_congr hu.cone rfl rfl rfl (fun _ _ => rfl) hu.cone.inv rfl
          hwm := hu.hwm, mv_eq := hu.mv_eq, nv_eq := hu.nv_eq, neq_eq := hu.neq_eq
          eqb_ok := hu.eqb_ok, part_ok := hu.part_ok }
      have hvs1_m : vs1.min_clr = mcl1 := rfl
      have hvs1_s : vs1.sim_sig = vs.sim_sig := rfl
      have hm1' : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs1 ⋆ R) m1 := by
        rw [sweepClasses_carve_minClr h vs1, hrest1, hvs1_m]; exact sep_cast hm1 (by ac_rfl)
      refine wp_join_group (fun (pn : Tup Val [i32]) m2 => ∃ vs2,
        ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs2 pn.1 neq ∧
        (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs2 ⋆ R) m2) ?_ ?_
      · rintro Jp ⟨part_n', ⟨⟩⟩ m2 ⟨vs2, hu2, hm2⟩
        rw [Blocks.get_here]
        exact classes_merge_postPart_wp E hu2 hpt hrl_lt hel_lt hlt_re hdiv_re heq_re hm2 J_after
          fun h' vs' neq' m' hu' hpt' hm' => hJ_after h' vs' part_n' neq' m' hu' hpt' hm'
      · intro Jp hJp
        have hmv := hu1.bounds.dense.max_vars_lt
        let p0 := swpUnpackU64List vs1.sim_sig
        have hp0_eq : p0 = swpUnpackU64List vs.sim_sig := by dsimp only [p0]; rw [hvs1_s]
        have hp0_len : p0.length = 2 * h.max_vars.toNat := by
          dsimp only [p0]; rw [swpUnpackU64List_length, hvs1_s, hsig_len]
        have hsig_fit : 8 * vs1.sim_sig.length ≤ 2 ^ 64 := by
          rw [hvs1_s, hsig_len]; unfold dimacsBound at hmv; omega
        dsimp only [swC32, swS32, swOff4, swZ32, swM64, swA64]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h3eq : part_n.toNat = 3 ∨ p0[part_n.toNat - 4]?.getD 0#32 = 0xFFFFFFFF#32 := by
                have hc : third = 0xFFFFFFFF#32 := by assumption
                rw [hthird] at hc; split at hc
                · left; have : part_n = 3#32 := by assumption
                  rw [this]; rfl
                · right; rw [← hp0_eq] at hc; exact hc
              have hp' := sweepPartU32Ok_pop3 (hp0_eq ▸ hp_u32) hpart3 h3eq
              have hpn' : (part_n - 3#32).toNat = part_n.toNat - 3 := by
                rw [BitVec.toNat_sub_of_le (by
                  simpa only [BitVec.le_def, BitVec.toNat_ofNat] using hpart3)]; rfl
              have hp_st : SweepPartStackOk (kittenStateOfScratch (kittenLayoutOfCap
                  h.scratch_cap.toNat) vs1.scratch_buf).nv.toNat h.max_vars.toNat
                  (part_n - 3#32).toNat vs1.sim_sig := by
                have hp2 : SweepPartU32Ok (kittenStateOfScratch (kittenLayoutOfCap
                    h.scratch_cap.toNat) vs1.scratch_buf).nv.toNat h.max_vars.toNat
                    (part_n - 3#32).toNat (swpUnpackU64List vs1.sim_sig) := by
                  rw [hpn']; dsimp only [p0] at hp'; exact hp'
                simpa only [SweepPartU32Ok, SweepPartStackOk, swpUnpackU64List_getElem?] using hp2
              exact ⟨vs1, classesInv_set_sig hu1 (hvs1_s ▸ hsig_len) hp_st, hm1'⟩
          · ftactic =>
              have h3ne : third ≠ 0xFFFFFFFF#32 := by assumption
              have hpn_ne3 : part_n ≠ 3#32 := fun c => h3ne (by rw [hthird]; simp [c])
              have hge4 : 4 ≤ part_n.toNat := by
                have : part_n.toNat ≠ 3 := fun c => hpn_ne3 (BitVec.eq_of_toNat_eq c)
                omega
              have h4ne : p0[part_n.toNat - 4]?.getD 0#32 ≠ 0xFFFFFFFF#32 := by
                rw [hthird] at h3ne; simp only [hpn_ne3, ↓reduceIte] at h3ne; exact h3ne
              have hkeep_eq : keep_c = p0[part_n.toNat - 3]?.getD 0#32 ∨
                  keep_c = p0[part_n.toNat - 2]?.getD 0#32 := by
                dsimp only [keep_c]; split; exact Or.inl hlit; exact Or.inr hoth
              have hbd3 : (BitVec.setWidth 64 (part_n - 3#32)).toNat < p0.length := by
                rw [hp0_len, FC.C0Stepper.normIdx_bv32_setWidth64_toNat,
                  BitVec.toNat_sub_of_le (by
                    simpa only [BitVec.le_def, BitVec.toNat_ofNat] using hpart3)]
                have : (3#32 : BitVec 32).toNat = 3 := rfl; omega
              have hm1_u32 : (Eq (h.At hp) ⋆ array (t := i32) h.sim_sig p0 ⋆
                  ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) vs1 ⋆ R) m1 := by
                rw [sweepClasses_carve_sig h vs1, ← array64_eq_array, array64_eq_array,
                  swp_array_i64_eq_i32_unpack h.sim_sig vs1.sim_sig hsig_fit] at hm1'
                exact sep_cast hm1' (by dsimp only [p0]; ac_rfl)
              clear hm1'
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ p1 hp1 _ _ m3 p2' hp2' _ hm3
                  have hbd3' : part_n.toNat - 3 < p0.length := by rw [hp0_len]; omega
                  have hbd2' : part_n.toNat - 2 < p0.length := by rw [hp0_len]; omega
                  have hp' := sweepPartU32Ok_replace_drop1 (hp0_eq ▸ hp_u32) hge4 h4ne
                    hkeep_eq hbd3' hbd2'
                  have hp2_eq : p2' = (p0.set (part_n.toNat - 3) keep_c).set
                      (part_n.toNat - 2) 0xFFFFFFFF#32 := by
                    rw [hp2', hp1]
                  have hpn' : (part_n - 1#32).toNat = part_n.toNat - 1 := by
                    have hp1_le : 1 ≤ part_n.toNat := by omega
                    rw [BitVec.toNat_sub_of_le (by
                      simpa only [BitVec.le_def, BitVec.toNat_ofNat] using hp1_le)]; rfl
                  have hm3' : (Eq (h.At hp) ⋆ array (t := i32) h.sim_sig p2' ⋆
                      ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) vs1 ⋆ R) m3 := by
                    dsimp only [FullHdr.At]; exact sep_cast hm3 (by ac_rfl)
                  have hupd := classes_part_upd_inv hu1 (by rw [hp2_eq]; simp [hp0_len])
                    (hpn' ▸ (hp2_eq ▸ hp')) hm3'
                  exact ⟨_, hupd.1, hupd.2⟩

public theorem classes_applyBinPair_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 third lit other gl go c0_off c0_cnt c1_off c1_cnt : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hpart3 : 3 ≤ part_n.toNat)
    (hlit : lit = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 3]?.getD 0#32)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hgl : gl.toNat < 2 * h.cur_vars.toNat) (hgo : go.toNat < 2 * h.cur_vars.toNat)
    (hdiv : gl.toNat / 2 ≠ go.toNat / 2)
    (hc0 : c0_off.toNat + c0_cnt.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (hc1 : c1_off.toNat + c1_cnt.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (hent1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [gl.toNat, (go ^^^ 1#32).toNat]))
    (hent2 : (cnfOfClauses F_cur).EntailsClause (cnfClause [(gl ^^^ 1#32).toNat, go.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_after : Cont [i32, i32])
    (hJ_after : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_after (part_n', neq', ()) m') :
    wp Γ Q X (swClsApplyBinPairAst hp k h.sim_sig h.work_stk2 h.min_clr
      part_n neq steps1 third lit other gl go c0_off c0_cnt c1_off c1_cnt J_after) m := by
  unfold swClsApplyBinPairAst
  refine classes_applyCore_wp E.hApplyCore hu hc0 hm _
    fun ok1 h1 vs1 m1 hu1 hf1 hs1 hscr1 hsig1 hm1 => ?_
  dsimp only
  cases ok1
  · sym =>
      fsteps_nogrp
      ftactic =>
        exact classes_finish_post E hu1 20#64 (Or.inr rfl)
          (fun c => absurd c (by decide)) (fun _ => (hf1 rfl).2) hm1
  · have hgo1_lt : (go ^^^ 1#32).toNat < 2 * h1.cur_vars.toNat :=
      classes_xor1_lt (hu1.cv ▸ hu.cv ▸ hgo)
    dsimp only [swX32]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine classes_addBinRaw_wp E.hAddBin hu1 (hu1.cv ▸ hu.cv ▸ hgl) hgo1_lt
          (by simpa only [bv32_lit_xor1] using hent1) hm1 _
          fun ab1 h2 vs2 m2 hu2 hr2 _ hinc2 hscr2 hsig2 hm2 => ?_
        dsimp only [swC64, swA64]
        sym =>
          fsteps_nogrp
          · ftactic =>
              let h2' := h2.set_oom 1#64
              have hu2' := classesInv_set_cfg_same (h' := h2') hu2 rfl
                (sweepDenseFrame_set_oom hu2.dense.cur_level_zero 1#64)
                rfl (Nat.le_refl _) (sweepHdrBounds_set_oom hu2.bounds 1#64) rfl rfl rfl rfl
                hu2.dense.witness.inconsistent_sound
              exact classes_finish_post E hu2' 1#64 (Or.inl rfl)
                (fun _ => hinc2.trans (hs1 rfl)) (fun c => absurd c (by decide))
                (by rw [ArrSet.congr_hdr (h := h2') (h' := h2) rfl]; framecalc)
          · ftactic =>
              have hsc2 : h2.scratch_cap = h.scratch_cap :=
                (congrArg FullHdrCfg.scratch_cap (hu2.fr.hdr.cfg : h2.cfg = h₀.cfg)).trans
                  (congrArg FullHdrCfg.scratch_cap (hu.fr.hdr.cfg : h.cfg = h₀.cfg)).symm
              have hc1' : c1_off.toNat + c1_cnt.toNat ≤ (kittenStateOfScratch
                  (kittenLayoutOfCap h2.scratch_cap.toNat) vs2.scratch_buf).acap.toNat := by
                rw [hsc2, hscr2, hscr1]; exact hc1
              refine classes_applyCore_wp E.hApplyCore hu2 hc1' hm2 _
                fun ok2 h3 vs3 m3 hu3 hf3 hs3 hscr3 hsig3 hm3 => ?_
              dsimp only
              cases ok2
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact classes_finish_post E hu3 20#64 (Or.inr rfl)
                      (fun c => absurd c (by decide)) (fun _ => (hf3 rfl).2) hm3
              · have hgl1_lt : (gl ^^^ 1#32).toNat < 2 * h3.cur_vars.toNat :=
                  classes_xor1_lt (hu3.cv ▸ hu.cv ▸ hgl)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine classes_addBinRaw_wp E.hAddBin hu3 hgl1_lt (hu3.cv ▸ hu.cv ▸ hgo)
                      (by simpa only [bv32_lit_xor1] using hent2) hm3 _
                      fun ab2 h4 vs4 m4 hu4 hr4 _ hinc4 hscr4 hsig4 hm4 => ?_
                    dsimp only [swC64, swA64]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          let h4' := h4.set_oom 1#64
                          have hu4' := classesInv_set_cfg_same (h' := h4') hu4 rfl
                            (sweepDenseFrame_set_oom hu4.dense.cur_level_zero 1#64)
                            rfl (Nat.le_refl _) (sweepHdrBounds_set_oom hu4.bounds 1#64) rfl rfl rfl
                            rfl hu4.dense.witness.inconsistent_sound
                          exact classes_finish_post E hu4' 1#64 (Or.inl rfl)
                            (fun _ => hinc4.trans (hs3 rfl)) (fun c => absurd c (by decide))
                            (by rw [ArrSet.congr_hdr (h := h4') (h' := h4) rfl]; framecalc)
                      · ftactic =>
                          have heq_gl_go : LitEquiv (cnfOfClauses F_cur) gl.toNat go.toNat :=
                            litEquiv_of_bin_entails
                              (by simpa only [bv32_lit_xor1] using hent1)
                              (by simpa only [bv32_lit_xor1] using hent2)
                          have hcfg4 : h.CfgEq h4 :=
                            Eq.trans (hu4.fr.hdr.cfg : h4.cfg = h₀.cfg)
                              (hu.fr.hdr.cfg : h.cfg = h₀.cfg).symm
                          have hpt4 := classesPtrs_congr hpt hcfg4
                          have hsig_eq : vs4.sim_sig = vs.sim_sig :=
                            hsig4.trans (hsig3.trans (hsig2.trans hsig1))
                          rw [show h.sim_sig = h4.sim_sig from
                              (congrArg FullHdrCfg.sim_sig hcfg4).symm,
                            show h.work_stk2 = h4.work_stk2 from
                              (congrArg FullHdrCfg.work_stk2 hcfg4).symm,
                            show h.min_clr = h4.min_clr from
                              (congrArg FullHdrCfg.min_clr hcfg4).symm]
                          exact classes_merge_wp E hu4 hpt4 hpart3
                            (hsig_eq ▸ hlit) (hsig_eq ▸ hoth) (hsig_eq ▸ hthird)
                            (hu4.cv ▸ hu.cv ▸ hgl) (hu4.cv ▸ hu.cv ▸ hgo) hdiv heq_gl_go hm4
                            J_after hJ_after

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
