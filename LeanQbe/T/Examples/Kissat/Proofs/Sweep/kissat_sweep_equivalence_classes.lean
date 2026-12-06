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
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ClassesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ClassesMerge
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_equivalence_classes`
(`Proofs.Sweep.kissat_sweep_equivalence_classes`)

Proves `kissat_sweep_equivalence_classes_wp` against `sweepClassesSpec`:
1. Partition-stack compaction (`src < part_n`) preserves `SweepPartU32Ok` on `part[0 ..< dst)` via
   explicit element provenance (`part0[k]` origin indices `< src`).
2. Dual Kitten implication checks (`d1 = 20`, `d2 = 20`) derive global binary clause entailments
   via `coneModelSet_unsat_bin`, materialize cores + raw binary clauses via `apply_core` /
   `kissat_new_binary_clause_raw`, and merge equivalent literals via `CongReprInv` +
   `kissat_sweep_substitute_literal` + `work_stk2`.
3. Every `d = 10` SAT outcome refines the partition stack via `kissat_sweep_refine_partition_stack`.
-/

set_option autoImplicit false
set_option framecalc.check true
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


/-! ## 3. Modular C0 AST Shorthands & Exact Structural Correspondence -/

private def swClsRemAst (k tlim : Val i64) (J : Cont [i64]) : Expr Val Cont [i64] :=
  swLoad32 (Arg.var k) (Arg.imm 11) fun tk => swZ32 (Arg.var tk) fun tkz =>
  swC64 .ult (Arg.var tkz.1) (Arg.var tlim) fun c => Expr.jnz (Arg.var c.1)
    (swLoad32 (Arg.var k) (Arg.imm 11) fun tk2 => swZ32 (Arg.var tk2) fun tkz2 =>
      swS64 (Arg.var tlim) (Arg.var tkz2.1) fun diff =>
      Expr.jump J (Arg.var diff.1, ()))
    (Expr.jump J (Arg.imm 0, ()))

private def swClsSolve2BranchAst (hp _tlim k assump k_ext part eqb cone_elim rem2 : Val i64)
    (nv part_n neq steps1 third lit other c0_off c0_cnt : Val i32)
    (J_ret : Cont [i32, i32, i32]) (J_lp : Cont [i32, i32, i32])
    (J_after : Cont [i32, i32]) : Expr Val Cont [i64] :=
  swOff4 (Arg.var k) (Arg.imm 15) fun p15 =>
  Expr.store (t := i32) (Arg.imm 2) (Arg.var p15.1)
    (swSext32 (Arg.imm 0) fun z0 => swM64 (Arg.var z0.1) (Arg.imm 4) fun o0 =>
      swA64 (Arg.var assump) (Arg.var o0.1) fun pa0 =>
      Expr.store (t := i32) (Arg.var lit) (Arg.var pa0.1)
        (swSext32 (Arg.imm 1) fun z1 => swM64 (Arg.var z1.1) (Arg.imm 4) fun o1 =>
          swA64 (Arg.var assump) (Arg.var o1.1) fun pa1 =>
          swX32 (Arg.var other) (Arg.imm 1) fun ox =>
          Expr.store (t := i32) (Arg.var ox.1) (Arg.var pa1.1)
            (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_solve"
              (Arg.var hp, Arg.var nv, Arg.var rem2, ()) fun d2 =>
              swC64 .eq (Arg.var d2.1) (Arg.imm 10) fun c10 => Expr.jnz (Arg.var c10.1)
                (Expr.call (as := [i64, i32, i32]) (bs := [i32])
                  "kissat_sweep_refine_partition_stack"
                  (Arg.var hp, Arg.var nv, Arg.var part_n, ()) fun pn =>
                  Expr.jump J_lp (Arg.var pn.1, Arg.var neq, Arg.var steps1, ()))
                (swC64 .ne (Arg.var d2.1) (Arg.imm 20) fun cne => Expr.jnz (Arg.var cne.1)
                  (swC64 .eq (Arg.var d2.1) (Arg.imm 0) fun c0 => Expr.jnz (Arg.var c0.1)
                    (Expr.jump J_ret (Arg.var part_n, Arg.var neq, Arg.var steps1, ()))
                    (Expr.jump J_lp (Arg.var part_n, Arg.var neq, Arg.var steps1, ())))
                  (Expr.call (as := [i64, i32]) (bs := [i32]) "kitten_save_core_to_top"
                    (Arg.var hp, Arg.var c0_off, ()) fun c1_cnt =>
                    swS32 (Arg.var c0_off) (Arg.var c1_cnt.1) fun c1_off =>
                    swLshr32 (Arg.var lit) (Arg.imm 1) fun lv =>
                    swLoad32 (Arg.var k_ext) (Arg.var lv.1) fun gv_l =>
                    swLshr32 (Arg.var other) (Arg.imm 1) fun ov =>
                    swLoad32 (Arg.var k_ext) (Arg.var ov.1) fun gv_o =>
                    swShl32 (Arg.var gv_l) (Arg.imm 1) fun gls =>
                    swN32 (Arg.var lit) (Arg.imm 1) fun lb =>
                    swO32 (Arg.var gls.1) (Arg.var lb.1) fun gl =>
                    swShl32 (Arg.var gv_o) (Arg.imm 1) fun gos =>
                    swN32 (Arg.var other) (Arg.imm 1) fun ob =>
                    swO32 (Arg.var gos.1) (Arg.var ob.1) fun go =>
                    swClsApplyBinPairAst hp k part eqb cone_elim part_n neq steps1 third lit other
                      gl.1 go.1 c0_off c0_cnt c1_off.1 c1_cnt.1 J_after)))))

private def swClsSolveBlockAst (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv part_n neq steps1 third lit other : Val i32)
    (J_ret : Cont [i32, i32, i32]) (J_lp : Cont [i32, i32, i32])
    (J_after : Cont [i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pr1 =>
    swOff4 (Arg.var k) (Arg.imm 15) fun p15 =>
    Expr.store (t := i32) (Arg.imm 2) (Arg.var p15.1)
      (swSext32 (Arg.imm 0) fun z0 => swM64 (Arg.var z0.1) (Arg.imm 4) fun o0 =>
        swA64 (Arg.var assump) (Arg.var o0.1) fun pa0 =>
        swX32 (Arg.var lit) (Arg.imm 1) fun lx =>
        Expr.store (t := i32) (Arg.var lx.1) (Arg.var pa0.1)
          (swSext32 (Arg.imm 1) fun z1 => swM64 (Arg.var z1.1) (Arg.imm 4) fun o1 =>
            swA64 (Arg.var assump) (Arg.var o1.1) fun pa1 =>
            Expr.store (t := i32) (Arg.var other) (Arg.var pa1.1)
              (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_solve"
                (Arg.var hp, Arg.var nv, Arg.var pr1.1, ()) fun d1 =>
                swC64 .eq (Arg.var d1.1) (Arg.imm 10) fun c10 => Expr.jnz (Arg.var c10.1)
                  (Expr.call (as := [i64, i32, i32]) (bs := [i32])
                    "kissat_sweep_refine_partition_stack"
                    (Arg.var hp, Arg.var nv, Arg.var part_n, ()) fun pn =>
                    Expr.jump J_lp (Arg.var pn.1, Arg.var neq, Arg.var steps1, ()))
                  (swC64 .ne (Arg.var d1.1) (Arg.imm 20) fun cne => Expr.jnz (Arg.var cne.1)
                    (swC64 .eq (Arg.var d1.1) (Arg.imm 0) fun c0 => Expr.jnz (Arg.var c0.1)
                      (Expr.jump J_ret (Arg.var part_n, Arg.var neq, Arg.var steps1, ()))
                      (Expr.jump J_lp (Arg.var part_n, Arg.var neq, Arg.var steps1, ())))
                    (swLoad32 (Arg.var k) (Arg.imm 14) fun acap =>
                      Expr.call (as := [i64, i32]) (bs := [i32]) "kitten_save_core_to_top"
                        (Arg.var hp, Arg.var acap, ()) fun c0_cnt =>
                        swS32 (Arg.var acap) (Arg.var c0_cnt.1) fun c0_off =>
                        swLoad32 (Arg.var k) (Arg.imm 11) fun tk => swZ32 (Arg.var tk) fun tkz =>
                        swC64 .uge (Arg.var tkz.1) (Arg.var tlim) fun cu => Expr.jnz (Arg.var cu.1)
                          (Expr.jump J_lp (Arg.var part_n, Arg.var neq, Arg.var steps1, ()))
                          (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pr2 =>
                            swClsSolve2BranchAst hp tlim k assump k_ext part eqb cone_elim pr2.1
                              nv part_n neq steps1 third lit other c0_off.1 c0_cnt.1
                              J_ret J_lp J_after) Blocks.nil) fun Jr2 =>
                            swClsRemAst k tlim Jr2.1))))))) Blocks.nil) fun Jr1 =>
    swClsRemAst k tlim Jr1.1

private def swClsPostCompactAst (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv part_n neq steps1 : Val i32) (J_ret : Cont [i32, i32, i32])
    (J_lp : Cont [i32, i32, i32]) : Expr Val Cont [i64] :=
  swC32 .eq (Arg.var part_n) (Arg.imm 0) fun c0 => Expr.jnz (Arg.var c0.1)
    (Expr.jump J_ret (Arg.var part_n, Arg.var neq, Arg.var steps1, ()))
    (swC32 .ule (Arg.var part_n) (Arg.imm 2) fun c2 => Expr.jnz (Arg.var c2.1)
      (Expr.jump J_ret (Arg.imm 0, Arg.var neq, Arg.var steps1, ()))
      (swS32 (Arg.var part_n) (Arg.imm 3) fun pn3 =>
        swLoad32 (Arg.var part) (Arg.var pn3.1) fun lit =>
        swS32 (Arg.var part_n) (Arg.imm 2) fun pn2 =>
        swLoad32 (Arg.var part) (Arg.var pn2.1) fun other =>
        Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pt =>
          Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun pa =>
            Expr.jump J_lp (Arg.var pa.1, Arg.var pa.2.1, Arg.var steps1, ())) Blocks.nil)
            fun J_cont =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun pb =>
              Expr.jump J_cont.1 (Arg.var pb.1, Arg.var pb.2.1, ())) Blocks.nil) fun J_after =>
            Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              swClsSolveBlockAst hp tlim k assump k_ext part eqb cone_elim
                nv part_n neq steps1 pt.1 lit other J_ret J_lp J_after.1) Blocks.nil)
              fun Js7 =>
            swLoad32 (Arg.var k) (Arg.imm 18) fun st2 =>
            swC32 .eq (Arg.var st2) (Arg.imm 10) fun cs2 => Expr.jnz (Arg.var cs2.1)
              (Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
                (Arg.var hp, Arg.var other, ()) fun ok => Expr.jnz (Arg.var ok.1)
                (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
                  Expr.jump J_after.1 (Arg.var p.1, Arg.var neq, ())) Blocks.nil) fun Ja =>
                  swC32 .eq (Arg.var pt.1) (Arg.imm 0xFFFFFFFF#32) fun c3 => Expr.jnz (Arg.var c3.1)
                    (swS32 (Arg.var part_n) (Arg.imm 3) fun pn3 =>
                      Expr.jump Ja.1 (Arg.var pn3.1, ()))
                    (swS32 (Arg.var part_n) (Arg.imm 2) fun pn2 =>
                      swOff4 (Arg.var part) (Arg.var pn2.1) fun pp2 =>
                      Expr.store (t := i32) (Arg.imm 0xFFFFFFFF#32) (Arg.var pp2.1)
                        (swS32 (Arg.var part_n) (Arg.imm 1) fun pn1 =>
                          Expr.jump Ja.1 (Arg.var pn1.1, ()))))
                (Expr.jump Js7.1 ()))
              (Expr.jump Js7.1 ())) Blocks.nil) fun Js5 =>
          swLoad32 (Arg.var k) (Arg.imm 18) fun st1 =>
          swC32 .eq (Arg.var st1) (Arg.imm 10) fun cs1 => Expr.jnz (Arg.var cs1.1)
            (Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
              (Arg.var hp, Arg.var lit, ()) fun ok => Expr.jnz (Arg.var ok.1)
              (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pc =>
                Expr.jump J_cont.1 (Arg.var pc.1, Arg.var neq, ())) Blocks.nil) fun Jc =>
                swC32 .eq (Arg.var pt.1) (Arg.imm 0xFFFFFFFF#32) fun c3 => Expr.jnz (Arg.var c3.1)
                  (swS32 (Arg.var part_n) (Arg.imm 3) fun pna =>
                    Expr.jump Jc.1 (Arg.var pna.1, ()))
                  (swS32 (Arg.var part_n) (Arg.imm 3) fun pnb =>
                    swOff4 (Arg.var part) (Arg.var pnb.1) fun pp3 =>
                    Expr.store (t := i32) (Arg.var other) (Arg.var pp3.1)
                      (swS32 (Arg.var part_n) (Arg.imm 2) fun pnc =>
                        swOff4 (Arg.var part) (Arg.var pnc.1) fun pp2 =>
                        Expr.store (t := i32) (Arg.imm 0xFFFFFFFF#32) (Arg.var pp2.1)
                          (swS32 (Arg.var part_n) (Arg.imm 1) fun pnd =>
                            Expr.jump Jc.1 (Arg.var pnd.1, ())))))
              (Expr.jump Js5.1 ()))
            (Expr.jump Js5.1 ())) Blocks.nil) fun Jth =>
          swC32 .eq (Arg.var part_n) (Arg.imm 3) fun ce3 => Expr.jnz (Arg.var ce3.1)
            (Expr.jump Jth.1 (Arg.imm 0xFFFFFFFF#32, ()))
            (swS32 (Arg.var part_n) (Arg.imm 4) fun pn4 =>
              swLoad32 (Arg.var part) (Arg.var pn4.1) fun v3 =>
              Expr.jump Jth.1 (Arg.var v3, ()))))

private def swClsCompactSegAst (hp part : Val i64) (dst src end_src : Val i32)
    (J_outer : Cont [i32, i32]) : Expr Val Cont [i64] :=
  swS32 (Arg.var end_src) (Arg.var src) fun sz0 =>
  Expr.group (sig := [[i32, i32, i32]]) (fun _ => Blocks.cons (fun pe =>
    Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pd =>
      swA32 (Arg.var end_src) (Arg.imm 1) fun s1 =>
      Expr.jump J_outer (Arg.var pd.1, Arg.var s1.1, ())) Blocks.nil) fun Jnxt =>
    swC32 .ugt (Arg.var pe.1) (Arg.imm 1) fun c => Expr.jnz (Arg.var c.1)
      (swOff4 (Arg.var part) (Arg.var pe.2.1) fun pp =>
        Expr.store (t := i32) (Arg.imm 0xFFFFFFFF#32) (Arg.var pp.1)
          (swA32 (Arg.var pe.2.1) (Arg.imm 1) fun q1 => Expr.jump Jnxt.1 (Arg.var q1.1, ())))
      (Expr.jump Jnxt.1 (Arg.var dst, ()))) Blocks.nil) fun Jend =>
  Expr.group (sig := [[i32, i32, i32]]) (fun Jp => Blocks.cons (fun qi =>
    swC32 .ult (Arg.var qi.2.2.1) (Arg.var end_src) fun cp => Expr.jnz (Arg.var cp.1)
      (swLoad32 (Arg.var part) (Arg.var qi.2.2.1) fun lit =>
        swA32 (Arg.var qi.2.2.1) (Arg.imm 1) fun p1 =>
        Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun pn =>
          Expr.jump Jp.1 (Arg.var pn.1, Arg.var pn.2.1, Arg.var p1.1, ())) Blocks.nil) fun Jn =>
        Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
          (Arg.var hp, Arg.var lit, ()) fun ok => Expr.jnz (Arg.var ok.1)
          (swS32 (Arg.var qi.1) (Arg.imm 1) fun sz1 =>
            swC32 .ult (Arg.var sz1.1) (Arg.imm 2) fun c2 => Expr.jnz (Arg.var c2.1)
              (Expr.jump Jend.1 (Arg.var sz1.1, Arg.var qi.2.1, Arg.var p1.1, ()))
              (Expr.jump Jn.1 (Arg.var sz1.1, Arg.var qi.2.1, ())))
          (swOff4 (Arg.var part) (Arg.var qi.2.1) fun pq =>
            Expr.store (t := i32) (Arg.var lit) (Arg.var pq.1)
              (swA32 (Arg.var qi.2.1) (Arg.imm 1) fun q1 =>
                Expr.jump Jn.1 (Arg.var qi.1, Arg.var q1.1, ()))))
      (Expr.jump Jend.1 (Arg.var qi.1, Arg.var qi.2.1, Arg.var qi.2.2.1, ()))) Blocks.nil)
    fun Jp => Expr.jump Jp.1 (Arg.var sz0.1, Arg.var dst, Arg.var src, ())

private def swClsCompactAst (hp tlim k part : Val i64) (part_n neq steps1 : Val i32)
    (J_ret : Cont [i32, i32, i32]) (J_after : Cont [i32]) : Expr Val Cont [i64] :=
  swLoad32 (Arg.var k) (Arg.imm 18) fun st =>
  swC32 .eq (Arg.var st) (Arg.imm 10) fun c => Expr.jnz (Arg.var c.1)
    (Expr.group (sig := [[i32, i32]]) (fun Jo => Blocks.cons (fun ds =>
      swC32 .ult (Arg.var ds.2.1) (Arg.var part_n) fun cs => Expr.jnz (Arg.var cs.1)
        (Expr.group (sig := [[i32]]) (fun Je => Blocks.cons (fun es =>
          swLoad32 (Arg.var part) (Arg.var es.1) fun w =>
          swC32 .ne (Arg.var w) (Arg.imm 0xFFFFFFFF#32) fun cw => Expr.jnz (Arg.var cw.1)
            (swA32 (Arg.var es.1) (Arg.imm 1) fun es1 => Expr.jump Je.1 (Arg.var es1.1, ()))
            (swClsCompactSegAst hp part ds.1 ds.2.1 es.1 Jo.1)) Blocks.nil) fun Je =>
          Expr.jump Je.1 (Arg.var ds.2.1, ()))
        (swLoad32 (Arg.var k) (Arg.imm 11) fun tk => swZ32 (Arg.var tk) fun tkz =>
          swC64 .uge (Arg.var tkz.1) (Arg.var tlim) fun ct => Expr.jnz (Arg.var ct.1)
            (Expr.jump J_ret (Arg.var ds.1, Arg.var neq, Arg.var steps1, ()))
            (swA64 (Arg.var hp) (Arg.imm 168) fun pf => Expr.load i64 (Arg.var pf.1) fun fl =>
              swC64 .eq (Arg.var fl) (Arg.imm 0) fun cf => Expr.jnz (Arg.var cf.1)
                (Expr.jump J_ret (Arg.var ds.1, Arg.var neq, Arg.var steps1, ()))
                (Expr.jump J_after (Arg.var ds.1, ()))))) Blocks.nil) fun Jo =>
      Expr.jump Jo.1 (Arg.imm 0, Arg.imm 0, ()))
    (Expr.jump J_after (Arg.var part_n, ()))

private def swClsLoopAst (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv rbit_in steps0 : Val i32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32, i32]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pr =>
      Expr.ret (Arg.var pr.1, ())) Blocks.nil) fun Jr =>
    swA64 (Arg.var hp) (Arg.imm 1024) fun pi => Expr.load i64 (Arg.var pi.1) fun inc =>
    swC64 .ne (Arg.var inc) (Arg.imm 0) fun ci => Expr.jnz (Arg.var ci.1)
      (Expr.jump Jr.1 (Arg.imm 20, ())) (Expr.jump Jr.1 (Arg.imm 1, ()))) Blocks.nil)
    fun J_ret =>
  Expr.group (sig := [[i32, i32, i32]]) (fun J_lp => Blocks.cons (fun pl =>
    swC32 .ugt (Arg.var pl.1) (Arg.imm 0) fun c1 => Expr.jnz (Arg.var c1.1)
      (swC32 .ugt (Arg.var pl.2.2.1) (Arg.imm 0) fun c2 => Expr.jnz (Arg.var c2.1)
        (swA64 (Arg.var hp) (Arg.imm 1024) fun pi => Expr.load i64 (Arg.var pi.1) fun inc =>
          swC64 .eq (Arg.var inc) (Arg.imm 0) fun c3 => Expr.jnz (Arg.var c3.1)
            (swA64 (Arg.var hp) (Arg.imm 760) fun po => Expr.load i64 (Arg.var po.1) fun om =>
              swC64 .eq (Arg.var om) (Arg.imm 0) fun c4 => Expr.jnz (Arg.var c4.1)
                (swA64 (Arg.var hp) (Arg.imm 168) fun pf => Expr.load i64 (Arg.var pf.1) fun fl =>
                  swC64 .ugt (Arg.var fl) (Arg.imm 0) fun c5 => Expr.jnz (Arg.var c5.1)
                    (swLoad32 (Arg.var k) (Arg.imm 11) fun tk => swZ32 (Arg.var tk) fun tkz =>
                      swC64 .ult (Arg.var tkz.1) (Arg.var tlim) fun c6 => Expr.jnz (Arg.var c6.1)
                        (swS32 (Arg.var pl.2.2.1) (Arg.imm 1) fun stp1 =>
                          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pa =>
                            swClsPostCompactAst hp tlim k assump k_ext part eqb cone_elim
                              nv pa.1 pl.2.1 stp1.1 J_ret.1 J_lp.1) Blocks.nil) fun J_after =>
                          swClsCompactAst hp tlim k part pl.1 pl.2.1 stp1.1 J_ret.1 J_after.1)
                        (Expr.jump J_ret.1 (Arg.var pl.1, Arg.var pl.2.1, Arg.var pl.2.2.1, ())))
                    (Expr.jump J_ret.1 (Arg.var pl.1, Arg.var pl.2.1, Arg.var pl.2.2.1, ())))
                (Expr.jump J_ret.1 (Arg.var pl.1, Arg.var pl.2.1, Arg.var pl.2.2.1, ())))
            (Expr.jump J_ret.1 (Arg.var pl.1, Arg.var pl.2.1, Arg.var pl.2.2.1, ())))
        (Expr.jump J_ret.1 (Arg.var pl.1, Arg.var pl.2.1, Arg.var pl.2.2.1, ())))
      (Expr.jump J_ret.1 (Arg.var pl.1, Arg.var pl.2.1, Arg.var pl.2.2.1, ()))) Blocks.nil)
    fun J_lp => Expr.jump J_lp.1 (Arg.var rbit_in, Arg.imm 0, Arg.var steps0, ())

private def swClsTopAst (hp : Val i64) (nv rbit_in : Val i32) (tlim : Val i64) :
    Expr Val Cont [i64] :=
  swA64 (Arg.var hp) (Arg.imm 928) fun psc => Expr.load i64 (Arg.var psc.1) fun sc =>
  Expr.call (as := [i64]) (bs := [i64]) "kitten_max_vars" (Arg.var sc, ()) fun rmv =>
  swTr32 (Arg.var rmv.1) fun mv =>
  swC32 .eq (Arg.var mv.1) (Arg.imm 0) fun cz => Expr.jnz (Arg.var cz.1)
    (Expr.ret (Arg.imm 1, ()))
    (swC32 .ugt (Arg.var nv) (Arg.var mv.1) fun cu => Expr.jnz (Arg.var cu.1)
      (Expr.ret (Arg.imm 1, ()))
      (swA64 (Arg.var hp) (Arg.imm 920) fun psb => Expr.load i64 (Arg.var psb.1) fun scr =>
        swShl32 (Arg.var mv.1) (Arg.imm 1) fun mv2 =>
        swA32 (Arg.imm 1280) (Arg.var mv2.1) fun kb32 =>
        swZ32 (Arg.var kb32.1) fun kbz => swM64 (Arg.var kbz.1) (Arg.imm 4) fun kbo =>
        swA64 (Arg.var scr) (Arg.var kbo.1) fun k =>
        swOff4 (Arg.var k.1) (Arg.imm 21) fun pk21 => Expr.load i32 (Arg.var pk21.1) fun kmv =>
        swM32 (Arg.imm 9) (Arg.var kmv) fun km9 => swA32 (Arg.imm 32) (Arg.var km9.1) fun ao32 =>
        swZ32 (Arg.var ao32.1) fun aoz => swM64 (Arg.var aoz.1) (Arg.imm 4) fun aoo =>
        swA64 (Arg.var k.1) (Arg.var aoo.1) fun assump =>
        swA32 (Arg.imm 1280) (Arg.var mv.1) fun ke32 =>
        swZ32 (Arg.var ke32.1) fun kez => swM64 (Arg.var kez.1) (Arg.imm 4) fun keo =>
        swA64 (Arg.var scr) (Arg.var keo.1) fun k_ext =>
        swA64 (Arg.var hp) (Arg.imm 856) fun peq => Expr.load i64 (Arg.var peq.1) fun eqb =>
        swA64 (Arg.var hp) (Arg.imm 824) fun ppt => Expr.load i64 (Arg.var ppt.1) fun part =>
        swA64 (Arg.var hp) (Arg.imm 240) fun pce => Expr.load i64 (Arg.var pce.1) fun cone_elim =>
        swOff4 (Arg.var k.1) (Arg.imm 24) fun pk24 =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var pk24.1)
          (swShl32 (Arg.var nv) (Arg.imm 2) fun nv4 =>
            swA32 (Arg.var nv4.1) (Arg.imm 64) fun steps0 =>
            swClsLoopAst hp tlim k.1 assump.1 k_ext.1 part eqb cone_elim nv rbit_in steps0.1)))

private theorem cls_e_let {V L rs ts} {op₁ op₂ : Op V ts} {k₁ k₂ : Tup V ts → Expr V L rs}
    (ho : op₁ = op₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.let_ op₁ k₁ = Expr.let_ op₂ k₂ := by
  subst ho; exact congrArg (Expr.let_ op₁) (funext hk)
private theorem cls_e_load {V L rs t} {a₁ a₂ : Arg V i64} {k₁ k₂ : V t → Expr V L rs}
    (ha : a₁ = a₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.load t a₁ k₁ = Expr.load t a₂ k₂ := by
  subst ha; exact congrArg (Expr.load t a₁) (funext hk)
private theorem cls_e_store {V L rs t} {v₁ v₂ : Arg V t} {a₁ a₂ : Arg V i64}
    {k₁ k₂ : Expr V L rs} (hv : v₁ = v₂) (ha : a₁ = a₂) (hk : k₁ = k₂) :
    Expr.store v₁ a₁ k₁ = Expr.store v₂ a₂ k₂ := by subst hv; subst ha; subst hk; rfl
private theorem cls_e_call {V L rs} (f : Sym) {as bs : List Ty}
    {a₁ a₂ : Tup (Arg V) as} {k₁ k₂ : Tup V bs → Expr V L rs}
    (ha : a₁ = a₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.call f a₁ k₁ = Expr.call f a₂ k₂ := by
  subst ha; exact congrArg (Expr.call f a₁) (funext hk)
private theorem cls_e_jnz {V L rs} {c₁ c₂ : Arg V Ty.bool} {t₁ t₂ e₁ e₂ : Expr V L rs}
    (hc : c₁ = c₂) (ht : t₁ = t₂) (he : e₁ = e₂) : Expr.jnz c₁ t₁ e₁ = Expr.jnz c₂ t₂ e₂ := by
  subst hc; subst ht; subst he; rfl
private theorem cls_e_grp {V L rs sig} {b₁ b₂ : Tup L sig → Blocks V L rs sig}
    {k₁ k₂ : Tup L sig → Expr V L rs} (hb : ∀ j, b₁ j = b₂ j) (hk : ∀ j, k₁ j = k₂ j) :
    Expr.group b₁ k₁ = Expr.group b₂ k₂ := by rw [funext hb, funext hk]
private theorem cls_e_cons {V L rs ts sig} {h₁ h₂ : Tup V ts → Expr V L rs}
    {t₁ t₂ : Blocks V L rs sig} (hh : ∀ x, h₁ x = h₂ x) (ht : t₁ = t₂) :
    Blocks.cons h₁ t₁ = Blocks.cons h₂ t₂ := by rw [funext hh, ht]

local syntax "cls_p1" : tactic
local macro_rules
  | `(tactic| cls_p1) => `(tactic| first
      | refine cls_e_let rfl (fun _ => ?_)
      | refine cls_e_load rfl (fun _ => ?_)
      | refine cls_e_store rfl rfl ?_
      | refine cls_e_call _ rfl (fun _ => ?_)
      | refine cls_e_jnz rfl ?_ ?_
      | refine cls_e_grp (fun _ => ?_) (fun _ => ?_)
      | refine cls_e_cons (fun _ => ?_) ?_
      | exact rfl)
local syntax "cls_p4" : tactic
local macro_rules | `(tactic| cls_p4) => `(tactic|
  (all_goals try cls_p1); (all_goals try cls_p1);
  (all_goals try cls_p1); (all_goals try cls_p1))
local syntax "cls_p16" : tactic
local macro_rules | `(tactic| cls_p16) => `(tactic| cls_p4; cls_p4; cls_p4; cls_p4)
local syntax "cls_p64" : tactic
local macro_rules | `(tactic| cls_p64) => `(tactic| cls_p16; cls_p16; cls_p16; cls_p16)

private theorem swClsTop_eq (hp : Val i64) (nv rbit_in : Val i32) (tlim : Val i64) :
    kissat_sweep_equivalence_classes_body Val Cont (hp, nv, rbit_in, tlim, ()) =
      swClsTopAst hp nv rbit_in tlim := by
  rw [kissat_sweep_equivalence_classes_body.eq_def]
  cls_p64; cls_p64; cls_p64; cls_p64; cls_p64; cls_p64

/-! ## 4. Partition Compaction Proof (`classes_compact_wp`) -/

private theorem classes_compact_end_wp {Γ rs Q X} {part0 : List (BitVec 32)}
    {part_ptr : BitVec 64} {part : List (BitVec 32)}
    {ks_nv max_vars src part_n : Nat} {src32 : BitVec 32} {R_rem : Mem 64 → Prop} {m : Mem 64}
    (hp0 : SweepPartU32Ok ks_nv max_vars part_n part0) (hmv : max_vars < 2 ^ 30)
    (hlen : part.length = 2 * max_vars)
    (hsrc_lt : src < part_n) (hsrc_eq : src32.toNat = src)
    (htail : ∀ i, src ≤ i → part[i]? = part0[i]?)
    (hm : (array (t := i32) part_ptr part ⋆ R_rem) m)
    (k : BitVec 32 → Expr Val Cont rs)
    (hk : ∀ (end_src : BitVec 32), src ≤ end_src.toNat → end_src.toNat < part_n →
      part0[end_src.toNat]?.getD 0#32 = 0xFFFFFFFF#32 →
      (∀ i, src ≤ i → i < end_src.toNat → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) →
      wp Γ Q X (k end_src) m) :
    wp Γ Q X (Expr.group (sig := [[i32]]) (fun Je => Blocks.cons (fun es =>
      swLoad32 (Arg.var part_ptr) (Arg.var es.1) fun w =>
      swC32 .ne (Arg.var w) (Arg.imm 0xFFFFFFFF#32) fun cw => Expr.jnz (Arg.var cw.1)
        (swA32 (Arg.var es.1) (Arg.imm 1) fun es1 => Expr.jump Je.1 (Arg.var es1.1, ()))
        (k es.1)) Blocks.nil) fun Je => Expr.jump Je.1 (Arg.var src32, ())) m := by
  sym =>
    fwhile (proj := fun es : BitVec 32 => (es, ()))
      (μ := fun es => part_n - es.toNat)
      (inv := fun es => src ≤ es.toNat ∧ es.toNat < part_n ∧
        ∀ i, src ≤ i → i < es.toNat → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    · fsteps_nogrp
      ftactic =>
        exact ⟨hsrc_eq ▸ Nat.le_refl _, hsrc_eq ▸ hsrc_lt, fun i h1 h2 => by omega⟩
    · ftactic =>
        rename_i Je es ih hse hep hne
        have hpn_le : part_n ≤ 2 * max_vars := hp0.1
        have hes_bd : es.toNat < part.length := by omega
        have hes64 : (es.setWidth 64).toNat < part.length := by grind
        have hlast : part0[part_n - 1]?.getD 0#32 = 0xFFFFFFFF#32 := hp0.2.2.1 (by omega)
        have htail_es : part[es.toNat] = part0[es.toNat]?.getD 0#32 := by
          have ht := htail es.toNat hse; rw [List.getElem?_eq_getElem hes_bd] at ht
          rw [← ht, Option.getD_some]
        have hes1 : (es + 1).toNat = es.toNat + 1 := by grind
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt1 : es.toNat + 1 < part_n := Nat.lt_of_not_ge fun hge => by
                apply hc
                rw [htail_es, (show es.toNat = part_n - 1 by omega), hlast]
              omega
          · ftactic =>
              have hne_ff : part0[es.toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 := by
                intro hff; apply hc; rw [htail_es, hff]
              have hlt1 : es.toNat + 1 < part_n :=
                Nat.lt_of_not_ge fun hge => hne_ff ((show es.toNat = part_n - 1 by omega) ▸ hlast)
              exact ⟨by omega, by omega, fun i hi1 hi2 => by
                by_cases hie : i = es.toNat
                · rcases hie with rfl; exact hne_ff
                · exact hne i hi1 (by omega)⟩
          · ftactic =>
              have hff : part0[es.toNat]?.getD 0#32 = 0xFFFFFFFF#32 := by
                rw [← htail_es]; exact hc
              exact hk es hse hep hff hne

private structure ClassesCompactState (F_cur : List (List Nat)) (h : FullHdr)
    (vs_base : ArrVals) (ks0_nv ks0_mv neq : BitVec 32) (scr part : List (BitVec 32)) : Prop where
  scr_len : scr.length = h.scratch_cap.toNat
  scr_inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
    (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs_base.scratch_buf)
      ks0_nv.toNat)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv = ks0_nv
  mv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v = ks0_mv
  neq_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).neq = neq
  scr_pre : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr[i]? = vs_base.scratch_buf[i]?
  hwm : SweepHwmOk h vs_base.glue_used scr
  part_len : part.length = 2 * h.max_vars.toNat

private theorem classes_compact_flip_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur h vs_base ks0_nv ks0_mv neq} {scr part : List (BitVec 32)} {hp64 : BitVec 64}
    {lit : BitVec 32} {R_rem : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hc : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr part)
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat) (hcap_lt : h.scratch_cap.toNat < dimacsBound)
    (hlit : lit.toNat < 2 * ks0_nv.toNat)
    (hm : (Eq (h.At hp64) ⋆ array (t := i32) h.scratch_buf scr ⋆
      array (t := i32) h.sim_sig part ⋆ R_rem) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) (scr' : List (BitVec 32)) m',
      ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part →
      (Eq (h.At hp64) ⋆ array (t := i32) h.scratch_buf scr' ⋆
        array (t := i32) h.sim_sig part ⋆ R_rem) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (Arg.var hp64, Arg.var lit, ()) k) m := by
  refine FC.Head.head_wp_call rfl (hFlip _ _ _ _ ?_)
  refine ⟨ConeModelSet F_cur
      (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs_base.scratch_buf) ks0_nv.toNat,
    h, scr, array (t := i32) h.sim_sig part ⋆ R_rem,
    ⟨hscr_ge, hcap_lt, hc.scr_len, hc.scr_inv, hc.nv_eq ▸ hlit⟩,
    sep_cast hm (by ac_rfl), fun ok scr' m' hpost hm' => ?_⟩
  have hc' : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part :=
    { scr_len := hpost.scr_len
      scr_inv := hpost.inv
      nv_eq := hpost.nv_eq.trans hc.nv_eq
      mv_eq := hpost.tail_eq.2.1.trans hc.mv_eq
      neq_eq := hpost.neq_eq.trans hc.neq_eq
      scr_pre := fun i hi => (hpost.prefix_eq i hi).trans (hc.scr_pre i hi)
      hwm := sweepHwmOk_of_tailEq hc.hwm rfl hpost.tail_eq hpost.nv_eq
      part_len := hc.part_len }
  exact hk ok scr' m' hc' (sep_cast hm' (by ac_rfl))

private theorem classes_compact_inner_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur h hp vs_base} {ks0_nv ks0_mv neq : BitVec 32} {part0 scr0 part_in : List (BitVec 32)}
    {dst src end_src part_n : Nat} {dst32 src32 end_src32 : BitVec 32}
    {R_rem : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat) (hcap_lt : h.scratch_cap.toNat < dimacsBound)
    (hmv : h.max_vars.toNat < 2 ^ 30)
    (hp0 : SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat part_n part0)
    (hc0 : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr0 part_in)
    (hp_dst : SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat dst part_in)
    (hdst_le : dst ≤ src) (hsrc_le : src ≤ end_src) (hend_lt : end_src < part_n)
    (hdst32 : dst32.toNat = dst) (hsrc32 : src32.toNat = src) (hend32 : end_src32.toNat = end_src)
    (htail0 : ∀ i, src ≤ i → part_in[i]? = part0[i]?)
    (hne_seg : ∀ i, src ≤ i → i < end_src → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (horig0 : ∀ i < dst, part_in[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < src, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧ part_in[i]?.getD 0#32 = part0[k]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr0 ⋆
      array (t := i32) h.sim_sig part_in ⋆ R_rem) m)
    (Jend : Cont [i32, i32, i32])
    (hJend : ∀ (sz_e q_e p_e : BitVec 32) scr' part' m',
      ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part' →
      (∀ i, end_src + 1 ≤ i → part'[i]? = part0[i]?) →
      (∀ i < dst, part'[i]? = part_in[i]?) →
      (1 < sz_e.toNat →
        (∀ i, end_src ≤ i → part'[i]? = part0[i]?) ∧
        dst ≤ q_e.toNat ∧ q_e.toNat ≤ end_src ∧ 2 ≤ q_e.toNat - dst ∧
        (∀ i < q_e.toNat, part'[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨
          (part'[i]?.getD 0#32).toNat < 2 * ks0_nv.toNat) ∧
        (∀ i, dst ≤ i → i < q_e.toNat → part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
        (∀ i < q_e.toNat, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
          ∃ k < end_src, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
            part'[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
        (∀ i < q_e.toNat, ∀ j < q_e.toNat, i ≠ j →
          part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part'[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
          (part'[i]?.getD 0#32).toNat / 2 ≠ (part'[j]?.getD 0#32).toNat / 2)) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
        array (t := i32) h.sim_sig part' ⋆ R_rem) m' →
      Jend (sz_e, q_e, p_e, ()) m') :
    wp Γ Q X (swS32 (Arg.var end_src32) (Arg.var src32) fun sz0 =>
      Expr.group (sig := [[i32, i32, i32]]) (fun Jp => Blocks.cons (fun qi =>
        swC32 .ult (Arg.var qi.2.2.1) (Arg.var end_src32) fun cp => Expr.jnz (Arg.var cp.1)
          (swLoad32 (Arg.var h.sim_sig) (Arg.var qi.2.2.1) fun lit =>
            swA32 (Arg.var qi.2.2.1) (Arg.imm 1) fun p1 =>
            Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun pn =>
              Expr.jump Jp.1 (Arg.var pn.1, Arg.var pn.2.1, Arg.var p1.1, ())) Blocks.nil)
              fun Jn =>
            Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
              (Arg.var hp, Arg.var lit, ()) fun ok => Expr.jnz (Arg.var ok.1)
              (swS32 (Arg.var qi.1) (Arg.imm 1) fun sz1 =>
                swC32 .ult (Arg.var sz1.1) (Arg.imm 2) fun c2 => Expr.jnz (Arg.var c2.1)
                  (Expr.jump Jend (Arg.var sz1.1, Arg.var qi.2.1, Arg.var p1.1, ()))
                  (Expr.jump Jn.1 (Arg.var sz1.1, Arg.var qi.2.1, ())))
              (swOff4 (Arg.var h.sim_sig) (Arg.var qi.2.1) fun pq =>
                Expr.store (t := i32) (Arg.var lit) (Arg.var pq.1)
                  (swA32 (Arg.var qi.2.1) (Arg.imm 1) fun q1 =>
                    Expr.jump Jn.1 (Arg.var qi.1, Arg.var q1.1, ()))))
          (Expr.jump Jend (Arg.var qi.1, Arg.var qi.2.1, Arg.var qi.2.2.1, ()))) Blocks.nil)
        fun Jp => Expr.jump Jp.1 (Arg.var sz0.1, Arg.var dst32, Arg.var src32, ())) m := by
  dsimp only [swS32]
  have hpn_le : part_n ≤ 2 * h.max_vars.toNat := hp0.1
  have hsz0 : (end_src32 - src32).toNat = end_src - src := by grind
  let Inv (st : BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32))
      (m' : Mem 64) : Prop :=
    let (sz, q, p, scr, part) := st
    ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr part ∧
    dst ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧ src ≤ p.toNat ∧ p.toNat ≤ end_src ∧
    sz.toNat = (end_src - p.toNat) + (q.toNat - dst) ∧
    (∀ i, p.toNat ≤ i → part[i]? = part0[i]?) ∧
    (∀ i < dst, part[i]? = part_in[i]?) ∧
    (∀ i < q.toNat, part[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨
      (part[i]?.getD 0#32).toNat < 2 * ks0_nv.toNat) ∧
    (∀ i, dst ≤ i → i < q.toNat → part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
    (∀ i < q.toNat, part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < p.toNat, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
        part[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
    (∀ i < q.toNat, ∀ j < q.toNat, i ≠ j →
      part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      (part[i]?.getD 0#32).toNat / 2 ≠ (part[j]?.getD 0#32).toNat / 2) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.sim_sig part ⋆ R_rem) m'
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record_mem
        (proj := fun st => (st.1, st.2.1, st.2.2.1, ()))
        (μ := fun st => end_src - st.2.2.1.toNat) (Inv := Inv) ?_ ?_
      · intro Jp hJp
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hJp (end_src32 - src32, dst32, src32, scr0, part_in) m
              ⟨hc0, by omega, by omega, by omega, by omega, by omega, hsrc32 ▸ htail0,
                fun _ _ => rfl, ?_, ?_, hdst32 ▸ hsrc32 ▸ horig0, ?_, hm⟩
            · intro i hi; exact hp_dst.2.1 i (by omega)
            · intro i _ hi2; omega
            · intro i hi j hj; exact hp_dst.2.2.2.2 i (by omega) j (by omega)
      · rintro Jp ⟨sz, q, p, scr, part⟩ m' ⟨hc_cur, hdq, hqp, hsp, hpe, hsz, htp, hpre, hval,
          hns, horig, hnd, hm_cur⟩ ih
        rw [Blocks.get_here]
        dsimp only [swC32, swLoad32, swOff4, swZ32, swM64, swA64, swA32, swS32]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hp_lt : p.toNat < end_src := by grind
              have hp_bd : p.toNat < part.length := by rw [hc_cur.part_len]; omega
              have hp64 : (p.setWidth 64).toNat < part.length := by grind
              have hstep := classes_compact_inner_step hp0 hp_lt hend_lt hdq hqp hc_cur.part_len
                htp hne_seg hsp hval hns horig hnd hsz
              have hp1_eq : (p + 1).toNat = p.toNat + 1 := by grind
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hlit_eq : part[p.toNat] = part[p.toNat]?.getD 0#32 := by
                    rw [List.getElem?_eq_getElem hp_bd, Option.getD_some]
                  have hlit_lt : part[p.toNat].toNat < 2 * ks0_nv.toNat := hlit_eq ▸ hstep.2.2.1
                  refine wp_join_group (fun (pn : Tup Val [i32, i32]) (m2 : Mem 64) =>
                    ∃ scr2 part2,
                      ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr2 part2 ∧
                      dst ≤ pn.2.1.toNat ∧ pn.2.1.toNat ≤ p.toNat + 1 ∧
                      pn.1.toNat = (end_src - (p.toNat + 1)) + (pn.2.1.toNat - dst) ∧
                      (∀ i, p.toNat + 1 ≤ i → part2[i]? = part0[i]?) ∧
                      (∀ i < dst, part2[i]? = part_in[i]?) ∧
                      (∀ i < pn.2.1.toNat, part2[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨
                        (part2[i]?.getD 0#32).toNat < 2 * ks0_nv.toNat) ∧
                      (∀ i, dst ≤ i → i < pn.2.1.toNat → part2[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
                      (∀ i < pn.2.1.toNat, part2[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
                        ∃ k < p.toNat + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                          part2[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
                      (∀ i < pn.2.1.toNat, ∀ j < pn.2.1.toNat, i ≠ j →
                        part2[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
                        part2[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
                        (part2[i]?.getD 0#32).toNat / 2 ≠ (part2[j]?.getD 0#32).toNat / 2) ∧
                      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆
                        array (t := i32) h.sim_sig part2 ⋆ R_rem) m2) ?_ ?_
                  · rintro Jn ⟨sz_n, q_n, ⟨⟩⟩ m2 ⟨scr2, part2, hc2, h2dq, h2qp, h2sz, h2tp, h2pr,
                      h2val, h2ns, h2or, h2nd, hm2⟩
                    rw [Blocks.get_here]; dsimp only
                    exact ih (sz_n, q_n, p + 1, scr2, part2) m2
                      (by dsimp only; rw [hp1_eq]; omega)
                      ⟨hc2, h2dq, by rw [hp1_eq]; omega, by rw [hp1_eq]; omega,
                        by rw [hp1_eq]; omega, by rw [hp1_eq]; omega,
                        hp1_eq ▸ h2tp, h2pr, h2val, h2ns, hp1_eq ▸ h2or, h2nd, hm2⟩
                  · intro Jn hJn
                    refine classes_compact_flip_wp hFlip
                      hc_cur hscr_ge hcap_lt hlit_lt hm_cur _ fun ok scr' m2 hc' hm2 => ?_
                    dsimp only
                    cases ok
                    · have hq_bd : q.toNat < part.length := by rw [hc_cur.part_len]; omega
                      have hq64 : (q.setWidth 64).toNat < part.length := by grind
                      have hq1_eq : (q + 1).toNat = q.toNat + 1 := by grind
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m3 pk hpk _ hm3
                          rw [hpk, hlit_eq] at hm3
                          have hc'2 : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq
                              scr' (part.set q.toNat (part[p.toNat]?.getD 0#32)) :=
                            { hc' with part_len := hstep.2.2.2.1 }
                          exact ⟨scr', _, hc'2, by rw [hq1_eq]; omega,
                            by rw [hq1_eq]; omega, by rw [hq1_eq]; omega,
                            hstep.2.2.2.2.1,
                            fun i hi => by
                              rw [List.getElem?_set_ne (by omega)]; exact hpre i hi,
                            hq1_eq ▸ hstep.2.2.2.2.2.1,
                            fun i hi1 hi2 =>
                              hstep.2.2.2.2.2.2.1 i hi1 (by rw [hq1_eq] at hi2; omega),
                            hq1_eq ▸ hstep.2.2.2.2.2.2.2.1,
                            fun i hi j hj => hstep.2.2.2.2.2.2.2.2 i
                              (by rw [hq1_eq] at hi; omega) j (by rw [hq1_eq] at hj; omega),
                            sep_cast hm3 (by ac_rfl)⟩
                    · have hsz_pos : 1 ≤ sz.toNat := by omega
                      have hsz1 : (sz - 1).toNat = sz.toNat - 1 := by grind
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hsz_lt2 : (sz - 1).toNat < 2 := by grind
                            refine hJend (sz - 1) q (p + 1) scr' part m2 hc'
                              (fun i hi => htp i (by omega)) hpre
                              (fun hgt => by rw [hsz1] at hgt hsz_lt2; omega) hm2
                        · ftactic =>
                            have hsz_ge2 : 2 ≤ (sz - 1).toNat := by grind
                            exact ⟨scr', part, hc', by omega, by omega,
                              by rw [hsz1]; omega, fun i hi => htp i (by omega), hpre,
                              fun i hi => hval i (by omega),
                              fun i hi1 hi2 => hns i hi1 (by omega),
                              fun i hi hni => by
                                obtain ⟨k, hk1, hk2, hk3⟩ := horig i (by omega) hni
                                exact ⟨k, by omega, hk2, hk3⟩,
                              fun i hi j hj => hnd i (by omega) j (by omega), hm2⟩
          · ftactic =>
              have hp_eq : p.toNat = end_src := by omega
              refine hJend sz q p scr part m' hc_cur (fun i hi => htp i (by omega)) hpre
                (fun hgt => ⟨fun i hi => htp i (by omega), hdq, by omega, by omega, hval, hns,
                  fun i hi hni => by
                    obtain ⟨k, hk1, hk2, hk3⟩ := horig i hi hni
                    exact ⟨k, by omega, hk2, hk3⟩,
                  hnd⟩) hm_cur

private theorem classes_compact_seg_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F_cur h hp vs_base ks0_nv ks0_mv neq part0 scr0 part_in}
    {dst src end_src part_n : Nat} {dst32 src32 end_src32 : BitVec 32}
    {R_rem : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat) (hcap_lt : h.scratch_cap.toNat < dimacsBound)
    (hmv : h.max_vars.toNat < 2 ^ 30)
    (hp0 : SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat part_n part0)
    (hc0 : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr0 part_in)
    (hp_dst : SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat dst part_in)
    (hdst_ge : dst = 0 ∨ 2 < dst) (hdst_le : dst ≤ src) (hsrc_le : src ≤ end_src)
    (hend_lt : end_src < part_n)
    (hdst32 : dst32.toNat = dst) (hsrc32 : src32.toNat = src) (hend32 : end_src32.toNat = end_src)
    (htail0 : ∀ i, src ≤ i → part_in[i]? = part0[i]?)
    (hne_seg : ∀ i, src ≤ i → i < end_src → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (horig0 : ∀ i < dst, part_in[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < src, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧ part_in[i]?.getD 0#32 = part0[k]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr0 ⋆
      array (t := i32) h.sim_sig part_in ⋆ R_rem) m)
    (J_outer : Cont [i32, i32])
    (hJ_outer : ∀ (dst' src' : BitVec 32) (scr' part' : List (BitVec 32)) (m' : Mem 64),
      ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part' →
      SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat dst'.toNat part' →
      (dst'.toNat = 0 ∨ 2 < dst'.toNat) → dst'.toNat ≤ src'.toNat → src'.toNat = end_src + 1 →
      (∀ i, end_src + 1 ≤ i → part'[i]? = part0[i]?) →
      (∀ i < dst'.toNat, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
        ∃ k < end_src + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
          part'[i]?.getD 0#32 = part0[k]?.getD 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
        array (t := i32) h.sim_sig part' ⋆ R_rem) m' →
      J_outer (dst', src', ()) m') :
    wp Γ Q X (swClsCompactSegAst hp h.sim_sig dst32 src32 end_src32 J_outer) m := by
  unfold swClsCompactSegAst
  have hpn_le : part_n ≤ 2 * h.max_vars.toNat := hp0.1
  have hend1 : (end_src32 + 1).toNat = end_src + 1 := by grind
  refine wp_join_group (fun (pe : Tup Val [i32, i32, i32]) (m2 : Mem 64) =>
    ∃ scr' part',
      ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part' ∧
      (∀ i, end_src + 1 ≤ i → part'[i]? = part0[i]?) ∧
      (∀ i < dst, part'[i]? = part_in[i]?) ∧
      (1 < pe.1.toNat →
        (∀ i, end_src ≤ i → part'[i]? = part0[i]?) ∧
        dst ≤ pe.2.1.toNat ∧ pe.2.1.toNat ≤ end_src ∧ 2 ≤ pe.2.1.toNat - dst ∧
        (∀ i < pe.2.1.toNat, part'[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨
          (part'[i]?.getD 0#32).toNat < 2 * ks0_nv.toNat) ∧
        (∀ i, dst ≤ i → i < pe.2.1.toNat → part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
        (∀ i < pe.2.1.toNat, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
          ∃ k < end_src, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
            part'[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
        (∀ i < pe.2.1.toNat, ∀ j < pe.2.1.toNat, i ≠ j →
          part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part'[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
          (part'[i]?.getD 0#32).toNat / 2 ≠ (part'[j]?.getD 0#32).toNat / 2)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
        array (t := i32) h.sim_sig part' ⋆ R_rem) m2) ?_ ?_
  · rintro Jend ⟨sz_e, q_e, p_e, ⟨⟩⟩ m2 ⟨scr', part', hc', htp', hpre', hge1, hm2⟩
    rw [Blocks.get_here]; dsimp only
    refine wp_join_group (fun (pd : Tup Val [i32]) (m3 : Mem 64) =>
      ∃ scr2 part2,
        ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr2 part2 ∧
        SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat pd.1.toNat part2 ∧
        (pd.1.toNat = 0 ∨ 2 < pd.1.toNat) ∧ pd.1.toNat ≤ end_src + 1 ∧
        (∀ i, end_src + 1 ≤ i → part2[i]? = part0[i]?) ∧
        (∀ i < pd.1.toNat, part2[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
          ∃ k < end_src + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
            part2[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆
          array (t := i32) h.sim_sig part2 ⋆ R_rem) m3) ?_ ?_
    · rintro Jnxt ⟨d_o, ⟨⟩⟩ m3 ⟨scr2, part2, hc2, hp2, hd2, hle2, htp2, hor2, hm3⟩
      rw [Blocks.get_here]; dsimp only [swA32]
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hJ_outer d_o (end_src32 + 1) scr2 part2 m3 hc2 hp2 hd2
            (by rw [hend1]; exact hle2) hend1 htp2 hor2 hm3
    · intro Jnxt hJnxt
      dsimp only [swC32, swOff4, swZ32, swM64, swA64, swA32]
      sym =>
        fsteps_nogrp
        · ftactic =>
            dsimp only at hge1
            have hsz1 : 1 < sz_e.toNat := by grind
            obtain ⟨htp_e, hdq, hqe, hsz2, hval, hns, horig, hnd⟩ := hge1 hsz1
            have hq_bd : q_e.toNat < part'.length := by rw [hc'.part_len]; omega
            have hq64 : (q_e.setWidth 64).toNat < part'.length := by grind
            have hq1_eq : (q_e + 1).toNat = q_e.toNat + 1 := by grind
            have hp_dst' := sweepPartU32Ok_prefix_eq hp_dst hpre'
            have hcl := classes_compact_close_seg hp0 hp_dst' hdst_ge hend_lt hqe hsz2
              hc'.part_len htp_e hval hns horig hnd
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m3 pk hpk _ hm3
                rw [hpk] at hm3
                exact ⟨scr', part'.set q_e.toNat 0xFFFFFFFF#32, { hc' with part_len := hcl.1 },
                  hq1_eq ▸ hcl.2.2.2.2.1, Or.inr (hq1_eq ▸ hcl.2.2.1),
                  by rw [hq1_eq]; exact hcl.2.1, hcl.2.2.2.1, hq1_eq ▸ hcl.2.2.2.2.2,
                  sep_cast hm3 (by ac_rfl)⟩
        · ftactic =>
            have hp_dst' := sweepPartU32Ok_prefix_eq hp_dst hpre'
            have h_or : ∀ i < dst, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
                ∃ k < end_src + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                  part'[i]?.getD 0#32 = part0[k]?.getD 0#32 := fun i hi hni => by
              rw [hpre' i hi] at hni ⊢
              obtain ⟨k, hk1, hk2, hk3⟩ := horig0 i hi hni
              exact ⟨k, by omega, hk2, hk3⟩
            exact ⟨scr', part', hc', hdst32 ▸ hp_dst', hdst32 ▸ hdst_ge,
              by rw [hdst32]; omega, htp', hdst32 ▸ h_or, hm2⟩
  · intro Jend hJend
    exact classes_compact_inner_wp hFlip hscr_ge hcap_lt hmv hp0 hc0 hp_dst hdst_le hsrc_le
      hend_lt hdst32 hsrc32 hend32 htail0 hne_seg horig0 hm Jend
      fun sz q p scr' part' m' hc' htp' hpre' hge1 hm' =>
        hJend (sz, q, p, ()) m' ⟨scr', part', hc', htp', hpre', hge1, hm'⟩

private theorem classes_compact_outer_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret : Cont [i32, i32, i32]) (J_after : Cont [i32])
    (hJ_ret : ∀ (dst : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' dst neq →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_ret (dst, neq, steps1, ()) m')
    (hJ_after : ∀ (dst : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' dst neq →
      (dst.toNat = 0 ∨ 2 < dst.toNat) →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
        vs'.scratch_buf).ticks.toNat < tlim.toNat →
      h.fuel ≠ 0#64 →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_after (dst, ()) m') :
    wp Γ Q X (Expr.group (sig := [[i32, i32]]) (fun Jo => Blocks.cons (fun ds =>
      swC32 .ult (Arg.var ds.2.1) (Arg.var part_n) fun cs => Expr.jnz (Arg.var cs.1)
        (Expr.group (sig := [[i32]]) (fun Je => Blocks.cons (fun es =>
          swLoad32 (Arg.var h.sim_sig) (Arg.var es.1) fun w =>
          swC32 .ne (Arg.var w) (Arg.imm 0xFFFFFFFF#32) fun cw => Expr.jnz (Arg.var cw.1)
            (swA32 (Arg.var es.1) (Arg.imm 1) fun es1 => Expr.jump Je.1 (Arg.var es1.1, ()))
            (swClsCompactSegAst hp h.sim_sig ds.1 ds.2.1 es.1 Jo.1)) Blocks.nil) fun Je =>
          Expr.jump Je.1 (Arg.var ds.2.1, ()))
        (swLoad32 (Arg.var k) (Arg.imm 11) fun tk => swZ32 (Arg.var tk) fun tkz =>
          swC64 .uge (Arg.var tkz.1) (Arg.var tlim) fun ct => Expr.jnz (Arg.var ct.1)
            (Expr.jump J_ret (Arg.var ds.1, Arg.var neq, Arg.var steps1, ()))
            (swA64 (Arg.var hp) (Arg.imm 168) fun pf => Expr.load i64 (Arg.var pf.1) fun fl =>
              swC64 .eq (Arg.var fl) (Arg.imm 0) fun cf => Expr.jnz (Arg.var cf.1)
                (Expr.jump J_ret (Arg.var ds.1, Arg.var neq, Arg.var steps1, ()))
                (Expr.jump J_after (Arg.var ds.1, ()))))) Blocks.nil) fun Jo =>
      Expr.jump Jo.1 (Arg.imm 0, Arg.imm 0, ())) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks0 := kittenStateOfScratch L vs.scratch_buf
  let part0 := swpUnpackU64List vs.sim_sig
  let R_rem := ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf, .sim_sig])) vs ⋆ R
  have hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat := hu.cone.scr_ge
  have hcap_lt : h.scratch_cap.toNat < dimacsBound := hu.bounds.scratch_cap_lt
  have hmv : h.max_vars.toNat < 2 ^ 30 :=
    Nat.lt_of_lt_of_le hu.bounds.dense.max_vars_lt (by unfold dimacsBound; omega)
  have hL : L.Valid := kittenLayoutOfCap_valid hscr_ge hcap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
  have hp0 : SweepPartU32Ok ks0.nv.toNat h.max_vars.toNat part_n.toNat part0 :=
    sweepPartStackOk_to_u32 hu.part_ok
  have hp0_empty : SweepPartU32Ok ks0.nv.toNat h.max_vars.toNat 0 part0 :=
    ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun hgt => absurd hgt (Nat.not_lt_zero _),
      fun hgt => absurd hgt (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  have hpart0_len : part0.length = 2 * h.max_vars.toNat := by
    dsimp only [part0]; rw [swpUnpackU64List_length, hsig_len]
  have hsig_fit : 8 * vs.sim_sig.length ≤ 2 ^ 64 := by rw [hsig_len]; omega
  rw [sweepClasses_carve_sig_scr h vs, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig hsig_fit]
    at hm
  let Inv (st : BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32)) (m' : Mem 64) :
      Prop :=
    let (dst, src, scr, part) := st
    ClassesCompactState F_cur h vs ks0.nv ks0.max_v neq scr part ∧
    SweepPartU32Ok ks0.nv.toNat h.max_vars.toNat dst.toNat part ∧
    (dst.toNat = 0 ∨ 2 < dst.toNat) ∧ dst.toNat ≤ src.toNat ∧ src.toNat ≤ part_n.toNat ∧
    (∀ i, src.toNat ≤ i → part[i]? = part0[i]?) ∧
    (∀ i < dst.toNat, part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < src.toNat, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
        part[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.sim_sig part ⋆ R_rem) m'
  refine wp_while_record_mem (proj := fun st => (st.1, st.2.1, ()))
    (μ := fun st => part_n.toNat - st.2.1.toNat) (Inv := Inv) ?_ ?_
  · intro Jo hJo
    sym =>
      fsteps_nogrp
      ftactic =>
        have hc_in : ClassesCompactState F_cur h vs ks0.nv ks0.max_v neq vs.scratch_buf part0 :=
          { scr_len := hscr_len, scr_inv := hu.cone.inv, nv_eq := rfl, mv_eq := rfl,
            neq_eq := hu.neq_eq, scr_pre := fun _ _ => rfl, hwm := hu.hwm, part_len := hpart0_len }
        exact hJo (0#32, 0#32, vs.scratch_buf, part0) m
          ⟨hc_in, hp0_empty, Or.inl rfl, Nat.zero_le _, Nat.zero_le _, fun _ _ => rfl,
            fun _ hi => absurd hi (Nat.not_lt_zero _),
            sep_cast hm (by dsimp only [R_rem]; ac_rfl)⟩
  · rintro Jo ⟨dst, src, scr, part⟩ m' ⟨hc_cur, hp_dst, hdst_ge, hds, hsp, htp, horig, hm'⟩ ih
    rw [Blocks.get_here]; dsimp only [swC32]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsrc_lt : src.toNat < part_n.toNat := by grind
          let R0 := Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R_rem
          have hm_end : (array (t := i32) h.sim_sig part ⋆ R0) m' :=
            sep_cast hm' (by dsimp only [R0]; ac_rfl)
          refine classes_compact_end_wp (part_ptr := h.sim_sig) (R_rem := R0)
            hp0 hmv hc_cur.part_len hsrc_lt rfl htp hm_end
            (fun end_src => swClsCompactSegAst hp h.sim_sig dst src end_src Jo)
            fun end_src hs_es he_pn hff hne_seg => ?_
          refine classes_compact_seg_wp hFlip hscr_ge hcap_lt hmv hp0 hc_cur hp_dst hdst_ge hds
            hs_es he_pn rfl rfl rfl htp hne_seg horig hm' Jo ?_
          intro dst' src' scr' part' m2 hc' hp_dst' hdst' hds' hse' htp' horig' hm2
          exact ih (dst', src', scr', part') m2 (by dsimp only; omega)
            ⟨hc', hp_dst', hdst', hds', by omega, hse' ▸ htp', hse' ▸ horig', hm2⟩
      · ftactic =>
          have hpeq : part.length % 2 = 0 := by rw [hc_cur.part_len]; omega
          have hp_fit : 4 * part.length ≤ 2 ^ 64 := by rw [hc_cur.part_len]; omega
          have hsig'_len : (swpPackU32List part).length = h.max_vars.toNat := by
            rw [swpPackU32List_length, hc_cur.part_len]; omega
          have hm_pack : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs
              ((vs.set .scratch_buf scr).set .sim_sig (swpPackU32List part)) ⋆ R) m' := by
            let vs' := (vs.set .scratch_buf scr).set .sim_sig (swpPackU32List part)
            have hrest : ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf, .sim_sig])) vs' =
                ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf, .sim_sig])) vs :=
              ArrSet.congr_vals fun a ha => by
                simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  decide_eq_true_eq] at ha
                dsimp only [vs']
                rw [ArrVals.get_set_ne (vs.set .scratch_buf scr) (a := .sim_sig) (b := a)
                    (fun he => ha.2.2 he) (swpPackU32List part),
                  ArrVals.get_set_ne vs (a := .scratch_buf) (b := a) (fun he => ha.2.1 he) scr]
            have hvs_s : vs'.scratch_buf = scr := rfl
            have hvs_p : vs'.sim_sig = swpPackU32List part := rfl
            rw [sweepClasses_carve_sig_scr h vs', hrest, hvs_s, hvs_p, ← array64_eq_array,
              array64_eq_array, swp_array_i64_pack_eq_i32 h.sim_sig part hpeq hp_fit]
            exact sep_cast hm' (by dsimp only [R_rem]; ac_rfl)
          have hscr_u := classesInv_scr_only_upd hu hc_cur.scr_len hc_cur.scr_pre hc_cur.scr_inv
            hc_cur.nv_eq hc_cur.mv_eq hc_cur.neq_eq hc_cur.hwm
          have hu' := classesInv_set_sig hscr_u hsig'_len (by
            change SweepPartStackOk (kittenStateOfScratch L scr).nv.toNat h.max_vars.toNat
              dst.toNat (swpPackU32List part)
            rw [hc_cur.nv_eq]; exact sweepPartStackOk_of_u32 hpeq hp_dst)
          have hk_eq := hpt.k_eq
          obtain ⟨_, hscr_L, hkb32⟩ := classes_k6Base_lt hscr_ge hcap_lt
          have hscr_L' := hc_cur.scr_len.trans hscr_L.symm
          have hlt11 : L.k6Base + 11 < scr.length := by dsimp only [L]; omega
          have he11 : (BitVec.setWidth 64 (BitVec.ofNat 32 (L.k6Base + 11))).toNat =
              L.k6Base + 11 := by
            have : L.k6Base + 11 < 2 ^ 32 := by dsimp only [L]; omega
            grind
          have hid11 : (BitVec.setWidth 64 (BitVec.ofNat 32 (L.k6Base + 11))).toNat <
              scr.length := by
            rw [he11]; exact hlt11
          have htk_eq := (classes_ks_hdr_words hL (hc_cur.scr_len.trans hL_scr.symm)).1
          have h11 : 11 + L.k6Base < scr.length := by dsimp only [L]; omega
          have htk_opt : scr[11 + L.k6Base]?.getD 0#32 = (kittenStateOfScratch L scr).ticks := by
            rw [Nat.add_comm 11 L.k6Base, htk_eq, Option.getD_some]
          have htk_val : scr[11 + L.k6Base]'h11 = (kittenStateOfScratch L scr).ticks := by
            simpa only [List.getElem?_eq_getElem h11, Option.getD_some] using htk_opt
          dsimp only [swZ32, swC64]
          sym =>
            fsteps_nogrp
            · ftactic => rw [htk_val] at *; exact hJ_ret dst _ m' hu' hm_pack
            · ftactic =>
                clear hm'
                dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hJ_ret dst _ m' hu' hm_pack
                  · ftactic =>
                      rw [htk_val] at *
                      have hlt_tlim : (kittenStateOfScratch L scr).ticks.toNat < tlim.toNat := by
                        grind
                      have hfl_nz : h.fuel ≠ 0#64 := by assumption
                      exact hJ_after dst _ m' hu' hdst_ge hlt_tlim hfl_nz hm_pack

private theorem classes_compact_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (htlim : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).ticks.toNat < tlim.toNat)
    (hfl : h.fuel ≠ 0#64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret : Cont [i32, i32, i32]) (J_after : Cont [i32])
    (hJ_ret : ∀ (dst : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' dst neq →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_ret (dst, neq, steps1, ()) m')
    (hJ_after : ∀ (dst : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' dst neq →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
        vs'.scratch_buf).ticks.toNat < tlim.toNat →
      h.fuel ≠ 0#64 →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_after (dst, ()) m') :
    wp Γ Q X (swClsCompactAst hp tlim k h.sim_sig part_n neq steps1 J_ret J_after) m := by
  unfold swClsCompactAst
  have hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat := hu.cone.scr_ge
  have hcap_lt : h.scratch_cap.toNat < dimacsBound := hu.bounds.scratch_cap_lt
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  rw [sweepClasses_carve_scr h vs] at hm
  have hm_k : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m := by
    rw [sweepClasses_carve_scr h vs]; exact hm
  refine classes_k_load_wp (scr := vs.scratch_buf)
    (R_rem := Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆ R)
    hscr_ge hcap_lt hscr_len hpt.k_eq (j := 18) (by decide) (sep_cast hm (by ac_rfl)) _ ?_
  dsimp only [swC32]
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact classes_compact_outer_wp hFlip hu hpt hm_k J_ret J_after hJ_ret
          fun dst vs' m' hu' _ htk' hfl' hm' =>
            hJ_after dst vs' m' hu' htk' hfl' hm'
    · ftactic => exact hJ_after part_n vs m hu htlim hfl hm_k


/-! ## 5. Solver Dispatch, Partition Popping, & Post-Compaction Step -/

private theorem classes_load_k6_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scr_ptr ptr : BitVec 64} {scr : List (BitVec 32)} {R_rem : Mem 64 → Prop} {m : Mem 64}
    {idx : Nat} (hidx : idx < scr.length)
    (heq : ptr = scr_ptr + BitVec.setWidth 64 (BitVec.ofNat 32 idx) * 4#64)
    (hlt : idx < 2 ^ 32)
    (hm : (array (t := i32) scr_ptr scr ⋆ R_rem) m)
    (cont : Val i32 → Expr Val Cont [i64])
    (hk : wp Γ Q X (cont (scr[idx]?.getD 0#32)) m) :
    wp Γ Q X (Expr.load i32 (Arg.var ptr) cont) m := by
  have hid_eq : (BitVec.setWidth 64 (BitVec.ofNat 32 idx)).toNat = idx := by
    rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hid : (BitVec.setWidth 64 (BitVec.ofNat 32 idx)).toNat < scr.length := by
    rw [hid_eq]; exact hidx
  rw [heq]
  sym =>
    fstep
    ftactic =>
      have hget : scr[(BitVec.setWidth 64 (BitVec.ofNat 32 idx)).toNat]'hid =
          scr[idx]?.getD 0#32 := by
        rw [← Option.getD_some (a := scr[_]'hid) (b := 0#32),
          ← List.getElem?_eq_getElem hid, hid_eq]
      have hget_i : scr[idx]'hidx = scr[idx]?.getD 0#32 := by
        rw [← Option.getD_some (a := scr[idx]'hidx) (b := 0#32),
          ← List.getElem?_eq_getElem hidx]
      try rw [hget]
      try rw [hget_i]
      exact hk

private theorem classes_store_k6_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scr_ptr ptr : BitVec 64} {scr : List (BitVec 32)} {R_rem : Mem 64 → Prop} {m : Mem 64}
    (v : Arg Val i32) {idx : Nat} (hidx : idx < scr.length)
    (heq : ptr = scr_ptr + BitVec.setWidth 64 (BitVec.ofNat 32 idx) * 4#64)
    (hlt : idx < 2 ^ 32)
    (hm : (array (t := i32) scr_ptr scr ⋆ R_rem) m)
    (k : Expr Val Cont [i64])
    (hk : ∀ m', (array (t := i32) scr_ptr (scr.set idx v.val) ⋆ R_rem) m' →
      wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) v (Arg.var ptr) k) m := by
  have hid_eq : (BitVec.setWidth 64 (BitVec.ofNat 32 idx)).toNat = idx := by
    rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hid : (BitVec.setWidth 64 (BitVec.ofNat 32 idx)).toNat < scr.length := by
    rw [hid_eq]; exact hidx
  rw [heq]
  sym =>
    fstep
    ftactic =>
      try rw [hid_eq] at *
      refine hk _ ?_
      cases v <;> dsimp only [Arg.val] <;> framecalc

private theorem classes_rem_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J : Cont [i64]) (hJ : ∀ (rem : BitVec 64), J (rem, ()) m) :
    wp Γ Q X (swClsRemAst k tlim J) m := by
  unfold swClsRemAst
  have hscr_ge := hu.cone.scr_ge; have hcap_lt := hu.bounds.scratch_cap_lt
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hm_s : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆ R)) m := by
    rw [sweepClasses_carve_scr h vs] at hm; exact sep_cast hm (by ac_rfl)
  refine classes_k_load_wp (scr := vs.scratch_buf)
    (R_rem := Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆ R)
    hscr_ge hcap_lt hscr_len hpt.k_eq (j := 11) (by decide) hm_s _ ?_
  dsimp only [swZ32, swC64]
  sym =>
    fstep; fstep; fstep
    · ftactic =>
        refine classes_k_load_wp (scr := vs.scratch_buf)
          (R_rem := Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆ R)
          hscr_ge hcap_lt hscr_len hpt.k_eq (j := 11) (by decide) hm_s _ ?_
        try dsimp only [swZ32, swS64]
        sym =>
          fsteps_nogrp
    · ftactic =>
        rw [wp_jump]; exact hJ 0#64

private def swClsPopOtherAst (part : Val i64) (part_n neq third : Val i32)
    (J_after : Cont [i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
    Expr.jump J_after (Arg.var p.1, Arg.var neq, ())) Blocks.nil) fun Ja =>
    swC32 .eq (Arg.var third) (Arg.imm 0xFFFFFFFF#32) fun c3 => Expr.jnz (Arg.var c3.1)
      (swS32 (Arg.var part_n) (Arg.imm 3) fun pn3 =>
        Expr.jump Ja.1 (Arg.var pn3.1, ()))
      (swS32 (Arg.var part_n) (Arg.imm 2) fun pn2 =>
        swOff4 (Arg.var part) (Arg.var pn2.1) fun pp2 =>
        Expr.store (t := i32) (Arg.imm 0xFFFFFFFF#32) (Arg.var pp2.1)
          (swS32 (Arg.var part_n) (Arg.imm 1) fun pn1 =>
            Expr.jump Ja.1 (Arg.var pn1.1, ())))

private def swClsPopLitAst (part : Val i64) (part_n neq third other : Val i32)
    (J_cont : Cont [i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pc =>
    Expr.jump J_cont (Arg.var pc.1, Arg.var neq, ())) Blocks.nil) fun Jc =>
    swC32 .eq (Arg.var third) (Arg.imm 0xFFFFFFFF#32) fun c3 => Expr.jnz (Arg.var c3.1)
      (swS32 (Arg.var part_n) (Arg.imm 3) fun pna =>
        Expr.jump Jc.1 (Arg.var pna.1, ()))
      (swS32 (Arg.var part_n) (Arg.imm 3) fun pnb =>
        swOff4 (Arg.var part) (Arg.var pnb.1) fun pp3 =>
        Expr.store (t := i32) (Arg.var other) (Arg.var pp3.1)
          (swS32 (Arg.var part_n) (Arg.imm 2) fun pnc =>
            swOff4 (Arg.var part) (Arg.var pnc.1) fun pp2 =>
            Expr.store (t := i32) (Arg.imm 0xFFFFFFFF#32) (Arg.var pp2.1)
              (swS32 (Arg.var part_n) (Arg.imm 1) fun pnd =>
                Expr.jump Jc.1 (Arg.var pnd.1, ()))))

private def swClsJs5Ast (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv part_n neq steps1 third lit other : Val i32)
    (J_ret J_lp : Cont [i32, i32, i32]) (J_cont : Cont [i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun pb =>
    Expr.jump J_cont (Arg.var pb.1, Arg.var pb.2.1, ())) Blocks.nil) fun J_after =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    swClsSolveBlockAst hp tlim k assump k_ext part eqb cone_elim
      nv part_n neq steps1 third lit other J_ret J_lp J_after.1) Blocks.nil) fun Js7 =>
  swLoad32 (Arg.var k) (Arg.imm 18) fun st2 =>
  swC32 .eq (Arg.var st2) (Arg.imm 10) fun cs2 => Expr.jnz (Arg.var cs2.1)
    (Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (Arg.var hp, Arg.var other, ()) fun ok => Expr.jnz (Arg.var ok.1)
      (swClsPopOtherAst part part_n neq third J_after.1)
      (Expr.jump Js7.1 ()))
    (Expr.jump Js7.1 ())

private theorem classes_cmp64_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (o : CmpOp) (a b : Arg Val i64) (t f : Expr Val Cont rs)
    (ht : o.evalBits a.val b.val = true → wp Γ Q X t m)
    (hf : o.evalBits a.val b.val = false → wp Γ Q X f m) :
    wp Γ Q X (swC64 o a b fun c => Expr.jnz (Arg.var c.1) t f) m := by
  dsimp only [swC64]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, Ty.hasFloat, liftCmp, CmpOp.evalBits]
  simp only [Bool.false_eq_true, ↓reduceIte]; rw [wp_jnz]
  exact ⟨ht, hf⟩

private theorem classes_s32_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (swS32 a b k) m := by
  dsimp only [swS32]; rw [wp_let]
  dsimp only [Op.wp, OpCode.wp, Arg.val, vals, Ty.hasFloat, lift2]
  simp only [Bool.false_eq_true, ↓reduceIte]; exact hk

private theorem classes_z32_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a : Arg Val i32) (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : wp Γ Q X (k (BitVec.setWidth 64 a.val, ())) m) :
    wp Γ Q X (swZ32 a k) m := by
  dsimp only [swZ32]; rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals]
  exact ⟨by omega, hk⟩

private theorem classes_solve2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {rem2 : BitVec 64} {nv part_n neq steps1 third lit other c0_off c0_cnt : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hpart3 : 3 ≤ part_n.toNat)
    (hlit : lit = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 3]?.getD 0#32)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hc0 : c0_off.toNat + c0_cnt.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (hc0_ent : let ws := sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf;
      (cnfOfClauses F_cur).EntailsClause (cnfClause
        [2 * (ws[lit.toNat / 2]?.getD 0#32).toNat + lit.toNat % 2,
         2 * (ws[other.toNat / 2]?.getD 0#32).toNat + (other.toNat ^^^ 1) % 2]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret J_lp : Cont [i32, i32, i32]) (J_after : Cont [i32, i32])
    (hJ_ret : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_ret (part_n', neq', steps1, ()) m')
    (hJ_lp : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_lp (part_n', neq', steps1, ()) m')
    (hJ_after : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_after (part_n', neq', ()) m') :
    wp Γ Q X (swClsSolve2BranchAst hp tlim k assump k_ext h.sim_sig h.work_stk2 h.min_clr
      rem2 nv part_n neq steps1 third lit other c0_off c0_cnt J_ret J_lp J_after) m := by
  unfold swClsSolve2BranchAst
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let Ek := kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat
  have hscr_ge := hu.cone.scr_ge; have hcap_lt := hu.bounds.scratch_cap_lt
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  have hlt2 := classes_part_m3_m2_lt hp_u32 hpart3
  have hlit_lt : lit.toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat :=
    hlit ▸ hlt2.1
  have hoth_lt : other.toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat :=
    hoth ▸ hlt2.2
  have hoth1_lt : (other ^^^ 1#32).toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat :=
    classes_xor1_lt hoth_lt
  obtain ⟨hl15, hla0, hla1, he15, hea0, hea1, hp15, hpa0, hpa1⟩ := classes_assump_bounds
    hscr_ge hcap_lt hscr_len (hu.fr.hdr.cfg : h.cfg = h₀.cfg) hu.mv_eq hpt
  obtain ⟨hlen3, hpre3, hass3, hu3⟩ := classes_prep_solve2_inv hu hlit_lt hoth1_lt
  let scr1 := vs.scratch_buf.set (L.k6Base + 15) 2#32
  let scr2 := scr1.set (L.k6Base + Ek.oAssump) lit
  let scr3 := scr2.set (L.k6Base + (Ek.oAssump + 1)) (other ^^^ 1#32)
  have h15_32 : L.k6Base + 15 < 2 ^ 32 := by
    have := classes_k6Base_lt hscr_ge hcap_lt; dsimp only [L]; omega
  have ha0_32 : L.k6Base + Ek.oAssump < 2 ^ 32 := by
    have : L.k6Base + (Ek.oAssump + 1) < vs.scratch_buf.length := hla1
    rw [hscr_len] at this; unfold dimacsBound at hcap_lt; omega
  have ha1_32 : L.k6Base + (Ek.oAssump + 1) < 2 ^ 32 := by
    have : L.k6Base + (Ek.oAssump + 1) < vs.scratch_buf.length := hla1
    rw [hscr_len] at this; unfold dimacsBound at hcap_lt; omega
  have hm_s : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆ R)) m := by
    rw [sweepClasses_carve_scr h vs] at hm; exact sep_cast hm (by ac_rfl)
  dsimp only [swOff4, swZ32, swM64, swA64, swSext32, swX32]
  sym =>
    fstep; fstep; fstep
    ftactic =>
      refine classes_store_k6_wp (Arg.imm 2) hl15 hp15 h15_32 hm_s _ fun m_s1 hm_s1 => ?_
      sym =>
        fstep; fstep; fstep
        ftactic =>
          refine classes_store_k6_wp (Arg.var lit)
            (by rw [List.length_set]; exact hla0) hpa0 ha0_32 hm_s1 _
            fun m_s2 hm_s2 => ?_
          sym =>
            fstep; fstep; fstep; fstep
            ftactic =>
              refine classes_store_k6_wp (Arg.var (other ^^^ 1#32))
                (by rw [List.length_set, List.length_set]; exact hla1)
                hpa1 ha1_32 hm_s2 _ fun m_s3 hm_s3 => ?_
              refine classes_solve_wp (R := R) E.hSolve hu3 hass3 ?_ _
                fun d2 fuel2 gu2 scr2_out m2 hu2 hd2 hkext2 hunsat2 hm2 => ?_
              · rw [sweepClasses_carve_scr h (vs.set .scratch_buf scr3)]
                have hrest : ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf]))
                    (vs.set .scratch_buf scr3) =
                    ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs :=
                  ArrSet.congr_vals fun a ha => by
                    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
                      decide_eq_true_eq] at ha
                    exact ArrVals.get_set_ne vs (fun he => ha.2 he) scr3
                rw [hrest, show (vs.set .scratch_buf scr3).scratch_buf = scr3 from rfl]
                dsimp only [Arg.val] at hm_s3
                exact sep_cast hm_s3 (by ac_rfl)
              · clear hm hm_s hm_s1 hm_s2 hm_s3
                let h2 := h.set_fuel fuel2
                let vs2 := ((vs.set .scratch_buf scr3).set .glue_used gu2).set
                  .scratch_buf scr2_out
                have hpt2 := classesPtrs_congr (h' := h2) hpt rfl
                rcases hd2 with rfl | rfl | rfl
                · refine classes_cmp64_wp .eq (Arg.var 0#64) (Arg.imm 10) _ _
                    (fun h => absurd h (by decide)) fun _ => ?_
                  refine classes_cmp64_wp .ne (Arg.var 0#64) (Arg.imm 20) _ _
                    (fun _ => ?_) fun h => absurd h (by decide)
                  refine classes_cmp64_wp .eq (Arg.var 0#64) (Arg.imm 0) _ _
                    (fun _ => ?_) fun h => absurd h (by decide)
                  rw [wp_jump]; exact hJ_ret h2 vs2 part_n neq m2 hu2 hpt2 hm2
                · refine classes_cmp64_wp .eq (Arg.var 10#64) (Arg.imm 10) _ _
                    (fun _ => ?_) fun h => absurd h (by decide)
                  refine classes_refine_wp E.hRefine hu2 hm2 _
                    fun pn_r vs_r m_r hu_r hm_r => ?_
                  rw [wp_jump]; exact hJ_lp h2 vs_r pn_r neq m_r hu_r hpt2 hm_r
                · have hc0_2 : c0_off.toNat + c0_cnt.toNat ≤ (kittenStateOfScratch
                      (kittenLayoutOfCap h2.scratch_cap.toNat) vs2.scratch_buf).acap.toNat := by
                    have hac := classes_acap_eq_of_mv hu2.cone.inv hu.cone.inv
                      (hu2.mv_eq.trans hu.mv_eq.symm)
                    change (kittenStateOfScratch L scr2_out).acap =
                      (kittenStateOfScratch L vs.scratch_buf).acap at hac
                    rw [show vs2.scratch_buf = scr2_out from rfl,
                      show h2.scratch_cap = h.scratch_cap from rfl, hac]
                    exact hc0
                  refine classes_cmp64_wp .eq (Arg.var 20#64) (Arg.imm 10) _ _
                    (fun h => absurd h (by decide)) fun _ => ?_
                  refine classes_cmp64_wp .ne (Arg.var 20#64) (Arg.imm 20) _ _
                    (fun h => absurd h (by decide)) fun _ => ?_
                  refine classes_saveCore_wp E.hSaveCore hu2
                    (Nat.le_trans (Nat.le_add_right _ _) hc0_2) hm2 _
                    fun c1_cnt scr_sc m_sc hu_sc hc1_le hacap_sc hkext_sc hm_sc => ?_
                  let vs_sc := vs2.set .scratch_buf scr_sc
                  have hpt_sc := classesPtrs_congr (h' := h2) hpt rfl
                  have hc0_sc : c0_off.toNat + c0_cnt.toNat ≤
                      (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
                        vs_sc.scratch_buf).acap.toNat := by
                    have hac2 : (kittenStateOfScratch
                        (kittenLayoutOfCap h2.scratch_cap.toNat) scr_sc).acap =
                        (kittenStateOfScratch
                          (kittenLayoutOfCap h2.scratch_cap.toNat) scr2_out).acap := hacap_sc
                    rw [show vs_sc.scratch_buf = scr_sc from rfl, hac2]
                    exact hc0_2
                  have hc1_off_bd : (c0_off - c1_cnt).toNat + c1_cnt.toNat ≤
                      (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
                        vs_sc.scratch_buf).acap.toNat := by
                    rw [show h2.scratch_cap = h.scratch_cap from rfl] at hc0_sc ⊢
                    have hsub : (c0_off - c1_cnt).toNat + c1_cnt.toNat = c0_off.toNat := by grind
                    rw [hsub]; omega
                  have hkext_all : sweepKExt L scr_sc = sweepKExt L vs.scratch_buf :=
                    (show sweepKExt L scr_sc = sweepKExt L scr2_out from hkext_sc).trans
                      ((show sweepKExt L scr2_out = sweepKExt L scr3 from hkext2).trans
                        (classes_kext_eq_of_pre hpre3))
                  have hnv_sc_eq : (kittenStateOfScratch L scr_sc).nv =
                      (kittenStateOfScratch L vs.scratch_buf).nv :=
                    (show (kittenStateOfScratch L scr_sc).nv =
                      (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat)
                        vs₀.scratch_buf).nv from hu_sc.nv_eq).trans hu.nv_eq.symm
                  have hlit_sc : lit.toNat < 2 * (kittenStateOfScratch
                      (kittenLayoutOfCap h2.scratch_cap.toNat)
                      vs_sc.scratch_buf).nv.toNat := by
                    change lit.toNat < 2 * (kittenStateOfScratch L scr_sc).nv.toNat
                    rw [hnv_sc_eq]; exact hlit_lt
                  have hoth_sc : other.toNat < 2 * (kittenStateOfScratch
                      (kittenLayoutOfCap h2.scratch_cap.toNat)
                      vs_sc.scratch_buf).nv.toNat := by
                    change other.toNat < 2 * (kittenStateOfScratch L scr_sc).nv.toNat
                    rw [hnv_sc_eq]; exact hoth_lt
                  refine classes_s32_wp _ _ _ ?_
                  refine classes_kext_load_wp hu_sc hpt_sc hlit_sc hm_sc _ ?_
                  refine classes_kext_load_wp hu_sc hpt_sc hoth_sc hm_sc _ ?_
                  dsimp only [swShl32, swN32, swO32]
                  iterate 6
                    rw [wp_let]
                    dsimp only [Op.wp, OpCode.wp, Arg.val, vals, Ty.hasFloat, lift2,
                      BitVec.toNat_ofNat, Nat.reduceMod]
                    try simp only [Bool.false_eq_true, ↓reduceIte]
                  let gv_l := vs_sc.scratch_buf[1280 + L.maxV + lit.toNat / 2]?.getD 0#32
                  let gv_o := vs_sc.scratch_buf[1280 + L.maxV + other.toNat / 2]?.getD 0#32
                  have hks := sweep_ks_nv_le_kmv hu.cone
                  have hl_maxv : lit.toNat / 2 < L.maxV := by
                    have h1 := hks.1; have h2m := hks.2.1
                    dsimp only [L] at hlit_lt ⊢; omega
                  have ho_maxv : other.toNat / 2 < L.maxV := by
                    have h1 := hks.1; have h2m := hks.2.1
                    dsimp only [L] at hoth_lt ⊢; omega
                  have hl_ks : lit.toNat / 2 < (kittenStateOfScratch L scr_sc).nv.toNat :=
                    Nat.div_lt_of_lt_mul (by
                      change lit.toNat < 2 * (kittenStateOfScratch L vs_sc.scratch_buf).nv.toNat
                      exact hlit_sc)
                  have ho_ks : other.toNat / 2 < (kittenStateOfScratch L scr_sc).nv.toNat :=
                    Nat.div_lt_of_lt_mul (by
                      change other.toNat < 2 * (kittenStateOfScratch L vs_sc.scratch_buf).nv.toNat
                      exact hoth_sc)
                  have hgvl_cv : gv_l.toNat < h.cur_vars.toNat := hu_sc.cone.kext_lt _ hl_ks
                  have hgvo_cv : gv_o.toNat < h.cur_vars.toNat := hu_sc.cone.kext_lt _ ho_ks
                  have hcv_max := hu.bounds.dense.cur_vars_le
                  have hmv_dim := hu.bounds.dense.max_vars_lt
                  have hgvl_30 : gv_l.toNat < 2 ^ 30 := by unfold dimacsBound at hmv_dim; omega
                  have hgvo_30 : gv_o.toNat < 2 ^ 30 := by unfold dimacsBound at hmv_dim; omega
                  have hgl_eq := classes_gl_eq gv_l lit hgvl_30
                  have hgo_eq := classes_gl_eq gv_o other hgvo_30
                  let gl := (gv_l <<< 1#32) ||| (lit &&& 1#32)
                  let go := (gv_o <<< 1#32) ||| (other &&& 1#32)
                  have hgl_lt : gl.toNat < 2 * h2.cur_vars.toNat := by
                    have hlt_m : 2 * gv_l.toNat + lit.toNat % 2 < 2 ^ 32 := by omega
                    dsimp only [gl]; rw [hgl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_m]
                    change _ < 2 * h.cur_vars.toNat; omega
                  have hgo_lt : go.toNat < 2 * h2.cur_vars.toNat := by
                    have hlt_m : 2 * gv_o.toNat + other.toNat % 2 < 2 ^ 32 := by omega
                    dsimp only [go]; rw [hgo_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_m]
                    change _ < 2 * h.cur_vars.toNat; omega
                  have hscr_len_sc : vs_sc.scratch_buf.length = h.scratch_cap.toNat :=
                    hu_sc.lens .scratch_buf (by decide)
                  have hle_sc := (classes_k6_scr_le h vs_sc.scratch_buf.length
                    (kittenStateOfScratch L vs_sc.scratch_buf).nv.toNat
                    hu.cone.scr_ge hcap_lt hscr_len_sc).1
                  have hsig_sc : vs_sc.sim_sig = vs.sim_sig := by
                    dsimp only [vs_sc, vs2]; simp only [ArrVals.set]
                  have hks_sc := sweep_ks_nv_le_kmv hu_sc.cone
                  have hnv_le_mv : (kittenStateOfScratch L vs_sc.scratch_buf).nv.toNat ≤ L.maxV :=
                    Nat.le_trans hks_sc.1 hks_sc.2.1
                  have hbd_ne : 1280 + L.maxV + (kittenStateOfScratch
                      (kittenLayoutOfCap h2.scratch_cap.toNat)
                      vs_sc.scratch_buf).nv.toNat ≤ vs_sc.scratch_buf.length := by
                    have h1 : (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
                        vs_sc.scratch_buf).nv.toNat ≤ L.maxV := hnv_le_mv
                    have h2m : 1280 + L.maxV + L.maxV ≤ vs_sc.scratch_buf.length := by
                      dsimp only [L] at hle_sc ⊢; omega
                    exact Nat.le_trans (Nat.add_le_add_left h1 _) h2m
                  have hvne := classes_var_ne_exact (L := L) (scr := vs_sc.scratch_buf)
                    (hsig_sc ▸ sweepPartStackOk_to_u32 hu_sc.part_ok) hpart3
                    hbd_ne
                    (fun a ha b hb hne => hu_sc.cone.kext_nodup a ha b hb hne)
                    (fun ki hki => by
                      have hklt : (vs_sc.scratch_buf[1280 + L.maxV + ki]?.getD
                          0#32).toNat < h2.cur_vars.toNat := hu_sc.cone.kext_lt ki hki
                      rw [show h2.cur_vars = h.cur_vars from rfl] at hklt
                      unfold dimacsBound at hmv_dim; omega)
                  have hdiv : gl.toNat / 2 ≠ go.toNat / 2 := by
                    have hd := hvne.2.2.2.2.2.1
                    rw [← hlit, ← hoth] at hd
                    change (BitVec.ofNat 32 (2 * gv_l.toNat + lit.toNat % 2)).toNat / 2 ≠
                      (BitVec.ofNat 32 (2 * gv_o.toNat + other.toNat % 2)).toNat / 2 at hd
                    rwa [← hgl_eq, ← hgo_eq] at hd
                  have hgvl_pre : (sweepKExt L vs.scratch_buf)[lit.toNat / 2]?.getD
                      0#32 = gv_l := by
                    rw [← hkext_all, classes_sweepKExt_get hl_maxv]; rfl
                  have hgvo_pre : (sweepKExt L vs.scratch_buf)[other.toNat / 2]?.getD
                      0#32 = gv_o := by
                    rw [← hkext_all, classes_sweepKExt_get ho_maxv]; rfl
                  have hent1 : (cnfOfClauses F_cur).EntailsClause
                      (cnfClause [gl.toNat, (go ^^^ 1#32).toNat]) := by
                    have h1 := hc0_ent
                    change (cnfOfClauses F_cur).EntailsClause (cnfClause
                      [2 * ((sweepKExt L vs.scratch_buf)[lit.toNat / 2]?.getD 0#32).toNat +
                         lit.toNat % 2,
                       2 * ((sweepKExt L vs.scratch_buf)[other.toNat / 2]?.getD 0#32).toNat +
                         (other.toNat ^^^ 1) % 2]) at h1
                    rw [hgvl_pre, hgvo_pre, classes_go_xor1_eq gv_o other hgvo_30,
                      ← hgo_eq] at h1
                    have hgl_n : gl.toNat = 2 * gv_l.toNat + lit.toNat % 2 := by
                      have hlt_m : 2 * gv_l.toNat + lit.toNat % 2 < 2 ^ 32 := by omega
                      dsimp only [gl]; rw [hgl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_m]
                    rwa [← hgl_n] at h1
                  have hent2 : (cnfOfClauses F_cur).EntailsClause
                      (cnfClause [(gl ^^^ 1#32).toNat, go.toNat]) := by
                    have huns2 := coneModelSet_unsat_bin (hunsat2 rfl)
                    have h2c := huns2.2
                    have hkext_3 : sweepKExt L scr3 = sweepKExt L vs.scratch_buf :=
                      classes_kext_eq_of_pre hpre3
                    have hl_div : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := by
                      rw [show lit.toNat = 2 * (lit.toNat / 2) + lit.toNat % 2 by omega,
                        nat_xor1_lit2 _ _ (Nat.mod_lt _ (by decide))]; omega
                    have ho_div2 : ((other ^^^ 1#32).toNat ^^^ 1) / 2 = other.toNat / 2 := by
                      rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                    have hox1 : ((other ^^^ 1#32).toNat ^^^ 1) % 2 = other.toNat % 2 := by
                      rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                    have hgo_n : go.toNat = 2 * gv_o.toNat + other.toNat % 2 := by
                      have hlt_m : 2 * gv_o.toNat + other.toNat % 2 < 2 ^ 32 := by omega
                      dsimp only [go]; rw [hgo_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_m]
                    change (cnfOfClauses F_cur).EntailsClause (cnfClause
                      [2 * ((sweepKExt L scr3)[(lit.toNat ^^^ 1) / 2]?.getD 0#32).toNat +
                         (lit.toNat ^^^ 1) % 2,
                       2 * ((sweepKExt L scr3)[((other ^^^ 1#32).toNat ^^^ 1) / 2]?.getD
                         0#32).toNat + ((other ^^^ 1#32).toNat ^^^ 1) % 2]) at h2c
                    rw [hkext_3, hl_div, ho_div2, hgvl_pre, hgvo_pre, hox1, ← hgo_n,
                      classes_go_xor1_eq gv_l lit hgvl_30, ← hgl_eq] at h2c
                    exact h2c
                  exact classes_applyBinPair_wp E hu_sc hpt_sc hpart3
                    (by rw [hsig_sc]; exact hlit) (by rw [hsig_sc]; exact hoth)
                    (by rw [hsig_sc]; exact hthird) hgl_lt hgo_lt hdiv hc0_sc
                    hc1_off_bd hent1 hent2 hm_sc J_after hJ_after

private theorem classes_solveBlock_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 third lit other : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hpart3 : 3 ≤ part_n.toNat)
    (hlit : lit = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 3]?.getD 0#32)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret J_lp : Cont [i32, i32, i32]) (J_after : Cont [i32, i32])
    (hJ_ret : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_ret (part_n', neq', steps1, ()) m')
    (hJ_lp : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_lp (part_n', neq', steps1, ()) m')
    (hJ_after : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_after (part_n', neq', ()) m') :
    wp Γ Q X (swClsSolveBlockAst hp tlim k assump k_ext h.sim_sig h.work_stk2 h.min_clr
      nv part_n neq steps1 third lit other J_ret J_lp J_after) m := by
  unfold swClsSolveBlockAst
  refine wp_join_group (fun _ m1 => m1 = m) ?_ ?_
  · intro _ ⟨rem1, _⟩ m1 hm1
    have hm_1 : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m1 := hm1 ▸ hm
    rw [Blocks.get_here]
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let Ek := kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat
    have hscr_ge := hu.cone.scr_ge; have hcap_lt := hu.bounds.scratch_cap_lt
    have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
    have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
    have hlt2 := classes_part_m3_m2_lt hp_u32 hpart3
    have hlit_lt : lit.toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat :=
      hlit ▸ hlt2.1
    have hlit1_lt : (lit ^^^ 1#32).toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat :=
      classes_xor1_lt hlit_lt
    have hoth_lt : other.toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat :=
      hoth ▸ hlt2.2
    obtain ⟨hl15, hla0, hla1, he15, hea0, hea1, hp15, hpa0, hpa1⟩ := classes_assump_bounds
      hscr_ge hcap_lt hscr_len (hu.fr.hdr.cfg : h.cfg = h₀.cfg) hu.mv_eq hpt
    obtain ⟨hlen3, hpre3, hass3, hu3⟩ := classes_prep_solve2_inv hu hlit1_lt hoth_lt
    let scr1 := vs.scratch_buf.set (L.k6Base + 15) 2#32
    let scr2 := scr1.set (L.k6Base + Ek.oAssump) (lit ^^^ 1#32)
    let scr3 := scr2.set (L.k6Base + (Ek.oAssump + 1)) other
    have h15_32 : L.k6Base + 15 < 2 ^ 32 := by
      have := classes_k6Base_lt hscr_ge hcap_lt; dsimp only [L]; omega
    have ha0_32 : L.k6Base + Ek.oAssump < 2 ^ 32 := by
      have : L.k6Base + (Ek.oAssump + 1) < vs.scratch_buf.length := hla1
      rw [hscr_len] at this; unfold dimacsBound at hcap_lt; omega
    have ha1_32 : L.k6Base + (Ek.oAssump + 1) < 2 ^ 32 := by
      have : L.k6Base + (Ek.oAssump + 1) < vs.scratch_buf.length := hla1
      rw [hscr_len] at this; unfold dimacsBound at hcap_lt; omega
    have hm_s : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆ R)) m1 := by
      rw [sweepClasses_carve_scr h vs] at hm_1; exact sep_cast hm_1 (by ac_rfl)
    dsimp only [swOff4, swZ32, swM64, swA64, swSext32, swX32]
    sym =>
      fstep; fstep; fstep
      ftactic =>
        refine classes_store_k6_wp (Arg.imm 2) hl15 hp15 h15_32 hm_s _ fun m_s1 hm_s1 => ?_
        sym =>
          fstep; fstep; fstep; fstep
          ftactic =>
            refine classes_store_k6_wp (Arg.var (lit ^^^ 1#32))
              (by rw [List.length_set]; exact hla0) hpa0 ha0_32 hm_s1 _
              fun m_s2 hm_s2 => ?_
            sym =>
              fstep; fstep; fstep
              ftactic =>
                refine classes_store_k6_wp (Arg.var other)
                  (by rw [List.length_set, List.length_set]; exact hla1)
                  hpa1 ha1_32 hm_s2 _ fun m_s3 hm_s3 => ?_
                refine classes_solve_wp (R := R) E.hSolve hu3 hass3 ?_ _
                  fun d1 fuel1 gu1 scr1_out m1_s hu1 hd1 hkext1 hunsat1 hm1_s => ?_
                · rw [sweepClasses_carve_scr h (vs.set .scratch_buf scr3)]
                  have hrest : ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf]))
                      (vs.set .scratch_buf scr3) =
                      ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs :=
                    ArrSet.congr_vals fun a ha => by
                      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
                        decide_eq_true_eq] at ha
                      exact ArrVals.get_set_ne vs (fun he => ha.2 he) scr3
                  rw [hrest, show (vs.set .scratch_buf scr3).scratch_buf = scr3 from rfl]
                  dsimp only [Arg.val] at hm_s3
                  exact sep_cast hm_s3 (by ac_rfl)
                · clear hm hm_1 hm_s hm_s1 hm_s2 hm_s3
                  let h1 := h.set_fuel fuel1
                  let vs1 := ((vs.set .scratch_buf scr3).set .glue_used gu1).set
                    .scratch_buf scr1_out
                  have hpt1 := classesPtrs_congr (h' := h1) hpt rfl
                  rcases hd1 with rfl | rfl | rfl
                  · refine classes_cmp64_wp .eq (Arg.var 0#64) (Arg.imm 10) _ _
                      (fun h => absurd h (by decide)) fun _ => ?_
                    refine classes_cmp64_wp .ne (Arg.var 0#64) (Arg.imm 20) _ _
                      (fun _ => ?_) fun h => absurd h (by decide)
                    refine classes_cmp64_wp .eq (Arg.var 0#64) (Arg.imm 0) _ _
                      (fun _ => ?_) fun h => absurd h (by decide)
                    rw [wp_jump]; exact hJ_ret h1 vs1 part_n neq m1_s hu1 hpt1 hm1_s
                  · refine classes_cmp64_wp .eq (Arg.var 10#64) (Arg.imm 10) _ _
                      (fun _ => ?_) fun h => absurd h (by decide)
                    refine classes_refine_wp E.hRefine hu1 hm1_s _
                      fun pn_r vs_r m_r hu_r hm_r => ?_
                    rw [wp_jump]; exact hJ_lp h1 vs_r pn_r neq m_r hu_r hpt1 hm_r
                  · refine classes_cmp64_wp .eq (Arg.var 20#64) (Arg.imm 10) _ _
                      (fun h => absurd h (by decide)) fun _ => ?_
                    refine classes_cmp64_wp .ne (Arg.var 20#64) (Arg.imm 20) _ _
                      (fun h => absurd h (by decide)) fun _ => ?_
                    have hscr1_len : vs1.scratch_buf.length = h1.scratch_cap.toNat :=
                      hu1.lens .scratch_buf (by decide)
                    have hL1 := kittenLayoutOfCap_valid hu1.cone.scr_ge hu1.bounds.scratch_cap_lt
                    have hL1_scr := kittenLayoutOfCap_scrLen hu1.cone.scr_ge
                    have hk_eq1 : k = h1.scratch_buf +
                        BitVec.setWidth 64 (BitVec.ofNat 32 L.k6Base) * 4#64 := hpt1.k_eq
                    have hw1 := classes_ks_hdr_words hL1 (hscr1_len.trans hL1_scr.symm)
                    have hm1_s2 : (array (t := i32) h1.scratch_buf vs1.scratch_buf ⋆
                        (Eq (h1.At hp) ⋆ ArrSet h1
                          (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs1 ⋆ R)) m1_s := by
                      rw [sweepClasses_carve_scr h1 vs1] at hm1_s
                      exact sep_cast hm1_s (by ac_rfl)
                    refine classes_k_load_wp (scr := vs1.scratch_buf)
                      (R_rem := Eq (h1.At hp) ⋆ ArrSet h1
                        (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs1 ⋆ R)
                      hu1.cone.scr_ge hu1.bounds.scratch_cap_lt hscr1_len hk_eq1 (j := 14)
                      (by decide) hm1_s2 _ ?_
                    have h14 : vs1.scratch_buf[(kittenLayoutOfCap h1.scratch_cap.toNat).k6Base +
                        14]?.getD 0#32 = (kittenStateOfScratch L scr1_out).acap := by
                      rw [hw1.2.1, Option.getD_some]; rfl
                    rw [h14]
                    refine classes_saveCore_wp E.hSaveCore hu1 (Nat.le_refl _) hm1_s _
                      fun c0_cnt scr_sc m_sc hu_sc hc0_le hacap_sc hkext_sc hm_sc => ?_
                    let vs_sc := vs1.set .scratch_buf scr_sc
                    have hpt_sc := classesPtrs_congr (h' := h1) hpt rfl
                    have hsc_len : vs_sc.scratch_buf.length = h1.scratch_cap.toNat :=
                      hu_sc.lens .scratch_buf (by decide)
                    have hm_sc_s : (array (t := i32) h1.scratch_buf vs_sc.scratch_buf ⋆
                        (Eq (h1.At hp) ⋆ ArrSet h1 (sweepClassesArrs.filter
                          (· ∉ [.scratch_buf])) vs_sc ⋆ R)) m_sc := by
                      rw [sweepClasses_carve_scr h1 vs_sc] at hm_sc
                      exact sep_cast hm_sc (by ac_rfl)
                    refine classes_s32_wp _ _ _ ?_
                    refine classes_k_load_wp (scr := vs_sc.scratch_buf)
                      (R_rem := Eq (h1.At hp) ⋆ ArrSet h1
                        (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs_sc ⋆ R)
                      hu_sc.cone.scr_ge hu_sc.bounds.scratch_cap_lt hsc_len hk_eq1
                      (j := 11) (by decide) hm_sc_s _ ?_
                    refine classes_z32_wp _ _ ?_
                    refine classes_cmp64_wp .uge (Arg.var _) (Arg.var tlim) _ _
                      (fun _ => ?_) (fun _ => ?_)
                    · rw [wp_jump]
                      exact hJ_lp h1 vs_sc part_n neq m_sc hu_sc hpt_sc hm_sc
                    · refine wp_join_group (fun _ m2 => m2 = m_sc) ?_ ?_
                      · intro _ ⟨rem2, _⟩ m2 hm2
                        rcases hm2 with rfl
                        rw [Blocks.get_here]
                        clear hm1_s hm1_s2 hm_sc_s
                        have hc0_bd : ((kittenStateOfScratch L scr1_out).acap -
                            c0_cnt).toNat + c0_cnt.toNat ≤ (kittenStateOfScratch
                              (kittenLayoutOfCap h1.scratch_cap.toNat)
                              vs_sc.scratch_buf).acap.toNat := by
                          change ((kittenStateOfScratch L scr1_out).acap -
                            c0_cnt).toNat + c0_cnt.toNat ≤
                            (kittenStateOfScratch
                              (kittenLayoutOfCap (h.set_fuel fuel1).scratch_cap.toNat)
                              scr_sc).acap.toNat
                          rw [hacap_sc]; grind
                        have hsig_sc : vs_sc.sim_sig = vs.sim_sig := by
                          dsimp only [vs_sc, vs1]; simp only [ArrVals.set]
                        let ws := sweepKExt (kittenLayoutOfCap h1.scratch_cap.toNat)
                          vs_sc.scratch_buf
                        have hc0_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
                            [2 * (ws[lit.toNat / 2]?.getD 0#32).toNat + lit.toNat % 2,
                             2 * (ws[other.toNat / 2]?.getD 0#32).toNat +
                               (other.toNat ^^^ 1) % 2]) := by
                          have huns1 := coneModelSet_unsat_bin (hunsat1 rfl)
                          have h2c := huns1.2
                          have hkext_all : sweepKExt L scr_sc = sweepKExt L scr3 :=
                            (show sweepKExt L scr_sc = sweepKExt L scr1_out from
                              hkext_sc).trans hkext1
                          have hlx_div : ((lit ^^^ 1#32).toNat ^^^ 1) / 2 = lit.toNat / 2 := by
                            rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                          have hlx_mod : ((lit ^^^ 1#32).toNat ^^^ 1) % 2 = lit.toNat % 2 := by
                            rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                          have ho_div : (other.toNat ^^^ 1) / 2 = other.toNat / 2 := by
                            rw [show other.toNat = 2 * (other.toNat / 2) + other.toNat % 2 by omega,
                              nat_xor1_lit2 _ _ (Nat.mod_lt _ (by decide))]; omega
                          change (cnfOfClauses F_cur).EntailsClause (cnfClause
                            [2 * ((sweepKExt L scr_sc)[lit.toNat / 2]?.getD 0#32).toNat +
                               lit.toNat % 2,
                             2 * ((sweepKExt L scr_sc)[other.toNat / 2]?.getD 0#32).toNat +
                               (other.toNat ^^^ 1) % 2])
                          rw [hkext_all]
                          change (cnfOfClauses F_cur).EntailsClause (cnfClause
                            [2 * ((sweepKExt L scr3)[((lit ^^^ 1#32).toNat ^^^ 1) / 2]?.getD
                               0#32).toNat + ((lit ^^^ 1#32).toNat ^^^ 1) % 2,
                             2 * ((sweepKExt L scr3)[(other.toNat ^^^ 1) / 2]?.getD 0#32).toNat +
                               (other.toNat ^^^ 1) % 2]) at h2c
                          rw [hlx_div, hlx_mod, ho_div] at h2c
                          exact h2c
                        exact classes_solve2_wp E hu_sc hpt_sc hpart3
                          (by rw [hsig_sc]; exact hlit) (by rw [hsig_sc]; exact hoth)
                          (by rw [hsig_sc]; exact hthird) hc0_bd hc0_ent hm_sc J_ret J_lp J_after
                          hJ_ret hJ_lp hJ_after
                      · intro Jr2 hJr2
                        exact classes_rem_wp hu_sc hpt_sc hm_sc Jr2
                          fun rem => hJr2 (rem, ()) m_sc rfl
  · intro Jr1 hJr1
    exact classes_rem_wp hu hpt hm Jr1 fun rem => hJr1 (rem, ()) m rfl

private theorem classes_pop_other_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv part_n neq third : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpart3 : 3 ≤ part_n.toNat)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_after : Cont [i32, i32])
    (hJ_after : ∀ vs' part_n' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' part_n' neq →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_after (part_n', neq, ()) m') :
    wp Γ Q X (swClsPopOtherAst h.sim_sig part_n neq third J_after) m := by
  unfold swClsPopOtherAst
  have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
  have hmv_dim := hu.bounds.dense.max_vars_lt
  refine wp_join_group (fun p m' => ∃ vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' p.1 neq ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨p, _⟩ m' ⟨vs', hu', hm'⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact hJ_after vs' p m' hu' hm'
  · intro Ja hJa
    dsimp only [swC32, swS32, swOff4, swZ32, swM64, swA64]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hth_eq : third = 0xFFFFFFFF#32 := by grind
          have hpop : part_n.toNat = 3 ∨
              (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 = 0xFFFFFFFF#32 := by
            by_cases h3 : part_n = 3#32
            · exact Or.inl (by rw [h3]; rfl)
            · have hth : third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
                rw [hthird]; simp only [h3, ↓reduceIte]
              exact Or.inr (hth ▸ hth_eq)
          have hu' : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs (part_n - 3#32) neq := by
            have heq : (part_n - 3#32).toNat = part_n.toNat - 3 := by grind
            have hpok := sweepPartStackOk_of_u32 (by rw [swpUnpackU64List_length]; omega)
              (sweepPartU32Ok_pop3 hp_u32 hpart3 hpop)
            rw [swpPackU32List_unpack] at hpok
            exact { hu with part_ok := by rw [heq]; exact hpok }
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨vs, hu', hm⟩
      · ftactic =>
          have hth_ne' : third ≠ 0xFFFFFFFF#32 := by grind
          have hne3 : part_n ≠ 3#32 := fun c => by
            rw [c] at hthird
            have : third = 0xFFFFFFFF#32 := by simpa only [↓reduceIte] using hthird
            exact hth_ne' this
          have hpart4 : 4 ≤ part_n.toNat := by grind
          have hth_ne : (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 ≠
              0xFFFFFFFF#32 := by
            have : third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
              rw [hthird]; simp only [hne3, ↓reduceIte]
            exact this ▸ hth_ne'
          have hpn_le := hp_u32.1
          have hsub2 : (part_n - 2#32).toNat = part_n.toNat - 2 := by grind
          have hlen_u32 : (swpUnpackU64List vs.sim_sig).length = 2 * h.max_vars.toNat := by
            rw [swpUnpackU64List_length, hsig_len]
          have hidx_bd : (BitVec.setWidth 64 (part_n - 2#32)).toNat <
              (swpUnpackU64List vs.sim_sig).length := by
            rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, hsub2, hlen_u32]; omega
          have hm_p : (array (t := i32) h.sim_sig (swpUnpackU64List vs.sim_sig) ⋆
              (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) vs ⋆ R)) m := by
            rw [sweepClasses_carve_sig h vs, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig
              (by rw [hsig_len]; unfold dimacsBound at hmv_dim; omega)] at hm
            exact sep_cast hm (by ac_rfl)
          sym =>
            fsteps_nogrp
            ftactic =>
              clear hm hm_p
              have hidx_eq : (BitVec.setWidth 64 (part_n - 2#32)).toNat = part_n.toNat - 2 := by
                rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, hsub2]
              let part' := (swpUnpackU64List vs.sim_sig).set (part_n.toNat - 2) 0xFFFFFFFF#32
              have hok' := sweepPartU32Ok_drop_last1 hp_u32 hpart4 hth_ne (by omega)
              have hdst_eq : (part_n - 1).toNat = part_n.toNat - 1 := by grind
              refine ⟨vs.set .sim_sig (swpPackU32List part'), ?_⟩
              exact classes_part_upd_inv hu (part_u32' := part')
                (by dsimp only [part']; rw [List.length_set, hlen_u32])
                (by rw [hdst_eq]; exact hok')
                (by dsimp only [part']; rw [← hidx_eq]; framecalc)

private theorem classes_pop_lit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv part_n neq third other : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpart3 : 3 ≤ part_n.toNat)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_cont : Cont [i32, i32])
    (hJ_cont : ∀ vs' part_n' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' part_n' neq →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_cont (part_n', neq, ()) m') :
    wp Γ Q X (swClsPopLitAst h.sim_sig part_n neq third other J_cont) m := by
  unfold swClsPopLitAst
  have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
  have hmv_dim := hu.bounds.dense.max_vars_lt
  refine wp_join_group (fun p m' => ∃ vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' p.1 neq ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨pc, _⟩ m' ⟨vs', hu', hm'⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact hJ_cont vs' pc m' hu' hm'
  · intro Jc hJc
    dsimp only [swC32, swS32, swOff4, swZ32, swM64, swA64]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hth_eq : third = 0xFFFFFFFF#32 := by grind
          have hpop : part_n.toNat = 3 ∨
              (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 = 0xFFFFFFFF#32 := by
            by_cases h3 : part_n = 3#32
            · exact Or.inl (by rw [h3]; rfl)
            · have hth : third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
                rw [hthird]; simp only [h3, ↓reduceIte]
              exact Or.inr (hth ▸ hth_eq)
          have hu' : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs (part_n - 3#32) neq := by
            have heq : (part_n - 3#32).toNat = part_n.toNat - 3 := by grind
            have hpok := sweepPartStackOk_of_u32 (by rw [swpUnpackU64List_length]; omega)
              (sweepPartU32Ok_pop3 hp_u32 hpart3 hpop)
            rw [swpPackU32List_unpack] at hpok
            exact { hu with part_ok := by rw [heq]; exact hpok }
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨vs, hu', hm⟩
      · ftactic =>
          have hth_ne' : third ≠ 0xFFFFFFFF#32 := by grind
          have hne3 : part_n ≠ 3#32 := fun c => by
            rw [c] at hthird
            have : third = 0xFFFFFFFF#32 := by simpa only [↓reduceIte] using hthird
            exact hth_ne' this
          have hpart4 : 4 ≤ part_n.toNat := by grind
          have hth_ne : (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 ≠
              0xFFFFFFFF#32 := by
            have : third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
              rw [hthird]; simp only [hne3, ↓reduceIte]
            exact this ▸ hth_ne'
          have hpn_le := hp_u32.1
          have hsub3 : (part_n - 3#32).toNat = part_n.toNat - 3 := by grind
          have hsub2 : (part_n - 2#32).toNat = part_n.toNat - 2 := by grind
          have hlen_u32 : (swpUnpackU64List vs.sim_sig).length = 2 * h.max_vars.toNat := by
            rw [swpUnpackU64List_length, hsig_len]
          have hid3 : (BitVec.setWidth 64 (part_n - 3#32)).toNat <
              (swpUnpackU64List vs.sim_sig).length := by
            rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, hsub3, hlen_u32]; omega
          have hid2 : (BitVec.setWidth 64 (part_n - 2#32)).toNat <
              ((swpUnpackU64List vs.sim_sig).set
                (BitVec.setWidth 64 (part_n - 3#32)).toNat other).length := by
            rw [List.length_set, FC.C0Stepper.normIdx_bv32_setWidth64_toNat, hsub2, hlen_u32]; omega
          have hm_p : (array (t := i32) h.sim_sig (swpUnpackU64List vs.sim_sig) ⋆
              (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) vs ⋆ R)) m := by
            rw [sweepClasses_carve_sig h vs, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig
              (by rw [hsig_len]; unfold dimacsBound at hmv_dim; omega)] at hm
            exact sep_cast hm (by ac_rfl)
          sym =>
            fsteps_nogrp
            ftactic =>
              clear hm hm_p
              have hidx3 : (BitVec.setWidth 64 (part_n - 3#32)).toNat = part_n.toNat - 3 := by
                rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, hsub3]
              have hidx2 : (BitVec.setWidth 64 (part_n - 2#32)).toNat = part_n.toNat - 2 := by
                rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat, hsub2]
              let part' := ((swpUnpackU64List vs.sim_sig).set (part_n.toNat - 3) other).set
                (part_n.toNat - 2) 0xFFFFFFFF#32
              have hok' := sweepPartU32Ok_replace_drop1 hp_u32 hpart4 hth_ne (Or.inr hoth)
                (by omega) (by omega)
              have hdst_eq : (part_n - 1).toNat = part_n.toNat - 1 := by grind
              refine ⟨vs.set .sim_sig (swpPackU32List part'), ?_⟩
              exact classes_part_upd_inv hu (part_u32' := part')
                (by dsimp only [part']; rw [List.length_set, List.length_set, hlen_u32])
                (by rw [hdst_eq]; exact hok')
                (by dsimp only [part']; rw [← hidx3, ← hidx2]; framecalc)

private theorem classes_postCompact_js5_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 third lit other : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hpart3 : 3 ≤ part_n.toNat)
    (hlit : lit = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 3]?.getD 0#32)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret J_lp : Cont [i32, i32, i32]) (J_cont : Cont [i32, i32])
    (hJ_ret : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_ret (part_n', neq', steps1, ()) m')
    (hJ_lp : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_lp (part_n', neq', steps1, ()) m')
    (hJ_cont : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_cont (part_n', neq', ()) m') :
    wp Γ Q X (swClsJs5Ast hp tlim k assump k_ext h.sim_sig h.work_stk2 h.min_clr
      nv part_n neq steps1 third lit other J_ret J_lp J_cont) m := by
  unfold swClsJs5Ast
  refine wp_join_group (fun pb m' => ∃ h' vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pb.1 pb.2.1 ∧
      ClassesPtrs h₀ h' vs₀ k assump k_ext ∧
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨pn, nq, _⟩ m' ⟨h', vs', hu', hpt', hm'⟩
    rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic => exact hJ_cont h' vs' pn nq m' hu' hpt' hm'
  · intro J_after hJ_after
    refine wp_join_group (fun _ m' => ∃ vs',
        ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' part_n neq ∧
        vs'.sim_sig = vs.sim_sig ∧
        (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
    · rintro _ _ m' ⟨vs', hu', hsig', hm'⟩
      rw [Blocks.get_here]
      exact classes_solveBlock_wp E hu' hpt hpart3 (hsig' ▸ hlit) (hsig' ▸ hoth) (hsig' ▸ hthird)
        hm' J_ret J_lp J_after hJ_ret hJ_lp fun h' vs'' pn' nq' m'' hu'' hpt'' hm'' =>
        hJ_after (pn', nq', ()) m'' ⟨h', vs'', hu'', hpt'', hm''⟩
    · intro Js7 hJs7
      have hscr_ge := hu.cone.scr_ge; have hcap_lt := hu.bounds.scratch_cap_lt
      have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
        hu.lens .scratch_buf (by decide)
      have hoth_lt : other.toNat < 2 * (kittenStateOfScratch
          (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat :=
        hoth ▸ (classes_part_m3_m2_lt (sweepPartStackOk_to_u32 hu.part_ok) hpart3).2
      have hm_s : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
          (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆ R)) m := by
        rw [sweepClasses_carve_scr h vs] at hm; exact sep_cast hm (by ac_rfl)
      refine classes_k_load_wp (scr := vs.scratch_buf)
        (R_rem := Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆ R)
        hscr_ge hcap_lt hscr_len hpt.k_eq (j := 18) (by decide) hm_s _ ?_
      dsimp only [swC32]
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine classes_flip_wp E.hFlip hu hoth_lt hm _ fun ok vs' m' hu' hsig' hm' => ?_
            dsimp only
            cases ok
            · sym => fsteps_nogrp; ftactic => exact ⟨vs', hu', hsig', hm'⟩
            · sym =>
                fsteps_nogrp
                ftactic =>
                  exact classes_pop_other_wp hu' hpart3 (hsig' ▸ hthird) hm' J_after
                    fun vs'' pn'' m'' hu'' hm'' => hJ_after (pn'', neq, ()) m''
                      ⟨h, vs'', hu'', hpt, hm''⟩
        · ftactic => exact ⟨vs, hu, rfl, hm⟩

private def swClsJthBodyAst (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv part_n neq steps1 third lit other : Val i32)
    (J_ret J_lp : Cont [i32, i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun pa =>
    Expr.jump J_lp (Arg.var pa.1, Arg.var pa.2.1, Arg.var steps1, ())) Blocks.nil) fun J_cont =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    swClsJs5Ast hp tlim k assump k_ext part eqb cone_elim nv part_n neq steps1
      third lit other J_ret J_lp J_cont.1) Blocks.nil) fun Js5 =>
  swLoad32 (Arg.var k) (Arg.imm 18) fun st1 =>
  swC32 .eq (Arg.var st1) (Arg.imm 10) fun cs1 => Expr.jnz (Arg.var cs1.1)
    (Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (Arg.var hp, Arg.var lit, ()) fun ok => Expr.jnz (Arg.var ok.1)
      (swClsPopLitAst part part_n neq third other J_cont.1)
      (Expr.jump Js5.1 ()))
    (Expr.jump Js5.1 ())

private theorem classes_jth_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 third lit other : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hpart3 : 3 ≤ part_n.toNat)
    (hlit : lit = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 3]?.getD 0#32)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret J_lp : Cont [i32, i32, i32])
    (hJ_ret : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_ret (part_n', neq', steps1, ()) m')
    (hJ_lp : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_lp (part_n', neq', steps1, ()) m') :
    wp Γ Q X (swClsJthBodyAst hp tlim k assump k_ext h.sim_sig h.work_stk2 h.min_clr
      nv part_n neq steps1 third lit other J_ret J_lp) m := by
  unfold swClsJthBodyAst
  have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  refine wp_join_group (fun pa m' => ∃ h' vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pa.1 pa.2.1 ∧
      ClassesPtrs h₀ h' vs₀ k assump k_ext ∧
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨pn, nq, _⟩ m' ⟨h', vs', hu', hpt', hm'⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact hJ_lp h' vs' pn nq m' hu' hpt' hm'
  · intro J_cont hJ_cont
    refine wp_join_group (fun _ m' => ∃ vs',
        ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' part_n neq ∧
        vs'.sim_sig = vs.sim_sig ∧
        (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
    · rintro _ _ m' ⟨vs', hu', hsig', hm'⟩
      rw [Blocks.get_here]
      exact classes_postCompact_js5_wp E hu' hpt hpart3 (hsig' ▸ hlit) (hsig' ▸ hoth)
        (hsig' ▸ hthird) hm' J_ret J_lp J_cont hJ_ret hJ_lp
        (fun h'' vs'' pn'' nq'' m'' hu'' hpt'' hm'' =>
          hJ_cont (pn'', nq'', ()) m'' ⟨h'', vs'', hu'', hpt'', hm''⟩)
    · intro Js5 hJs5
      have hscr_ge := hu.cone.scr_ge; have hcap_lt := hu.bounds.scratch_cap_lt
      have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
        hu.lens .scratch_buf (by decide)
      have hlit_lt : lit.toNat < 2 * (kittenStateOfScratch
          (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat :=
        hlit ▸ (classes_part_m3_m2_lt hp_u32 hpart3).1
      have hm_s : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
          (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆ R)) m := by
        rw [sweepClasses_carve_scr h vs] at hm; exact sep_cast hm (by ac_rfl)
      refine classes_k_load_wp (scr := vs.scratch_buf)
        (R_rem := Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆ R)
        hscr_ge hcap_lt hscr_len hpt.k_eq (j := 18) (by decide) hm_s _ ?_
      dsimp only [swC32]
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine classes_flip_wp E.hFlip hu hlit_lt hm _ fun ok vs' m' hu' hsig' hm' => ?_
            dsimp only
            cases ok
            · sym =>
                fsteps_nogrp
                ftactic => exact ⟨vs', hu', hsig', hm'⟩
            · sym =>
                fsteps_nogrp
                ftactic =>
                  exact classes_pop_lit_wp hu' hpart3 (hsig' ▸ hoth) (hsig' ▸ hthird) hm' J_cont
                    fun vs'' pn'' m'' hu'' hm'' =>
                      hJ_cont (pn'', neq, ()) m'' ⟨h, vs'', hu'', hpt, hm''⟩
        · ftactic => exact ⟨vs, hu, rfl, hm⟩

private theorem classes_postCompact_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret J_lp : Cont [i32, i32, i32])
    (hJ_ret : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_ret (part_n', neq', steps1, ()) m')
    (hJ_lp : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_lp (part_n', neq', steps1, ()) m') :
    wp Γ Q X (swClsPostCompactAst hp tlim k assump k_ext h.sim_sig h.work_stk2 h.min_clr
      nv part_n neq steps1 J_ret J_lp) m := by
  unfold swClsPostCompactAst
  change wp Γ Q X
    (swC32 .eq (Arg.var part_n) (Arg.imm 0) fun c0 => Expr.jnz (Arg.var c0.1)
      (Expr.jump J_ret (Arg.var part_n, Arg.var neq, Arg.var steps1, ()))
      (swC32 .ule (Arg.var part_n) (Arg.imm 2) fun c2 => Expr.jnz (Arg.var c2.1)
        (Expr.jump J_ret (Arg.imm 0, Arg.var neq, Arg.var steps1, ()))
        (swS32 (Arg.var part_n) (Arg.imm 3) fun pn3 =>
          swLoad32 (Arg.var h.sim_sig) (Arg.var pn3.1) fun lit =>
          swS32 (Arg.var part_n) (Arg.imm 2) fun pn2 =>
          swLoad32 (Arg.var h.sim_sig) (Arg.var pn2.1) fun other =>
          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pt =>
            swClsJthBodyAst hp tlim k assump k_ext h.sim_sig h.work_stk2 h.min_clr
              nv part_n neq steps1 pt.1 lit other J_ret J_lp) Blocks.nil) fun Jth =>
          swC32 .eq (Arg.var part_n) (Arg.imm 3) fun ce3 => Expr.jnz (Arg.var ce3.1)
            (Expr.jump Jth.1 (Arg.imm 0xFFFFFFFF#32, ()))
            (swS32 (Arg.var part_n) (Arg.imm 4) fun pn4 =>
              swLoad32 (Arg.var h.sim_sig) (Arg.var pn4.1) fun v3 =>
              Expr.jump Jth.1 (Arg.var v3, ()))))) m
  dsimp only [swC32]
  sym =>
    fsteps_nogrp
    · ftactic => exact hJ_ret h vs part_n neq m hu hpt hm
    · ftactic =>
        have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
        have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
        have hlen_u32 : (swpUnpackU64List vs.sim_sig).length = 2 * h.max_vars.toNat := by
          rw [swpUnpackU64List_length, hsig_len]
        let ks_nv := (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
          vs.scratch_buf).nv.toNat
        have hpok := sweepPartStackOk_of_u32 (by rw [swpUnpackU64List_length]; omega)
          (sweepPartU32Ok_zero ks_nv h.max_vars.toNat (swpUnpackU64List vs.sim_sig))
        rw [swpPackU32List_unpack] at hpok
        have hu0 : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs 0#32 neq :=
          { hu with part_ok := hpok }
        exact hJ_ret h vs 0#32 neq m hu0 hpt hm
    ·
          ftactic =>
              have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
              have hpart3 : 3 ≤ part_n.toNat := by grind
              have hpn_le := hp_u32.1
              have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
              have hmv_dim := hu.bounds.dense.max_vars_lt
              have hlen_u32 : (swpUnpackU64List vs.sim_sig).length = 2 * h.max_vars.toNat := by
                rw [swpUnpackU64List_length, hsig_len]
              have hid3 : (BitVec.setWidth 64 (part_n - 3#32)).toNat = part_n.toNat - 3 := by
                rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat]; grind
              have hid2 : (BitVec.setWidth 64 (part_n - 2#32)).toNat = part_n.toNat - 2 := by
                rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat]; grind
              have hbd3 : (BitVec.setWidth 64 (part_n - 3#32)).toNat <
                  (swpUnpackU64List vs.sim_sig).length := by
                rw [hid3, hlen_u32]; omega
              have hbd2 : (BitVec.setWidth 64 (part_n - 2#32)).toNat <
                  (swpUnpackU64List vs.sim_sig).length := by
                rw [hid2, hlen_u32]; omega
              have hm_p : (array (t := i32) h.sim_sig (swpUnpackU64List vs.sim_sig) ⋆
                  (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) vs ⋆ R))
                  m := by
                rw [sweepClasses_carve_sig h vs, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig
                  (by rw [hsig_len]; unfold dimacsBound at hmv_dim; omega)] at hm
                exact sep_cast hm (by ac_rfl)
              dsimp only [swS32, swLoad32, swOff4, swZ32, swM64, swA64]
              sym =>
                fsteps_nogrp
                ftactic =>
                  clear hm_p
                  refine wp_join_group (fun pt m' =>
                      pt.1 = (if part_n = 3#32 then 0xFFFFFFFF#32
                        else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32) ∧
                      m' = m) ?_ ?_
                  · rintro _ ⟨third, _⟩ m' ⟨hthird, hm_eq⟩
                    rw [hm_eq, Blocks.get_here]
                    refine classes_jth_body_wp E hu hpt hpart3 ?_ ?_ hthird hm J_ret J_lp
                      hJ_ret hJ_lp
                    · rw [List.getElem?_eq_getElem (by rw [hlen_u32]; omega), Option.getD_some]
                    · rw [List.getElem?_eq_getElem (by rw [hlen_u32]; omega), Option.getD_some]
                  · intro Jth hJth
                    have hm_p' : (array (t := i32) h.sim_sig (swpUnpackU64List vs.sim_sig) ⋆
                        (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) vs ⋆
                          R)) m := by
                      rw [sweepClasses_carve_sig h vs,
                        swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig
                        (by rw [hsig_len]; unfold dimacsBound at hmv_dim; omega)] at hm
                      exact sep_cast hm (by ac_rfl)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hp3 : part_n = 3#32 := ‹part_n = 3#32›
                          exact ⟨by split <;> first | rfl | exact absurd hp3 ‹_›, rfl⟩
                      · ftactic =>
                          have hne3 : part_n ≠ 3#32 := ‹part_n ≠ 3#32›
                          have hpart4 : 4 ≤ part_n.toNat := by grind
                          have hid4 : (BitVec.setWidth 64 (part_n - 4#32)).toNat =
                              part_n.toNat - 4 := by
                            rw [FC.C0Stepper.normIdx_bv32_setWidth64_toNat]; grind
                          have hbd4 : (BitVec.setWidth 64 (part_n - 4#32)).toNat <
                              (swpUnpackU64List vs.sim_sig).length := by
                            rw [hid4, hlen_u32]; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              clear hm_p'
                              have hbd4' : part_n.toNat - 4 <
                                  (swpUnpackU64List vs.sim_sig).length := by
                                rw [hlen_u32]; omega
                              have h4eq' : (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4] =
                                  (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
                                rw [List.getElem?_eq_getElem hbd4', Option.getD_some]
                              exact ⟨by
                                split <;> first | exact absurd ‹_› hne3 | exact h4eq', rfl⟩


/-! ## 6. Main Loop, Initialization, & Top-Level `kissat_sweep_equivalence_classes` WP -/

private theorem classes_ret_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h' : FullHdr} {hp tlim : BitVec 64}
    {nv pn' nq' : BitVec 32} {vs₀ vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu' : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pn' nq')
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m') :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pr =>
        Expr.ret (Arg.var pr.1, ())) Blocks.nil) fun Jr =>
      swA64 (Arg.var hp) (Arg.imm 1024) fun pi => Expr.load i64 (Arg.var pi.1) fun inc =>
      swC64 .ne (Arg.var inc) (Arg.imm 0) fun ci => Expr.jnz (Arg.var ci.1)
        (Expr.jump Jr.1 (Arg.imm 20, ())) (Expr.jump Jr.1 (Arg.imm 1, ()))) m' := by
  refine wp_join_group (fun pr m'' => ∃ h'' vs'' pn'' nq'',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h'' vs'' pn'' nq'' ∧
      (pr.1 = 1#64 ∨ pr.1 = 20#64) ∧ (pr.1 = 1#64 → h''.inconsistent = 0#64) ∧
      (pr.1 = 20#64 → h''.inconsistent ≠ 0#64) ∧
      (Eq (h''.At hp) ⋆ ArrSet h'' sweepClassesArrs vs'' ⋆ R) m'') ?_ ?_
  · rintro _ ⟨pr, _⟩ m'' ⟨h'', vs'', pn'', nq'', hu'', h12, h1, h20, hm''⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact classes_finish_post E hu'' pr h12 h1 h20 hm''
  · intro Jr hJr
    dsimp only [swA64, swC64]
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨h', vs', pn', nq', hu', Or.inr rfl, fun c => absurd c (by decide),
            fun _ => by grind, hm'⟩
      · ftactic =>
          exact ⟨h', vs', pn', nq', hu', Or.inl rfl, fun _ => by grind,
            fun c => absurd c (by decide), hm'⟩

private theorem classes_main_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv rbit_in steps0 : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit_in 0#32)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) :
    wp Γ Q X (swClsLoopAst hp tlim k assump k_ext h.sim_sig h.work_stk2 h.min_clr
      nv rbit_in steps0) m := by
  unfold swClsLoopAst
  refine wp_join_group (fun pr m' => ∃ h' vs' pn' nq',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pn' nq' ∧
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨_, _, _, _⟩ m' ⟨h', vs', pn', nq', hu', hm'⟩
    rw [Blocks.get_here]; exact classes_ret_wp E hu' hm'
  · intro J_ret hJ_ret
    let LoopSt := BitVec 32 × BitVec 32 × BitVec 32 × FullHdr × ArrVals
    let Inv : LoopSt → Mem 64 → Prop := fun ⟨pn, nq, steps, h', vs'⟩ m' =>
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pn nq ∧
      ClassesPtrs h₀ h' vs₀ k assump k_ext ∧
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m'
    refine wp_while_record_mem (proj := fun st : LoopSt => (st.1, st.2.1, st.2.2.1, ()))
      (μ := fun st : LoopSt => st.2.2.1.toNat) (Inv := Inv) ?_ ?_
    · intro J_lp hJ_lp
      sym =>
        fsteps_nogrp
        ftactic => exact hJ_lp (rbit_in, 0#32, steps0, h, vs) m ⟨hu, hpt, hm⟩
    · rintro J_lp ⟨pn, nq, steps, h', vs'⟩ m' ⟨hu', hpt', hm'⟩ ih
      rw [Blocks.get_here]
      dsimp only [swC32, swA64, swC64]
      sym =>
        fstep; fstep
        · fstep; fstep
          · fstep; fstep; fstep; fstep
            · fstep; fstep; fstep; fstep
              · fstep; fstep; fstep; fstep
                · ftactic =>
                    let L := kittenLayoutOfCap h'.scratch_cap.toNat
                    have hscr_ge := hu'.cone.scr_ge
                    have hcap_lt := hu'.bounds.scratch_cap_lt
                    have hscr_len : vs'.scratch_buf.length = h'.scratch_cap.toNat :=
                      hu'.lens .scratch_buf (by decide)
                    have hL := kittenLayoutOfCap_valid hscr_ge hcap_lt
                    have hL_scr := kittenLayoutOfCap_scrLen hscr_ge
                    have htk_eq := (classes_ks_hdr_words hL (hscr_len.trans hL_scr.symm)).1
                    have hm_s : (array (t := i32) h'.scratch_buf vs'.scratch_buf ⋆
                        (Eq (h'.At hp) ⋆ ArrSet h' (sweepClassesArrs.filter (· ∉ [.scratch_buf]))
                          vs' ⋆ R)) m' := by
                      rw [sweepClasses_carve_scr h' vs'] at hm'; exact sep_cast hm' (by ac_rfl)
                    refine classes_k_load_wp (scr := vs'.scratch_buf)
                      (R_rem := Eq (h'.At hp) ⋆
                        ArrSet h' (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs' ⋆ R)
                      hscr_ge hcap_lt hscr_len hpt'.k_eq (j := 11) (by decide) hm_s _ ?_
                    try dsimp only [swZ32, swC64, swS32]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          clear hm_s
                          have htk_val : vs'.scratch_buf[L.k6Base + 11]?.getD 0#32 =
                              (kittenStateOfScratch L vs'.scratch_buf).ticks := by
                            rw [htk_eq]; rfl
                          have hlt_steps : (steps - 1#32).toNat < steps.toNat := by grind
                          have hlt_tlim : (kittenStateOfScratch
                              (kittenLayoutOfCap h'.scratch_cap.toNat)
                              vs'.scratch_buf).ticks.toNat < tlim.toNat := by
                            dsimp only [L] at htk_val; rw [← htk_val]; grind
                          have hfl_nz : h'.fuel ≠ 0#64 := by grind
                          have hcfg_s : h'.sim_sig = h.sim_sig :=
                            congrArg FullHdrCfg.sim_sig (hu.fr.hdr.cfg.symm.trans hu'.fr.hdr.cfg)
                          have hcfg_w : h'.work_stk2 = h.work_stk2 :=
                            congrArg FullHdrCfg.work_stk2 (hu.fr.hdr.cfg.symm.trans hu'.fr.hdr.cfg)
                          have hcfg_m : h'.min_clr = h.min_clr :=
                            congrArg FullHdrCfg.min_clr (hu.fr.hdr.cfg.symm.trans hu'.fr.hdr.cfg)
                          rw [← hcfg_s, ← hcfg_w, ← hcfg_m]
                          refine wp_join_group (fun pa m_a => ∃ vs_a,
                              ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs_a pa.1 nq ∧
                              (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat)
                                vs_a.scratch_buf).ticks.toNat < tlim.toNat ∧
                              h'.fuel ≠ 0#64 ∧
                              (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs_a ⋆ R) m_a) ?_ ?_
                          · rintro _ ⟨pa, _⟩ m_a ⟨vs_a, hu_a, _, _, hm_a⟩
                            rw [Blocks.get_here]
                            exact classes_postCompact_wp E hu_a hpt' hm_a J_ret J_lp
                              (fun h'' vs'' pn'' nq'' m'' hu'' _ hm'' => hJ_ret (pn'', nq'',
                                steps - 1#32, ()) m'' ⟨h'', vs'', pn'', nq'', hu'', hm''⟩)
                              (fun h'' vs'' pn'' nq'' m'' hu'' hpt'' hm'' =>
                                ih (pn'', nq'', steps - 1#32, h'', vs'') m'' hlt_steps
                                  ⟨hu'', hpt'', hm''⟩)
                          · intro J_after hJ_after
                            exact classes_compact_wp E.hFlip hu' hpt' hlt_tlim hfl_nz hm'
                              J_ret J_after
                              (fun dst vs_r m_r hu_r hm_r =>
                                hJ_ret (dst, nq, steps - 1#32, ()) m_r
                                  ⟨h', vs_r, dst, nq, hu_r, hm_r⟩)
                              (fun dst vs_a m_a hu_a htk_a hfl_a hm_a =>
                                hJ_after (dst, ()) m_a ⟨vs_a, hu_a, htk_a, hfl_a, hm_a⟩)
                      · ftactic =>
                          clear hm_s
                          exact ⟨h', vs', pn, nq, hu', hm'⟩
                · ftactic => rw [wp_jump]; exact hJ_ret _ m' ⟨h', vs', pn, nq, hu', hm'⟩
              · ftactic => rw [wp_jump]; exact hJ_ret _ m' ⟨h', vs', pn, nq, hu', hm'⟩
            · ftactic => rw [wp_jump]; exact hJ_ret _ m' ⟨h', vs', pn, nq, hu', hm'⟩
          · ftactic => rw [wp_jump]; exact hJ_ret _ m' ⟨h', vs', pn, nq, hu', hm'⟩
        · ftactic => rw [wp_jump]; exact hJ_ret _ m' ⟨h', vs', pn, nq, hu', hm'⟩

public theorem kissat_sweep_equivalence_classes_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" Clause.addBinRawSpec)
    (hSubLit : Γ.Has "kissat_sweep_substitute_literal" sweepElsLitSpec) :
    ∀ args m Q X, sweepClassesSpec args m Q X →
      Func.wp Γ kissat_sweep_equivalence_classes_body args m Q X := by
  rintro ⟨hp, nv, rbit_in, tlim, _⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hkhdr, hdense, hlens, hcone, hpart, hrepr, hhwm, hm, hpost⟩
  let E : ClassesEnv Γ Q X F0 F_cur h hp tlim nv vs R :=
    ⟨hpost, hFlip, hSolve, hRefine, hSaveCore, hApplyCore, hAddBin, hSubLit⟩
  unfold Func.wp
  rw [swClsTop_eq hp nv rbit_in tlim]
  unfold swClsTopAst
  have hscr_ge := hcone.scr_ge; have hcap_lt := hkhdr.1.scratch_cap_lt
  have hL := kittenLayoutOfCap_valid hscr_ge hcap_lt
  have hL_scr := kittenLayoutOfCap_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hmaxv_eq : (kittenMaxVars h.scratch_cap.toNat) =
      (kittenLayoutOfCap h.scratch_cap.toNat).maxV := rfl
  have hmv32_val : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 =
      BitVec.ofNat 32 (kittenLayoutOfCap h.scratch_cap.toNat).maxV := by
    have h1 := hL.1; have h2 := hL.2.1; rw [← hmaxv_eq] at h1 h2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : kittenMaxVars h.scratch_cap.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : kittenMaxVars h.scratch_cap.toNat < 2 ^ 32), hmaxv_eq,
      Nat.mod_eq_of_lt (by omega : (kittenLayoutOfCap h.scratch_cap.toNat).maxV < 2 ^ 32)]
  have hmv_nz : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
    rw [hmv32_val]; intro c
    have hc := congrArg BitVec.toNat c
    rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl] at hc
    have h1 := hL.1; have h2 := hL.2.1
    rw [Nat.mod_eq_of_lt (by omega : (kittenLayoutOfCap h.scratch_cap.toNat).maxV < 2 ^ 32)] at hc
    omega
  have hnv_le : nv.toNat ≤
      ((BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32).toNat := by
    rw [hmv32_val, BitVec.toNat_ofNat]
    have h1 := hL.1; have h2 := hL.2.1
    rw [Nat.mod_eq_of_lt (by omega : (kittenLayoutOfCap h.scratch_cap.toNat).maxV < 2 ^ 32)]
    exact hcone.nv_le_maxV
  dsimp only [swA64, swTr32, swC32, swShl32, swA32, swZ32, swM64, swOff4, swM32]
  sym =>
    fsteps_nogrp
    fcall! hMaxV
    fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    ftactic =>
                let L := kittenLayoutOfCap h.scratch_cap.toNat
                let mv32 : BitVec 32 :=
                  BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat))
                have hmv32_nat : mv32.toNat = L.maxV := by
                  have h1 := hL.1; have h2 := hL.2.1
                  dsimp only [mv32, L]; rw [hmv32_val, BitVec.toNat_ofNat]
                  exact Nat.mod_eq_of_lt (by omega)
                obtain ⟨hkb_scr, hkb_len, hkb32⟩ := classes_k6Base_lt hscr_ge hcap_lt
                have hL_kb : L.k6Base + 32 ≤ L.scrLen := hkb_scr
                have hL_kb32 : L.k6Base + 32 < 2 ^ 32 := hkb32
                have hL_k6_eq : L.k6Base = 1280 + 2 * L.maxV := rfl
                have hL_scr' : L.scrLen = h.scratch_cap.toNat := hL_scr
                have hk_eq : h.scratch_buf +
                    BitVec.setWidth 64 (1280#32 + (mv32 <<< 1#32)) * 4#64 =
                    h.scratch_buf + BitVec.setWidth 64 (BitVec.ofNat 32 L.k6Base) * 4#64 := by
                  congr 2; apply BitVec.eq_of_toNat_eq
                  have hmv_shl : (mv32 <<< 1#32).toNat = 2 * L.maxV := by
                    rw [show (mv32 <<< 1#32 : BitVec 32) = mv32 <<< 1 from rfl,
                      BitVec.toNat_shiftLeft, hmv32_nat]; omega
                  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
                    hmv_shl, hL_k6_eq]
                have hk_ext_eq : h.scratch_buf +
                    BitVec.setWidth 64 (1280#32 + mv32) * 4#64 =
                    h.scratch_buf +
                      BitVec.setWidth 64 (BitVec.ofNat 32 (1280 + L.maxV)) * 4#64 := by
                  congr 2; apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
                    hmv32_nat]
                have hl21 : L.k6Base + 21 < vs.scratch_buf.length := by omega
                have hp21 : h.scratch_buf + BitVec.setWidth 64 (1280#32 + (mv32 <<< 1#32)) * 4#64 +
                    BitVec.setWidth 64 21#32 * 4#64 =
                    h.scratch_buf +
                      BitVec.setWidth 64 (BitVec.ofNat 32 (L.k6Base + 21)) * 4#64 := by
                  rw [hk_eq]; exact classes_k_off_eq h.scratch_buf (by omega)
                rw [sweepClasses_carve_scr h vs] at hm
                have hm_s : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
                    (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs ⋆
                      R)) m := sep_cast hm (by ac_rfl)
                clear hm
                refine classes_load_k6_wp hl21 hp21 (by omega) hm_s _ ?_
                have hw := classes_ks_hdr_words hL (hscr_len.trans hL_scr.symm)
                have hkmv_eq : vs.scratch_buf[L.k6Base + 21]?.getD 0#32 =
                    (kittenStateOfScratch L vs.scratch_buf).max_v := by
                  rw [hw.2.2.2.1]; rfl
                have heff := Proofs.Kitten.kittenSubOf_effV hcone.inv.heff
                let Ek := kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat
                have hks_inv := sweep_ks_nv_le_kmv hcone
                have hass_lt : Ek.oAssump < 2 ^ 32 := by
                  unfold KittenSub.oAssump; rw [heff]; omega
                have hass_off : h.scratch_buf +
                    BitVec.setWidth 64 (1280#32 + (mv32 <<< 1#32)) * 4#64 +
                    BitVec.setWidth 64 (32#32 + 9#32 *
                      (vs.scratch_buf[L.k6Base + 21]?.getD 0#32)) * 4#64 =
                    h.scratch_buf + BitVec.setWidth 64
                      (BitVec.ofNat 32 (L.k6Base + Ek.oAssump)) * 4#64 := by
                  rw [hk_eq, hkmv_eq]; apply BitVec.eq_of_toNat_eq
                  have ho_nat : (32#32 + 9#32 *
                      (kittenStateOfScratch L vs.scratch_buf).max_v).toNat = Ek.oAssump := by
                    unfold KittenSub.oAssump Ek; rw [heff]; grind
                  have hkbo : L.k6Base + Ek.oAssump < 2 ^ 32 := by
                    unfold KittenSub.oAssump Ek; rw [heff]
                    unfold KittenLayout.scrLen KittenLayout.k6Fixed at hL_scr'
                    unfold dimacsBound at hcap_lt; omega
                  grind
                have hl24 : L.k6Base + 24 < vs.scratch_buf.length := by omega
                have hp24 : h.scratch_buf +
                    BitVec.setWidth 64 (1280#32 + (mv32 <<< 1#32)) * 4#64 +
                    BitVec.setWidth 64 24#32 * 4#64 =
                    h.scratch_buf + BitVec.setWidth 64 (BitVec.ofNat 32 (L.k6Base + 24)) *
                      4#64 := by
                  rw [hk_eq]; exact classes_k_off_eq h.scratch_buf (by omega)
                sym =>
                  fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                  fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                  ftactic =>
                    refine classes_store_k6_wp (Arg.imm 0) hl24 hp24 (by omega) hm_s _ ?_
                    intro m' hm_s'
                    let scr' := vs.scratch_buf.set (L.k6Base + 24) 0#32
                    obtain ⟨hlen', hpre', hks'⟩ := kittenStateOfScratch_set_neq
                      hL (hscr_len.trans hL_scr.symm) hcone.inv 0#32
                    have hinv' : KittenInv L (ConeModelSet F_cur
                        (sweepKExt L vs.scratch_buf)
                        (kittenStateOfScratch L vs.scratch_buf).nv.toNat)
                        (kittenStateOfScratch L scr') := by
                      rw [hks']; exact kittenInv_set_neq 0#32 hcone.inv
                    have hhwm' : SweepHwmOk h vs.glue_used scr' :=
                      sweepHwmOk_of_tailEq hhwm rfl
                        (by rw [hks']; exact ⟨rfl, rfl, fun _ _ _ =>
                          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
                        (by rw [hks'])
                    have hcone' : SweepConeOk F_cur h (vs.set .scratch_buf scr') nv.toNat :=
                      sweepConeOk_congr hcone rfl rfl rfl
                        (fun i hi => hpre' i hi) hinv'
                        (by change (kittenStateOfScratch L scr').nv = _; rw [hks'])
                    have hlen_scr' : scr'.length = h.scratch_cap.toNat := by
                      dsimp only [scr']; rw [List.length_set]; exact hscr_len
                    have hlens' : ArrLensOk h sweepClassesArrs (vs.set .scratch_buf scr') :=
                      fun a ha => by
                        cases a <;>
                          first
                          | exact hlens _ ha
                          | exact hlen_scr'
                    have hu' : ClassesStateInv F0 F_cur h hp nv vs h
                        (vs.set .scratch_buf scr') rbit_in 0#32 :=
                      { fr := ⟨DenseHdrFrame.refl h, rfl, rfl, hdense.cur_level_zero⟩
                        cv := rfl, fuel := Nat.le_refl _, bounds := hkhdr.1, khdr := hkhdr
                        dense := sweepDenseInvW_congr hdense rfl rfl rfl rfl
                          hdense.cur_level_zero rfl hdense.witness.inconsistent_sound
                          rfl rfl rfl rfl rfl rfl rfl rfl rfl hdense.lit_marks_clear
                        lens := hlens'
                        out := fun a ha => by
                          cases a <;>
                            first
                            | rfl
                            | exact absurd (by decide : .scratch_buf ∈ sweepClassesArrs) ha
                        ws1 := rfl, refs := rfl
                        repr_ok := hrepr, gu_other := fun _ _ _ _ _ _ => rfl
                        cone := hcone', hwm := hhwm'
                        mv_eq := by
                          change (kittenStateOfScratch L scr').max_v = _; rw [hks']
                        nv_eq := by
                          change (kittenStateOfScratch L scr').nv = _; rw [hks']
                        neq_eq := by
                          change (kittenStateOfScratch L scr').neq = 0#32; rw [hks']
                        eqb_ok := ⟨Nat.zero_le _,
                          fun i (hi : i < (0#32).toNat) => False.elim (Nat.not_lt_zero i hi)⟩
                        part_ok := by
                          change SweepPartStackOk (kittenStateOfScratch L scr').nv.toNat
                            h.max_vars.toNat rbit_in.toNat vs.sim_sig
                          rw [hks']; exact hpart }
                    have hpt' : ClassesPtrs h h vs
                        (h.scratch_buf +
                          BitVec.setWidth 64 (1280#32 + (mv32 <<< 1#32)) * 4#64)
                        (h.scratch_buf +
                          BitVec.setWidth 64 (1280#32 + (mv32 <<< 1#32)) * 4#64 +
                          BitVec.setWidth 64 (32#32 + 9#32 *
                            (vs.scratch_buf[L.k6Base + 21]?.getD 0#32)) * 4#64)
                        (h.scratch_buf + BitVec.setWidth 64 (1280#32 + mv32) * 4#64) :=
                      ⟨hk_eq, hass_off, hk_ext_eq⟩
                    have hm' : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs
                        (vs.set .scratch_buf scr') ⋆ R) m' := by
                      rw [sweepClasses_carve_scr h (vs.set .scratch_buf scr')]
                      have hrest : ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf]))
                          (vs.set .scratch_buf scr') =
                          ArrSet h (sweepClassesArrs.filter (· ∉ [.scratch_buf])) vs :=
                        ArrSet.congr_vals fun a ha => by
                          simp only [List.mem_filter, List.mem_cons, List.not_mem_nil,
                            or_false, decide_eq_true_eq] at ha
                          exact ArrVals.get_set_ne vs (fun he => ha.2 he) scr'
                      rw [hrest]
                      have : (vs.set .scratch_buf scr').scratch_buf = scr' := rfl
                      rw [this]; exact sep_cast hm_s' (by ac_rfl)
                    exact classes_main_wp E hu' hpt' hm'

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
