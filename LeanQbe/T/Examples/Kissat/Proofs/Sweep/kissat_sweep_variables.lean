/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_variables
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_schedule_inner
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_schedule_outer
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_next_scheduled
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_collect_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_variable
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_count_occurrences
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.Bytes

/-! # FrameCalc WP Soundness for `kissat_sweep_variables` (`Proofs.Sweep`) -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. Pure C0 AST Shorthands -/

section SwVarsAst
open LeanQbe.T.Arg (var imm)
open LeanQbe.T.Expr (load store call jnz jump group ret)

private abbrev swNot64 (a : Arg Val i64) := swL (rs := [i64]) (OpCode.not i64) (a, ())
private abbrev swOff4_64 (b i : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := swM64 i (imm 4) fun off => swA64 b (var off.1) k
private abbrev swLoad32_64 (b i : Arg Val i64) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := swOff4_64 b i fun ptr => load i32 (var ptr.1) k
private abbrev swOff4S (b : Arg Val i64) (i : Arg Val i32)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swSext32 i fun s => swM64 (var s.1) (imm 4) fun o => swA64 b (var o.1) k

private abbrev swVarsClampAst (c0 : Val i32) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  group (sig := [[i32]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    swC32 .ugt (var c0) (imm 5) fun p => jnz (var p.1) (jump Js.1 (imm 5, ()))
      (jump Js.1 (var c0, ()))

private abbrev swVarsVal032Ast (vals : Val i64) (v : Val i32) (ky kn : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  swShl32 (var v) (imm 1) fun ps => swZ32 (var ps.1) fun pz => swA64 (var vals) (var pz.1)
    fun pa => load i8 (var pa.1) fun ld => swTr8 (imm 0) fun z0 => swSx8 (var ld) fun sld =>
    swSx8 (var z0.1) fun sz => swC32 .eq (var sld.1) (var sz.1) fun pc => jnz (var pc.1) ky kn

private abbrev swVarsClrSweep32Ast (fl : Val i64) (v : Val i32) (cont : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  swOff4 (var fl) (var v) fun pf1 => swLoad32 (var fl) (var v) fun ld =>
    swNot32 (imm 1024) fun mn => swN32 (var ld) (var mn.1) fun nv =>
    store (t := i32) (var nv.1) (var pf1.1) cont

private abbrev swVarsActiveUnasgnAst (fl vals : Val i64) (v : Val i32)
    (ky kn : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swLoad32 (var fl) (var v) fun ldf => swN32 (var ldf) (imm 1) fun pa =>
    swC32 .ne (var pa.1) (imm 0) fun pne => jnz (var pne.1) (swVarsVal032Ast vals v ky kn) kn

private def swVarsPostEndAst (gu cv fl swept_cnt : Val i64) : Expr Val Cont [i64] :=
  group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun st =>
    group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      swOff4 (var gu) (imm 32) fun pg32 =>
        group (sig := [[i32]]) (fun _ => Blocks.cons (fun sw32 =>
          store (t := i32) (var sw32.1) (var pg32.1) (ret (imm 1, ()))) Blocks.nil) fun Jsw =>
          swC64 .ugt (var swept_cnt) (imm 4294967295) fun pgt =>
            jnz (var pgt.1) (jump Jsw.1 (imm 4294967295, ()))
              (swTr32 (var swept_cnt) fun st32 => jump Jsw.1 (var st32.1, ()))) Blocks.nil)
      fun Jend => swC64 .eq (var st.2.1) (imm 0) fun peq =>
        jnz (var peq.1) (swOff4 (var gu) (imm 29) fun pg29 =>
          store (t := i32) (imm 0) (var pg29.1)
            (group (sig := [[]]) (fun _ => Blocks.cons (fun _ => jump Jend.1 ()) Blocks.nil)
              fun Jg => swLoad32 (var gu) (imm 28) fun ld28 =>
                swC32 .ult (var ld28) (imm 4294967295) fun pu =>
                  jnz (var pu.1) (swOff4 (var gu) (imm 28) fun pg28 =>
                    swLoad32 (var gu) (imm 28) fun ldc => swA32 (var ldc) (imm 1) fun pc1 =>
                    store (t := i32) (var pc1.1) (var pg28.1) (jump Jg.1 ()))
                    (jump Jg.1 ())))
          (swOff4 (var gu) (imm 29) fun pg29 =>
            store (t := i32) (imm 1) (var pg29.1) (jump Jend.1 ()))) Blocks.nil) fun Jia =>
    group (sig := [[i64]]) (fun Jl => Blocks.cons (fun piv =>
      swC64 .ult (var piv.1) (var cv) fun pcv => jnz (var pcv.1)
        (swLoad32_64 (var fl) (var piv.1) fun ldf =>
          swO32 (imm 1) (imm 1024) fun m1 => swN32 (var ldf) (var m1.1) fun ma =>
          swO32 (imm 1) (imm 1024) fun m2 => swC32 .eq (var ma.1) (var m2.1) fun peq =>
          jnz (var peq.1) (swA64 (imm 0) (imm 1) fun o1 => jump Jia.1 (var piv.1, var o1.1, ()))
            (swA64 (var piv.1) (imm 1) fun iv1 => jump Jl.1 (var iv1.1, ())))
        (jump Jia.1 (var piv.1, imm 0, ()))) Blocks.nil) fun Jl => jump Jl.1 (imm 0, ())

private def swVarsPostAst (hp gu cv fl vals sw_next swp_sched swept_cnt : Val i64) :
    Expr Val Cont [i64] :=
  swA64 (var hp) (imm 1024) fun p => load i64 (var p.1) fun ldi =>
    swC64 .ne (var ldi) (imm 0) fun pi => jnz (var pi.1) (ret (imm 20, ()))
      (swLoad32 (var gu) (imm 6) fun cur0 =>
        group (sig := [[i32, i32]]) (fun Jw => Blocks.cons (fun st =>
          let nsched := st.1; let cur_s := st.2.1
          group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            swOff4 (var gu) (imm 23) fun pg23 =>
              store (t := i32) (var nsched) (var pg23.1) (swVarsPostEndAst gu cv fl swept_cnt))
            Blocks.nil) fun Jex =>
          swC32 .ne (var cur_s) (imm 4294967295) fun pne => jnz (var pne.1)
            (swZ32 (var nsched) fun ns64 => swA64 (var hp) (imm 768) fun pmv =>
              load i64 (var pmv.1) fun lmv => swC64 .ule (var ns64.1) (var lmv) fun ple =>
              jnz (var ple.1) (swLoad32 (var sw_next) (var cur_s) fun nxt =>
                group (sig := [[i32]]) (fun _ => Blocks.cons (fun ns' =>
                  jump Jw.1 (var ns'.1, var nxt, ())) Blocks.nil) fun Jstep =>
                  swVarsActiveUnasgnAst fl vals cur_s
                    (swOff4 (var swp_sched) (var nsched) fun ps =>
                      store (t := i32) (var cur_s) (var ps.1)
                        (swA32 (var nsched) (imm 1) fun ns1 => jump Jstep.1 (var ns1.1, ())))
                    (jump Jstep.1 (var nsched, ()))) (jump Jex.1 ())) (jump Jex.1 ()))
          Blocks.nil) fun Jw => jump Jw.1 (imm 0, var cur0, ()))

private def swVarsEqSchedAst (hp cv fl vals rp nlits eqb : Val i64) (neq : Val i32)
    (J_next : Cont []) : Expr Val Cont [i64] :=
  group (sig := [[i32]]) (fun Je => Blocks.cons (fun pei =>
    swC32 .ult (var pei.1) (var neq) fun pe1 => jnz (var pe1.1)
      (swZ32 (var pei.1) fun ei64 => swC64 .ult (var ei64.1) (var cv) fun pe2 =>
        jnz (var pe2.1) (swShl32 (var pei.1) (imm 1) fun ps2 =>
          swLoad32 (var eqb) (var ps2.1) fun lit =>
            group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              swA32 (var pei.1) (imm 1) fun ei1 => jump Je.1 (var ei1.1, ())) Blocks.nil)
              fun Jstep => swZ32 (var lit) fun l64 => swC64 .ult (var l64.1) (var nlits) fun plt =>
                jnz (var plt.1) (call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
                  (var rp, var lit, ()) fun rep => swLshr32 (var rep.1) (imm 1) fun rv =>
                    group (sig := [[]]) (fun _ => Blocks.cons (fun _ => jump Jstep.1 ())
                      Blocks.nil) fun Jr => swZ32 (var rv.1) fun r64 =>
                      swC64 .ult (var r64.1) (var cv) fun prc => jnz (var prc.1)
                        (swVarsActiveUnasgnAst fl vals rv.1
                          (call (as := [i64, i32]) (bs := []) "kissat_sweep_schedule_inner"
                            (var hp, var rv.1, ()) fun _ => jump Jr.1 ())
                          (jump Jr.1 ())) (jump Jr.1 ())) (jump Jstep.1 ()))
          (jump J_next ())) (jump J_next ())) Blocks.nil) fun Je => jump Je.1 (imm 0, ())

private def swVarsMainBodyAst (hp cv fl vals rp nlits k_ptr eqb rt0 tot_ticks swept_cnt : Val i64)
    (v : Val i32) (J_loop : Cont [i64, i64]) : Expr Val Cont [i64] :=
  swVarsClrSweep32Ast fl v (swLoad32 (var fl) (var v) fun ldf =>
    swN32 (var ldf) (imm 1) fun pa => swC32 .eq (var pa.1) (imm 0) fun peq =>
    jnz (var peq.1) (jump J_loop (var tot_ticks, var swept_cnt, ()))
      (swShl32 (var v) (imm 1) fun ps => swZ32 (var ps.1) fun pz =>
        swA64 (var vals) (var pz.1) fun pva => load i8 (var pva.1) fun ldv =>
        swTr8 (imm 0) fun z0 => swSx8 (var ldv) fun sld => swSx8 (var z0.1) fun sz =>
        swC32 .ne (var sld.1) (var sz.1) fun pne =>
        jnz (var pne.1) (jump J_loop (var tot_ticks, var swept_cnt, ()))
          (swOff4 (var k_ptr) (imm 11) fun pt => store (t := i32) (imm 0) (var pt.1)
            (swA64 (var swept_cnt) (imm 1) fun swc1 =>
              swA64 (var hp) (imm 1080) fun psw => load i64 (var psw.1) fun sw0 =>
              group (sig := [[i64]]) (fun _ => Blocks.cons (fun rem_t =>
                call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_variable"
                  (var hp, var v, var rem_t.1, ()) fun rv =>
                swC64 .eq (var rv.1) (imm 20) fun pr20 => jnz (var pr20.1) (ret (imm 20, ()))
                  (group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                    swLoad32 (var k_ptr) (imm 11) fun ldt => swZ32 (var ldt) fun dt64 =>
                    swA64 (var tot_ticks) (var dt64.1) fun tot1 =>
                    group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                      jump J_loop (var tot1.1, var swc1.1, ())) Blocks.nil) fun J_next =>
                      swA64 (var hp) (imm 1080) fun psw1 => load i64 (var psw1.1) fun sw1 =>
                      swC64 .ugt (var sw1) (var sw0) fun pgt => jnz (var pgt.1)
                        (swLoad32 (var k_ptr) (imm 24) fun neq =>
                          swVarsEqSchedAst hp cv fl vals rp nlits eqb neq J_next.1)
                        (jump J_next.1 ())) Blocks.nil) fun Jdp =>
                    swA64 (var hp) (imm 152) fun ppr => load i64 (var ppr.1) fun lpr =>
                    swA64 (var hp) (imm 144) fun pte => load i64 (var pte.1) fun lte =>
                    swC64 .ult (var lpr) (var lte) fun plt => jnz (var plt.1)
                      (call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (var hp, ())
                        fun ok => jnz (var ok.1) (jump Jdp.1 ()) (ret (imm 20, ())))
                      (jump Jdp.1 ()))) Blocks.nil) fun Jrem =>
                swC64 .ult (var tot_ticks) (var rt0) fun plt => jnz (var plt.1)
                  (swS64 (var rt0) (var tot_ticks) fun rd => jump Jrem.1 (var rd.1, ()))
                  (jump Jrem.1 (imm 0, ()))))))

private def swVarsMainLoopAst (hp gu cv fl vals sw_next swp_sched rp nlits k_ptr eqb rt0 : Val i64)
    : Expr Val Cont [i64] :=
  group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun st =>
    swVarsPostAst hp gu cv fl vals sw_next swp_sched st.2.1) Blocks.nil) fun J_post =>
    group (sig := [[i64, i64]]) (fun J_loop => Blocks.cons (fun st =>
      let tot_ticks := st.1; let swept_cnt := st.2.1
      swLoad32 (var gu) (imm 7) fun ld7 => swC32 .ne (var ld7) (imm 4294967295) fun p1 =>
      jnz (var p1.1) (swSext32 (imm 2) fun s2 => swShl64 (var cv) (var s2.1) fun c4 =>
        swA64 (var c4.1) (imm 64) fun slim => swC64 .ult (var swept_cnt) (var slim.1) fun p2 =>
        jnz (var p2.1) (swC64 .ult (var tot_ticks) (var rt0) fun p3 =>
          jnz (var p3.1) (swA64 (var hp) (imm 760) fun p4 => load i64 (var p4.1) fun loom =>
            swC64 .eq (var loom) (imm 0) fun p5 => jnz (var p5.1)
              (swA64 (var hp) (imm 168) fun p6 => load i64 (var p6.1) fun lfl =>
                swC64 .ugt (var lfl) (imm 0) fun p7 => jnz (var p7.1)
                  (swA64 (var hp) (imm 1024) fun p8 => load i64 (var p8.1) fun linc =>
                    swC64 .eq (var linc) (imm 0) fun p9 => jnz (var p9.1)
                      (call (as := [i64]) (bs := [i32]) "kissat_sweep_next_scheduled" (var hp, ())
                        fun pv => swC32 .eq (var pv.1) (imm 4294967295) fun peq =>
                          jnz (var peq.1) (jump J_post.1 (var tot_ticks, var swept_cnt, ()))
                            (swVarsMainBodyAst hp cv fl vals rp nlits k_ptr eqb rt0 tot_ticks
                              swept_cnt pv.1 J_loop.1))
                      (jump J_post.1 (var tot_ticks, var swept_cnt, ())))
                  (jump J_post.1 (var tot_ticks, var swept_cnt, ())))
              (jump J_post.1 (var tot_ticks, var swept_cnt, ())))
          (jump J_post.1 (var tot_ticks, var swept_cnt, ())))
        (jump J_post.1 (var tot_ticks, var swept_cnt, ())))
      (jump J_post.1 (var tot_ticks, var swept_cnt, ()))) Blocks.nil) fun J_loop =>
      jump J_loop.1 (imm 0, imm 0, ())

private def swVarsInitReprAst (hp tlim gu cv fl vals sw_next swp_sched : Val i64) (mv : Val i32) :
    Expr Val Cont [i64] :=
  swA64 (var hp) (imm 816) fun prp => load i64 (var prp.1) fun rp =>
  swSext32 (imm 1) fun s1 => swShl64 (var cv) (var s1.1) fun nlits =>
  group (sig := [[i64]]) (fun Jl => Blocks.cons (fun pri =>
    swC64 .ult (var pri.1) (var nlits.1) fun plt => jnz (var plt.1)
      (swOff4_64 (var rp) (var pri.1) fun pa => swTr32 (var pri.1) fun r32 =>
        store (t := i32) (var r32.1) (var pa.1)
          (swA64 (var pri.1) (imm 1) fun ri1 => jump Jl.1 (var ri1.1, ())))
      (swA64 (var hp) (imm 920) fun psb => load i64 (var psb.1) fun sb =>
        swShl32 (var mv) (imm 1) fun pm => swA32 (imm 1280) (var pm.1) fun pk =>
        swOff4 (var sb) (var pk.1) fun k_ptr =>
        swA64 (var hp) (imm 856) fun peq => load i64 (var peq.1) fun eqb =>
        group (sig := [[i64]]) (fun _ => Blocks.cons (fun rt0 =>
          swVarsMainLoopAst hp gu cv fl vals sw_next swp_sched rp nlits.1 k_ptr.1 eqb rt0.1)
          Blocks.nil) fun Jrt => swC64 .ugt (var tlim) (imm 4294967295) fun pgt =>
            jnz (var pgt.1) (jump Jrt.1 (imm 4294967295, ())) (jump Jrt.1 (var tlim, ()))))
    Blocks.nil) fun Jl => jump Jl.1 (imm 0, ())

private def swVarsMarkIncAst (hp tlim gu cv fl vals sw_next swp_sched : Val i64) (mv : Val i32) :
    Expr Val Cont [i64] :=
  group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun st =>
    group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      swVarsInitReprAst hp tlim gu cv fl vals sw_next swp_sched mv) Blocks.nil) fun J_after =>
      swC64 .eq (var st.1) (imm 0) fun peq => jnz (var peq.1)
        (group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          swLoad32 (var gu) (imm 6) fun cur0 =>
            group (sig := [[i32]]) (fun Jw => Blocks.cons (fun pc =>
              swC32 .ne (var pc.1) (imm 4294967295) fun pne => jnz (var pne.1)
                (swLoad32 (var sw_next) (var pc.1) fun nxt =>
                  swOff4 (var fl) (var pc.1) fun pf1 => swLoad32 (var fl) (var pc.1) fun ldf =>
                  swO32 (var ldf) (imm 1024) fun fv =>
                  store (t := i32) (var fv.1) (var pf1.1) (jump Jw.1 (var nxt, ())))
                (swOff4 (var gu) (imm 29) fun pg29 =>
                  store (t := i32) (imm 1) (var pg29.1) (jump J_after.1 ()))) Blocks.nil)
              fun Jw => jump Jw.1 (var cur0, ())) Blocks.nil) fun J_mark =>
          swLoad32 (var gu) (imm 29) fun l29 => swC32 .ne (var l29) (imm 0) fun p29 =>
            jnz (var p29.1) (swLoad32 (var gu) (imm 28) fun l28 =>
              swC32 .ult (var l28) (imm 4294967295) fun p28 => jnz (var p28.1)
                (swOff4 (var gu) (imm 28) fun pg28 => swLoad32 (var gu) (imm 28) fun lc =>
                  swA32 (var lc) (imm 1) fun c1 =>
                  store (t := i32) (var c1.1) (var pg28.1) (jump J_mark.1 ()))
                (jump J_mark.1 ())) (jump J_mark.1 ())) (jump J_after.1 ())) Blocks.nil)
    fun J_inc => group (sig := [[i64]]) (fun Jl => Blocks.cons (fun piv =>
      swC64 .ult (var piv.1) (var cv) fun pcv => jnz (var pcv.1)
        (swLoad32_64 (var fl) (var piv.1) fun ldf =>
          swO32 (imm 1) (imm 1024) fun m1 => swN32 (var ldf) (var m1.1) fun ma =>
          swO32 (imm 1) (imm 1024) fun m2 => swC32 .eq (var ma.1) (var m2.1) fun peq =>
          jnz (var peq.1) (swA64 (imm 0) (imm 1) fun o1 => jump J_inc.1 (var o1.1, var piv.1, ()))
            (swA64 (var piv.1) (imm 1) fun iv1 => jump Jl.1 (var iv1.1, ())))
        (jump J_inc.1 (imm 0, var piv.1, ()))) Blocks.nil) fun Jl => jump Jl.1 (imm 0, ())

private def swVarsCollectAst (hp tlim gu cv fl vals sw_next swp_sched : Val i64) (mv : Val i32) :
    Expr Val Cont [i64] :=
  call (as := [i64]) (bs := [i32]) "kissat_sweep_collect_candidates" (var hp, ()) fun pnc =>
  swA64 (var hp) (imm 848) fun pc => load i64 (var pc.1) fun cands =>
  group (sig := [[i32]]) (fun Jl => Blocks.cons (fun psi =>
    swC32 .ult (var psi.1) (var pnc.1) fun plt => jnz (var plt.1)
      (swLoad32 (var cands) (var psi.1) fun v =>
        call (as := [i64, i32]) (bs := []) "kissat_sweep_schedule_outer" (var hp, var v, ())
          fun _ => swA32 (var psi.1) (imm 1) fun si1 => jump Jl.1 (var si1.1, ()))
      (swVarsMarkIncAst hp tlim gu cv fl vals sw_next swp_sched mv)) Blocks.nil) fun Jl =>
    jump Jl.1 (imm 0, ())

private def swVarsLoadSchedAst (hp tlim gu cv fl vals mo sw_prev sw_next swp_sched : Val i64)
    (mv slen : Val i32) : Expr Val Cont [i64] :=
  group (sig := [[i32]]) (fun Jl => Blocks.cons (fun psi =>
    swC32 .ult (var psi.1) (var slen) fun plt => jnz (var plt.1)
      (swLoad32 (var swp_sched) (var psi.1) fun v =>
        group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          swA32 (var psi.1) (imm 1) fun si1 => jump Jl.1 (var si1.1, ())) Blocks.nil) fun Jc =>
        swZ32 (var v) fun v64 => swC64 .ult (var v64.1) (var cv) fun pcv => jnz (var pcv.1)
          (swVarsActiveUnasgnAst fl vals v
            (group (sig := [[]]) (fun _ => Blocks.cons (fun _ => jump Jc.1 ()) Blocks.nil)
              fun Jsk => swLoad32 (var sw_prev) (var v) fun lpr =>
                swC32 .eq (var lpr) (imm 4294967295) fun ppr => jnz (var ppr.1)
                  (swLoad32 (var sw_next) (var v) fun lnx =>
                    swC32 .eq (var lnx) (imm 4294967295) fun pnx => jnz (var pnx.1)
                      (swLoad32 (var gu) (imm 6) fun lf => swC32 .ne (var lf) (var v) fun pnf =>
                        jnz (var pnf.1)
                          (swShl32 (var v) (imm 1) fun plp =>
                            call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences"
                              (var hp, var plp.1, var mo, ()) fun dp =>
                            swShl32 (var v) (imm 1) fun pln0 =>
                            swO32 (var pln0.1) (imm 1) fun pln =>
                            call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences"
                              (var hp, var pln.1, var mo, ()) fun dn =>
                            group (sig := [[]]) (fun _ => Blocks.cons (fun _ => jump Jsk.1 ())
                              Blocks.nil) fun Jd =>
                            group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                              swVarsClrSweep32Ast fl v (jump Jd.1 ())) Blocks.nil) fun Jcl =>
                              swC64 .ugt (var dp.1) (imm 0) fun c1 => jnz (var c1.1)
                                (swC64 .ugt (var dn.1) (imm 0) fun c2 => jnz (var c2.1)
                                  (swC64 .ule (var dp.1) (var mo) fun c3 => jnz (var c3.1)
                                    (swC64 .ule (var dn.1) (var mo) fun c4 => jnz (var c4.1)
                                      (call (as := [i64, i32]) (bs := [])
                                        "kissat_sweep_schedule_inner" (var hp, var v, ())
                                        fun _ => jump Jd.1 ())
                                      (jump Jcl.1 ())) (jump Jcl.1 ())) (jump Jcl.1 ()))
                                (jump Jcl.1 ())) (jump Jsk.1 ())) (jump Jsk.1 ())) (jump Jsk.1 ()))
            (jump Jc.1 ())) (jump Jc.1 ()))
      (swOff4 (var gu) (imm 23) fun pg23 => store (t := i32) (imm 0) (var pg23.1)
        (swVarsCollectAst hp tlim gu cv fl vals sw_next swp_sched mv))) Blocks.nil) fun Jl =>
    jump Jl.1 (imm 0, ())

private def swVarsInitSchedAst (hp tlim gu cv fl vals mo : Val i64) (mv : Val i32) :
    Expr Val Cont [i64] :=
  swA64 (var hp) (imm 872) fun ptr => load i64 (var ptr.1) fun sw_prev =>
  swM64 (var cv) (imm 4) fun cv4 => swA64 (var sw_prev) (var cv4.1) fun sw_next =>
  group (sig := [[i64]]) (fun Jl => Blocks.cons (fun pvi =>
    swC64 .ult (var pvi.1) (var cv) fun plt => jnz (var plt.1)
      (swOff4_64 (var sw_prev) (var pvi.1) fun pp =>
        store (t := i32) (imm 4294967295) (var pp.1)
          (swOff4_64 (var sw_next.1) (var pvi.1) fun pn =>
            store (t := i32) (imm 4294967295) (var pn.1)
              (swA64 (var pvi.1) (imm 1) fun vi1 => jump Jl.1 (var vi1.1, ()))))
      (swA64 (var hp) (imm 768) fun pmv => load i64 (var pmv.1) fun mv64 =>
        swA64 (var mv64) (imm 1) fun mp1 => swSext32 (imm 2) fun s2 =>
        swShl64 (var mp1.1) (var s2.1) fun sh => swA64 (var sh.1) (imm 7) fun a7 =>
        swNot64 (imm 7) fun n7 => swN64 (var a7.1) (var n7.1) fun ub =>
        swA64 (var hp) (imm 112) fun par => load i64 (var par.1) fun ar =>
        swS64 (var ar) (var ub.1) fun swp_sched => swLoad32 (var gu) (imm 23) fun slen =>
        swVarsLoadSchedAst hp tlim gu cv fl vals mo sw_prev sw_next.1 swp_sched.1 mv slen))
    Blocks.nil) fun Jl => jump Jl.1 (imm 0, ())

private def swVarsTopAst (hp budget tlim : Val i64) : Expr Val Cont [i64] :=
  swA64 (var hp) (imm 432) fun pgu => load i64 (var pgu.1) fun gu =>
  swOff4S (var gu) (imm 0) fun p0 => store (t := i32) (imm 0) (var p0.1)
  (swOff4S (var gu) (imm 1) fun p1 => store (t := i32) (imm 0) (var p1.1)
  (swOff4S (var gu) (imm 2) fun p2 => store (t := i32) (imm 0) (var p2.1)
  (swOff4S (var gu) (imm 3) fun p3 => store (t := i32) (imm 0) (var p3.1)
  (swOff4S (var gu) (imm 4) fun p4 => store (t := i32) (imm 0) (var p4.1)
  (swOff4S (var gu) (imm 33) fun p33 => store (t := i32) (imm 4294967295) (var p33.1)
  (swOff4 (var gu) (imm 32) fun p32 => store (t := i32) (imm 0) (var p32.1)
  (swOff4 (var gu) (imm 6) fun p6 => store (t := i32) (imm 4294967295) (var p6.1)
  (swOff4 (var gu) (imm 7) fun p7 => store (t := i32) (imm 4294967295) (var p7.1)
  (swA64 (var hp) (imm 928) fun psc => load i64 (var psc.1) fun lsc =>
  call (as := [i64]) (bs := [i64]) "kitten_max_vars" (var lsc, ()) fun pmv =>
  swTr32 (var pmv.1) fun mv => swC32 .eq (var mv.1) (imm 0) fun pmv0 =>
  jnz (var pmv0.1) (ret (imm 1, ()))
    (swC64 .eq (var budget) (imm 0) fun pb0 => jnz (var pb0.1) (ret (imm 1, ()))
      (swC64 .eq (var tlim) (imm 0) fun pt0 => jnz (var pt0.1) (ret (imm 1, ()))
        (call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (var hp, ()) fun ok =>
          jnz (var ok.1)
            (swA64 (var hp) (imm 776) fun pcv => load i64 (var pcv.1) fun cv =>
              swC64 .eq (var cv) (imm 0) fun pcv0 => jnz (var pcv0.1) (ret (imm 1, ()))
                (swA64 (var hp) (imm 800) fun pfl => load i64 (var pfl.1) fun fl =>
                  swA64 (var hp) (imm 64) fun pva => load i64 (var pva.1) fun vals =>
                  swLoad32 (var gu) (imm 28) fun lc0 => swVarsClampAst lc0 fun comp =>
                    swShl32 (imm 1024) (var comp.1) fun pm => swZ32 (var pm.1) fun mo =>
                    swVarsInitSchedAst hp tlim gu cv fl vals mo.1 mv.1))
            (ret (imm 20, ()))))))))))))))

end SwVarsAst

private theorem vs_e_let {V L rs ts} {op₁ op₂ : Op V ts} {k₁ k₂ : Tup V ts → Expr V L rs}
    (ho : op₁ = op₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.let_ op₁ k₁ = Expr.let_ op₂ k₂ := by
  subst ho; exact congrArg (Expr.let_ op₁) (funext hk)
private theorem vs_e_load {V L rs t} {a₁ a₂ : Arg V i64} {k₁ k₂ : V t → Expr V L rs}
    (ha : a₁ = a₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.load t a₁ k₁ = Expr.load t a₂ k₂ := by
  subst ha; exact congrArg (Expr.load t a₁) (funext hk)
private theorem vs_e_store {V L rs t} {v₁ v₂ : Arg V t} {a₁ a₂ : Arg V i64}
    {k₁ k₂ : Expr V L rs} (hv : v₁ = v₂) (ha : a₁ = a₂) (hk : k₁ = k₂) :
    Expr.store v₁ a₁ k₁ = Expr.store v₂ a₂ k₂ := by subst hv; subst ha; subst hk; rfl
private theorem vs_e_call {V L rs} (f : Sym) {as bs : List Ty}
    {a₁ a₂ : Tup (Arg V) as} {k₁ k₂ : Tup V bs → Expr V L rs}
    (ha : a₁ = a₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.call f a₁ k₁ = Expr.call f a₂ k₂ := by
  subst ha; exact congrArg (Expr.call f a₁) (funext hk)
private theorem vs_e_jnz {V L rs} {c₁ c₂ : Arg V Ty.bool} {t₁ t₂ e₁ e₂ : Expr V L rs}
    (hc : c₁ = c₂) (ht : t₁ = t₂) (he : e₁ = e₂) : Expr.jnz c₁ t₁ e₁ = Expr.jnz c₂ t₂ e₂ := by
  subst hc; subst ht; subst he; rfl
private theorem vs_e_grp {V L rs sig} {b₁ b₂ : Tup L sig → Blocks V L rs sig}
    {k₁ k₂ : Tup L sig → Expr V L rs} (hb : ∀ j, b₁ j = b₂ j) (hk : ∀ j, k₁ j = k₂ j) :
    Expr.group b₁ k₁ = Expr.group b₂ k₂ := by rw [funext hb, funext hk]
private theorem vs_e_cons {V L rs ts sig} {h₁ h₂ : Tup V ts → Expr V L rs}
    {t₁ t₂ : Blocks V L rs sig} (hh : ∀ x, h₁ x = h₂ x) (ht : t₁ = t₂) :
    Blocks.cons h₁ t₁ = Blocks.cons h₂ t₂ := by rw [funext hh, ht]

local syntax "vs_p1" : tactic
local macro_rules
  | `(tactic| vs_p1) => `(tactic| first
      | refine vs_e_let rfl (fun _ => ?_) | refine vs_e_load rfl (fun _ => ?_)
      | refine vs_e_store rfl rfl ?_ | refine vs_e_call _ rfl (fun _ => ?_)
      | refine vs_e_jnz rfl ?_ ?_ | refine vs_e_grp (fun _ => ?_) (fun _ => ?_)
      | refine vs_e_cons (fun _ => ?_) ?_ | exact rfl)
local syntax "vs_p4" : tactic
local macro_rules | `(tactic| vs_p4) => `(tactic|
  (all_goals try vs_p1); (all_goals try vs_p1); (all_goals try vs_p1); (all_goals try vs_p1))
local syntax "vs_p16" : tactic
local macro_rules | `(tactic| vs_p16) => `(tactic| vs_p4; vs_p4; vs_p4; vs_p4)
local syntax "vs_p64" : tactic
local macro_rules | `(tactic| vs_p64) => `(tactic| vs_p16; vs_p16; vs_p16; vs_p16)

private theorem swVarsTopAst_rfl (hp budget tlim : BitVec 64) :
    kissat_sweep_variables_body Val Cont (hp, budget, tlim, ()) =
      swVarsTopAst hp budget tlim := by
  rw [kissat_sweep_variables_body.eq_def]; dsimp only
  unfold swVarsTopAst swVarsInitSchedAst swVarsLoadSchedAst swVarsCollectAst
    swVarsMarkIncAst swVarsInitReprAst swVarsMainLoopAst swVarsMainBodyAst
    swVarsEqSchedAst swVarsPostAst swVarsPostEndAst
  vs_p64; vs_p64; vs_p64; vs_p64; vs_p64; vs_p64; vs_p64; vs_p64

attribute [irreducible] swVarsPostEndAst swVarsPostAst swVarsEqSchedAst swVarsMainBodyAst
  swVarsMainLoopAst swVarsInitReprAst swVarsMarkIncAst swVarsCollectAst swVarsLoadSchedAst
  swVarsInitSchedAst swVarsTopAst

private theorem wp_expr_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e₁ e₂ : Expr Val Cont rs} {m : Mem 64} (he : e₁ = e₂) (h : wp Γ Q X e₂ m) :
    wp Γ Q X e₁ m := he ▸ h

/-! ## 2. Pure, Region & Framing Helpers -/

private abbrev VarsF0 := CNF Nat × List Nat
private abbrev VarsMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop := (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ R) m
private abbrev VarsHwm (h : FullHdr) (vs : ArrVals) : Prop := KittenHwmClean
  (kittenLayoutOfCap h.scratch_cap.toNat) (vs.glue_used[swpGuHwm]?.getD 0#32)
  (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
private abbrev VarsPost (F0 : VarsF0) (h₀ : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64), SweepDenseFrame h₀ h' →
    h'.cur_vars = h₀.cur_vars → h'.fuel.toNat ≤ h₀.fuel.toNat → SweepHdrGeom h' hp →
    SweepDenseInv F0.1 h' vs' → ArrLensOk h' sweepVarsArrs vs' →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = F0.2 →
    SweepTmkZero h'.cur_vars.toNat vs'.tarjan_mark →
    (vs'.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
    (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.1.Unsat) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' → Q (r, ()) m'

private structure VarsCtx (Γ : Env) (F0 : VarsF0) (h₀ : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop where
  dp : Γ.Has "kissat_dense_propagate" densePropagateSpec
  occ : Γ.Has "kissat_count_occurrences" countOccurrencesSpec
  sIn : Γ.Has "kissat_sweep_schedule_inner" sweepScheduleInnerSpec
  sOut : Γ.Has "kissat_sweep_schedule_outer" sweepScheduleOuterSpec
  sNext : Γ.Has "kissat_sweep_next_scheduled" sweepNextScheduledSpec
  cands : Γ.Has "kissat_sweep_collect_candidates" sweepCollectCandsSpec
  var : Γ.Has "kissat_sweep_variable" sweepVarSpec
  find : Γ.Has "kissat_congruence_find" congFindSpec
  post : VarsPost F0 h₀ hp R Q
  geom : SweepHdrGeom h₀ hp

private structure VarsState (F0 : VarsF0) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h₀ h : FullHdr) (vs : ArrVals) : Prop where
  fr : SweepDenseFrame h₀ h
  cv_eq : h.cur_vars = h₀.cur_vars
  fl_le : h.fuel.toNat ≤ h₀.fuel.toNat
  khdr : SweepKittenHdr h hp
  dw : SweepDenseInvW F0.1 F_cur h vs
  lens : ArrLensOk h sweepVarsArrs vs
  tmk : SweepTmkZero h.cur_vars.toNat vs.tarjan_mark
  refs : arenaClauseRefs vs.arena h.arena_len.toNat = F0.2
  slen : (vs.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1

private abbrev VarsWalkCur (nodes : List Nat) (cur_s : BitVec 32) (k : Nat) : Prop :=
  k ≤ nodes.length ∧
    cur_s = if hk : k < nodes.length then BitVec.ofNat 32 (nodes[k]'hk) else 0xFFFFFFFF#32

private theorem vars_walk_init {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    (hs : SweepSchedList cv gu trc nodes) :
    VarsWalkCur nodes (gu[swpGuFirst]?.getD 0xFFFFFFFF#32) 0 := by
  refine ⟨Nat.zero_le _, ?_⟩
  rw [hs.2.2.1]; cases nodes with
  | nil => rfl
  | cons v rest => rfl

private theorem vars_walk_step {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    {cur_s : BitVec 32} {k : Nat} (hcv : cv < 2 ^ 31) (hs : SweepSchedList cv gu trc nodes)
    (hw : VarsWalkCur nodes cur_s k) (hne : cur_s ≠ 0xFFFFFFFF#32) :
    ∃ hk : k < nodes.length, cur_s.toNat = nodes[k]'hk ∧ cur_s.toNat < cv ∧
      VarsWalkCur nodes (trc[cv + cur_s.toNat]?.getD 0xFFFFFFFF#32) (k + 1) := by
  by_cases hk : k < nodes.length
  · have heq : cur_s = BitVec.ofNat 32 (nodes[k]'hk) := by
      have h2 := hw.2; simp only [hk, ↓reduceDIte] at h2; exact h2
    have hlt : nodes[k]'hk < cv := hs.2.1 _ (List.getElem_mem hk)
    have hnat : cur_s.toNat = nodes[k]'hk := by
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨hk, hnat, by omega, by omega, ?_⟩
    rw [hnat]; exact (hs.2.2.2.2.2 k hk).2
  · have h2 := hw.2; simp only [hk, ↓reduceDIte] at h2; exact absurd h2 hne

private theorem VarsState.fl_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.flags.length = h.max_vars.toNat := hst.lens .flags (by decide)
private theorem VarsState.va_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.values.length = 2 * h.max_vars.toNat := hst.lens .values (by decide)
private theorem VarsState.tr_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.tarjan_reach.length = 2 * h.max_vars.toNat := hst.lens .tarjan_reach (by decide)
private theorem VarsState.ws1_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.work_stk1.length = 2 * h.max_vars.toNat := hst.lens .work_stk1 (by decide)
private theorem VarsState.ws2_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.work_stk2.length = 2 * h.max_vars.toNat := hst.lens .work_stk2 (by decide)
private theorem VarsState.rp_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.repr.length = 2 * h.max_vars.toNat := hst.lens .repr (by decide)
private theorem VarsState.gu_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.glue_used.length = 64 := hst.lens .glue_used (by decide)
private theorem VarsState.gu_lt {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    {i : Nat} (hi : i < 64) : i < vs.glue_used.length := hst.gu_len ▸ hi

private theorem VarsState.ret {F0 F_cur hp h₀ h vs R Q m} (hQ : VarsPost F0 h₀ hp R Q)
    (hg₀ : SweepHdrGeom h₀ hp) (hst : VarsState F0 F_cur hp h₀ h vs) (r : BitVec 64)
    (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.1.Unsat)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) : Q (r, ()) m := by
  dsimp only [VarsMem] at hm
  have hm' : (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ swpSchedRegion h ⋆ R) m := by
    rw [swpSchedRegion_cfgEq hst.fr.hdr.cfg]; exact sep_cast hm (by ac_rfl)
  exact hQ r h vs m hst.fr hst.cv_eq hst.fl_le
    (sweepHdrGeom_of_frame hg₀ hst.khdr.toBounds hst.fr.hdr.cfg) ⟨F_cur, hst.dw⟩ hst.lens
    hst.refs hst.tmk hst.slen hr huns hm'

private theorem swpSched_ub_eq {h : FullHdr} (hb : SweepHdrBounds h) :
    (((h.max_vars + 1#64) <<< BitVec.signExtend 64 2#32) + 7#64) &&& ~~~7#64 =
      BitVec.ofNat 64 (swpSchedBytes h) ∧
    h.max_vars.toNat + 1 ≤ swpSchedBytes h / 4 ∧
    4 * (swpSchedBytes h / 4) = swpSchedBytes h ∧
    swpSchedBytes h < 2 ^ 64 := by
  have hmx := hb.dense.max_vars_lt; unfold dimacsBound at hmx
  have hmul : 4 * (swpSchedBytes h / 4) = swpSchedBytes h := by unfold swpSchedBytes; omega
  have hle : h.max_vars.toNat + 1 ≤ swpSchedBytes h / 4 := by unfold swpSchedBytes; omega
  have hlt : swpSchedBytes h < 2 ^ 64 := by unfold swpSchedBytes; omega
  have hub : (((h.max_vars + 1#64) <<< BitVec.signExtend 64 2#32) + 7#64) &&& ~~~7#64 =
      BitVec.ofNat 64 (swpSchedBytes h) := by
    unfold swpSchedBytes
    have hse : BitVec.signExtend 64 2#32 = (2#64 : BitVec 64) := rfl
    rw [hse]; grind
  exact ⟨hub, hle, hmul, hlt⟩

private theorem swpSched_unpack {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : SweepHdrBounds h) (hm : (swpSchedRegion h ⋆ R) m) :
    ∃ sched : List (BitVec 32), sched.length = swpSchedBytes h / 4 ∧
      (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) sched ⋆ R) m := by
  obtain ⟨_, _, hmul, hlt⟩ := swpSched_ub_eq hb
  have hr : ((fun f => ∃ xs : List (BitVec 32), xs.length = swpSchedBytes h / 4 ∧
      array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) xs f) ⋆ R) m :=
    LeanQbe.T.sep_mono (fun f hf => by
      have hf' : region (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
          (4 * (swpSchedBytes h / 4)) f := hmul.symm ▸ hf
      simpa only [show (8 * 4 : Nat) = 32 from rfl] using
        LeanQbe.T.region_to_array_bits (b := 4) _ (swpSchedBytes h / 4) (by omega) hf') hm
  obtain ⟨xs, hxs⟩ := LeanQbe.T.sep_ex_l.mp hr
  exact ⟨xs, LeanQbe.T.sep_pure_l.mp hxs⟩

private theorem swpSched_pack {h : FullHdr} {sched : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} (hb : SweepHdrBounds h) (hlen : sched.length = swpSchedBytes h / 4)
    (hm : (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) sched ⋆ R) m) :
    (swpSchedRegion h ⋆ R) m := by
  obtain ⟨_, _, hmul, hlt⟩ := swpSched_ub_eq hb
  exact LeanQbe.T.sep_mono (fun _ hf => by
    have hr := array_to_region (t := i32)
      (by simp [Ty.bytes, Ty.size, i32, hlen]; omega) hf
    unfold swpSchedRegion
    simpa [Ty.bytes, Ty.size, i32, hlen, hmul] using hr) hm

private theorem kittenHwmClean_set_ticks {L : KittenLayout} {hw : BitVec 32}
    {scr : List (BitVec 32)} (hL : L.Valid) (h11 : L.k6Base + 11 < scr.length)
    (hhwm : KittenHwmClean L hw (kittenStateOfScratch L scr)) (v : BitVec 32) :
    KittenHwmClean L hw (kittenStateOfScratch L (scr.set (L.k6Base + 11) v)) := by
  have hkb := hL.2.2.1
  have hdrop : (scr.set (L.k6Base + 11) v).drop L.k6Base = (scr.drop L.k6Base).set 11 v := by
    apply List.ext_getElem?; intro j; rw [List.getElem?_drop]
    by_cases hj : j = 11
    · subst hj
      have h2 : 11 < (scr.drop L.k6Base).length := by rw [List.length_drop]; omega
      rw [List.getElem?_set_self h11, List.getElem?_set_self h2]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hj), List.getElem?_drop]
  let E := kittenSubOfSlab L (scr.drop L.k6Base)
  have hsub : kittenSubOfSlab L ((scr.set (L.k6Base + 11) v).drop L.k6Base) = E := by
    unfold kittenSubOfSlab; rw [hdrop, List.getElem?_set_ne (by decide)]; rfl
  have hdrop_k : ∀ k, 25 ≤ k →
      ((scr.drop L.k6Base).set 11 v).drop k = (scr.drop L.k6Base).drop k := fun k hk =>
    List.ext_getElem? fun j => by
      rw [List.getElem?_drop, List.getElem?_drop]
      exact List.getElem?_set_ne (by omega : 11 ≠ k + j)
  have hge25 : 25 ≤ E.oLvl ∧ 25 ≤ E.oRsn ∧ 25 ≤ E.oFlags ∧ 25 ≤ E.oVals ∧ 25 ≤ E.oWHead ∧
      25 ≤ E.oWTail := by
    dsimp only [KittenSub.oWTail, KittenSub.oClSz, KittenSub.oClOff, KittenSub.oWLink,
      KittenSub.oWHead, KittenSub.oVals, KittenSub.oFlags, KittenSub.oRsn, KittenSub.oLvl]
    omega
  unfold kittenStateOfScratch KittenState.ofSlab at hhwm ⊢
  rw [hsub, hdrop]
  change KittenHwmClean L hw (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v))
  have hmv : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).max_v =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).max_v := by
    unfold KittenState.ofSlabAt; dsimp only; rw [List.getElem?_set_ne (by decide)]
  have hlvl : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).lvlArr =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).lvlArr := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.1]
  have hrsn : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).rsn =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).rsn := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.2.1]
  have hfl : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).flags =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).flags := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.2.2.1]
  have hva : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).vals =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).vals := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.2.2.2.1]
  have hwh : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).whead =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).whead := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.2.2.2.2.1]
  have hwt : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).wtail =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).wtail := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.2.2.2.2.2]
  unfold KittenHwmClean at hhwm ⊢
  rw [hmv, hlvl, hrsn, hfl, hva, hwh, hwt]; exact hhwm

private theorem vars_merge_eq {h h' : FullHdr} {hp sub vs vs_sub R m} (hsub : sub ⊆ sweepVarsArrs)
    (hnd : sub.Nodup) (hcfg : h.CfgEq h') (hout : ∀ a, a ∉ sub → vs_sub a = vs a)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs_sub ⋆
      (ArrSet h (sweepVarsArrs.filter (· ∉ sub)) vs ⋆ R)) m) : VarsMem hp h' vs_sub R m := by
  obtain ⟨hm', _, _⟩ := arrSet_merge_call (hp := hp) (vs := vs) (vs_sub := vs_sub) (R := R)
    hsub sweepVarsArrs_nodup hnd hcfg (sep_cast hm (by ac_rfl))
  have hvs : (ArrVals.ofFn fun a => if a ∈ sub then vs_sub a else vs a) = vs_sub := ArrVals.ext
    fun a => by rw [ArrVals.get_ofFn]; by_cases hmem : a ∈ sub <;> simp [hmem, hout]
  rwa [hvs] at hm'

private theorem vars_watch_layout {F0 F_cur h vs} (hd : SweepDenseInvW F0 F_cur h vs) :
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
  have hw := hd.witness.watches; simp only [ModeWatchesInv, hd.dense_nz, ↓reduceIte] at hw; exact
    hw.layout

private theorem vars_set_arr {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    (a : ArrayFieldTag) {xs : List (Val a.elemTy)}
    (ha : a = .flags ∨ a = .repr ∨ a = .tarjan_reach ∨ a = .work_stk1 ∨ a = .work_stk2 ∨
      a = .wsort ∨ a = .scratch_buf)
    (hlen : xs.length = expectedArrLen h a) : VarsState F0 F_cur hp h₀ h (vs.set a xs) := by
  have hne : ∀ b ∈ [ArrayFieldTag.values, .arena, .watch_vec, .watch_stk, .level, .reason,
      .trail, .trail_pos, .frame_trail, .lit_mark, .tarjan_mark, .glue_used], b ≠ a := by
    intro b hb he; subst he
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;>
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
  have gs (c) (hc : c ∈ [ArrayFieldTag.values, .arena, .watch_vec, .watch_stk, .level, .reason,
      .trail, .trail_pos, .frame_trail, .lit_mark, .tarjan_mark, .glue_used]) :
      (vs.set a xs) c = vs c := @ArrVals.get_set_ne vs a c (hne c hc) xs
  have hdw' : SweepDenseInvW F0.1 F_cur h (vs.set a xs) := sweepDenseInvW_congr hst.dw rfl rfl rfl
    rfl hst.dw.cur_level_zero rfl hst.dw.witness.inconsistent_sound (gs .values (by simp))
    (gs .level (by simp)) (gs .reason (by simp)) (gs .trail (by simp)) (gs .trail_pos (by simp))
    (gs .frame_trail (by simp)) (gs .arena (by simp)) (gs .watch_vec (by simp))
    (gs .watch_stk (by simp)) fun l hl => by
      rw [show (vs.set a xs).lit_mark = vs.lit_mark from gs .lit_mark (by simp)]
      exact hst.dw.lit_marks_clear l hl
  refine ⟨hst.fr, hst.cv_eq, hst.fl_le, hst.khdr, hdw', arrLensOk_set hst.lens a xs hlen,
    by rw [show (vs.set a xs).tarjan_mark = vs.tarjan_mark from gs .tarjan_mark (by simp)]
       exact hst.tmk,
    by rw [show (vs.set a xs).arena = vs.arena from gs .arena (by simp)]; exact hst.refs,
    by rw [show (vs.set a xs).glue_used = vs.glue_used from gs .glue_used (by simp)]
       exact hst.slen⟩

private theorem vars_set_gu {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    {gu' : List (BitVec 32)} (hlen : gu'.length = 64)
    (hslen : (gu'[swpGuSchedLen]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1) :
    VarsState F0 F_cur hp h₀ h (vs.set .glue_used gu') := by
  have gs (c) (hc : c ≠ ArrayFieldTag.glue_used) : (vs.set .glue_used gu') c = vs c :=
    @ArrVals.get_set_ne vs .glue_used c hc gu'
  have hdw' : SweepDenseInvW F0.1 F_cur h (vs.set .glue_used gu') := sweepDenseInvW_congr hst.dw
    rfl rfl rfl rfl hst.dw.cur_level_zero rfl hst.dw.witness.inconsistent_sound
    (gs .values (by decide)) (gs .level (by decide)) (gs .reason (by decide))
    (gs .trail (by decide)) (gs .trail_pos (by decide)) (gs .frame_trail (by decide))
    (gs .arena (by decide)) (gs .watch_vec (by decide)) (gs .watch_stk (by decide)) fun l hl => by
      rw [show (vs.set .glue_used gu').lit_mark = vs.lit_mark from gs .lit_mark (by decide)]
      exact hst.dw.lit_marks_clear l hl
  refine ⟨hst.fr, hst.cv_eq, hst.fl_le, hst.khdr, hdw', arrLensOk_set hst.lens .glue_used gu' hlen,
    by rw [show (vs.set .glue_used gu').tarjan_mark = vs.tarjan_mark from
         gs .tarjan_mark (by decide)]
       exact hst.tmk,
    by rw [show (vs.set .glue_used gu').arena = vs.arena from gs .arena (by decide)]
       exact hst.refs,
    by rw [show (vs.set .glue_used gu').glue_used = gu' from
         @ArrVals.get_set_self vs .glue_used gu']; exact hslen⟩

private theorem vars_ext {hp h vs R m} (a : ArrayFieldTag) (ha : a ∈ sweepVarsArrs)
    (atom : Mem 64 → Prop) (hat : arrAtom h a vs = atom) (hm : VarsMem hp h vs R m) :
    (Eq (h.At hp) ⋆ atom ⋆ ArrSet h (sweepVarsArrs.erase a) vs ⋆ R) m := by
  dsimp only [VarsMem] at hm; rw [ArrSet.extract (a := a) ha, hat] at hm
  exact sep_cast hm (by ac_rfl)

private theorem vars_carve {hp h vs R m} (sub : List ArrayFieldTag) (hsub : sub ⊆ sweepVarsArrs)
    (hnd : sub.Nodup) (hm : VarsMem hp h vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h (sweepVarsArrs.filter (· ∉ sub)) vs ⋆ R)) m := by
  dsimp only [VarsMem] at hm; rw [ArrSet.carve sub hsub sweepVarsArrs_nodup hnd] at hm
  exact sep_cast hm (by ac_rfl)

private theorem vars_arr_reasm {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (a : ArrayFieldTag) (ha : a ∈ sweepVarsArrs) (hne : a ∉ sweepVarsArrs.erase a)
    (xs : List (Val a.elemTy)) (atom : Mem 64 → Prop) (hat : arrAtom h a (vs.set a xs) = atom)
    (hm : (Eq (h.At hp) ⋆ (atom ⋆ (ArrSet h (sweepVarsArrs.erase a) vs ⋆ R))) m) :
    VarsMem hp h (vs.set a xs) R m := by
  rw [VarsMem, ArrSet.extract (a := a) ha, hat, ArrSet.set_of_not_mem hne xs]; framecalc

private theorem vars_nlits_eq {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    (h.cur_vars <<< BitVec.signExtend 64 1#32).toNat = 2 * h.cur_vars.toNat := by
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  rw [show (h.cur_vars <<< BitVec.signExtend 64 1#32 : BitVec 64) = h.cur_vars <<< 1 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by omega)

private theorem vars_slim_eq {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    ((h.cur_vars <<< BitVec.signExtend 64 2#32) + 64#64).toNat = 4 * h.cur_vars.toNat + 64 := by
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hsh : (h.cur_vars <<< BitVec.signExtend 64 2#32 : BitVec 64).toNat =
      4 * h.cur_vars.toNat := by
    rw [show (h.cur_vars <<< BitVec.signExtend 64 2#32 : BitVec 64) = h.cur_vars <<< 2 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, hsh, show (64#64 : BitVec 64).toNat = 64 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem vars_bv32_shl1 {v : BitVec 32} {cv mv : Nat}
    (hv : v.toNat < cv) (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    (BitVec.setWidth 64 (v <<< 1#32)).toNat = 2 * v.toNat ∧
    (v <<< 1#32).toNat = 2 * v.toNat ∧
    ((v <<< 1#32) ||| 1#32).toNat = 2 * v.toNat + 1 ∧
    (BitVec.setWidth 64 v).toNat = v.toNat ∧ 2 * v.toNat + 1 < 2 * mv := by
  have hmx := hmv; unfold dimacsBound at hmx
  have hsh : (v <<< 1#32 : BitVec 32).toNat = 2 * v.toNat := by
    rw [show (v <<< 1#32 : BitVec 32) = v <<< 1 from rfl, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hor : ((v <<< 1#32) ||| 1#32 : BitVec 32).toNat = 2 * v.toNat + 1 := by
    rw [BitVec.toNat_or, hsh, show (1#32 : BitVec 32).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq; intro k; rcases k with _ | k
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (1 : Nat) / 2 = 0 by omega, show (2 * v.toNat + 1) / 2 = v.toNat by omega]
  exact ⟨by rw [BitVec.toNat_setWidth, hsh, Nat.mod_eq_of_lt (by omega)], hsh, hor,
    by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)], by omega⟩

private theorem vars_k6_bounds {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    (hk : SweepKittenHdr h hp) (hlens : ArrLensOk h sweepVarsArrs vs) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    L.Valid ∧ L.mv32.toNat = L.maxV ∧
    L.mv32 = (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ∧
    (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat = L.k6Base ∧
    1280 + 2 * L.mv32.toNat = L.k6Base ∧
    (11#64 : BitVec 64).toNat + (1280#32 + L.mv32 <<< 1).toNat < vs.scratch_buf.length ∧
    (24#64 : BitVec 64).toNat + (1280#32 + L.mv32 <<< 1).toNat < vs.scratch_buf.length ∧
    1280 + 2 * L.mv32.toNat + 11 < vs.scratch_buf.length ∧
    1280 + 2 * L.mv32.toNat + 24 < vs.scratch_buf.length := by
  intro L; have hL := sweep_layout_valid hk.scr_ge hk.toBounds.scratch_cap_lt
  have hmv_n := Proofs.Kitten.kittenLayout_mv32_toNat hL
  have hmv_le := (sweep_maxV_bounds hk.scr_ge).2.1
  obtain ⟨hk6, hk6'⟩ := classes_k6_base_toNat L hL hmv_le
  have hle32 := (classes_k6_scr_le h vs.scratch_buf.length 0 hk.scr_ge hk.toBounds.scratch_cap_lt
    (hlens .scratch_buf (by decide))).1
  have hmv_eq : L.mv32 = (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 := by
    exact BitVec.eq_of_toNat_eq (by
      rw [hmv_n, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hmax : L.maxV = kittenMaxVars h.scratch_cap.toNat := rfl
      rw [hmax] at hmv_le ⊢; omega)
  have hbase : 1280 + 2 * L.mv32.toNat = L.k6Base := by
    rw [hmv_n]; rfl
  refine ⟨hL, hmv_n, hmv_eq, hk6, hbase, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hk6'] at *
      have h1 : (11#64 : BitVec 64).toNat = 11 := rfl
      have h2 : (24#64 : BitVec 64).toNat = 24 := rfl
      dsimp only [L, KittenLayout.k6Base] at hle32 hbase ⊢; omega

/-! ## 3. Callee WP Wrappers -/

private theorem arrVals_set_get_self (vs : ArrVals) (a : ArrayFieldTag) :
    vs.set a (vs a) = vs :=
  ArrVals.ext fun b => by
    by_cases h : b = a
    · subst h; exact @ArrVals.get_set_self vs b (vs b)
    · exact @ArrVals.get_set_ne vs a b h (vs a)

private theorem arrVals_set_set_self (vs : ArrVals) (a : ArrayFieldTag)
    (x y : List (Val a.elemTy)) : (vs.set a x).set a y = vs.set a y :=
  ArrVals.ext fun b => by
    by_cases h : b = a
    · subst h
      exact (@ArrVals.get_set_self (vs.set b x) b y).trans (@ArrVals.get_set_self vs b y).symm
    · exact (@ArrVals.get_set_ne (vs.set a x) a b h y).trans
        ((@ArrVals.get_set_ne vs a b h x).trans (@ArrVals.get_set_ne vs a b h y).symm)

private theorem vars_denseProp_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hDP : Γ.Has "kissat_dense_propagate" densePropagateSpec) (hst : VarsState F0 F_cur hp h₀ h vs)
    (hm : VarsMem hp h vs R m) {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hk : ∀ ok h' vs' m', h'.cur_level = 0#64 → h.CfgEq h' → VarsState F0 F_cur hp h₀ h' vs' →
      (ok = true ↔ h'.inconsistent = 0#64) → (ok = false → F0.1.Unsat) →
      (∀ a, a ∉ densePropArrs → vs' a = vs a) → VarsMem hp h' vs' R m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (Arg.var hp, ()) k)
      m := by
  have hm_c := vars_carve densePropArrs densePropArrs_sub_sweepVars densePropArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDP
  refine ⟨h, F0.1, F_cur, vs, ArrSet h (sweepVarsArrs.filter (· ∉ densePropArrs)) vs ⋆ R,
    hst.khdr.toBounds.dense, arrLensOk_subset densePropArrs_sub_sweepVars hst.lens,
    hst.dw.witness.toLevel0 hst.dw.cur_level_zero, hst.dw.arena_nodup, hst.dw.dense_nz, hm_c,
    fun ok h' vs_s m' hfr' hb' hlen' hl0' hnd' _ hok1 hok0 hm' => ?_⟩
  let vs' := ArrVals.ofFn fun a => if a ∈ densePropArrs then vs_s a else vs a
  obtain ⟨hm_m', h_in, h_out⟩ := arrSet_merge_call densePropArrs_sub_sweepVars sweepVarsArrs_nodup
    densePropArrs_nodup hfr'.hdr.cfg (vs_sub := vs_s) (R := R) (m := m') (by framecalc)
  change VarsMem hp h' vs' R m' at hm_m'
  have hcfg : h.CfgEq h' := hfr'.hdr.cfg; have hcv : h'.cur_vars = h.cur_vars := hfr'.hdr.cur_vars
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hva : vs'.values = vs_s.values := h_in .values (by decide)
  have har : vs'.arena = vs_s.arena := h_in .arena (by decide)
  have hwv : vs'.watch_vec = vs_s.watch_vec := h_in .watch_vec (by decide)
  have hws : vs'.watch_stk = vs_s.watch_stk := h_in .watch_stk (by decide)
  have htr : vs'.trail = vs_s.trail := h_in .trail (by decide)
  have hlv : vs'.level = vs_s.level := h_in .level (by decide)
  have htp : vs'.trail_pos = vs_s.trail_pos := h_in .trail_pos (by decide)
  have hrs : vs'.reason = vs_s.reason := h_in .reason (by decide)
  exact hk ok h' vs' m' hl0'.cur_level_zero hcfg
    ⟨hst.fr.trans (sweepDenseFrame_of_denseProp hfr' hl0'.cur_level_zero), hcv.trans hst.cv_eq,
      hfr'.fuel ▸ hst.fl_le, sweepKittenHdr_of_frame hst.khdr
        (sweepHdrBounds_of_denseProp hst.khdr.toBounds hfr' hb') hcfg,
      sweepDenseInvW_of_denseProp { hl0' with
        arena := har ▸ hl0'.arena, watches := har ▸ hwv ▸ hws ▸ hl0'.watches
        trail_lits_lt := htr ▸ hl0'.trail_lits_lt, trail_vars_nodup := htr ▸ hl0'.trail_vars_nodup
        vals_domain := hva ▸ hl0'.vals_domain, vals_neg_iff := hva ▸ hl0'.vals_neg_iff
        trail_vals_true := hva ▸ htr ▸ hl0'.trail_vals_true
        vals_lvl_zero := hva ▸ hlv ▸ hl0'.vals_lvl_zero
        vals_level0_sound := hva ▸ hl0'.vals_level0_sound
        trail_pos_inv := htp ▸ htr ▸ hl0'.trail_pos_inv
        vals_level0_rsn_none := hva ▸ hrs ▸ hl0'.vals_level0_rsn_none
        srch_ok := har ▸ hl0'.srch_ok } (har ▸ hnd') (fun l hl => by
          rw [show vs'.lit_mark = vs.lit_mark from h_out .lit_mark (by decide)]
          exact hst.dw.lit_marks_clear l (hmv ▸ hl)) (hfr'.dense_mode ▸ hst.dw.dense_nz),
      arrLensOk_merge hcfg hst.lens (fun a ha => by
        rw [show vs' a = vs_s a from h_in a ha]; exact hlen' a ha) h_out,
      by rw [hcv, show vs'.tarjan_mark = vs.tarjan_mark from h_out .tarjan_mark (by decide)]
         exact hst.tmk,
      by rw [har]; exact hfr'.arena_refs.trans hst.refs,
      by rw [hmv, show vs'.glue_used = vs.glue_used from h_out .glue_used (by decide)]
         exact hst.slen⟩ hok1 (fun hf => (hok0 hf).1) h_out hm_m'

private theorem vars_count_occ_wp {Γ Q X F0 F_cur h vs hp R m}
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec) (hb : DenseHdrBounds h)
    (dw : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarsArrs vs)
    (lit : BitVec 32) (mo : BitVec 64) (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hm : VarsMem hp h vs R m) {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ dp : BitVec 64, VarsMem hp h vs R m → wp Γ Q X (k (dp, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences"
      (Arg.var hp, Arg.var lit, Arg.var mo, ()) k) m := by
  have hm' := hm; dsimp only [VarsMem] at hm'
  rw [ArrSet.extract (a := .watch_vec) (by decide),
    ArrSet.extract (a := .watch_stk) (by decide)] at hm'
  dsimp only [arrAtom] at hm'; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOcc
  refine ⟨h, vs.watch_vec, vs.watch_stk, _, occCountOk_of_layout hb hlit
    (hlens .watch_vec (by decide)) (hlens .watch_stk (by decide)) (vars_watch_layout dw),
    by framecalc using hm', fun r => hk r hm⟩

private theorem vars_trc_gu_upd {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    (trc' gu' : List (BitVec 32)) (htrc : trc'.length = 2 * h.max_vars.toNat)
    (hgu : gu'.length = 64)
    (hgu_o : ∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast → gu'[i]? = vs.glue_used[i]?) :
    let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
    VarsState F0 F_cur hp h₀ h vs' ∧ vs'.tarjan_reach = trc' ∧ vs'.glue_used = gu' ∧
    vs'.scratch_buf = vs.scratch_buf ∧ vs'.repr = vs.repr ∧ vs'.work_stk1 = vs.work_stk1 ∧
    vs'.work_stk2 = vs.work_stk2 ∧ (VarsHwm h vs → VarsHwm h vs') := by
  intro vs'
  have hst1 := vars_set_arr hst .tarjan_reach (Or.inr (Or.inr (Or.inl rfl))) htrc
  have h23 : gu'[swpGuSchedLen]? = vs.glue_used[swpGuSchedLen]? :=
    hgu_o swpGuSchedLen (by decide) (by decide) (by decide)
  have h33 : gu'[swpGuHwm]? = vs.glue_used[swpGuHwm]? :=
    hgu_o swpGuHwm (by decide) (by decide) (by decide)
  have hst2 := vars_set_gu hst1 hgu (by
    rw [h23]; exact hst.slen)
  have htrc_eq : vs'.tarjan_reach = trc' :=
    (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used .tarjan_reach (by decide) gu').trans
      (@ArrVals.get_set_self vs .tarjan_reach trc')
  have hgu_eq : vs'.glue_used = gu' :=
    @ArrVals.get_set_self (vs.set .tarjan_reach trc') .glue_used gu'
  have hsb_eq : vs'.scratch_buf = vs.scratch_buf :=
    (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used .scratch_buf (by decide) gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach .scratch_buf (by decide) trc')
  have hrp_eq : vs'.repr = vs.repr :=
    (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used .repr (by decide) gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach .repr (by decide) trc')
  have hws1_eq : vs'.work_stk1 = vs.work_stk1 :=
    (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used .work_stk1 (by decide) gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach .work_stk1 (by decide) trc')
  have hws2_eq : vs'.work_stk2 = vs.work_stk2 :=
    (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used .work_stk2 (by decide) gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach .work_stk2 (by decide) trc')
  refine ⟨hst2, htrc_eq, hgu_eq, hsb_eq, hrp_eq, hws1_eq, hws2_eq, fun hhwm => ?_⟩
  unfold VarsHwm at hhwm ⊢; rw [hgu_eq, hsb_eq, h33]; exact hhwm

private theorem vars_schedInner_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hSIn : Γ.Has "kissat_sweep_schedule_inner" sweepScheduleInnerSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hsok : SweepSchedOk h.cur_vars.toNat vs.glue_used vs.tarjan_reach)
    (v : BitVec 32) (hm : VarsMem hp h vs R m) {k : Tup Val [] → Expr Val Cont [i64]}
    (hk : ∀ vs' m', VarsState F0 F_cur hp h₀ h vs' → VarsHwm h vs' →
      SweepSchedOk h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach →
      vs'.repr = vs.repr → vs'.work_stk2 = vs.work_stk2 → VarsMem hp h vs' R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_sweep_schedule_inner"
      (Arg.var hp, Arg.var v, ()) k) m := by
  have hm_c := vars_carve sweepScheduleArrs sweepScheduleArrs_sub_sweepVars
    sweepScheduleArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSIn
  refine ⟨h, vs, ArrSet h (sweepVarsArrs.filter (· ∉ sweepScheduleArrs)) vs ⋆ R,
    hst.khdr.toBounds, arrLensOk_subset sweepScheduleArrs_sub_sweepVars hst.lens,
    hsok, hm_c, fun trc' gu' m' htrc hgu hgu_o hsok' hm' => ?_⟩
  let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
  have hout : ∀ a, a ∉ sweepScheduleArrs → vs' a = vs a := fun a ha => by
    have h1 : a ≠ .glue_used := fun he => ha (he ▸ by decide)
    have h2 : a ≠ .tarjan_reach := fun he => ha (he ▸ by decide)
    exact (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used a h1 gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach a h2 trc')
  have hm_m := vars_merge_eq sweepScheduleArrs_sub_sweepVars sweepScheduleArrs_nodup rfl hout hm'
  obtain ⟨hst', htrc_eq, hgu_eq, _, hrp_eq, _, hws2_eq, hhwm_f⟩ :=
    vars_trc_gu_upd hst trc' gu' htrc hgu hgu_o
  exact hk vs' m' hst' (hhwm_f hhwm) (by rw [hgu_eq, htrc_eq]; exact hsok') hrp_eq hws2_eq hm_m

private theorem vars_schedOuter_wp {Γ Q X F0 F_cur hp h₀ h vs nodes R m}
    (hSOut : Γ.Has "kissat_sweep_schedule_outer" sweepScheduleOuterSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (v : BitVec 32) (hnm : v.toNat < h.cur_vars.toNat → v.toNat ∉ nodes)
    (hm : VarsMem hp h vs R m) {k : Tup Val [] → Expr Val Cont [i64]}
    (hk : ∀ vs' m', VarsState F0 F_cur hp h₀ h vs' → VarsHwm h vs' →
      SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach
        (if v.toNat < h.cur_vars.toNat then v.toNat :: nodes else nodes) →
      vs'.work_stk1 = vs.work_stk1 → VarsMem hp h vs' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_sweep_schedule_outer"
      (Arg.var hp, Arg.var v, ()) k) m := by
  have hm_c := vars_carve sweepScheduleArrs sweepScheduleArrs_sub_sweepVars
    sweepScheduleArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSOut
  refine ⟨h, vs, nodes, ArrSet h (sweepVarsArrs.filter (· ∉ sweepScheduleArrs)) vs ⋆ R,
    hst.khdr.toBounds, arrLensOk_subset sweepScheduleArrs_sub_sweepVars hst.lens, hs, hnm, hm_c,
    fun trc' gu' m' htrc hgu hgu_o hs' hm' => ?_⟩
  let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
  have hout : ∀ a, a ∉ sweepScheduleArrs → vs' a = vs a := fun a ha => by
    have h1 : a ≠ .glue_used := fun he => ha (he ▸ by decide)
    have h2 : a ≠ .tarjan_reach := fun he => ha (he ▸ by decide)
    exact (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used a h1 gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach a h2 trc')
  have hm_m := vars_merge_eq sweepScheduleArrs_sub_sweepVars sweepScheduleArrs_nodup rfl hout hm'
  obtain ⟨hst', htrc_eq, hgu_eq, _, _, hws1_eq, _, hhwm_f⟩ :=
    vars_trc_gu_upd hst trc' gu' htrc hgu hgu_o
  exact hk vs' m' hst' (hhwm_f hhwm) (by rw [hgu_eq, htrc_eq]; exact hs') hws1_eq hm_m

private theorem vars_nextSched_wp {Γ Q X F0 F_cur hp h₀ h vs nodes R m}
    (hSN : Γ.Has "kissat_sweep_next_scheduled" sweepNextScheduledSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs R m) {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hk : ∀ r vs' m', VarsState F0 F_cur hp h₀ h vs' → VarsHwm h vs' →
      vs'.repr = vs.repr →
      ((r = 0xFFFFFFFF#32 ∧ nodes = [] ∧
          SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach []) ∨
        (r.toNat < h.cur_vars.toNat ∧ ∃ nodes', nodes = nodes' ++ [r.toNat] ∧
          SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes')) →
      VarsMem hp h vs' R m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i32]) "kissat_sweep_next_scheduled"
      (Arg.var hp, ()) k) m := by
  have hm_c := vars_carve sweepScheduleArrs sweepScheduleArrs_sub_sweepVars
    sweepScheduleArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSN
  refine ⟨h, vs, nodes, ArrSet h (sweepVarsArrs.filter (· ∉ sweepScheduleArrs)) vs ⋆ R,
    hst.khdr.toBounds, arrLensOk_subset sweepScheduleArrs_sub_sweepVars hst.lens, hs, hm_c,
    fun r trc' gu' m' htrc hgu hgu_o hpost hm' => ?_⟩
  let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
  have hout : ∀ a, a ∉ sweepScheduleArrs → vs' a = vs a := fun a ha => by
    have h1 : a ≠ .glue_used := fun he => ha (he ▸ by decide)
    have h2 : a ≠ .tarjan_reach := fun he => ha (he ▸ by decide)
    exact (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used a h1 gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach a h2 trc')
  have hm_m := vars_merge_eq sweepScheduleArrs_sub_sweepVars sweepScheduleArrs_nodup rfl hout hm'
  obtain ⟨hst', htrc_eq, hgu_eq, _, hrp_eq, _, _, hhwm_f⟩ :=
    vars_trc_gu_upd hst trc' gu' htrc hgu hgu_o
  exact hk r vs' m' hst' (hhwm_f hhwm) hrp_eq (by rw [hgu_eq, htrc_eq]; exact hpost) hm_m

private theorem vars_collectCands_wp {Γ Q X F0 F_cur hp h₀ h vs nodes R m}
    (hC : Γ.Has "kissat_sweep_collect_candidates" sweepCollectCandsSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs R m) {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hk : ∀ nc vs' m', VarsState F0 F_cur hp h₀ h vs' → VarsHwm h vs' →
      SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes →
      nc.toNat ≤ h.cur_vars.toNat →
      (∀ i < nc.toNat, (vs'.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) →
      (∀ i < nc.toNat, ∀ j < nc.toNat, i ≠ j → vs'.work_stk1[i]? ≠ vs'.work_stk1[j]?) →
      (∀ i < nc.toNat, (vs'.work_stk1[i]?.getD 0#32).toNat ∉ nodes) →
      VarsMem hp h vs' R m' → wp Γ Q X (k (nc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i32]) "kissat_sweep_collect_candidates"
      (Arg.var hp, ()) k) m := by
  have hm_c := vars_carve sweepCollectCandsArrs sweepCollectCandsArrs_sub_sweepVars
    sweepCollectCandsArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hC
  refine ⟨h, vs, ArrSet h (sweepVarsArrs.filter (· ∉ sweepCollectCandsArrs)) vs ⋆ R,
    hst.khdr.toBounds, arrLensOk_subset sweepCollectCandsArrs_sub_sweepVars hst.lens,
    vars_watch_layout hst.dw, hm_c,
    fun nc fl' wsrt' ws1' ws2' m' hfl hwsrt hws1 hws2 _ hnc hlt hnd hfresh hm' => ?_⟩
  let vs1 := vs.set .flags fl'
  let vs2 := vs1.set .wsort wsrt'
  let vs3 := vs2.set .work_stk1 ws1'
  let vs4 := vs3.set .work_stk2 ws2'
  have hget_ne (a : ArrayFieldTag) (h1 : a ≠ .flags) (h2 : a ≠ .wsort) (h3 : a ≠ .work_stk1)
      (h4 : a ≠ .work_stk2) : vs4 a = vs a :=
    (@ArrVals.get_set_ne vs3 .work_stk2 a h4 ws2').trans
      ((@ArrVals.get_set_ne vs2 .work_stk1 a h3 ws1').trans
        ((@ArrVals.get_set_ne vs1 .wsort a h2 wsrt').trans
          (@ArrVals.get_set_ne vs .flags a h1 fl')))
  have hout : ∀ a, a ∉ sweepCollectCandsArrs → vs4 a = vs a := fun a ha =>
    hget_ne a (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
      (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
  have hm_m := vars_merge_eq sweepCollectCandsArrs_sub_sweepVars sweepCollectCandsArrs_nodup rfl
    hout hm'
  have hst1 := vars_set_arr hst .flags (Or.inl rfl) hfl
  have hst2 := vars_set_arr hst1 .wsort (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    hwsrt
  have hst3 := vars_set_arr hst2 .work_stk1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hws1
  have hst4 := vars_set_arr hst3 .work_stk2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hws2
  have hgu4 : vs4.glue_used = vs.glue_used :=
    hget_ne .glue_used (by decide) (by decide) (by decide) (by decide)
  have htr4 : vs4.tarjan_reach = vs.tarjan_reach :=
    hget_ne .tarjan_reach (by decide) (by decide) (by decide) (by decide)
  have hsb4 : vs4.scratch_buf = vs.scratch_buf :=
    hget_ne .scratch_buf (by decide) (by decide) (by decide) (by decide)
  have hws1_4 : vs4.work_stk1 = ws1' :=
    (@ArrVals.get_set_ne vs3 .work_stk2 .work_stk1 (by decide) ws2').trans
      (@ArrVals.get_set_self vs2 .work_stk1 ws1')
  have hhwm4 : VarsHwm h vs4 := by dsimp only [VarsHwm] at hhwm ⊢; rw [hgu4, hsb4]; exact hhwm
  have hs4 : SweepSchedList h.cur_vars.toNat vs4.glue_used vs4.tarjan_reach nodes := by
    rw [hgu4, htr4]; exact hs
  have hcv_lt : h.cur_vars.toNat < 2 ^ 31 := by
    have h1 := hst.khdr.toBounds.dense.cur_vars_le
    have h2 := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at h2; omega
  refine hk nc vs4 m' hst4 hhwm4 hs4 hnc (by rw [hws1_4]; exact hlt) (by rw [hws1_4]; exact hnd)
    (fun i hi => ?_) hm_m
  rw [hws1_4]
  exact (sweepSchedList_not_mem_iff hcv_lt hs (hlt i hi)).mpr (hfresh i hi)

private theorem vars_sweepVar_wp {Γ Q X F0 F_cur hp h₀ h vs nodes R m}
    (hVar : Γ.Has "kissat_sweep_variable" sweepVarSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hrp : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (v : BitVec 32) (hv : v.toNat < h.cur_vars.toNat) (rem_t : BitVec 64)
    (hm : VarsMem hp h vs R m) {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ r h' vs' m', h.CfgEq h' → VarsState F0 F_cur hp h₀ h' vs' → VarsHwm h' vs' →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      SweepSchedList h'.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.1.Unsat) → VarsMem hp h' vs' R m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_variable"
      (Arg.var hp, Arg.var v, Arg.var rem_t, ()) k) m := by
  have hm_c := vars_carve sweepVarArrs sweepVarArrs_sub_sweepVars sweepVarArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVar
  refine ⟨h, F0.1, F_cur, vs, ArrSet h (sweepVarsArrs.filter (· ∉ sweepVarArrs)) vs ⋆ R,
    hst.khdr, hst.dw, arrLensOk_subset sweepVarArrs_sub_sweepVars
    hst.lens, hv, hst.tmk, hrp, hhwm, hm_c,
    fun r h' vs' m' hfr' hcv' hfl' hkh' hdw' hlen' hout' hrefs' htmk' hrp' hgu' hhwm' hr huns
      hm' => ?_⟩
  have hcfg : h.CfgEq h' := hfr'.hdr.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hm_m := vars_merge_eq sweepVarArrs_sub_sweepVars sweepVarArrs_nodup hcfg hout' hm'
  have htrc : vs'.tarjan_reach = vs.tarjan_reach := hout' .tarjan_reach (by decide)
  have hf6 : vs'.glue_used[swpGuFirst]? = vs.glue_used[swpGuFirst]? :=
    hgu' swpGuFirst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl7 : vs'.glue_used[swpGuLast]? = vs.glue_used[swpGuLast]? :=
    hgu' swpGuLast (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 : vs'.glue_used[swpGuSchedLen]? = vs.glue_used[swpGuSchedLen]? :=
    hgu' swpGuSchedLen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hst' : VarsState F0 F_cur hp h₀ h' vs' :=
    ⟨hst.fr.trans hfr', hcv'.trans hst.cv_eq, Nat.le_trans hfl' hst.fl_le, hkh', hdw',
      arrLensOk_merge hcfg hst.lens hlen' hout', htmk', hrefs'.trans hst.refs,
      by rw [h23, hmv]; exact hst.slen⟩
  have hs' : SweepSchedList h'.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes := by
    rw [hcv', htrc]; exact sweepSchedList_gu_eq hs hf6 hl7
  exact hk r h' vs' m' hcfg hst' hhwm' hrp' hs' hr huns hm_m

private theorem vars_congFind_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hrp : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (lit : BitVec 32) (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hm : VarsMem hp h vs R m)
    {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hk : ∀ rep vs' m', VarsState F0 F_cur hp h₀ h vs' →
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr →
      vs'.glue_used = vs.glue_used → vs'.tarjan_reach = vs.tarjan_reach →
      vs'.scratch_buf = vs.scratch_buf → vs'.work_stk2 = vs.work_stk2 →
      VarsMem hp h vs' R m' → wp Γ Q X (k (rep, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
      (Arg.var h.repr, Arg.var lit, ()) k) m := by
  have hm_rp := vars_ext .repr (by decide) (array _ _) rfl hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFind
  refine ⟨F_cur, 2 * h.cur_vars.toNat, vs.repr,
    Eq (h.At hp) ⋆ ArrSet h (sweepVarsArrs.erase .repr) vs ⋆ R,
    hrp, hlit, sep_cast hm_rp (by ac_rfl), fun rep rp' m' hlen' hrp' _ _ _ hm' => ?_⟩
  let vs' := vs.set .repr rp'
  have hst' := vars_set_arr hst .repr (Or.inr (Or.inl rfl)) (hlen'.trans hst.rp_len)
  have hm'' := vars_arr_reasm (hp := hp) (vs := vs) (R := R) .repr (by decide) (by decide) rp'
    (array (t := i32) h.repr rp') rfl (sep_cast hm' (by ac_rfl))
  exact hk rep vs' m' hst' (by rw [show vs'.repr = rp' from @ArrVals.get_set_self vs .repr rp']
                               exact hrp')
    (@ArrVals.get_set_ne vs .repr .glue_used (by decide) rp')
    (@ArrVals.get_set_ne vs .repr .tarjan_reach (by decide) rp')
    (@ArrVals.get_set_ne vs .repr .scratch_buf (by decide) rp')
    (@ArrVals.get_set_ne vs .repr .work_stk2 (by decide) rp') hm''

private theorem vars_clamp_wp {Γ Q X} (c0 : BitVec 32) {m : Mem 64}
    (k : Tup Val [i32] → Expr Val Cont [i64]) (hk : ∀ c, wp Γ Q X (k (c, ())) m) :
    wp Γ Q X (swVarsClampAst c0 k) m :=
  wp_join_state1 (fun x : BitVec 32 => x) (fun _ m' => m' = m)
    (fun _ c _ hm' => by subst hm'; rw [Blocks.get_here]; exact hk c)
    (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))

private theorem vars_clr_sweep32_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hst : VarsState F0 F_cur hp h₀ h vs) (v : BitVec 32) (hv : v.toNat < h.cur_vars.toNat)
    (hm : VarsMem hp h vs R m) (k : Expr Val Cont [i64])
    (hk : ∀ vs' m', VarsState F0 F_cur hp h₀ h vs' → vs'.glue_used = vs.glue_used →
      vs'.tarjan_reach = vs.tarjan_reach → vs'.scratch_buf = vs.scratch_buf →
      vs'.repr = vs.repr → VarsMem hp h vs' R m' → wp Γ Q X k m') :
    wp Γ Q X (swVarsClrSweep32Ast h.flags v k) m := by
  have hfl_len := hst.fl_len; have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hv_z : (BitVec.setWidth 64 v).toNat = v.toNat :=
    by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
  have hv_bd : (BitVec.setWidth 64 v).toNat < vs.flags.length := by rw [hv_z, hfl_len]; omega
  have hm_fl := vars_ext .flags (by decide) (array _ _) rfl hm; clear hm
  dsimp only [swVarsClrSweep32Ast, swOff4, swLoad32]; sym => fsteps_nogrp; ftactic =>
    rename_i fl' hfl' _ hm'
    have hlen' : fl'.length = h.max_vars.toNat := by rw [hfl']; exact List.length_set.trans hfl_len
    exact hk (vs.set .flags fl') _ (vars_set_arr hst .flags (Or.inl rfl) hlen')
      (@ArrVals.get_set_ne vs .flags .glue_used (by decide) fl')
      (@ArrVals.get_set_ne vs .flags .tarjan_reach (by decide) fl')
      (@ArrVals.get_set_ne vs .flags .scratch_buf (by decide) fl')
      (@ArrVals.get_set_ne vs .flags .repr (by decide) fl')
      (vars_arr_reasm .flags (by decide) (by decide) fl' (array (t := i32) h.flags fl') rfl hm')

private theorem vars_active_unasgn_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hst : VarsState F0 F_cur hp h₀ h vs) (v : BitVec 32) (hv : v.toNat < h.cur_vars.toNat)
    (hm : VarsMem hp h vs R m) (ky kn : Expr Val Cont [i64])
    (hy : wp Γ Q X ky m) (hn : wp Γ Q X kn m) :
    wp Γ Q X (swVarsActiveUnasgnAst h.flags h.values v ky kn) m := by
  have hfl_len := hst.fl_len; have hva_len := hst.va_len
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt
  obtain ⟨h2v, _, _, hvz, h2v_lt⟩ := vars_bv32_shl1 hv hcv hmx
  have hv_fl : (BitVec.setWidth 64 v).toNat < vs.flags.length := by rw [hvz, hfl_len]; omega
  have hv_va : (BitVec.setWidth 64 (v <<< 1#32)).toNat < vs.values.length := by
    rw [h2v, hva_len]; omega
  have hm_fl := vars_ext .flags (by decide) (array _ _) rfl hm
  dsimp only [swVarsActiveUnasgnAst, swVarsVal032Ast, swLoad32]
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hm_va := vars_ext .values (by decide) (array _ _) rfl hm
      sym =>
        fsteps_nogrp
        · ftactic => exact hy
        · ftactic => exact hn
    · ftactic => exact hn

/-! ## 4. Phase WP Proofs (Bottom-Up: Post -> EqSched -> MainLoop -> InitRepr -> Mark -> Collect ->
LoadSched -> InitSched) -/

private theorem vars_post_end_wp {Γ Q X F0 F_cur hp h₀ h vs swept_cnt R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    wp Γ Q X (swVarsPostEndAst h.glue_used h.cur_vars h.flags swept_cnt) m := by
  unfold swVarsPostEndAst
  have h_gu_set : ∀ {vs1 : ArrVals} {m1 : Mem 64} (hst1 : VarsState F0 F_cur hp h₀ h vs1)
      (idx : Nat) (hidx : idx < 64) (hne23 : idx ≠ swpGuSchedLen) (val : BitVec 32),
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used (vs1.glue_used.set idx val) ⋆
        ArrSet h (sweepVarsArrs.erase .glue_used) vs1 ⋆ swpSchedRegion h₀ ⋆ R) m1 →
      ∃ vs2, VarsState F0 F_cur hp h₀ h vs2 ∧ VarsMem hp h vs2 (swpSchedRegion h₀ ⋆ R) m1 := by
    intro vs1 m1 hst1 idx _ hne23 val hm1
    have hlen' : (vs1.glue_used.set idx val).length = 64 :=
      List.length_set.trans hst1.gu_len
    have hsl' : ((vs1.glue_used.set idx val)[swpGuSchedLen]?.getD 0#32).toNat ≤
        h.max_vars.toNat + 1 := by
      rw [List.getElem?_set_ne hne23]; exact hst1.slen
    exact ⟨vs1.set .glue_used (vs1.glue_used.set idx val), vars_set_gu hst1 hlen' hsl',
      vars_arr_reasm (hp := hp) (vs := vs1) .glue_used (by decide) (by decide) _
        (array (t := i32) h.glue_used _) rfl (sep_cast hm1 (by ac_rfl))⟩
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64) (fun x => (x.1, x.2, ()))
    (fun _ m1 => ∃ vs1, VarsState F0 F_cur hp h₀ h vs1 ∧
      VarsMem hp h vs1 (swpSchedRegion h₀ ⋆ R) m1) ?_ ?_
  · rintro _ ⟨_, inc_a⟩ m1 ⟨vs1, hst1, hm1⟩; rw [Blocks.get_here]; dsimp only
    refine wp_join0 (fun m2 => ∃ vs2, VarsState F0 F_cur hp h₀ h vs2 ∧
      VarsMem hp h vs2 (swpSchedRegion h₀ ⋆ R) m2) ?_ ?_
    · rintro _ m2 ⟨vs2, hst2, hm2⟩; rw [Blocks.get_here]
      have h32_bd := hst2.gu_lt (i := (32#64 : BitVec 64).toNat) (by decide)
      have hm2_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm2
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (fun x : BitVec 32 => x) (fun _ m3 => m3 = m2)
          (fun _ sw32 m3 hm3 => by
            subst hm3; rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic =>
              rename_i gu' hgu' _ hm'
              rw [hgu'] at hm'
              obtain ⟨vs3, hst3, hm3⟩ := h_gu_set hst2 32 (by decide) (by decide) sw32
                (sep_cast hm' (by ac_rfl))
              exact hst3.ret ctx.post ctx.geom 1#64 (Or.inl rfl) (fun h => by cases h) hm3)
          (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))
    · intro _ hJend
      have h29_bd := hst1.gu_lt (i := (29#64 : BitVec 64).toNat) (by decide)
      have hm1_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm1
      sym =>
        fsteps_nogrp
        · ftactic =>
          rename_i gu' hgu' _ hm'
          rw [hgu'] at hm'
          obtain ⟨vs2, hst2, hm2⟩ := h_gu_set hst1 29 (by decide) (by decide) 0#32
            (sep_cast hm' (by ac_rfl))
          refine wp_join0 (fun m3 => ∃ vs3, VarsState F0 F_cur hp h₀ h vs3 ∧
            VarsMem hp h vs3 (swpSchedRegion h₀ ⋆ R) m3)
            (fun _ m3 h3 => by rw [Blocks.get_here]; sym => (fstep; exact hJend m3 h3)) ?_
          intro _ hJg
          have h28_bd := hst2.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
          have hm2_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm2
          clear hm'
          sym =>
            fsteps_nogrp
            · ftactic =>
              rename_i gu2 hgu2 _ hm2'
              rw [hgu2] at hm2'
              exact h_gu_set hst2 28 (by decide) (by decide) _ (sep_cast hm2' (by ac_rfl))
            · ftactic => exact ⟨vs2, hst2, hm2⟩
        · ftactic =>
          rename_i gu' hgu' _ hm'
          rw [hgu'] at hm'
          exact h_gu_set hst1 29 (by decide) (by decide) 1#32 (sep_cast hm' (by ac_rfl))
  · intro _ hJia
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
      (fun iv => h.cur_vars.toNat - iv.toNat)
      (fun iv mp => iv.toNat ≤ h.cur_vars.toNat ∧ mp = m)
      (fun _ hJl => by sym => (fstep; exact hJl 0#64 m ⟨Nat.zero_le _, rfl⟩)) ?_
    rintro Jl iv mp ⟨hiv_le, rfl⟩ hJl; rw [Blocks.get_here]; dsimp only
    have hfl_len := hst.fl_len; have hcv := hst.khdr.toBounds.dense.cur_vars_le
    have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hiv_lt : iv.toNat < h.cur_vars.toNat := by assumption
        have hiv_fl : iv.toNat < vs.flags.length := by rw [hfl_len]; omega
        have hiv1 : (iv + 1).toNat = iv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm_fl := vars_ext .flags (by decide) (array _ _) rfl hm
        sym =>
          fsteps_nogrp
          · ftactic => exact hJia (iv, 0#64 + 1#64) mp ⟨vs, hst, hm⟩
          · ftactic => rw [hiv1]; omega
          · ftactic => exact ⟨by rw [hiv1]; omega, rfl⟩
      · ftactic => exact hJia (iv, 0#64) mp ⟨vs, hst, hm⟩

private theorem vars_post_wp {Γ Q X F0 F_cur hp h₀ h vs nodes swept_cnt R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    wp Γ Q X (swVarsPostAst hp h.glue_used h.cur_vars h.flags h.values
      (h.tarjan_reach + h.cur_vars * 4#64)
      (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) swept_cnt) m := by
  unfold swVarsPostAst
  have h6_bd := hst.gu_lt (i := 6) (by decide)
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hinc : h.inconsistent ≠ 0#64 := by assumption
      exact hst.ret ctx.post ctx.geom 20#64 (Or.inr rfl)
        (fun _ => hst.dw.witness.ext_sound.2 (hst.dw.witness.inconsistent_sound hinc)) hm
    · ftactic =>
      have hm_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm
      sym => fsteps_nogrp; ftactic =>
        clear hm_gu
        have hcfg0 := hst.fr.hdr.cfg
        have hcur_eq : vs.glue_used[6]'h6_bd = vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 := by
          unfold swpGuFirst; rw [List.getElem?_eq_getElem h6_bd]; rfl
        have hreg_h : (swpSchedRegion h ⋆ (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ R)) m := by
          rw [swpSchedRegion_cfgEq hcfg0]; exact sep_cast hm (by ac_rfl)
        obtain ⟨sched0, hsch0_len, hm_sc0⟩ := swpSched_unpack hst.khdr.toBounds hreg_h
        obtain ⟨_, hmv_le_sc, _, _⟩ := swpSched_ub_eq hst.khdr.toBounds
        have hcv_lt31 : h.cur_vars.toNat < 2 ^ 31 := by
          have h1 := hst.khdr.toBounds.dense.cur_vars_le
          have h2 := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at h2; omega
        have htr_len := hst.tr_len
        have hcv_le := hst.khdr.toBounds.dense.cur_vars_le
        have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
        refine wp_while_record_mem (ts := [i32, i32])
          (α := BitVec 32 × BitVec 32 × Nat × List (BitVec 32))
          (fun st => (st.1, st.2.1, ())) (fun st => nodes.length - st.2.2.1)
          (fun st mp => st.1.toNat ≤ h.max_vars.toNat + 1 ∧ VarsWalkCur nodes st.2.1 st.2.2.1 ∧
            st.2.2.2.length = swpSchedBytes h / 4 ∧
            VarsMem hp h vs (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
              st.2.2.2 ⋆ R) mp)
          (fun _ hJw => by
            sym =>
              fstep
              exact hJw (0#32, vs.glue_used[6]'h6_bd, 0, sched0) m
                ⟨Nat.zero_le _, hcur_eq.symm ▸ vars_walk_init hs, hsch0_len,
                  sep_cast hm_sc0 (by ac_rfl)⟩) ?_
        rintro Jw ⟨nsched, cur_s, k, sched⟩ mp ⟨hns_le, hwalk, hsch_len, hmp⟩ hJw
        rw [Blocks.get_here]; dsimp only at hns_le hwalk hsch_len hmp ⊢
        refine wp_join0 (fun m1 => ∃ sched', sched'.length = swpSchedBytes h / 4 ∧
          VarsMem hp h vs (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
            sched' ⋆ R) m1) ?_ ?_
        · rintro _ m1 ⟨sched', hsch'_len, hm1⟩; rw [Blocks.get_here]
          have hm1_reg : (swpSchedRegion h ⋆ (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ R)) m1 :=
            swpSched_pack hst.khdr.toBounds hsch'_len (by
              dsimp only [VarsMem] at hm1; exact sep_cast hm1 (by ac_rfl))
          rw [swpSchedRegion_cfgEq hcfg0] at hm1_reg
          have hm1_v : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m1 := by
            unfold VarsMem; exact sep_cast hm1_reg (by ac_rfl)
          have h23_bd := hst.gu_lt (i := (23#64 : BitVec 64).toNat) (by decide)
          have hm1_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm1_v
          sym => fsteps_nogrp; ftactic =>
            rename_i gu' hgu' _ hm'
            have hlen' : gu'.length = 64 := by rw [hgu']; exact List.length_set.trans hst.gu_len
            have hsl' : (gu'[swpGuSchedLen]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 := by
              rw [hgu']; unfold swpGuSchedLen
              rw [List.getElem?_set_self (by rw [hst.gu_len]; decide), Option.getD_some]
              exact hns_le
            have hst' := vars_set_gu hst hlen' hsl'
            have hm'' := vars_arr_reasm .glue_used (by decide) (by decide) gu'
              (array (t := i32) h.glue_used gu') rfl hm'
            exact vars_post_end_wp ctx hst' hm''
        · intro _ hJex
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hcur_ne : cur_s ≠ 0xFFFFFFFF#32 := by assumption
              obtain ⟨hk_lt, hcur_nat, hcur_lt, hwalk_nxt⟩ :=
                vars_walk_step hcv_lt31 hs hwalk hcur_ne
              have hns_z : (BitVec.setWidth 64 nsched).toNat = nsched.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans nsched.isLt (by decide))]
              have hns_le_mv : nsched.toNat ≤ h.max_vars.toNat := by
                have hle' : nsched.toNat % 2 ^ 64 ≤ h.max_vars.toNat := by assumption
                rwa [Nat.mod_eq_of_lt (Nat.lt_trans nsched.isLt (by decide))] at hle'
              have hns_bd : (BitVec.setWidth 64 nsched).toNat < sched.length := by
                rw [hns_z, hsch_len]; omega
              have hns1 : (nsched + 1).toNat = nsched.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hcur_z : (BitVec.setWidth 64 cur_s).toNat = cur_s.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans cur_s.isLt (by decide))]
              have htr_idx : h.cur_vars.toNat + (BitVec.setWidth 64 cur_s).toNat <
                  vs.tarjan_reach.length := by rw [hcur_z, htr_len]; omega
              have htr_idx' : h.cur_vars.toNat + cur_s.toNat < vs.tarjan_reach.length := by
                rw [htr_len]; omega
              have hmp_tr := vars_ext .tarjan_reach (by decide) (array _ _) rfl hmp
              sym => fsteps_nogrp; ftactic =>
                clear hmp_tr
                have hnxt_eq : vs.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]'htr_idx' =
                    vs.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]?.getD 0xFFFFFFFF#32 := by
                  rw [List.getElem?_eq_getElem htr_idx']; rfl
                refine wp_join_state1 (fun x : BitVec 32 => x)
                  (fun ns' m1 => ns'.toNat ≤ h.max_vars.toNat + 1 ∧ ∃ sched',
                    sched'.length = swpSchedBytes h / 4 ∧
                    VarsMem hp h vs (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
                      sched' ⋆ R) m1) ?_ ?_
                · rintro _ ns' m1 ⟨hns'_le, sched', hsch'_len, hm1⟩; rw [Blocks.get_here]
                  sym =>
                    fstep
                    exact hJw (ns', vs.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]'htr_idx',
                      k + 1, sched') m1 (by dsimp only; omega)
                      ⟨hns'_le, by dsimp only; rw [hnxt_eq]; exact hwalk_nxt, hsch'_len, hm1⟩
                · intro _ hJstep
                  refine vars_active_unasgn_wp hst cur_s hcur_lt hmp _ _ ?_ ?_
                  · sym => fsteps_nogrp; ftactic =>
                      rename_i sched' hsch' _ hm'
                      exact ⟨by rw [hns1]; omega, sched',
                        by rw [hsch']; exact List.length_set.trans hsch_len,
                        sep_cast hm' (by ac_rfl)⟩
                  · sym => (fstep; exact hJstep _ _ ⟨hns_le, sched, hsch_len, hmp⟩)
            · ftactic => exact ⟨sched, hsch_len, hmp⟩
            · ftactic => exact ⟨sched, hsch_len, hmp⟩

private theorem vars_eq_sched_wp {Γ Q X F0 F_cur hp h₀ h vs neq R R' m} {J_next : Cont []}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hrp : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hsok : SweepSchedOk h.cur_vars.toNat vs.glue_used vs.tarjan_reach)
    (hm : VarsMem hp h vs R' m)
    (hJn : ∀ vs' m', VarsState F0 F_cur hp h₀ h vs' → VarsHwm h vs' →
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr →
      SweepSchedOk h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach →
      VarsMem hp h vs' R' m' → J_next () m') :
    wp Γ Q X (swVarsEqSchedAst hp h.cur_vars h.flags h.values h.repr
      (h.cur_vars <<< BitVec.signExtend 64 1#32) h.work_stk2 neq J_next) m := by
  unfold swVarsEqSchedAst
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hnl := vars_nlits_eq hst
  refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × ArrVals) (fun st => (st.1, ()))
    (fun st => h.cur_vars.toNat - st.1.toNat)
    (fun st mp => st.1.toNat ≤ h.cur_vars.toNat ∧ VarsState F0 F_cur hp h₀ h st.2 ∧
      VarsHwm h st.2 ∧ CongReprInv F_cur (2 * h.cur_vars.toNat) st.2.repr ∧
      SweepSchedOk h.cur_vars.toNat st.2.glue_used st.2.tarjan_reach ∧ VarsMem hp h st.2 R' mp)
    (fun _ hJe => by sym => (fstep; exact hJe (0#32, vs) m ⟨Nat.zero_le _, hst, hhwm, hrp, hsok,
      hm⟩)) ?_
  rintro Je ⟨ei, st⟩ mp ⟨hei_le, hst_i, hhwm_i, hrp_i, hsok_i, hmp⟩ hJe
  rw [Blocks.get_here]; dsimp only at hei_le hst_i hhwm_i hrp_i hsok_i hmp ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hei_z : (BitVec.setWidth 64 ei).toNat = ei.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ei.isLt (by decide))]
      have hei_lt : ei.toNat < h.cur_vars.toNat := by
        have := ei.isLt; omega
      have hei1 : (ei + 1#32).toNat = ei.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      obtain ⟨h2ei, _, _, _, h2ei_lt⟩ :=
        vars_bv32_shl1 hei_lt hcv hst.khdr.toBounds.dense.max_vars_lt
      have hei_ws2 : (BitVec.setWidth 64 (ei <<< 1#32)).toNat < st.work_stk2.length := by
        rw [h2ei, hst_i.ws2_len]; omega
      have hmp_ws2 := vars_ext .work_stk2 (by decide) (array _ _) rfl hmp
      sym => fsteps_nogrp; ftactic =>
        clear hmp_ws2
        refine wp_join0 (fun m1 => ∃ st1, VarsState F0 F_cur hp h₀ h st1 ∧ VarsHwm h st1 ∧
          CongReprInv F_cur (2 * h.cur_vars.toNat) st1.repr ∧
          SweepSchedOk h.cur_vars.toNat st1.glue_used st1.tarjan_reach ∧ VarsMem hp h st1 R' m1)
          (fun _ m1 ⟨st1, hst1, hhwm1, hrp1, hsok1, hm1⟩ => by
            rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic =>
              exact hJe (ei + 1#32, st1) m1 (by dsimp only; rw [hei1]; omega)
                ⟨by rw [hei1]; omega, hst1, hhwm1, hrp1, hsok1, hm1⟩) ?_
        intro _ hJstep
        sym =>
          fsteps_nogrp
          · ftactic =>
            have h2ei_bd : 2 * ei.toNat < st.work_stk2.length := by rw [hst_i.ws2_len]; omega
            have hlit_lt : (st.work_stk2[2 * ei.toNat]'h2ei_bd).toNat < 2 * h.cur_vars.toNat := by
              have h' : (st.work_stk2[2 * ei.toNat]'h2ei_bd).toNat % 2 ^ 64 <
                  (h.cur_vars <<< BitVec.signExtend 64 1#32).toNat := by assumption
              rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hnl] at h'
              exact h'
            refine vars_congFind_wp ctx.find hst_i hrp_i _ hlit_lt hmp fun rep st1 m1 hst1 hrp1
              hgu1 htr1 hsb1 _ hm1 => ?_
            have hhwm1 : VarsHwm h st1 := by
              dsimp only [VarsHwm] at hhwm_i ⊢; rw [hgu1, hsb1]; exact hhwm_i
            have hsok1 : SweepSchedOk h.cur_vars.toNat st1.glue_used st1.tarjan_reach := by
              rw [hgu1, htr1]; exact hsok_i
            sym => fsteps_nogrp; ftactic =>
              refine wp_join0 (fun m2 => ∃ st2, VarsState F0 F_cur hp h₀ h st2 ∧ VarsHwm h st2 ∧
                CongReprInv F_cur (2 * h.cur_vars.toNat) st2.repr ∧
                SweepSchedOk h.cur_vars.toNat st2.glue_used st2.tarjan_reach ∧
                VarsMem hp h st2 R' m2)
                (fun _ m2 h2 => by rw [Blocks.get_here]; sym => (fstep; exact hJstep m2 h2)) ?_
              intro _ hJr
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hrv_lt : (rep >>> 1#32).toNat < h.cur_vars.toNat := by
                    have h' : (rep >>> 1#32).toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
                    rwa [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at h'
                  obtain ⟨h2rv, _, _, hrvz, h2rv_lt⟩ :=
                    vars_bv32_shl1 hrv_lt hcv hst1.khdr.toBounds.dense.max_vars_lt
                  have hrv_fl : (BitVec.setWidth 64 (rep >>> 1#32)).toNat < st1.flags.length := by
                    rw [hrvz, hst1.fl_len]; omega
                  have hrv_va : (BitVec.setWidth 64 ((rep >>> 1#32) <<< 1#32)).toNat <
                      st1.values.length := by rw [h2rv, hst1.va_len]; omega
                  have hm1_fl := vars_ext .flags (by decide) (array _ _) rfl hm1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      clear hm1_fl
                      have hm1_va := vars_ext .values (by decide) (array _ _) rfl hm1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          clear hm1_va
                          refine vars_schedInner_wp ctx.sIn hst1 hhwm1 hsok1 (rep >>> 1#32) hm1
                            fun st2 m2 hst2 hhwm2 hsok2 hrp2 _ hm2 => by
                              sym =>
                                fstep
                                exact hJr m2 ⟨st2, hst2, hhwm2, hrp2 ▸ hrp1, hsok2, hm2⟩
                        · ftactic => exact ⟨st1, hst1, hhwm1, hrp1, hsok1, hm1⟩
                    · ftactic => exact ⟨st1, hst1, hhwm1, hrp1, hsok1, hm1⟩
                · ftactic => exact ⟨st1, hst1, hhwm1, hrp1, hsok1, hm1⟩
          · ftactic => exact ⟨st, hst_i, hhwm_i, hrp_i, hsok_i, hmp⟩
    · ftactic => exact hJn st mp hst_i hhwm_i hrp_i hsok_i hmp
    · ftactic => exact hJn st mp hst_i hhwm_i hrp_i hsok_i hmp

private theorem vars_main_body_wp {Γ Q X F0 F_cur hp h₀ h vs nodes rt0 tot_ticks swept_cnt R m}
    {v : BitVec 32} {J_loop : Cont [i64, i64]}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hrp : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hv : v.toNat < h.cur_vars.toNat)
    (hsw_lt : swept_cnt.toNat < 4 * h.cur_vars.toNat + 64)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m)
    (hJl : ∀ tot' swc' h' vs' nodes' m', h.CfgEq h' → VarsState F0 F_cur hp h₀ h' vs' →
      VarsHwm h' vs' → CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      SweepSchedList h'.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes' →
      (swc' = swept_cnt ∧ nodes' = nodes ∨ swc'.toNat = swept_cnt.toNat + 1) →
      VarsMem hp h' vs' (swpSchedRegion h₀ ⋆ R) m' → J_loop (tot', swc', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsMainBodyAst hp h.cur_vars h.flags h.values h.repr
      (h.cur_vars <<< BitVec.signExtend 64 1#32)
      (h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64)
      h.work_stk2 rt0 tot_ticks swept_cnt v J_loop) m := by
  intro L; unfold swVarsMainBodyAst
  have hcv_le := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  obtain ⟨h2v, _, _, hvz, h2v_lt⟩ := vars_bv32_shl1 hv hcv_le hst.khdr.toBounds.dense.max_vars_lt
  refine vars_clr_sweep32_wp hst v hv hm _ fun vs1 m1 hst1 hgu1 htr1 hsb1 hrp1 hm1 => ?_
  have hhwm1 : VarsHwm h vs1 := by dsimp only [VarsHwm] at hhwm ⊢; rw [hgu1, hsb1]; exact hhwm
  have hrp1' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs1.repr := hrp1 ▸ hrp
  have hs1 : SweepSchedList h.cur_vars.toNat vs1.glue_used vs1.tarjan_reach nodes := by
    rw [hgu1, htr1]; exact hs
  have hv_fl : (BitVec.setWidth 64 v).toNat < vs1.flags.length := by rw [hvz, hst1.fl_len]; omega
  have hv_va : (BitVec.setWidth 64 (v <<< 1#32)).toNat < vs1.values.length := by
    rw [h2v, hst1.va_len]; omega
  have hm1_fl := vars_ext .flags (by decide) (array _ _) rfl hm1
  sym =>
    fsteps_nogrp
    · ftactic =>
      exact hJl tot_ticks swept_cnt h vs1 nodes m1 rfl hst1 hhwm1 hrp1' hs1
        (Or.inl ⟨rfl, rfl⟩) hm1
    · ftactic =>
      have hm1_va := vars_ext .values (by decide) (array _ _) rfl hm1
      sym =>
        fsteps_nogrp
        · ftactic =>
          exact hJl tot_ticks swept_cnt h vs1 nodes m1 rfl hst1 hhwm1 hrp1' hs1
            (Or.inl ⟨rfl, rfl⟩) hm1
        · ftactic =>
          obtain ⟨hL, hmv_n, _, hk6_z, hk6_nat, h11_bd, _, h11_bd', _⟩ :=
            vars_k6_bounds hst1.khdr hst1.lens
          have hswc1 : (swept_cnt + 1#64).toNat = swept_cnt.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hm1_scr := vars_ext .scratch_buf (by decide) (array _ _) rfl hm1
          clear hm1_va hm1_fl hm1
          sym => fsteps_nogrp; ftactic =>
            rename_i m2' scr2 hscr2 _ hm2'
            have hscr2_len : scr2.length = h.scratch_cap.toNat := by
              rw [hscr2]; exact List.length_set.trans (hst1.lens .scratch_buf (by decide))
            let vs2 := vs1.set .scratch_buf scr2
            have hst2 := vars_set_arr hst1 .scratch_buf
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hscr2_len
            have hgu2 : vs2.glue_used = vs1.glue_used :=
              @ArrVals.get_set_ne vs1 .scratch_buf .glue_used (by decide) scr2
            have htr2 : vs2.tarjan_reach = vs1.tarjan_reach :=
              @ArrVals.get_set_ne vs1 .scratch_buf .tarjan_reach (by decide) scr2
            have hrp2 : vs2.repr = vs1.repr :=
              @ArrVals.get_set_ne vs1 .scratch_buf .repr (by decide) scr2
            have hsb2 : vs2.scratch_buf = scr2 :=
              @ArrVals.get_set_self vs1 .scratch_buf scr2
            have hhwm2 : VarsHwm h vs2 := by
              dsimp only [VarsHwm] at hhwm1 ⊢; rw [hgu2, hsb2, hscr2, hk6_nat]
              exact kittenHwmClean_set_ticks hL (hk6_nat ▸ h11_bd') hhwm1 0#32
            have hs2 : SweepSchedList h.cur_vars.toNat vs2.glue_used vs2.tarjan_reach nodes := by
              rw [hgu2, htr2]; exact hs1
            have hm2 := vars_arr_reasm .scratch_buf (by decide) (by decide) scr2
              (array (t := i32) h.scratch_buf scr2) rfl hm2'
            refine wp_join_state1 (fun x : BitVec 64 => x) (fun _ mx => mx = m2') ?_
              (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))
            rintro _ rem_t _ rfl; rw [Blocks.get_here]
            refine vars_sweepVar_wp ctx.var hst2 hhwm2 (hrp2 ▸ hrp1') hs2 v hv rem_t hm2
              fun rv h3 vs3 m3 hcfg3 hst3 hhwm3 hrp3 hs3 hrv3 huns3 hm3 => ?_
            sym =>
              fsteps_nogrp
              · ftactic =>
                exact hst3.ret ctx.post ctx.geom 20#64 (Or.inr rfl)
                  (fun _ => huns3 (by assumption)) hm3
              · ftactic =>
                refine wp_join0 (fun m4 => ∃ h4 vs4, h.CfgEq h4 ∧
                  VarsState F0 F_cur hp h₀ h4 vs4 ∧ VarsHwm h4 vs4 ∧
                  CongReprInv F_cur (2 * h4.cur_vars.toNat) vs4.repr ∧
                  SweepSchedList h4.cur_vars.toNat vs4.glue_used vs4.tarjan_reach nodes ∧
                  VarsMem hp h4 vs4 (swpSchedRegion h₀ ⋆ R) m4) ?_ ?_
                · rintro _ m4 ⟨h4, vs4, hcfg4, hst4, hhwm4, hrp4, hs4, hm4⟩; rw [Blocks.get_here]
                  have hsc4 : h4.scratch_cap = h.scratch_cap :=
                    congrArg FullHdrCfg.scratch_cap hcfg4
                  have hsb4_p : h4.scratch_buf = h.scratch_buf :=
                    congrArg FullHdrCfg.scratch_buf hcfg4
                  have hcv4 : h4.cur_vars = h.cur_vars := hst4.cv_eq.trans hst.cv_eq.symm
                  have hfl4_p : h4.flags = h.flags := congrArg FullHdrCfg.flags hcfg4
                  have hva4_p : h4.values = h.values := congrArg FullHdrCfg.values hcfg4
                  have hrp4_p : h4.repr = h.repr := congrArg FullHdrCfg.repr hcfg4
                  have hws4_p : h4.work_stk2 = h.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfg4
                  obtain ⟨_, hmv4_n, _, _, _, h11_4, h24_4, h11_4', h24_4'⟩ :=
                    vars_k6_bounds hst4.khdr hst4.lens
                  have h11_bd4 : 1280 + 2 * L.mv32.toNat + 11 < vs4.scratch_buf.length := by
                    dsimp only [L]; rw [← hsc4]; exact h11_4'
                  have h24_bd4 : 1280 + 2 * L.mv32.toNat + 24 < vs4.scratch_buf.length := by
                    dsimp only [L]; rw [← hsc4]; exact h24_4'
                  have hm4_scr := vars_ext .scratch_buf (by decide) (array _ _) rfl hm4
                  rw [hsb4_p] at hm4_scr
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_join0 (fun m5 => ∃ vs5, VarsState F0 F_cur hp h₀ h4 vs5 ∧
                      VarsHwm h4 vs5 ∧ CongReprInv F_cur (2 * h4.cur_vars.toNat) vs5.repr ∧
                      SweepSchedOk h4.cur_vars.toNat vs5.glue_used vs5.tarjan_reach ∧
                      VarsMem hp h4 vs5 (swpSchedRegion h₀ ⋆ R) m5) ?_ ?_
                    · rintro _ m5 ⟨vs5, hst5, hhwm5, hrp5, ⟨nodes5, hs5⟩, hm5⟩
                      rw [Blocks.get_here]
                      sym =>
                        fstep
                        exact hJl _ (swept_cnt + 1#64) h4 vs5 nodes5 m5 hcfg4 hst5 hhwm5 hrp5 hs5
                          (Or.inr hswc1) hm5
                    · intro _ hJnext
                      clear hm4_scr
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hm4_scr2 := vars_ext .scratch_buf (by decide) (array _ _) rfl hm4
                          rw [hsb4_p] at hm4_scr2
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_expr_eq (by rw [hcv4, hfl4_p, hva4_p, hrp4_p, hws4_p])
                              (vars_eq_sched_wp ctx hst4 hhwm4 hrp4 ⟨nodes, hs4⟩ hm4
                                fun vs5 m5 hst5 hhwm5 hrp5 hsok5 hm5 =>
                                  hJnext m5 ⟨vs5, hst5, hhwm5, hrp5, hsok5, hm5⟩)
                        · ftactic => exact ⟨vs4, hst4, hhwm4, hrp4, ⟨nodes, hs4⟩, hm4⟩
                · intro _ hJdp
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      refine vars_denseProp_wp ctx.dp hst3 hm3 fun ok h4 vs4 m4 _ hcfg4 hst4 _
                        hok0 hout4 hm4 => ?_
                      have hsc4 : h4.scratch_cap = h3.scratch_cap :=
                        congrArg FullHdrCfg.scratch_cap hcfg4
                      have hcv4 : h4.cur_vars = h3.cur_vars := hst4.cv_eq.trans hst3.cv_eq.symm
                      have hgu4 : vs4.glue_used = vs3.glue_used := hout4 .glue_used (by decide)
                      have hsb4 : vs4.scratch_buf = vs3.scratch_buf :=
                        hout4 .scratch_buf (by decide)
                      have htr4 : vs4.tarjan_reach = vs3.tarjan_reach :=
                        hout4 .tarjan_reach (by decide)
                      have hrp4 : vs4.repr = vs3.repr := hout4 .repr (by decide)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          refine ⟨h4, vs4, hcfg4.trans hcfg3, hst4, ?_, ?_, ?_, hm4⟩
                          · rw [hsc4, hgu4, hsb4]; exact hhwm3
                          · rw [hcv4, hrp4]; exact hrp3
                          · rw [hcv4, hgu4, htr4]; exact hs3
                        · ftactic =>
                          exact hst4.ret ctx.post ctx.geom 20#64 (Or.inr rfl)
                            (fun _ => hok0 (by cases ok <;> first | rfl | contradiction |
                              exact absurd rfl (by assumption))) hm4
                    · ftactic => exact ⟨h3, vs3, hcfg3, hst3, hhwm3, hrp3, hs3, hm3⟩

private theorem vars_main_loop_wp {Γ Q X F0 F_cur hp h₀ h vs nodes rt0 R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hrp : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsMainLoopAst hp h.glue_used h.cur_vars h.flags h.values
      (h.tarjan_reach + h.cur_vars * 4#64) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
      h.repr (h.cur_vars <<< BitVec.signExtend 64 1#32)
      (h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64)
      h.work_stk2 rt0) m := by
  intro L; unfold swVarsMainLoopAst
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64) (fun x => (x.1, x.2, ()))
    (fun _ m1 => ∃ h1 vs1 nodes1, h.CfgEq h1 ∧ VarsState F0 F_cur hp h₀ h1 vs1 ∧
      SweepSchedList h1.cur_vars.toNat vs1.glue_used vs1.tarjan_reach nodes1 ∧
      VarsMem hp h1 vs1 (swpSchedRegion h₀ ⋆ R) m1) ?_ ?_
  · rintro _ ⟨_, swc⟩ m1 ⟨h1, vs1, nodes1, hcfg1, hst1, hs1, hm1⟩; rw [Blocks.get_here]; dsimp only
    have hgu1 : h1.glue_used = h.glue_used := congrArg FullHdrCfg.glue_used hcfg1
    have hcv1 : h1.cur_vars = h.cur_vars := hst1.cv_eq.trans hst.cv_eq.symm
    have hfl1 : h1.flags = h.flags := congrArg FullHdrCfg.flags hcfg1
    have hva1 : h1.values = h.values := congrArg FullHdrCfg.values hcfg1
    have htr1 : h1.tarjan_reach = h.tarjan_reach := congrArg FullHdrCfg.tarjan_reach hcfg1
    have har1 : h1.arena = h.arena := congrArg FullHdrCfg.arena hcfg1
    have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg1
    have hsb_eq : swpSchedBytes h1 = swpSchedBytes h := by unfold swpSchedBytes; rw [hmv1]
    exact wp_expr_eq (by rw [hgu1, hcv1, hfl1, hva1, htr1, har1, hsb_eq])
      (vars_post_wp ctx hst1 hs1 hm1)
  · intro _ hJp
    let lim := 4 * h.cur_vars.toNat + 64
    refine wp_while_record_mem (ts := [i64, i64])
      (α := BitVec 64 × BitVec 64 × FullHdr × ArrVals × List Nat)
      (fun st => (st.1, st.2.1, ()))
      (fun st => (lim - st.2.1.toNat) * (h.cur_vars.toNat + 1) + st.2.2.2.2.length)
      (fun st mp => st.2.1.toNat ≤ lim ∧ h.CfgEq st.2.2.1 ∧
        VarsState F0 F_cur hp h₀ st.2.2.1 st.2.2.2.1 ∧ VarsHwm st.2.2.1 st.2.2.2.1 ∧
        CongReprInv F_cur (2 * st.2.2.1.cur_vars.toNat) st.2.2.2.1.repr ∧
        SweepSchedList st.2.2.1.cur_vars.toNat st.2.2.2.1.glue_used st.2.2.2.1.tarjan_reach
          st.2.2.2.2 ∧ VarsMem hp st.2.2.1 st.2.2.2.1 (swpSchedRegion h₀ ⋆ R) mp)
      (fun _ hJl => by
        sym =>
          fstep
          exact hJl (0#64, 0#64, h, vs, nodes) m ⟨Nat.zero_le _, rfl, hst, hhwm, hrp, hs, hm⟩) ?_
    rintro Jl ⟨tot, swc, hi, vi, ni⟩ mp ⟨hswc_le, hcfgi, hsti, hhwmi, hrpi, hsi, hmpi⟩ hJl
    rw [Blocks.get_here]; dsimp only at hswc_le hcfgi hsti hhwmi hrpi hsi hmpi ⊢
    have hgui : hi.glue_used = h.glue_used := congrArg FullHdrCfg.glue_used hcfgi
    have hcvi : hi.cur_vars = h.cur_vars := hsti.cv_eq.trans hst.cv_eq.symm
    have hfli : hi.flags = h.flags := congrArg FullHdrCfg.flags hcfgi
    have hvai : hi.values = h.values := congrArg FullHdrCfg.values hcfgi
    have hrpi_p : hi.repr = h.repr := congrArg FullHdrCfg.repr hcfgi
    have hsbi_p : hi.scratch_buf = h.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfgi
    have hsci_p : hi.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfgi
    have hws2i_p : hi.work_stk2 = h.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfgi
    have h7_bd := hsti.gu_lt (i := (7#64 : BitVec 64).toNat) (by decide)
    have hmpi_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmpi
    rw [hgui] at hmpi_gu
    have hslim := vars_slim_eq hsti
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hswc_lt : swc.toNat < lim := by
          have h' : swc.toNat < ((h.cur_vars <<< BitVec.signExtend 64 2#32) + 64#64).toNat := by
            assumption
          rw [← hcvi, hslim, hcvi] at h'; exact h'
        clear hmpi_gu
        sym =>
          fsteps_nogrp
          · ftactic =>
            refine vars_nextSched_wp ctx.sNext hsti hhwmi hsi hmpi
              fun v vi1 m1 hst1 hhwm1 hrp1 hpost1 hm1 => ?_
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hv_ff : v = 0xFFFFFFFF#32 := by assumption
                rcases hpost1 with ⟨_, _, hs1⟩ | ⟨hv_lt, _⟩
                · exact hJp (tot, swc) m1 ⟨hi, vi1, [], hcfgi, hst1, hs1, hm1⟩
                · have hcv1 := hst1.khdr.toBounds.dense.cur_vars_le
                  have hmx1 := hst1.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx1
                  rw [hv_ff] at hv_lt
                  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
                  omega
              · ftactic =>
                have hv_ne : v ≠ 0xFFFFFFFF#32 := by assumption
                rcases hpost1 with ⟨hv_ff, _, _⟩ | ⟨hv_lt, nodes', hni_eq, hs1⟩
                · exact absurd hv_ff hv_ne
                · have hlen_lt : nodes'.length < ni.length := by rw [hni_eq]; simp
                  refine wp_expr_eq (by dsimp only [L]; rw [hcvi, hfli, hvai, hrpi_p, hsbi_p,
                      hsci_p, hws2i_p])
                    (vars_main_body_wp ctx hst1 hhwm1 (hrp1 ▸ hrpi) hs1 hv_lt
                      (by rw [hcvi]; exact hswc_lt)
                      hm1 fun tot' swc' h' vs' nodes'2 m' hcfg' hst' hhwm' hrp' hs' hmeas
                        hm' => ?_)
                  have hcv' : h'.cur_vars = h.cur_vars := hst'.cv_eq.trans hst.cv_eq.symm
                  have hmeas_lt : (lim - swc'.toNat) * (h.cur_vars.toNat + 1) + nodes'2.length <
                      (lim - swc.toNat) * (h.cur_vars.toNat + 1) + ni.length ∧
                        swc'.toNat ≤ lim := by
                    rcases hmeas with ⟨rfl, rfl⟩ | hinc
                    · exact ⟨by omega, hswc_le⟩
                    · have hlen_le : nodes'2.length ≤ h.cur_vars.toNat := by
                        rw [← hcv']; exact sweepSchedList_len_le hs'
                      have hmul : (lim - (swc.toNat + 1)) * (h.cur_vars.toNat + 1) +
                          (h.cur_vars.toNat + 1) = (lim - swc.toNat) * (h.cur_vars.toNat + 1) := by
                        have hsub : lim - swc.toNat = (lim - (swc.toNat + 1)) + 1 := by omega
                        rw [hsub, Nat.add_mul, Nat.one_mul]
                      exact ⟨by rw [hinc]; omega, by omega⟩
                  exact hJl (tot', swc', h', vs', nodes'2) m' hmeas_lt.1
                    ⟨hmeas_lt.2, FullHdr.CfgEq.trans hcfgi hcfg', hst', hhwm', hrp', hs', hm'⟩
          · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
          · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
          · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
      · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
      · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
      · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩

private theorem vars_init_repr_wp {Γ Q X F0 F_cur hp h₀ h vs nodes tlim R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsInitReprAst hp tlim h.glue_used h.cur_vars h.flags h.values
      (h.tarjan_reach + h.cur_vars * 4#64) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
      L.mv32) m := by
  intro L; unfold swVarsInitReprAst
  have hnl := vars_nlits_eq hst
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
      (fun st => (st.1, ()))
      (fun st => 2 * h.cur_vars.toNat - st.1.toNat)
      (fun st mp => st.1.toNat ≤ 2 * h.cur_vars.toNat ∧ st.2.length = 2 * h.max_vars.toNat ∧
        (∀ j < st.1.toNat, st.2[j]?.getD 0#32 = BitVec.ofNat 32 j) ∧
        VarsMem hp h (vs.set .repr st.2) (swpSchedRegion h₀ ⋆ R) mp)
      (fun _ hJl => by
        sym =>
          fstep
          exact hJl (0#64, vs.repr) m ⟨Nat.zero_le _, hst.rp_len,
            fun _ hj => by dsimp only at hj; simp only [BitVec.toNat_ofNat] at hj; omega, by
              dsimp only; rw [show vs.set .repr vs.repr = vs from arrVals_set_get_self vs .repr]
              exact hm⟩) ?_
    rintro Jl ⟨ri, rp⟩ mp ⟨hri_le, hrp_len, hid, hmp⟩ hJl
    rw [Blocks.get_here]; dsimp only at hri_le hrp_len hid hmp ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hri_lt : ri.toNat < 2 * h.cur_vars.toNat := by
          have h' : ri.toNat < (h.cur_vars <<< BitVec.signExtend 64 1#32).toNat := by assumption
          omega
        have hri_bd : ri.toNat < rp.length := by rw [hrp_len]; omega
        have hri1 : (ri + 1#64).toNat = ri.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hmp_rp := vars_ext .repr (by decide) (array _ _) rfl hmp
        rw [show (vs.set .repr rp).repr = rp from @ArrVals.get_set_self vs .repr rp] at hmp_rp
        sym => fsteps_nogrp; ftactic =>
          rename_i m' rp' hrp' _ hm'
          have hrp'_len : rp'.length = 2 * h.max_vars.toNat := by
            rw [hrp']; exact List.length_set.trans hrp_len
          have hmp' : VarsMem hp h (vs.set .repr rp') (swpSchedRegion h₀ ⋆ R) m' := by
            have h1 := vars_arr_reasm (vs := vs.set .repr rp) .repr (by decide) (by decide) rp'
              (array (t := i32) h.repr rp') rfl hm'
            rwa [arrVals_set_set_self vs .repr rp rp'] at h1
          exact hJl (ri + 1#64, rp') m' (by dsimp only; rw [hri1]; omega)
            ⟨by rw [hri1]; omega, hrp'_len, fun j hj => by
              dsimp only at hj; rw [hri1] at hj; rw [hrp']
              by_cases hjr : j = ri.toNat
              · subst hjr; rw [List.getElem?_set_self hri_bd, Option.getD_some]
                exact BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              · rw [List.getElem?_set_ne (Ne.symm hjr)]; exact hid j (by omega), hmp'⟩
      · ftactic =>
        have hri_eq : ri.toNat = 2 * h.cur_vars.toNat := by
          have h' : ¬ (ri.toNat < (h.cur_vars <<< BitVec.signExtend 64 1#32).toNat) := by assumption
          rw [hnl] at h'; omega
        let vs' := vs.set .repr rp
        have hst' := vars_set_arr hst .repr (Or.inr (Or.inl rfl)) hrp_len
        have hgu' : vs'.glue_used = vs.glue_used :=
          @ArrVals.get_set_ne vs .repr .glue_used (by decide) rp
        have htr' : vs'.tarjan_reach = vs.tarjan_reach :=
          @ArrVals.get_set_ne vs .repr .tarjan_reach (by decide) rp
        have hsb' : vs'.scratch_buf = vs.scratch_buf :=
          @ArrVals.get_set_ne vs .repr .scratch_buf (by decide) rp
        have hhwm' : VarsHwm h vs' := by
          dsimp only [VarsHwm] at hhwm ⊢; rw [hgu', hsb']; exact hhwm
        have hs' : SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes := by
          rw [hgu', htr']; exact hs
        have hrp_inv : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
          rw [show vs'.repr = rp from @ArrVals.get_set_self vs .repr rp]
          exact congReprInv_init_id F_cur (2 * h.cur_vars.toNat) rp (by rw [hrp_len]; omega)
            (by omega) (fun j hj => hid j (by omega))
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (fun x : BitVec 64 => x) (fun _ mx => mx = mp) ?_
            (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))
          rintro _ rt0 _ rfl; rw [Blocks.get_here]
          exact vars_main_loop_wp ctx hst' hhwm' hrp_inv hs' hmp

private theorem vars_mark_inc_wp {Γ Q X F0 F_cur hp h₀ h vs nodes tlim R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsMarkIncAst hp tlim h.glue_used h.cur_vars h.flags h.values
      (h.tarjan_reach + h.cur_vars * 4#64) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
      L.mv32) m := by
  intro L; unfold swVarsMarkIncAst
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv_lt31 : h.cur_vars.toNat < 2 ^ 31 := by omega
  have htr_len := hst.tr_len
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64) (fun x => (x.1, x.2, ()))
    (fun _ m1 => m1 = m) ?_ ?_
  · rintro _ ⟨inc_c, _⟩ _ rfl; rw [Blocks.get_here]; dsimp only
    refine wp_join0 (fun m2 => ∃ vs2, VarsState F0 F_cur hp h₀ h vs2 ∧ VarsHwm h vs2 ∧
      SweepSchedList h.cur_vars.toNat vs2.glue_used vs2.tarjan_reach nodes ∧
      VarsMem hp h vs2 (swpSchedRegion h₀ ⋆ R) m2)
      (fun _ m2 ⟨vs2, hst2, hhwm2, hs2, hm2⟩ => by
        rw [Blocks.get_here]; exact vars_init_repr_wp ctx hst2 hhwm2 hs2 hm2) ?_
    intro _ hJafter
    sym =>
      fsteps_nogrp
      · ftactic =>
        refine wp_join0 (fun m2 => ∃ vs2, VarsState F0 F_cur hp h₀ h vs2 ∧ VarsHwm h vs2 ∧
          SweepSchedList h.cur_vars.toNat vs2.glue_used vs2.tarjan_reach nodes ∧
          VarsMem hp h vs2 (swpSchedRegion h₀ ⋆ R) m2) ?_ ?_
        · rintro _ m2 ⟨vs2, hst2, hhwm2, hs2, hm2⟩; rw [Blocks.get_here]
          have h6_bd := hst2.gu_lt (i := 6) (by decide)
          have hm2_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm2
          sym => fsteps_nogrp; ftactic =>
            clear hm2_gu
            have hcur_eq : vs2.glue_used[6]'h6_bd =
                vs2.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 := by
              unfold swpGuFirst; rw [List.getElem?_eq_getElem h6_bd]; rfl
            refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × Nat × ArrVals)
              (fun st => (st.1, ())) (fun st => nodes.length - st.2.1)
              (fun st mp => VarsWalkCur nodes st.1 st.2.1 ∧ VarsState F0 F_cur hp h₀ h st.2.2 ∧
                VarsHwm h st.2.2 ∧
                SweepSchedList h.cur_vars.toNat st.2.2.glue_used st.2.2.tarjan_reach nodes ∧
                VarsMem hp h st.2.2 (swpSchedRegion h₀ ⋆ R) mp)
              (fun _ hJw => by
                sym =>
                  fstep
                  exact hJw (vs2.glue_used[6]'h6_bd, 0, vs2) m2
                    ⟨hcur_eq.symm ▸ vars_walk_init hs2, hst2, hhwm2, hs2, hm2⟩) ?_
            rintro Jw ⟨cur_s, k, vsk⟩ mp ⟨hwalk, hstk, hhwmk, hsk, hmpk⟩ hJw
            rw [Blocks.get_here]; dsimp only at hwalk hstk hhwmk hsk hmpk ⊢
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hcur_ne : cur_s ≠ 0xFFFFFFFF#32 := by assumption
                obtain ⟨hk_lt, hcur_nat, hcur_lt, hwalk_nxt⟩ :=
                  vars_walk_step hcv_lt31 hsk hwalk hcur_ne
                have hcur_z : (BitVec.setWidth 64 cur_s).toNat = cur_s.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans cur_s.isLt (by decide))]
                have htr_idx : h.cur_vars.toNat + (BitVec.setWidth 64 cur_s).toNat <
                    vsk.tarjan_reach.length := by rw [hcur_z, hstk.tr_len]; omega
                have htr_idx' : h.cur_vars.toNat + cur_s.toNat < vsk.tarjan_reach.length := by
                  rw [hstk.tr_len]; omega
                have hfl_idx : (BitVec.setWidth 64 cur_s).toNat < vsk.flags.length := by
                  rw [hcur_z, hstk.fl_len]; omega
                have hmp_tr := vars_ext .tarjan_reach (by decide) (array _ _) rfl hmpk
                sym => fsteps_nogrp; ftactic =>
                  clear hmp_tr
                  have hnxt_eq : vsk.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]'htr_idx' =
                      vsk.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]?.getD 0xFFFFFFFF#32 := by
                    rw [List.getElem?_eq_getElem htr_idx']; rfl
                  have hmp_fl := vars_ext .flags (by decide) (array _ _) rfl hmpk
                  sym => fsteps_nogrp; ftactic =>
                    rename_i fl' hfl' _ hm'
                    have hfl'_len : fl'.length = h.max_vars.toNat := by
                      rw [hfl']; exact List.length_set.trans hstk.fl_len
                    let vsk' := vsk.set .flags fl'
                    have hstk' := vars_set_arr hstk .flags (Or.inl rfl) hfl'_len
                    have hguk : vsk'.glue_used = vsk.glue_used :=
                      @ArrVals.get_set_ne vsk .flags .glue_used (by decide) fl'
                    have htrk : vsk'.tarjan_reach = vsk.tarjan_reach :=
                      @ArrVals.get_set_ne vsk .flags .tarjan_reach (by decide) fl'
                    have hsbk : vsk'.scratch_buf = vsk.scratch_buf :=
                      @ArrVals.get_set_ne vsk .flags .scratch_buf (by decide) fl'
                    have hhwmk' : VarsHwm h vsk' := by
                      dsimp only [VarsHwm] at hhwmk ⊢; rw [hguk, hsbk]; exact hhwmk
                    have hsk' : SweepSchedList h.cur_vars.toNat vsk'.glue_used vsk'.tarjan_reach
                        nodes := by rw [hguk, htrk]; exact hsk
                    have hmpk' := vars_arr_reasm .flags (by decide) (by decide) fl'
                      (array (t := i32) h.flags fl') rfl hm'
                    exact hJw (vsk.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]'htr_idx',
                      k + 1, vsk') _ (by dsimp only; omega)
                      ⟨by dsimp only; rw [hnxt_eq]; exact hwalk_nxt, hstk', hhwmk', hsk', hmpk'⟩
              · ftactic =>
                have h29_bd := hstk.gu_lt (i := (29#64 : BitVec 64).toNat) (by decide)
                have hmp_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmpk
                sym => fsteps_nogrp; ftactic =>
                  rename_i gu' hgu' _ hm'
                  have hlen' : gu'.length = 64 := by
                    rw [hgu']; exact List.length_set.trans hstk.gu_len
                  have hst' := vars_set_gu hstk hlen' (by
                    rw [hgu', List.getElem?_set_ne (by decide)]; exact hstk.slen)
                  have hgu_s : (vsk.set .glue_used gu').glue_used = gu' :=
                    @ArrVals.get_set_self vsk .glue_used gu'
                  have htr_s : (vsk.set .glue_used gu').tarjan_reach = vsk.tarjan_reach :=
                    @ArrVals.get_set_ne vsk .glue_used .tarjan_reach (by decide) gu'
                  have hsb_s : (vsk.set .glue_used gu').scratch_buf = vsk.scratch_buf :=
                    @ArrVals.get_set_ne vsk .glue_used .scratch_buf (by decide) gu'
                  refine ⟨vsk.set .glue_used gu', hst', ?_, ?_,
                    vars_arr_reasm .glue_used (by decide) (by decide) gu'
                      (array (t := i32) h.glue_used gu') rfl hm'⟩
                  · rw [hgu_s, hsb_s, hgu', List.getElem?_set_ne (by decide)]; exact hhwmk
                  · rw [hgu_s, htr_s]
                    exact sweepSchedList_gu_eq hsk (by rw [hgu', List.getElem?_set_ne (by decide)])
                      (by rw [hgu', List.getElem?_set_ne (by decide)])
        · intro _ hJmark
          have h29_bd := hst.gu_lt (i := (29#64 : BitVec 64).toNat) (by decide)
          have h28_bd := hst.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
          have hm_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm
          sym =>
            fsteps_nogrp
            · ftactic =>
              rename_i gu' hgu' _ hm'
              have hlen' : gu'.length = 64 := by rw [hgu']; exact List.length_set.trans hst.gu_len
              have hst' := vars_set_gu hst hlen' (by
                rw [hgu', List.getElem?_set_ne (by decide)]; exact hst.slen)
              have hgu_s : (vs.set .glue_used gu').glue_used = gu' :=
                @ArrVals.get_set_self vs .glue_used gu'
              have htr_s : (vs.set .glue_used gu').tarjan_reach = vs.tarjan_reach :=
                @ArrVals.get_set_ne vs .glue_used .tarjan_reach (by decide) gu'
              have hsb_s : (vs.set .glue_used gu').scratch_buf = vs.scratch_buf :=
                @ArrVals.get_set_ne vs .glue_used .scratch_buf (by decide) gu'
              refine ⟨vs.set .glue_used gu', hst', ?_, ?_,
                vars_arr_reasm .glue_used (by decide) (by decide) gu'
                  (array (t := i32) h.glue_used gu') rfl hm'⟩
              · rw [hgu_s, hsb_s, hgu', List.getElem?_set_ne (by decide)]; exact hhwm
              · rw [hgu_s, htr_s]
                exact sweepSchedList_gu_eq hs (by rw [hgu', List.getElem?_set_ne (by decide)])
                  (by rw [hgu', List.getElem?_set_ne (by decide)])
            · ftactic => exact ⟨vs, hst, hhwm, hs, hm⟩
            · ftactic => exact ⟨vs, hst, hhwm, hs, hm⟩
      · ftactic => exact ⟨vs, hst, hhwm, hs, hm⟩
  · intro _ hJinc
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
      (fun iv => h.cur_vars.toNat - iv.toNat)
      (fun iv mp => iv.toNat ≤ h.cur_vars.toNat ∧ mp = m)
      (fun _ hJl => by sym => (fstep; exact hJl 0#64 m ⟨Nat.zero_le _, rfl⟩)) ?_
    rintro Jl iv mp ⟨hiv_le, rfl⟩ hJl; rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hiv_lt : iv.toNat < h.cur_vars.toNat := by assumption
        have hiv_fl : iv.toNat < vs.flags.length := by rw [hst.fl_len]; omega
        have hiv1 : (iv + 1).toNat = iv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm_fl := vars_ext .flags (by decide) (array _ _) rfl hm
        sym =>
          fsteps_nogrp
          · ftactic => exact hJinc (0#64 + 1#64, iv) mp rfl
          · ftactic => rw [hiv1]; omega
          · ftactic => exact ⟨by rw [hiv1]; omega, rfl⟩
      · ftactic => exact hJinc (0#64, iv) mp rfl

private theorem vars_collect_wp {Γ Q X F0 F_cur hp h₀ h vs nodes tlim R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsCollectAst hp tlim h.glue_used h.cur_vars h.flags h.values
      (h.tarjan_reach + h.cur_vars * 4#64) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
      L.mv32) m := by
  intro L; unfold swVarsCollectAst
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  refine vars_collectCands_wp ctx.cands hst hhwm hs hm
    fun nc vs1 m1 hst1 hhwm1 hs1 hnc hlt hnd hfresh hm1 => ?_
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × ArrVals × List Nat)
      (fun st => (st.1, ()))
      (fun st => nc.toNat - st.1.toNat)
      (fun st mp => st.1.toNat ≤ nc.toNat ∧ VarsState F0 F_cur hp h₀ h st.2.1 ∧ VarsHwm h st.2.1 ∧
        st.2.1.work_stk1 = vs1.work_stk1 ∧
        SweepSchedList h.cur_vars.toNat st.2.1.glue_used st.2.1.tarjan_reach st.2.2 ∧
        (∀ j, st.1.toNat ≤ j → j < nc.toNat → (vs1.work_stk1[j]?.getD 0#32).toNat ∉ st.2.2) ∧
        VarsMem hp h st.2.1 (swpSchedRegion h₀ ⋆ R) mp)
      (fun _ hJl => by
        sym =>
          fstep
          exact hJl (0#32, vs1, nodes) m1 ⟨Nat.zero_le _, hst1, hhwm1, rfl, hs1,
            fun j _ hj => hfresh j hj, hm1⟩) ?_
    rintro Jl ⟨si, vsi, ni⟩ mp ⟨hsi_le, hsti, hhwmi, hws1i, hsi, hfri, hmpi⟩ hJl
    rw [Blocks.get_here]; dsimp only at hsi_le hsti hhwmi hws1i hsi hfri hmpi ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hsi_lt : si.toNat < nc.toNat := by assumption
        have hsi_z : (BitVec.setWidth 64 si).toNat = si.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans si.isLt (by decide))]
        have hsi_bd : (BitVec.setWidth 64 si).toNat < vsi.work_stk1.length := by
          rw [hsi_z, hsti.ws1_len]; omega
        have hsi1 : (si + 1#32).toNat = si.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hsi_bd' : si.toNat < vsi.work_stk1.length := by rw [hsti.ws1_len]; omega
        have hmp_ws1 := vars_ext .work_stk1 (by decide) (array _ _) rfl hmpi
        sym => fsteps_nogrp; ftactic =>
          clear hmp_ws1
          have hv_eq : vsi.work_stk1[si.toNat]'hsi_bd' = vs1.work_stk1[si.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem (by rw [hst1.ws1_len]; omega), Option.getD_some]
            simp only [hws1i]
          have hv_lt : (vs1.work_stk1[si.toNat]?.getD 0#32).toNat < h.cur_vars.toNat := hlt _ hsi_lt
          refine vars_schedOuter_wp ctx.sOut hsti hhwmi hsi _
            (fun _ => by rw [hv_eq]; exact hfri si.toNat (Nat.le_refl _) hsi_lt) hmpi
            fun vsi1 m2 hsti1 hhwmi1 hsi_s hws1_1 hm2 => ?_
          sym => fsteps_nogrp; ftactic =>
            simp only [hv_eq, hv_lt, ↓reduceIte] at hsi_s
            refine hJl (si + 1#32, vsi1, (vs1.work_stk1[si.toNat]?.getD 0#32).toNat :: ni) m2
              (by dsimp only; rw [hsi1]; omega)
              ⟨by rw [hsi1]; omega, hsti1, hhwmi1, hws1_1.trans hws1i, hsi_s, fun j hj1 hj2 => ?_,
                hm2⟩
            dsimp only at hj1; rw [hsi1] at hj1
            simp only [List.mem_cons, not_or]
            refine ⟨?_, hfri j (by omega) hj2⟩
            intro heq
            have h1 : j < vs1.work_stk1.length := by rw [hst1.ws1_len]; omega
            have h2 : si.toNat < vs1.work_stk1.length := by rw [hst1.ws1_len]; omega
            have hneq := hnd j hj2 si.toNat hsi_lt (by omega)
            rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at heq hneq
            exact hneq (congrArg some (BitVec.eq_of_toNat_eq heq))
      · ftactic => exact vars_mark_inc_wp ctx hsti hhwmi hsi hmpi

private theorem vars_load_sched_wp {Γ Q X F0 F_cur hp h₀ h vs mo tlim slen R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hsok : SweepSchedOk h.cur_vars.toNat vs.glue_used vs.tarjan_reach)
    (hslen : slen.toNat ≤ h.max_vars.toNat + 1)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsLoadSchedAst hp tlim h.glue_used h.cur_vars h.flags h.values mo
      h.tarjan_reach (h.tarjan_reach + h.cur_vars * 4#64)
      (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) L.mv32 slen) m := by
  intro L; unfold swVarsLoadSchedAst
  have hcfg0 := hst.fr.hdr.cfg
  have hreg_h : (swpSchedRegion h ⋆ (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ R)) m := by
    dsimp only [VarsMem] at hm
    rw [swpSchedRegion_cfgEq hcfg0]; exact sep_cast hm (by ac_rfl)
  obtain ⟨sched, hsch_len, hm_sc⟩ := swpSched_unpack hst.khdr.toBounds hreg_h
  obtain ⟨_, hmv_le_sc, _, _⟩ := swpSched_ub_eq hst.khdr.toBounds
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hm_rs : VarsMem hp h vs
      (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) sched ⋆ R) m := by
    unfold VarsMem; exact sep_cast hm_sc (by ac_rfl)
  refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × ArrVals) (fun st => (st.1, ()))
    (fun st => slen.toNat - st.1.toNat)
    (fun st mp => st.1.toNat ≤ slen.toNat ∧ VarsState F0 F_cur hp h₀ h st.2 ∧ VarsHwm h st.2 ∧
      SweepSchedOk h.cur_vars.toNat st.2.glue_used st.2.tarjan_reach ∧
      VarsMem hp h st.2 (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
        sched ⋆ R) mp)
    (fun _ hJl => by sym => (fstep; exact hJl (0#32, vs) m ⟨Nat.zero_le _, hst, hhwm, hsok,
      hm_rs⟩)) ?_
  rintro Jl ⟨si, st⟩ mp ⟨hsi_le, hsti, hhwmi, hsoki, hmpi⟩ hJl
  rw [Blocks.get_here]; dsimp only at hsi_le hsti hhwmi hsoki hmpi ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hsi_lt : si.toNat < slen.toNat := by assumption
      have hsi_z : (BitVec.setWidth 64 si).toNat = si.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans si.isLt (by decide))]
      have hsi_bd : (BitVec.setWidth 64 si).toNat < sched.length := by rw [hsi_z, hsch_len]; omega
      have hsi_bd' : si.toNat < sched.length := by rw [hsch_len]; omega
      have hsi1 : (si + 1#32).toNat = si.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      sym => fsteps_nogrp; ftactic =>
        let v := sched[si.toNat]'hsi_bd'
        refine wp_join0 (fun m1 => ∃ st1, VarsState F0 F_cur hp h₀ h st1 ∧ VarsHwm h st1 ∧
          SweepSchedOk h.cur_vars.toNat st1.glue_used st1.tarjan_reach ∧
          VarsMem hp h st1 (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
            sched ⋆ R) m1)
          (fun _ m1 ⟨st1, hst1, hhwm1, hsok1, hm1⟩ => by
            rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic =>
              exact hJl (si + 1#32, st1) m1 (by dsimp only; rw [hsi1]; omega)
                ⟨by rw [hsi1]; omega, hst1, hhwm1, hsok1, hm1⟩) ?_
        intro _ hJc
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hv_z : (BitVec.setWidth 64 v).toNat = v.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
            have hv_lt : v.toNat < h.cur_vars.toNat := by
              have h' : v.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
              rwa [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))] at h'
            obtain ⟨h2v_z, h2v, h2v1, _, _⟩ :=
              vars_bv32_shl1 hv_lt hcv hsti.khdr.toBounds.dense.max_vars_lt
            have hv_fl : (BitVec.setWidth 64 v).toNat < st.flags.length := by
              rw [hv_z, hsti.fl_len]; omega
            have hv_va : (BitVec.setWidth 64 (v <<< 1#32)).toNat < st.values.length := by
              rw [h2v_z, hsti.va_len]; omega
            have hmpi_fl := vars_ext .flags (by decide) (array _ _) rfl hmpi
            sym =>
              fsteps_nogrp
              · ftactic =>
                clear hmpi_fl
                have hmpi_va := vars_ext .values (by decide) (array _ _) rfl hmpi
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    clear hmpi_va
                    refine wp_join0 (fun m1 => ∃ st1, VarsState F0 F_cur hp h₀ h st1 ∧
                      VarsHwm h st1 ∧
                      SweepSchedOk h.cur_vars.toNat st1.glue_used st1.tarjan_reach ∧
                      VarsMem hp h st1 (array (t := i32)
                        (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) sched ⋆ R) m1)
                      (fun _ m1 h1 => by rw [Blocks.get_here]; sym => (fstep; exact hJc m1 h1)) ?_
                    intro _ hJsk
                    have hv_tr1 : (BitVec.setWidth 64 v).toNat < st.tarjan_reach.length := by
                      rw [hv_z, hsti.tr_len]; omega
                    have hv_tr2 : h.cur_vars.toNat + (BitVec.setWidth 64 v).toNat <
                        st.tarjan_reach.length := by rw [hv_z, hsti.tr_len]; omega
                    have h6_bd := hsti.gu_lt (i := (6#64 : BitVec 64).toNat) (by decide)
                    have hmpi_tr := vars_ext .tarjan_reach (by decide) (array _ _) rfl hmpi
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        clear hmpi_tr
                        have hmpi_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmpi
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            clear hmpi_gu
                            refine vars_count_occ_wp ctx.occ hsti.khdr.toBounds.dense hsti.dw
                              hsti.lens (v <<< 1#32) mo (by rw [h2v]; omega) hmpi fun dp hmp1 => by
                                sym => fsteps_nogrp; ftactic =>
                                  refine vars_count_occ_wp ctx.occ hsti.khdr.toBounds.dense hsti.dw
                                    hsti.lens ((v <<< 1#32) ||| 1#32) mo (by rw [h2v1]; omega) hmp1
                                    fun dn hmp2 => ?_
                                  refine wp_join0 (fun m2 => ∃ st2, VarsState F0 F_cur hp h₀ h st2 ∧
                                    VarsHwm h st2 ∧
                                    SweepSchedOk h.cur_vars.toNat st2.glue_used st2.tarjan_reach ∧
                                    VarsMem hp h st2
                                      (array (t := i32) (h.arena - BitVec.ofNat 64
                                        (swpSchedBytes h)) sched ⋆ R) m2)
                                    (fun _ m2 h2 => by
                                      rw [Blocks.get_here]; sym => (fstep; exact hJsk m2 h2)) ?_
                                  intro _ hJd
                                  refine wp_join0 (fun m2 => ∃ st2, VarsState F0 F_cur hp h₀ h st2 ∧
                                    VarsHwm h st2 ∧
                                    SweepSchedOk h.cur_vars.toNat st2.glue_used st2.tarjan_reach ∧
                                    VarsMem hp h st2
                                      (array (t := i32) (h.arena - BitVec.ofNat 64
                                        (swpSchedBytes h)) sched ⋆ R) m2) ?_ ?_
                                  · rintro _ m2 ⟨st2, hst2, hhwm2, hsok2, hm2⟩; rw [Blocks.get_here]
                                    refine vars_clr_sweep32_wp hst2 v hv_lt hm2 _
                                      fun st3 m3 hst3 hgu3 htr3 hsb3 _ hm3 => by
                                        sym =>
                                          fstep
                                          exact hJd m3 ⟨st3, hst3,
                                            by rw [hgu3, hsb3]; exact hhwm2,
                                            by rw [hgu3, htr3]; exact hsok2, hm3⟩
                                  · intro _ hJcl
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        refine vars_schedInner_wp ctx.sIn hsti hhwmi hsoki v hmp2
                                          fun st2 m2 hst2 hhwm2 hsok2 _ _ hm2 => by
                                            sym => (fstep; exact hJd m2 ⟨st2, hst2, hhwm2, hsok2,
                                              hm2⟩)
                                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmp2⟩
                                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmp2⟩
                                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmp2⟩
                                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmp2⟩
                          · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
                  · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
              · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
          · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
    · ftactic =>
      have hm_reg : (swpSchedRegion h ⋆ (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs st ⋆ R)) mp :=
        swpSched_pack hsti.khdr.toBounds hsch_len (sep_cast hmpi (by ac_rfl))
      rw [swpSchedRegion_cfgEq hcfg0] at hm_reg
      have hmp_v : VarsMem hp h st (swpSchedRegion h₀ ⋆ R) mp := by
        unfold VarsMem; exact sep_cast hm_reg (by ac_rfl)
      have h23_bd := hsti.gu_lt (i := (23#64 : BitVec 64).toNat) (by decide)
      have hmp_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmp_v
      sym => fsteps_nogrp; ftactic =>
        rename_i gu' hgu' _ hm'
        have hlen' : gu'.length = 64 := by rw [hgu']; exact List.length_set.trans hsti.gu_len
        have hst' := vars_set_gu hsti hlen' (by
          rw [hgu']; unfold swpGuSchedLen
          rw [List.getElem?_set_self (by rw [hsti.gu_len]; decide), Option.getD_some]
          exact Nat.zero_le _)
        have hgu_s : (st.set .glue_used gu').glue_used = gu' :=
          @ArrVals.get_set_self st .glue_used gu'
        have htr_s : (st.set .glue_used gu').tarjan_reach = st.tarjan_reach :=
          @ArrVals.get_set_ne st .glue_used .tarjan_reach (by decide) gu'
        have hsb_s : (st.set .glue_used gu').scratch_buf = st.scratch_buf :=
          @ArrVals.get_set_ne st .glue_used .scratch_buf (by decide) gu'
        have hhwm' : VarsHwm h (st.set .glue_used gu') := by
          dsimp only [VarsHwm] at hhwmi ⊢
          rw [hgu_s, hsb_s, hgu', List.getElem?_set_ne (by decide)]
          exact hhwmi
        obtain ⟨nodes, hs⟩ := hsoki
        have hs' : SweepSchedList h.cur_vars.toNat (st.set .glue_used gu').glue_used
            (st.set .glue_used gu').tarjan_reach nodes := by
          rw [hgu_s, htr_s]
          exact sweepSchedList_gu_eq hs (by rw [hgu', List.getElem?_set_ne (by decide)])
            (by rw [hgu', List.getElem?_set_ne (by decide)])
        have hm'' := vars_arr_reasm .glue_used (by decide) (by decide) gu'
          (array (t := i32) h.glue_used gu') rfl hm'
        exact vars_collect_wp ctx hst' hhwm' hs' hm''

private theorem vars_init_sched_wp {Γ Q X F0 F_cur hp h₀ h vs mo tlim R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hf : vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hl : vs.glue_used[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsInitSchedAst hp tlim h.glue_used h.cur_vars h.flags h.values mo L.mv32) m := by
  intro L; unfold swVarsInitSchedAst
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
      (fun st => (st.1, ()))
      (fun st => h.cur_vars.toNat - st.1.toNat)
      (fun st mp => st.1.toNat ≤ h.cur_vars.toNat ∧ st.2.length = 2 * h.max_vars.toNat ∧
        (∀ u < st.1.toNat, st.2[u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          st.2[h.cur_vars.toNat + u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
        VarsMem hp h (vs.set .tarjan_reach st.2) (swpSchedRegion h₀ ⋆ R) mp)
      (fun _ hJl => by
        sym =>
          fstep
          exact hJl (0#64, vs.tarjan_reach) m ⟨Nat.zero_le _, hst.tr_len,
            fun _ hu => by dsimp only at hu; simp only [BitVec.toNat_ofNat] at hu; omega, by
              dsimp only
              rw [show vs.set .tarjan_reach vs.tarjan_reach = vs from
                arrVals_set_get_self vs .tarjan_reach]
              exact hm⟩) ?_
    rintro Jl ⟨vi, trc⟩ mp ⟨hvi_le, htrc_len, hinit, hmp⟩ hJl
    rw [Blocks.get_here]; dsimp only at hvi_le htrc_len hinit hmp ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hvi_lt : vi.toNat < h.cur_vars.toNat := by assumption
        have hvi1 : (vi + 1#64).toNat = vi.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hbd1 : vi.toNat < trc.length := by rw [htrc_len]; omega
        have hbd2 : vi.toNat + h.cur_vars.toNat < (trc.set vi.toNat 0xFFFFFFFF#32).length := by
          rw [List.length_set, htrc_len]; omega
        have hmp_tr := vars_ext .tarjan_reach (by decide) (array _ _) rfl hmp
        rw [show (vs.set .tarjan_reach trc).tarjan_reach = trc from
          @ArrVals.get_set_self vs .tarjan_reach trc] at hmp_tr
        sym => fsteps_nogrp; ftactic =>
          rename_i m1' trc1 htrc1 _ _ m2' trc2 htrc2 _ hm'
          have htrc2_len : trc2.length = 2 * h.max_vars.toNat := by
            rw [htrc2, htrc1]; exact List.length_set.trans (List.length_set.trans htrc_len)
          have hmp' : VarsMem hp h (vs.set .tarjan_reach trc2) (swpSchedRegion h₀ ⋆ R) m2' := by
            have h1 := vars_arr_reasm (vs := vs.set .tarjan_reach trc) .tarjan_reach (by decide)
              (by decide) trc2 (array (t := i32) h.tarjan_reach trc2) rfl hm'
            rwa [arrVals_set_set_self vs .tarjan_reach trc trc2] at h1
          refine hJl (vi + 1#64, trc2) m2' (by dsimp only; rw [hvi1]; omega)
            ⟨by rw [hvi1]; omega, htrc2_len, fun u hu => ?_, hmp'⟩
          dsimp only at hu; rw [hvi1] at hu; rw [htrc2, htrc1]
          by_cases huv : u = vi.toNat
          · subst huv
            exact ⟨by rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hbd1,
                        Option.getD_some],
                   by rw [Nat.add_comm h.cur_vars.toNat vi.toNat,
                        List.getElem?_set_self hbd2, Option.getD_some]⟩
          · exact ⟨by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm huv)]
                      exact (hinit u (by omega)).1,
                   by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                      exact (hinit u (by omega)).2⟩
      · ftactic =>
        have hvi_eq : vi.toNat = h.cur_vars.toNat := by
          have h' : ¬ (vi.toNat < h.cur_vars.toNat) := by assumption
          omega
        let vs' := vs.set .tarjan_reach trc
        have hst' := vars_set_arr hst .tarjan_reach (Or.inr (Or.inr (Or.inl rfl))) htrc_len
        have hgu' : vs'.glue_used = vs.glue_used :=
          @ArrVals.get_set_ne vs .tarjan_reach .glue_used (by decide) trc
        have hsb' : vs'.scratch_buf = vs.scratch_buf :=
          @ArrVals.get_set_ne vs .tarjan_reach .scratch_buf (by decide) trc
        have htr' : vs'.tarjan_reach = trc := @ArrVals.get_set_self vs .tarjan_reach trc
        have hhwm' : VarsHwm h vs' := by
          dsimp only [VarsHwm] at hhwm ⊢; rw [hgu', hsb']; exact hhwm
        have hs' : SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach [] := by
          rw [hgu', htr']
          exact sweepSchedList_empty hf hl (fun u hu => (hinit u (by omega)).1)
            (fun u hu => (hinit u (by omega)).2)
        have h23_bd := hst'.gu_lt (i := 23) (by decide)
        obtain ⟨hub, _, _, _⟩ := swpSched_ub_eq hst'.khdr.toBounds
        sym => fsteps_nogrp; ftactic =>
          have hmp_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmp
          sym => fsteps_nogrp; ftactic =>
            clear hmp_gu
            have hsl_le : (vs'.glue_used[23]'h23_bd).toNat ≤ h.max_vars.toNat + 1 := by
              have h1 := hst'.slen; unfold swpGuSchedLen at h1
              rwa [List.getElem?_eq_getElem h23_bd, Option.getD_some] at h1
            have hub' : (((h.max_vars + 1) <<< (2 : Nat)) + 7) &&& ~~~7 =
                BitVec.ofNat 64 (swpSchedBytes h) := hub
            exact wp_expr_eq (by dsimp only; rw [hub']; rfl)
              (vars_load_sched_wp (mo := mo) (tlim := tlim) ctx hst' hhwm' ⟨[], hs'⟩ hsl_le hmp)

/-! ## 5. Top-Level `kissat_sweep_variables_wp` -/

/-- FrameCalc `Func.wp` soundness proof for `kissat_sweep_variables`. -/
public theorem kissat_sweep_variables_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec)
    (hSIn : Γ.Has "kissat_sweep_schedule_inner" sweepScheduleInnerSpec)
    (hSOut : Γ.Has "kissat_sweep_schedule_outer" sweepScheduleOuterSpec)
    (hSNext : Γ.Has "kissat_sweep_next_scheduled" sweepNextScheduledSpec)
    (hCands : Γ.Has "kissat_sweep_collect_candidates" sweepCollectCandsSpec)
    (hVar : Γ.Has "kissat_sweep_variable" sweepVarSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec) :
    ∀ args m Q X, sweepVarsSpec args m Q X → Func.wp Γ kissat_sweep_variables_body args m Q X := by
  rintro ⟨hp, budget, tlim, ⟨⟩⟩ m Q X
    ⟨h₀, F0, vs₀, R, hg₀, ⟨F_cur, hdw₀⟩, hlen₀, htmk₀, hslen₀, hm₀, hQ⟩
  let P0 : VarsF0 := (F0, arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
  let ctx : VarsCtx Γ P0 h₀ hp R Q :=
    ⟨hDenseProp, hOcc, hSIn, hSOut, hSNext, hCands, hVar, hFind, hQ, hg₀⟩
  unfold Func.wp; rw [swVarsTopAst_rfl]; unfold swVarsTopAst
  have hgu_len : vs₀.glue_used.length = 64 := hlen₀ .glue_used (by decide)
  have hm₀' : VarsMem hp h₀ vs₀ (swpSchedRegion h₀ ⋆ R) m := by
    unfold VarsMem; exact sep_cast hm₀ (by ac_rfl)
  have hm_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm₀'
  clear hm₀'
  have h0_lt : (BitVec.signExtend 64 0#32).toNat < vs₀.glue_used.length := by rw [hgu_len]; decide
  have h1_lt : (BitVec.signExtend 64 1#32).toNat <
      (vs₀.glue_used.set 0 0#32).length := by rw [List.length_set, hgu_len]; decide
  have h2_lt : (BitVec.signExtend 64 2#32).toNat <
      ((vs₀.glue_used.set 0 0#32).set 1 0#32).length := by
    simp only [List.length_set, hgu_len]; decide
  have h3_lt : (BitVec.signExtend 64 3#32).toNat <
      (((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).length := by
    simp only [List.length_set, hgu_len]; decide
  have h4_lt : (BitVec.signExtend 64 4#32).toNat <
      ((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).length := by
    simp only [List.length_set, hgu_len]; decide
  have h33_lt : (BitVec.signExtend 64 33#32).toNat <
      (((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set 4 0#32).length := by
    simp only [List.length_set, hgu_len]; decide
  have h32_lt : (BitVec.setWidth 64 32#32).toNat <
      ((((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set 4 0#32).set
        33 4294967295#32).length := by simp only [List.length_set, hgu_len]; decide
  have h6_lt : (BitVec.setWidth 64 6#32).toNat <
      (((((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set 4 0#32).set
        33 4294967295#32).set 32 0#32).length := by simp only [List.length_set, hgu_len]; decide
  have h7_lt : (BitVec.setWidth 64 7#32).toNat <
      ((((((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set 4 0#32).set
        33 4294967295#32).set 32 0#32).set 6 4294967295#32).length := by
    simp only [List.length_set, hgu_len]; decide
  clear hm₀
  sym => fsteps_nogrp; ftactic =>
    rename_i g0 hg0 _ _ _ g1 hg1 _ _ _ g2 hg2 _ _ _ g3 hg3 _ _ _ g4 hg4 _ _ _ g5 hg5 _ _ _ g6 hg6
      _ _ _ g7 hg7 _ _ _ gu' hgu' _ hm'
    have hgu_eq : gu' = ((((((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set
        4 0#32).set 33 4294967295#32).set 32 0#32).set 6 4294967295#32).set 7 4294967295#32 := by
      rw [hgu', hg7, hg6, hg5, hg4, hg3, hg2, hg1, hg0]
    have hgu_len' : gu'.length = 64 := by rw [hgu_eq]; simp only [List.length_set, hgu_len]
    have h23_eq : gu'[swpGuSchedLen]? = vs₀.glue_used[swpGuSchedLen]? := by
      rw [hgu_eq]; unfold swpGuSchedLen; flist
    have h33_eq : gu'[swpGuHwm]?.getD 0#32 = 0xFFFFFFFF#32 := by
      rw [hgu_eq]; unfold swpGuHwm; flist
    have h6_eq : gu'[swpGuFirst]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      rw [hgu_eq]; unfold swpGuFirst; flist
    have h7_eq : gu'[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      rw [hgu_eq]; unfold swpGuLast; flist
    let vs1 := vs₀.set .glue_used gu'
    have hdw1 : SweepDenseInvW F0 F_cur h₀ vs1 := sweepDenseInvW_congr hdw₀ rfl rfl rfl rfl
      hdw₀.cur_level_zero rfl hdw₀.witness.inconsistent_sound
      (@ArrVals.get_set_ne vs₀ .glue_used .values (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .level (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .reason (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .trail (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .trail_pos (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .frame_trail (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .arena (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .watch_vec (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .watch_stk (by decide) gu') fun l hl => by
        rw [show vs1.lit_mark = vs₀.lit_mark from
          @ArrVals.get_set_ne vs₀ .glue_used .lit_mark (by decide) gu']
        exact hdw₀.lit_marks_clear l hl
    have hlen1 := arrLensOk_set hlen₀ .glue_used gu' hgu_len'
    have hm1' : VarsMem hp h₀ vs1 (swpSchedRegion h₀ ⋆ R) _ :=
      vars_arr_reasm .glue_used (by decide) (by decide) gu' (array (t := i32) h₀.glue_used gu') rfl
        hm'
    have htmk1 : SweepTmkZero h₀.cur_vars.toNat vs1.tarjan_mark := htmk₀
    have href1 : arenaClauseRefs vs1.arena h₀.arena_len.toNat =
        arenaClauseRefs vs₀.arena h₀.arena_len.toNat := rfl
    have hslen1 : (vs1.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h₀.max_vars.toNat + 1 := by
      rw [show vs1.glue_used = gu' from @ArrVals.get_set_self vs₀ .glue_used gu', h23_eq]
      exact hslen₀
    clear hm_gu
    have hret1 : Q (1#64, ()) _ := hQ 1#64 h₀ vs1 _ (SweepDenseFrame.refl hdw1.cur_level_zero)
      rfl (Nat.le_refl _) hg₀ ⟨F_cur, hdw1⟩ hlen1 href1 htmk1 hslen1 (Or.inl rfl)
      (fun h => by cases h) (by dsimp only [VarsMem] at hm1'; exact sep_cast hm1' (by ac_rfl))
    refine wp_call_of_spec _ _ (hMaxV (h₀.scratch_cap, ()) _ _ X ?_)
    dsimp only [kittenMaxVarsSpec]
    sym =>
      fsteps_nogrp
      · ftactic => exact hret1
      · ftactic => exact hret1
      · ftactic => exact hret1
      · ftactic =>
        have hmv_nz : (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 ≠ 0#32 :=
          by assumption
        have hscr_ge : kittenMinScr ≤ h₀.scratch_cap.toNat :=
          Classical.byContradiction fun hlt => by
            have h0 : kittenMaxVars h₀.scratch_cap.toNat = 0 := by
              simp only [kittenMaxVars, Nat.lt_of_not_le hlt, ↓reduceIte]
            exact hmv_nz (by rw [h0]; rfl)
        have hkh₀ : SweepKittenHdr h₀ hp := ⟨hg₀, hscr_ge⟩
        have hst₀ : VarsState P0 F_cur hp h₀ h₀ vs1 := ⟨SweepDenseFrame.refl hdw1.cur_level_zero,
          rfl, Nat.le_refl _, hkh₀, hdw1, hlen1, htmk1, href1, hslen1⟩
        have hmv_eq := (vars_k6_bounds hkh₀ hlen1).2.2.1
        refine vars_denseProp_wp ctx.dp hst₀ hm1' fun ok h₁ vs₂ m₂ _ hcfg₁ hst₁ _ hok0 hout₁
          hm₂ => ?_
        have h28_bd := hst₁.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
        have hgu_eq₁ : h₀.glue_used = h₁.glue_used := (congrArg FullHdrCfg.glue_used hcfg₁).symm
        have hgu_vs2 : vs₂.glue_used = gu' :=
          (hout₁ .glue_used (by decide)).trans (@ArrVals.get_set_self vs₀ .glue_used gu')
        have hhwm₁ : VarsHwm h₁ vs₂ := Or.inl (by rw [hgu_vs2]; exact h33_eq)
        have hmv_eq₁ : (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 =
            (kittenLayoutOfCap h₁.scratch_cap.toNat).mv32 := by
          rw [← hmv_eq, show h₁.scratch_cap = h₀.scratch_cap from
            congrArg FullHdrCfg.scratch_cap hcfg₁]
        sym =>
          fsteps_nogrp
          · ftactic => exact hst₁.ret hQ hg₀ 1#64 (Or.inl rfl) (fun h => by cases h) hm₂
          · ftactic =>
            rw [hgu_eq₁]; have hm₂_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm₂
            sym => fsteps_nogrp; ftactic =>
              refine vars_clamp_wp _ _ fun comp => by
                sym => fsteps_nogrp; ftactic =>
                  exact wp_expr_eq (by rw [hmv_eq₁])
                    (vars_init_sched_wp ctx hst₁ hhwm₁ (by rw [hgu_vs2]; exact h6_eq)
                      (by rw [hgu_vs2]; exact h7_eq) hm₂)
          · ftactic =>
            exact hst₁.ret hQ hg₀ 20#64 (Or.inr rfl) (fun _ => hok0 (by
              cases ok <;> first | rfl | contradiction | exact absurd rfl (by assumption))) hm₂

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
