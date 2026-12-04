/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_variables
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_collect_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_variable
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_count_occurrences
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-! # FrameCalc WP Soundness for `kissat_sweep_variables` (`Proofs.Sweep`) -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-! ## 1. Pure C0 AST Shorthands -/

section SwVarsAst
open LeanQbe.T.Arg (var imm)
open LeanQbe.T.Expr (load store call jnz jump group ret)

private abbrev swTr32 (a : Arg Val i64) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } k
private abbrev swLshr32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.lshr (Ty.bits 32), args := (a, b, ()) } k
private abbrev swOff4_64 (b i : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := swM64 i (imm 4) fun off => swA64 b (var off.1) k
private abbrev swLoad32_64 (b i : Arg Val i64) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := swOff4_64 b i fun ptr => load i32 (var ptr.1) k
private abbrev swVarsClampAst (c0 : Val i32) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  group (sig := [[i32]]) (fun _ => Blocks.cons k Blocks.nil) fun Js => swC32 .ugt (var c0) (imm 5)
  fun p => jnz (var p.1) (jump Js.1 (imm 5, ())) (jump Js.1 (var c0, ()))
private abbrev swVarsOccCheckAst (hp v mo : Val i64) (ky kn : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  swSext32 (imm 1) fun p1 => swShl64 (var v) (var p1.1) fun plp => swTr32 (var plp.1) fun lp =>
  call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences" (var hp, var lp.1, var mo,
  ()) fun dp => swSext32 (imm 1) fun p2 => swShl64 (var v) (var p2.1) fun pln => swO64 (var pln.1)
  (imm 1) fun pln1 => swTr32 (var pln1.1) fun ln => call (as := [i64, i32, i64]) (bs := [i64])
  "kissat_count_occurrences" (var hp, var ln.1, var mo, ()) fun dn => swC64 .ugt (var dp.1) (imm 0)
  fun c1 => jnz (var c1.1) (swC64 .ugt (var dn.1) (imm 0) fun c2 => jnz (var c2.1) (swC64 .ule
  (var dp.1) (var mo) fun c3 => jnz (var c3.1) (swC64 .ule (var dn.1) (var mo) fun c4 => jnz (var
  c4.1) ky kn) kn) kn) kn
private abbrev swVarsClearFl64Ast (fl v : Val i64) (cont : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  swOff4_64 (var fl) (var v) fun pf1 => swLoad32_64 (var fl) (var v) fun ld => swO32 (imm 1024)
  (imm 1073741824) fun m1 => swO32 (var m1.1) (imm 536870912) fun m2 => swNot32 (var m2.1) fun mn
  => swN32 (var ld) (var mn.1) fun nv => store (t := i32) (var nv.1) (var pf1.1) cont
private abbrev swVarsClearFl32Ast (fl : Val i64) (v : Val i32) (cont : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  swOff4 (var fl) (var v) fun pf1 => swLoad32 (var fl) (var v) fun ld => swO32 (imm 1024)
  (imm 1073741824) fun m1 => swO32 (var m1.1) (imm 536870912) fun m2 => swNot32 (var m2.1) fun mn
  => swN32 (var ld) (var mn.1) fun nv => store (t := i32) (var nv.1) (var pf1.1) cont
private abbrev swVarsVal064Ast (vals v : Val i64) (ky kn : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  swSext32 (imm 1) fun p1 => swShl64 (var v) (var p1.1) fun pv => swA64 (var vals) (var pv.1)
  fun pa => load i8 (var pa.1) fun ld => swTr8 (imm 0) fun z0 => swSx8 (var ld) fun sld => swSx8
  (var z0.1) fun sz => swC32 .eq (var sld.1) (var sz.1) fun pc => jnz (var pc.1) ky kn
private abbrev swVarsVal032Ast (vals : Val i64) (v : Val i32) (ky kn : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  swShl32 (var v) (imm 1) fun ps => swZ32 (var ps.1) fun pz => swA64 (var vals) (var pz.1) fun pa
  => load i8 (var pa.1) fun ld => swTr8 (imm 0) fun z0 => swSx8 (var ld) fun sld => swSx8 (var
  z0.1) fun sz => swC32 .eq (var sld.1) (var sz.1) fun pc => jnz (var pc.1) ky kn
private abbrev swVarsPostLoopAst (hp cv fl vals mo : Val i64) (Jli : Cont [i64, i64]) :
    Expr Val Cont [i64] :=
  group (sig := [[i64]]) (fun Jl => Blocks.cons (fun pv => swC64 .ult (var pv.1) (var cv) fun pcv
  => jnz (var pcv.1) (group (sig := [[i64]]) (fun _ => Blocks.cons (fun _ => swA64 (var pv.1) (imm
  1) fun pv1 => jump Jl.1 (var pv1.1, ())) Blocks.nil) fun Jn => swLoad32_64 (var fl) (var pv.1)
  fun ldf => swO32 (imm 1) (imm 1024) fun m1 => swO32 (var m1.1) (imm 1073741824) fun m2 => swN32
  (var ldf) (var m2.1) fun ma => swO32 (imm 1) (imm 1024) fun m3 => swO32 (var m3.1) (imm
  1073741824) fun m4 => swC32 .eq (var ma.1) (var m4.1) fun peq => jnz (var peq.1) (group (sig :=
  [[i64]]) (fun _ => Blocks.cons (fun p41 => swVarsClearFl64Ast fl pv.1 (jump Jn.1 (var p41.1,
  ()))) Blocks.nil) fun Jc => swVarsVal064Ast vals pv.1 (swVarsOccCheckAst hp pv.1 mo (jump Jli
  (imm 1, var pv.1, ())) (jump Jc.1 (imm 0, ()))) (jump Jc.1 (imm 0, ()))) (jump Jn.1 (imm 0,
  ()))) (jump Jli (imm 0, var pv.1, ()))) Blocks.nil) fun Jl => jump Jl.1 (imm 0, ())
private def swVarsPostAst (hp budget gu cv fl vals mo rb : Val i64) : Expr Val Cont [i64] :=
  swA64 (var hp) (imm 1024) fun p => load i64 (var p.1) fun ldi => swC64 .ne (var ldi) (imm 0) fun
  pi => jnz (var pi.1) (ret (imm 20, ())) (group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun
  pr => group (sig := [[]]) (fun _ => Blocks.cons (fun _ => swS64 (var budget) (var rb) fun swept =>
  swOff4 (var gu) (imm 32) fun pg32 => group (sig := [[i32]]) (fun _ => Blocks.cons (fun sw32 =>
  store (t := i32) (var sw32.1) (var pg32.1) (ret (imm 1, ()))) Blocks.nil) fun Jsw => swC64 .ugt
  (var swept.1) (imm 4294967295) fun pgt => jnz (var pgt.1) (jump Jsw.1 (imm 4294967295, ()))
  (swTr32 (var swept.1) fun st32 => jump Jsw.1 (var st32.1, ()))) Blocks.nil) fun Jend => swC64 .eq
  (var pr.1) (imm 0) fun peq => jnz (var peq.1) (swOff4 (var gu) (imm 29) fun pg29 => store (t :=
  i32) (imm 0) (var pg29.1) (swOff4 (var gu) (imm 30) fun pg30 => store (t := i32) (imm 0) (var
  pg30.1) (group (sig := [[]]) (fun _ => Blocks.cons (fun _ => jump Jend.1 ()) Blocks.nil) fun Jg =>
  swLoad32 (var gu) (imm 28) fun ld28 => swC32 .ult (var ld28) (imm 4294967295) fun pu => jnz (var
  pu.1) (swOff4 (var gu) (imm 28) fun pg28 => swLoad32 (var gu) (imm 28) fun ldc => swA32 (var ldc)
  (imm 1) fun pc1 => store (t := i32) (var pc1.1) (var pg28.1) (jump Jg.1 ())) (jump Jg.1 ()))))
  (jump Jend.1 ())) Blocks.nil) fun Jli => swVarsPostLoopAst hp cv fl vals mo Jli.1)
private abbrev swVarsRecFlagAst (cv fl cands : Val i64) (prv nc : Val i32) (Jr : Cont [i32]) :
    Expr Val Cont [i64] :=
  group (sig := [[i32]]) (fun _ => Blocks.cons (fun nc3 => swOff4 (var fl) (var prv) fun pfl1 =>
  swOff4 (var fl) (var prv) fun pfl2 => load i32 (var pfl2.1) fun ldf2 => swO32 (var ldf2) (imm
  1024) fun o1 => swO32 (var o1.1) (imm 536870912) fun o2 => store (t := i32) (var o2.1) (var
  pfl1.1) (jump Jr (var nc3.1, ()))) Blocks.nil) fun Jap => swLoad32 (var fl) (var prv) fun ldf3 =>
  swN32 (var ldf3) (imm 536870912) fun pinr => swC32 .eq (var pinr.1) (imm 0) fun pinr0 => jnz (var
  pinr0.1) (swZ32 (var nc) fun nc64 => swSext32 (imm 1) fun p1 => swShl64 (var cv) (var p1.1) fun
  nlits' => swC64 .ult (var nc64.1) (var nlits'.1) fun pnlt => jnz (var pnlt.1) (swOff4 (var cands)
  (var nc) fun pcn => store (t := i32) (var prv) (var pcn.1) (swA32 (var nc) (imm 1) fun nc1 => jump
  Jap.1 (var nc1.1, ()))) (jump Jap.1 (var nc, ()))) (jump Jap.1 (var nc, ()))
private def swVarsRecollectLitAst (cv fl vals rp nlits cands : Val i64) (nc lit : Val i32)
    (Jn : Cont [i32]) : Expr Val Cont [i64] :=
  swZ32 (var lit) fun l64 => swC64 .ult (var l64.1) (var nlits) fun plt => jnz (var plt.1) (call
  (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find" (var rp, var lit, ()) fun pf =>
  swLshr32 (var pf.1) (imm 1) fun prv => group (sig := [[i32]]) (fun _ => Blocks.cons (fun nc2 =>
  jump Jn (var nc2.1, ())) Blocks.nil) fun Jr => swZ32 (var prv.1) fun r64 => swC64 .ult (var
  r64.1) (var cv) fun prc => jnz (var prc.1) (swLoad32 (var fl) (var prv.1) fun ldf => swN32 (var
  ldf) (imm 1) fun pfa => swC32 .ne (var pfa.1) (imm 0) fun pact => jnz (var pact.1)
  (swVarsVal032Ast vals prv.1 (swVarsRecFlagAst cv fl cands prv.1 nc Jr.1) (jump Jr.1 (var nc, ())))
  (jump Jr.1 (var nc, ()))) (jump Jr.1 (var nc, ()))) (jump Jn (var nc, ()))
private def swVarsRecollectAst (hp cv fl vals rp nlits cands k_ptr eqb rt rb : Val i64)
    (nc : Val i32) (sw0 : Val i64) (Jn : Cont [i64, i64, i32]) : Expr Val Cont [i64] :=
  swLoad32 (var k_ptr) (imm 11) fun ldt => swZ32 (var ldt) fun sp => group (sig := [[i64]]) (fun _
  => Blocks.cons (fun rt' => group (sig := [[i32]]) (fun _ => Blocks.cons (fun nc' => jump Jn (var
  rt'.1, var rb, var nc'.1, ())) Blocks.nil) fun Jnc => swA64 (var hp) (imm 1080) fun ps => load i64
  (var ps.1) fun sw1 => swC64 .ugt (var sw1) (var sw0) fun pgt => jnz (var pgt.1) (swLoad32 (var
  k_ptr) (imm 24) fun neq => group (sig := [[i32, i32]]) (fun Je => Blocks.cons (fun st => swC32
  .ult (var st.2.1) (var neq) fun pe1 => jnz (var pe1.1) (swZ32 (var st.2.1) fun ei64 => swC64 .ult
  (var ei64.1) (var cv) fun pe2 => jnz (var pe2.1) (swShl32 (var st.2.1) (imm 1) fun ps2 => swOff4
  (var eqb) (var ps2.1) fun peq => load i32 (var peq.1) fun lit => group (sig := [[i32]]) (fun _ =>
  Blocks.cons (fun nc1 => swA32 (var st.2.1) (imm 1) fun ei1 => jump Je.1 (var nc1.1, var ei1.1,
  ())) Blocks.nil) fun Jn => swVarsRecollectLitAst cv fl vals rp nlits cands st.1 lit Jn.1) (jump
  Jnc.1 (var st.1, ()))) (jump Jnc.1 (var st.1, ()))) Blocks.nil) fun Je => jump Je.1 (var nc, imm
  0, ())) (jump Jnc.1 (var nc, ()))) Blocks.nil) fun Jrt => swC64 .uge (var sp.1) (var rt) fun pge
  => jnz (var pge.1) (jump Jrt.1 (imm 0, ())) (swS64 (var rt) (var sp.1) fun rdiff => jump Jrt.1
  (var rdiff.1, ()))
private abbrev swVarsMainDpAst (hp cv fl vals rp nlits cands k_ptr eqb rt rb1 sw0 : Val i64)
    (nc : Val i32) (Jn : Cont [i64, i64, i32]) : Expr Val Cont [i64] :=
  group (sig := [[]]) (fun _ => Blocks.cons (fun _ => swVarsRecollectAst hp cv fl vals rp nlits
  cands k_ptr eqb rt rb1 nc sw0 Jn) Blocks.nil) fun Jdp => swA64 (var hp) (imm 152) fun ppr => load
  i64 (var ppr.1) fun lpr => swA64 (var hp) (imm 144) fun pte => load i64 (var pte.1) fun lte =>
  swC64 .ult (var lpr) (var lte) fun plt => jnz (var plt.1) (call (as := [i64]) (bs := [.bool])
  "kissat_dense_propagate" (var hp, ()) fun ok => jnz (var ok.1) (jump Jdp.1 ()) (ret (imm 20,
  ()))) (jump Jdp.1 ())
private def swVarsMainStepAst (hp cv fl vals rp nlits cands k_ptr eqb rt rb : Val i64)
    (nc v : Val i32) (Jn : Cont [i64, i64, i32]) : Expr Val Cont [i64] :=
  swLoad32 (var fl) (var v) fun ldf => swO32 (imm 1) (imm 1024) fun m1 => swN32 (var ldf) (var
  m1.1) fun ma => swO32 (imm 1) (imm 1024) fun m2 => swC32 .eq (var ma.1) (var m2.1) fun peq => jnz
  (var peq.1) (swVarsVal032Ast vals v (swVarsClearFl32Ast fl v (swS64 (var rb) (imm 1) fun rb1 =>
  swA64 (var hp) (imm 1080) fun ps0 => load i64 (var ps0.1) fun sw0 => call (as := [i64, i32, i64])
  (bs := [i64]) "kissat_sweep_variable" (var hp, var v, var rt, ()) fun rv => swC64 .eq (var rv.1)
  (imm 20) fun pr20 => jnz (var pr20.1) (ret (imm 20, ())) (swVarsMainDpAst hp cv fl vals rp nlits
  cands k_ptr eqb rt rb1.1 sw0 nc Jn))) (jump Jn (var rt, var rb, var nc, ()))) (jump Jn (var rt,
  var rb, var nc, ()))
private def swVarsMainLoopAst (hp budget gu cv fl vals rp nlits cands k_ptr eqb mo rt0 : Val i64)
    (nc0 : Val i32) : Expr Val Cont [i64] :=
  group (sig := [[i64, i64, i32, i32]]) (fun J_loop => Blocks.cons (fun st => let rt := st.1; let
  rb := st.2.1; let nc := st.2.2.1; let ci := st.2.2.2.1; group (sig := [[]]) (fun _ => Blocks.cons
  (fun _ => swVarsPostAst hp budget gu cv fl vals mo rb) Blocks.nil) fun J_ex => swC32 .ult (var
  ci) (var nc) fun p1 => jnz (var p1.1) (swC64 .ugt (var rb) (imm 0) fun p2 => jnz (var p2.1) (swC64
  .ugt (var rt) (imm 0) fun p3 => jnz (var p3.1) (swA64 (var hp) (imm 760) fun p4 => load i64 (var
  p4.1) fun lom => swC64 .eq (var lom) (imm 0) fun p5 => jnz (var p5.1) (swA64 (var hp) (imm 168)
  fun p6 => load i64 (var p6.1) fun lfl => swC64 .ugt (var lfl) (imm 0) fun p7 => jnz (var p7.1)
  (swA64 (var hp) (imm 1024) fun p8 => load i64 (var p8.1) fun linc => swC64 .eq (var linc) (imm 0)
  fun p9 => jnz (var p9.1) (swLoad32 (var cands) (var ci) fun v => swA32 (var ci) (imm 1) fun ci1
  => swOff4 (var gu) (imm 30) fun pg30 => group (sig := [[i32]]) (fun _ => Blocks.cons (fun cur =>
  store (t := i32) (var cur.1) (var pg30.1) (group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons
  (fun nx => jump J_loop.1 (var nx.1, var nx.2.1, var nx.2.2.1, var ci1.1, ())) Blocks.nil) fun Jn
  => swVarsMainStepAst hp cv fl vals rp nlits cands k_ptr eqb rt rb nc v Jn.1)) Blocks.nil) fun Jcur
  => swZ32 (var v) fun v64 => swA64 (var v64.1) (imm 1) fun vp1 => swC64 .ult (var vp1.1) (var cv)
  fun pcv => jnz (var pcv.1) (swA32 (var v) (imm 1) fun v1 => jump Jcur.1 (var v1.1, ())) (jump
  Jcur.1 (imm 0, ()))) (jump J_ex.1 ())) (jump J_ex.1 ())) (jump J_ex.1 ())) (jump J_ex.1 ())) (jump
  J_ex.1 ())) (jump J_ex.1 ())) Blocks.nil) fun J_loop => jump J_loop.1 (var rt0, var budget, var
  nc0, imm 0, ())
private def swVarsInitReprAst (hp budget tlim gu cv fl vals : Val i64) (mv : Val i32) (mo : Val i64)
    : Expr Val Cont [i64] :=
  swA64 (var hp) (imm 816) fun prp => load i64 (var prp.1) fun rp => swSext32 (imm 1) fun p1 =>
  swShl64 (var cv) (var p1.1) fun nlits => group (sig := [[i64]]) (fun Jl => Blocks.cons (fun ri =>
  swC64 .ult (var ri.1) (var nlits.1) fun plt => jnz (var plt.1) (swOff4_64 (var rp) (var ri.1) fun
  pri => swTr32 (var ri.1) fun r32 => store (t := i32) (var r32.1) (var pri.1) (swA64 (var ri.1)
  (imm 1) fun ri1 => jump Jl.1 (var ri1.1, ()))) (swA64 (var hp) (imm 872) fun pc => load i64 (var
  pc.1) fun cands => swA64 (var hp) (imm 920) fun ps => load i64 (var ps.1) fun sb => swShl32 (var
  mv) (imm 1) fun pm => swA32 (imm 1280) (var pm.1) fun pk => swOff4 (var sb) (var pk.1) fun k_ptr
  => swA64 (var hp) (imm 856) fun pe => load i64 (var pe.1) fun eqb => group (sig := [[i64]]) (fun _
  => Blocks.cons (fun rt0 => call (as := [i64]) (bs := [i32]) "kissat_sweep_collect_candidates" (var
  hp, ()) fun nc0 => swVarsMainLoopAst hp budget gu cv fl vals rp nlits.1 cands k_ptr.1 eqb mo rt0.1
  nc0.1) Blocks.nil) fun Jrt => swC64 .ugt (var tlim) (imm 4294967295) fun pgt => jnz (var pgt.1)
  (jump Jrt.1 (imm 4294967295, ())) (jump Jrt.1 (var tlim, ())))) Blocks.nil) fun Jl => jump Jl.1
  (imm 0, ())
private abbrev swVarsMarkStepAst (hp fl vals pv mo : Val i64) (Jv0 Jv1 : Cont []) :
    Expr Val Cont [i64] :=
  swLoad32_64 (var fl) (var pv) fun ldf => swN32 (var ldf) (imm 1) fun pfa => swC32 .ne (var pfa.1)
  (imm 0) fun pact => jnz (var pact.1) (swVarsVal064Ast vals pv (swSext32 (imm 1) fun p1 => swShl64
  (var pv) (var p1.1) fun plp => swTr32 (var plp.1) fun lp => call (as := [i64, i32, i64]) (bs :=
  [i64]) "kissat_count_occurrences" (var hp, var lp.1, var mo, ()) fun dp => swSext32 (imm 1) fun
  p2 => swShl64 (var pv) (var p2.1) fun pln => swO64 (var pln.1) (imm 1) fun pln1 => swTr32 (var
  pln1.1) fun ln => call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences" (var hp,
  var ln.1, var mo, ()) fun dn => group (sig := [[]]) (fun _ => Blocks.cons (fun _ => jump Jv1 ())
  Blocks.nil) fun J6 => group (sig := [[]]) (fun _ => Blocks.cons (fun _ => swVarsClearFl64Ast fl pv
  (jump J6.1 ())) Blocks.nil) fun J7 => swC64 .ugt (var dp.1) (imm 0) fun c1 => jnz (var c1.1)
  (swC64 .ugt (var dn.1) (imm 0) fun c2 => jnz (var c2.1) (swC64 .ule (var dp.1) (var mo) fun c3 =>
  jnz (var c3.1) (swC64 .ule (var dn.1) (var mo) fun c4 => jnz (var c4.1) (swOff4_64 (var fl) (var
  pv) fun pf1 => swLoad32_64 (var fl) (var pv) fun ldf2 => swNot32 (imm 536870912) fun m1 => swN32
  (var ldf2) (var m1.1) fun m2 => swO32 (var m2.1) (imm 1024) fun m3 => swO32 (var m3.1) (imm
  1073741824) fun m4 => store (t := i32) (var m4.1) (var pf1.1) (jump J6.1 ())) (jump J7.1 ()))
  (jump J7.1 ())) (jump J7.1 ())) (jump J7.1 ())) (jump Jv0 ())) (jump Jv0 ())
private def swVarsMarkAst (hp budget tlim gu cv fl vals : Val i64) (mv : Val i32) (mo : Val i64)
    (nm : Bool) : Expr Val Cont [i64] :=
  group (sig := [[]]) (fun _ => Blocks.cons (fun _ => swVarsInitReprAst hp budget tlim gu cv fl
  vals mv mo) Blocks.nil) fun J_after => jnz (var nm) (group (sig := [[i64]]) (fun Jl =>
  Blocks.cons (fun pv => swC64 .ult (var pv.1) (var cv) fun pcv => jnz (var pcv.1) (group (sig :=
  [[]]) (fun _ => Blocks.cons (fun _ => swA64 (var pv.1) (imm 1) fun pv1 => jump Jl.1 (var pv1.1,
  ())) Blocks.nil) fun Jv1 => group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
  swVarsClearFl64Ast fl pv.1 (jump Jv1.1 ())) Blocks.nil) fun Jv0 => swVarsMarkStepAst hp fl vals
  pv.1 mo Jv0.1 Jv1.1) (swOff4 (var gu) (imm 29) fun pg29 => store (t := i32) (imm 1) (var pg29.1)
  (swOff4 (var gu) (imm 30) fun pg30 => store (t := i32) (imm 0) (var pg30.1) (jump J_after.1
  ())))) Blocks.nil) fun Jl => jump Jl.1 (imm 0, ())) (jump J_after.1 ())
private abbrev swVarsRemStepAst (hp fl vals rem v mo : Val i64) (Jv1 : Cont [i64]) :
    Expr Val Cont [i64] :=
  group (sig := [[i64]]) (fun _ => Blocks.cons (fun r28 => jump Jv1 (var r28.1, ())) Blocks.nil)
  fun J28 => swVarsVal064Ast vals v (swSext32 (imm 1) fun p1 => swShl64 (var v) (var p1.1) fun plp
  => swTr32 (var plp.1) fun lp => call (as := [i64, i32, i64]) (bs := [i64])
  "kissat_count_occurrences" (var hp, var lp.1, var mo, ()) fun dp => swSext32 (imm 1) fun p2 =>
  swShl64 (var v) (var p2.1) fun pln => swO64 (var pln.1) (imm 1) fun pln1 => swTr32 (var pln1.1)
  fun ln => call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences" (var hp, var
  ln.1, var mo, ()) fun dn => group (sig := [[i64]]) (fun _ => Blocks.cons (fun r34 => jump J28.1
  (var r34.1, ())) Blocks.nil) fun J34 => group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
  swVarsClearFl64Ast fl v (jump J34.1 (var rem, ()))) Blocks.nil) fun Jc => swC64 .ugt (var dp.1)
  (imm 0) fun c1 => jnz (var c1.1) (swC64 .ugt (var dn.1) (imm 0) fun c2 => jnz (var c2.1) (swC64
  .ule (var dp.1) (var mo) fun c3 => jnz (var c3.1) (swC64 .ule (var dn.1) (var mo) fun c4 => jnz
  (var c4.1) (swA64 (var rem) (imm 1) fun rem1 => jump J34.1 (var rem1.1, ())) (jump Jc.1 ()))
  (jump Jc.1 ())) (jump Jc.1 ())) (jump Jc.1 ())) (swVarsClearFl64Ast fl v (jump J28.1 (var rem,
  ())))
private def swVarsRemIncAst (hp budget tlim gu cv fl vals : Val i64) (mv comp : Val i32)
    (mo : Val i64) (nm : Bool) : Expr Val Cont [i64] :=
  group (sig := [[i32, i64, .bool]]) (fun _ => Blocks.cons (fun st => swVarsMarkAst hp budget tlim
  gu cv fl vals mv st.2.1 st.2.2.1) Blocks.nil) fun Jnm => jnz (var nm) (jump Jnm.1 (var comp, var
  mo, var nm, ())) (group (sig := [[i64, i64]]) (fun Jl => Blocks.cons (fun st => let rem := st.1;
  let v := st.2.1; swC64 .ult (var v) (var cv) fun pcv => jnz (var pcv.1) (group (sig := [[i64]])
  (fun _ => Blocks.cons (fun rem' => swA64 (var v) (imm 1) fun v1 => jump Jl.1 (var rem'.1, var
  v1.1, ())) Blocks.nil) fun Jv1 => swLoad32_64 (var fl) (var v) fun ldf => swO32 (imm 1) (imm
  1024) fun m1 => swO32 (var m1.1) (imm 1073741824) fun m2 => swN32 (var ldf) (var m2.1) fun ma =>
  swO32 (imm 1) (imm 1024) fun m3 => swO32 (var m3.1) (imm 1073741824) fun m4 => swC32 .eq (var
  ma.1) (var m4.1) fun peq => jnz (var peq.1) (swVarsRemStepAst hp fl vals rem v mo Jv1.1) (jump
  Jv1.1 (var rem, ()))) (group (sig := [[i32, i64, .bool]]) (fun _ => Blocks.cons (fun st2 => jump
  Jnm.1 (var st2.1, var st2.2.1, var st2.2.2.1, ())) Blocks.nil) fun J3 => swC64 .eq (var rem) (imm
  0) fun prem => jnz (var prem.1) (group (sig := [[]]) (fun _ => Blocks.cons (fun _ => swLoad32 (var
  gu) (imm 28) fun lc => swVarsClampAst lc fun comp' => swShl32 (imm 1024) (var comp'.1) fun pm =>
  swZ32 (var pm.1) fun mo' => jump J3.1 (var comp'.1, var mo'.1, imm true, ())) Blocks.nil) fun Jg
  => swLoad32 (var gu) (imm 28) fun l28 => swC32 .ult (var l28) (imm 4294967295) fun plt => jnz (var
  plt.1) (swOff4 (var gu) (imm 28) fun pg28 => swLoad32 (var gu) (imm 28) fun lc => swA32 (var lc)
  (imm 1) fun pc1 => store (t := i32) (var pc1.1) (var pg28.1) (jump Jg.1 ())) (jump Jg.1 ())) (jump
  J3.1 (var comp, var mo, var nm, ())))) Blocks.nil) fun Jl => jump Jl.1 (imm 0, imm 0, ()))

private def swVarsTopAst (hp budget tlim : Val i64) : Expr Val Cont [i64] :=
  swA64 (var hp) (imm 432) fun p => load i64 (var p.1) fun gu => swSext32 (imm 33) fun s33 =>
  swM64 (var s33.1) (imm 4) fun o33 => swA64 (var gu) (var o33.1) fun p33 => store (t := i32) (imm
  4294967295) (var p33.1) (swOff4 (var gu) (imm 32) fun p32 => store (t := i32) (imm 0) (var p32.1)
  (swA64 (var hp) (imm 928) fun psc => load i64 (var psc.1) fun lsc => call (as := [i64]) (bs :=
  [i64]) "kitten_max_vars" (var lsc, ()) fun pmv => swTr32 (var pmv.1) fun mv => swC32 .eq (var
  mv.1) (imm 0) fun pmv0 => jnz (var pmv0.1) (ret (imm 1, ())) (swC64 .eq (var budget) (imm 0) fun
  pb0 => jnz (var pb0.1) (ret (imm 1, ())) (swC64 .eq (var tlim) (imm 0) fun pt0 => jnz (var pt0.1)
  (ret (imm 1, ())) (call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (var hp, ()) fun
  ok => jnz (var ok.1) (swA64 (var hp) (imm 776) fun pcv => load i64 (var pcv.1) fun cv => swC64 .eq
  (var cv) (imm 0) fun pcv0 => jnz (var pcv0.1) (ret (imm 1, ())) (swA64 (var hp) (imm 800) fun pfl
  => load i64 (var pfl.1) fun fl => swA64 (var hp) (imm 64) fun pva => load i64 (var pva.1) fun vals
  => swLoad32 (var gu) (imm 28) fun lc0 => swVarsClampAst lc0 fun comp => swShl32 (imm 1024) (var
  comp.1) fun pm => swZ32 (var pm.1) fun mo => swLoad32 (var gu) (imm 29) fun ldg => swC32 .eq (var
  ldg) (imm 0) fun nm => swVarsRemIncAst hp budget tlim gu cv fl vals mv.1 comp.1 mo.1 nm.1)) (ret
  (imm 20, ())))))))

end SwVarsAst
private theorem swVarsTopAst_rfl (hp budget tlim : BitVec 64) :
    kissat_sweep_variables_body Val Cont (hp, budget, tlim, ()) =
      swVarsTopAst hp budget tlim := by
  set_option maxRecDepth 8192 in rfl

/-! ## 2. Pure & Framing Helpers for `kissat_sweep_variables` -/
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
    (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.1.Unsat) → VarsMem hp h' vs' R m' → Q (r, ()) m'
private structure VarsCtx (Γ : Env) (F0 : VarsF0) (h₀ : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop where
  dp : Γ.Has "kissat_dense_propagate" densePropagateSpec
  occ : Γ.Has "kissat_count_occurrences" countOccurrencesSpec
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
private abbrev VarsGuInv (F0 : VarsF0) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h₀ h : FullHdr) (gu sb : List (BitVec 32)) (R : Mem 64 → Prop) (vs : ArrVals) (m : Mem 64) :
    Prop := VarsState F0 F_cur hp h₀ h vs ∧ vs.glue_used = gu ∧ vs.scratch_buf = sb ∧
  VarsMem hp h vs R m
private abbrev VarsHwmInv (F0 : VarsF0) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h₀ h : FullHdr) (R : Mem 64 → Prop) (vs : ArrVals) (m : Mem 64) : Prop :=
  VarsState F0 F_cur hp h₀ h vs ∧ VarsHwm h vs ∧ VarsMem hp h vs R m
private abbrev VarsRecInv (F0 : VarsF0) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h₀ h : FullHdr) (nc_lo : Nat) (gu0 sb0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (nc1 : BitVec 32) (m1 : Mem 64) : Prop :=
  ∃ vs1, VarsState F0 F_cur hp h₀ h vs1 ∧ CongReprInv F_cur (2 * h.cur_vars.toNat) vs1.repr ∧
    nc_lo ≤ nc1.toNat ∧ nc1.toNat ≤ 2 * h.cur_vars.toNat ∧ (∀ i < nc1.toNat,
      (vs1.tarjan_reach[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧ vs1.glue_used = gu0 ∧
    vs1.scratch_buf = sb0 ∧ VarsMem hp h vs1 R m1

private abbrev VarsStepInv (F0 : VarsF0) (F_cur : List (List Nat)) (hp budget : BitVec 64)
    (h₀ hi : FullHdr) (rb : BitVec 64) (ci : BitVec 32) (R : Mem 64 → Prop) (_nx_rt nx_rb :
      BitVec 64) (nx_nc : BitVec 32) (hx : FullHdr) (vx : ArrVals) (m_nx : Mem 64) : Prop :=
  (nx_rb.toNat < rb.toNat ∨ nx_rb = rb) ∧ hi.CfgEq hx ∧ (ci + 1#32).toNat ≤ nx_nc.toNat ∧
  nx_nc.toNat ≤ 2 * hx.cur_vars.toNat ∧ nx_rb.toNat ≤ budget.toNat ∧ VarsState F0 F_cur hp h₀ hx vx
  ∧ CongReprInv F_cur (2 * hx.cur_vars.toNat) vx.repr ∧ VarsHwm hx vx ∧ (∀ i < nx_nc.toNat,
    (vx.tarjan_reach[i]?.getD 0#32).toNat < hx.cur_vars.toNat) ∧ VarsMem hp hx vx R m_nx

private theorem VarsState.fl_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.flags.length = h.max_vars.toNat := hst.lens .flags (by decide)
private theorem VarsState.va_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.values.length = 2 * h.max_vars.toNat := hst.lens .values (by decide)
private theorem VarsState.tr_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.tarjan_reach.length = 2 * h.max_vars.toNat := hst.lens .tarjan_reach (by decide)
private theorem VarsState.ws2_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.work_stk2.length = 2 * h.max_vars.toNat := hst.lens .work_stk2 (by decide)
private theorem VarsState.gu_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.glue_used.length = 64 := hst.lens .glue_used (by decide)
private theorem VarsState.gu_lt {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    {i : Nat} (hi : i < 64) : i < vs.glue_used.length := hst.gu_len ▸ hi
private theorem VarsState.fl_lt {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    {v : BitVec 64} (hv : v.toNat < h.cur_vars.toNat) : v.toNat < vs.flags.length :=
  hst.fl_len ▸ Nat.lt_of_lt_of_le hv hst.khdr.toBounds.dense.cur_vars_le
private theorem VarsState.fl_lt32 {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    {v : BitVec 32} (hv : v.toNat < h.cur_vars.toNat) :
    (BitVec.setWidth 64 v).toNat < vs.flags.length := by
  have hm := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hm
  rw [hst.fl_len, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
  exact Nat.lt_of_lt_of_le hv hst.khdr.toBounds.dense.cur_vars_le
private theorem vars_bv32_add1 {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    {x : BitVec 32} (hx : x.toNat < 2 * h.cur_vars.toNat) : (x + 1#32).toNat = x.toNat + 1 := by
  have h1 := hst.khdr.toBounds.dense.cur_vars_le
  have h2 := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at h2
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
private theorem vars_lt_of_mod {a : BitVec 32} {n : Nat} (h : a.toNat % 2 ^ 64 < n) :
    a.toNat < n := by have := a.isLt; omega

private theorem VarsState.ret {F0 F_cur hp h₀ h vs R Q m} (hQ : VarsPost F0 h₀ hp R Q)
    (hg₀ : SweepHdrGeom h₀ hp) (hst : VarsState F0 F_cur hp h₀ h vs) (r : BitVec 64)
    (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.1.Unsat) (hm : VarsMem hp h vs R m) :
    Q (r, ()) m :=
  hQ r h vs m hst.fr hst.cv_eq hst.fl_le (sweepHdrGeom_of_frame hg₀ hst.khdr.toBounds
    hst.fr.hdr.cfg) ⟨F_cur, hst.dw⟩ hst.lens hst.refs hst.tmk hr huns hm

private theorem vars_merge_eq {h h' : FullHdr} {hp sub vs vs_sub R m} (hsub : sub ⊆ sweepVarsArrs)
    (hnd : sub.Nodup) (hcfg : h.CfgEq h') (hout : ∀ a, a ∉ sub → vs_sub a = vs a) (hm : (Eq
      (h'.At hp) ⋆ ArrSet h' sub vs_sub ⋆ ArrSet h (sweepVarsArrs.filter (· ∉ sub)) vs ⋆ R) m) :
    VarsMem hp h' vs_sub R m := by
  obtain ⟨hm', _, _⟩ := arrSet_merge_call hsub sweepVarsArrs_nodup hnd hcfg hm
  have hvs : (ArrVals.ofFn fun a => if a ∈ sub then vs_sub a else vs a) = vs_sub := ArrVals.ext
    fun a => by rw [ArrVals.get_ofFn]; by_cases hmem : a ∈ sub <;> simp [hmem, hout]
  rwa [hvs] at hm'

private theorem vars_watch_layout {F0 F_cur h vs} (hd : SweepDenseInvW F0 F_cur h vs) :
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
  have hw := hd.witness.watches; simp only [ModeWatchesInv, hd.dense_nz, ↓reduceIte] at hw; exact
    hw.layout

private theorem vars_set_arr {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    (a : ArrayFieldTag) {xs : List (Val a.elemTy)}
    (ha : a = .flags ∨ a = .glue_used ∨ a = .repr ∨ a = .tarjan_reach ∨ a = .work_stk2)
    (hlen : xs.length = expectedArrLen h a) : VarsState F0 F_cur hp h₀ h (vs.set a xs) := by
  have hne : ∀ b ∈ [ArrayFieldTag.values, .arena, .watch_vec, .watch_stk, .level, .reason,
      .trail, .trail_pos, .frame_trail, .lit_mark, .tarjan_mark], b ≠ a := by
    intro b hb he; subst he; rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;>
      rcases hb with h | h | h | h | h | h | h | h | h | h | h <;> cases h
  have gs (c) (hc : c ∈ [ArrayFieldTag.values, .arena, .watch_vec, .watch_stk, .level, .reason,
      .trail, .trail_pos, .frame_trail, .lit_mark, .tarjan_mark]) :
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
       exact hst.tmk, by rw [show (vs.set a xs).arena = vs.arena from gs .arena (by simp)]
                         exact hst.refs⟩

private theorem vars_ext {hp h vs R m} (a : ArrayFieldTag) (ha : a ∈ sweepVarsArrs)
    (atom : Mem 64 → Prop) (hat : arrAtom h a vs = atom) (hm : VarsMem hp h vs R m) :
    (Eq (h.At hp) ⋆ atom ⋆ ArrSet h (sweepVarsArrs.erase a) vs ⋆ R) m := by
  dsimp only [VarsMem] at hm; rw [ArrSet.extract (a := a) ha, hat] at hm
  exact sep_cast hm (by ac_rfl)

private theorem vars_nlits_eq {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    (h.cur_vars <<< (BitVec.setWidth 64 (1#32))).toNat = 2 * h.cur_vars.toNat := by
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  rw [show (h.cur_vars <<< (BitVec.setWidth 64 (1#32)) : BitVec 64) = h.cur_vars <<< 1 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by omega)

private theorem vars_carve {hp h vs R m} (sub : List ArrayFieldTag) (hsub : sub ⊆ sweepVarsArrs)
    (hnd : sub.Nodup) (hm : VarsMem hp h vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ ArrSet h (sweepVarsArrs.filter (· ∉ sub)) vs ⋆ R) m := by
  dsimp only [VarsMem] at hm; rw [ArrSet.carve sub hsub sweepVarsArrs_nodup hnd] at hm
  exact sep_cast hm (by ac_rfl)

private theorem vars_arr_reasm {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (a : ArrayFieldTag) (ha : a ∈ sweepVarsArrs) (hne : a ∉ sweepVarsArrs.erase a)
    (xs : List (Val a.elemTy)) (atom : Mem 64 → Prop) (hat : arrAtom h a (vs.set a xs) = atom)
    (hm : (Eq (h.At hp) ⋆ atom ⋆ ArrSet h (sweepVarsArrs.erase a) vs ⋆ R) m) :
    VarsMem hp h (vs.set a xs) R m := by
  rw [VarsMem, ArrSet.extract (a := a) ha, hat, ArrSet.set_of_not_mem hne xs]; framecalc

private theorem vars_gu_upd_mem {F0 F_cur hp h₀ h st R m xs} (hst : VarsState F0 F_cur hp h₀ h st)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used xs ⋆
      ArrSet h (sweepVarsArrs.erase .glue_used) st ⋆ R) m) (hx : xs.length = 64) :
    ∃ st', VarsState F0 F_cur hp h₀ h st' ∧ VarsMem hp h st' R m :=
  ⟨st.set .glue_used xs, vars_set_arr hst .glue_used (Or.inr (Or.inl rfl)) hx,
    vars_arr_reasm .glue_used (by decide) (by decide) xs (array (t := i32) _ xs) rfl hm⟩

private theorem vars_set_gu_hwm {F0 F_cur hp h₀ h vs} (R : Mem 64 → Prop) {m : Mem 64}
    (hst : VarsState F0 F_cur hp h₀ h vs) (gu' : List (BitVec 32)) (hlen : gu'.length = 64)
    (hhwm : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu'[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf))
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      ArrSet h (sweepVarsArrs.erase .glue_used) vs ⋆ R) m) :
    ∃ vs', VarsState F0 F_cur hp h₀ h vs' ∧ VarsHwm h vs' ∧ VarsMem hp h vs' R m :=
  ⟨vs.set .glue_used gu', vars_set_arr hst .glue_used (Or.inr (Or.inl rfl)) hlen,
    by rw [VarsHwm, show (vs.set .glue_used gu').scratch_buf = vs.scratch_buf from
      @ArrVals.get_set_ne vs .glue_used .scratch_buf (by decide) _,
      show (vs.set .glue_used gu').glue_used = gu' from rfl]; exact hhwm,
    vars_arr_reasm .glue_used (by decide) (by decide) gu' (array (t := i32) _ gu') rfl hm⟩

private theorem vars_set_fl {F0 F_cur hp h₀ h vs} (R : Mem 64 → Prop) {m : Mem 64}
    (hst : VarsState F0 F_cur hp h₀ h vs) (fl' : List (BitVec 32))
    (hlen : fl'.length = h.max_vars.toNat) (hm : (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
      ArrSet h (sweepVarsArrs.erase .flags) vs ⋆ R) m) :
    VarsState F0 F_cur hp h₀ h (vs.set .flags fl') ∧ (vs.set .flags fl').glue_used = vs.glue_used ∧
    (vs.set .flags fl').scratch_buf = vs.scratch_buf ∧ VarsMem hp h (vs.set .flags fl') R m :=
  ⟨vars_set_arr hst .flags (Or.inl rfl) hlen,
    @ArrVals.get_set_ne vs .flags .glue_used (by decide) fl',
    @ArrVals.get_set_ne vs .flags .scratch_buf (by decide) fl',
    vars_arr_reasm .flags (by decide) (by decide) fl' (array (t := i32) _ fl') rfl hm⟩

private theorem vars_denseProp_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hDP : Γ.Has "kissat_dense_propagate" densePropagateSpec) (hst : VarsState F0 F_cur hp h₀ h vs)
    (hm : VarsMem hp h vs R m) {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hk : ∀ ok h' vs' m', h'.cur_level = 0#64 → h.CfgEq h' → VarsState F0 F_cur hp h₀ h' vs' →
      (ok = true ↔ h'.inconsistent = 0#64) → (ok = false → F0.1.Unsat) →
      (∀ a, a ∉ densePropArrs → vs' a = vs a) → VarsMem hp h' vs' R m' → wp Γ Q X (k (ok, ()))
      m') : wp Γ Q X (Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (Arg.var hp,
      ()) k) m := by
  have hm_c := vars_carve densePropArrs densePropArrs_sub_sweepVars densePropArrs_nodup hm
  c0_hcall hDP; refine ⟨h, F0.1, F_cur, vs, _, hst.khdr.toBounds.dense, arrLensOk_subset
    densePropArrs_sub_sweepVars hst.lens, hst.dw.witness.toLevel0 hst.dw.cur_level_zero,
    hst.dw.arena_nodup, hst.dw.dense_nz, by framecalc using hm_c, fun ok h' vs_s m' hfr' hb'
      hlen' hl0' hnd' hte' hok1 hok0 hm' => ?_⟩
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
        vals_domain := hva ▸ hl0'.vals_domain, vals_true_iff := hva ▸ htr ▸ hl0'.vals_true_iff
        vals_false_iff := hva ▸ htr ▸ hl0'.vals_false_iff, lvl_zero := hlv ▸ htr ▸ hl0'.lvl_zero
        level0_sound := htr ▸ hl0'.level0_sound, trail_pos_inv := htp ▸ htr ▸ hl0'.trail_pos_inv
        level0_rsn_none := hrs ▸ htr ▸ hl0'.level0_rsn_none } (har ▸ hnd') (fun l hl => by
          rw [show vs'.lit_mark = vs.lit_mark from h_out .lit_mark (by decide)]
          exact hst.dw.lit_marks_clear l (hmv ▸ hl)) (hfr'.dense_mode ▸ hst.dw.dense_nz) (by
          rw [show vs'.frame_trail = vs.frame_trail from h_out .frame_trail (by decide)]
          exact Nat.le_trans (hst.dw.witness.frame_trail_lt 0 (Nat.zero_le _)) hte'),
      arrLensOk_merge hcfg hst.lens (fun a ha => by
        rw [show vs' a = vs_s a from h_in a ha]; exact hlen' a ha) h_out,
      by rw [hcv, show vs'.tarjan_mark = vs.tarjan_mark from h_out .tarjan_mark (by decide)]
         exact hst.tmk,
      by rw [har]; exact hfr'.arena_refs.trans hst.refs⟩ hok1 (fun hf => (hok0 hf).1) h_out hm_m'

private theorem vars_count_occ_wp {Γ Q X F0 F_cur h vs hp R m}
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec) (hb : DenseHdrBounds h)
    (dw : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarsArrs vs)
    (lit : BitVec 32) (mo : BitVec 64) (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hm : VarsMem hp h vs R m) {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ dp : BitVec 64, VarsMem hp h vs R m → wp Γ Q X (k (dp, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences"
      (Arg.var hp, Arg.var lit, Arg.var mo, ()) k) m := by
  have hm' := hm; dsimp only [VarsMem] at hm'; rw [ArrSet.extract (a := .watch_vec) (by decide),
    ArrSet.extract (a := .watch_stk) (by decide)] at hm'; dsimp only [arrAtom] at hm'; c0_hcall hOcc
  refine ⟨h, vs.watch_vec, vs.watch_stk, _, occCountOk_of_layout hb hlit
    (hlens .watch_vec (by decide)) (hlens .watch_stk (by decide)) (vars_watch_layout dw),
    by framecalc, fun r => hk r hm⟩

private theorem vars_k6_bounds {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    (hk : SweepKittenHdr h hp) (hlens : ArrLensOk h sweepVarsArrs vs) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    L.mv32 = (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ∧
    (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat = L.k6Base ∧
    BitVec.signExtend 64 (1280#32 + L.mv32 <<< 1) = BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) ∧
    (11#64 : BitVec 64).toNat + (1280#32 + L.mv32 <<< 1).toNat < vs.scratch_buf.length ∧
    (24#64 : BitVec 64).toNat + (1280#32 + L.mv32 <<< 1).toNat < vs.scratch_buf.length := by
  intro L; have hL := sweep_layout_valid hk.scr_ge hk.toBounds.scratch_cap_lt
  have hmv_le := (sweep_maxV_bounds hk.scr_ge).2.1
  obtain ⟨hk6, hk6'⟩ := classes_k6_base_toNat L hL hmv_le
  have hle32 := (classes_k6_scr_le h vs.scratch_buf.length 0 hk.scr_ge hk.toBounds.scratch_cap_lt
    (hlens .scratch_buf (by decide))).1
  have hklt : 2 * (1280#32 + L.mv32 <<< 1).toNat < 2 ^ 32 := by
    rw [hk6']; dsimp only [L, KittenLayout.k6Base] at hmv_le ⊢; omega
  have hmv_eq : L.mv32 = (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 := by
    unfold KittenLayout.mv32; have hkmv := Proofs.Kitten.kittenLayout_mv32_toNat hL
    exact BitVec.eq_of_toNat_eq (by
      change (kittenLayoutOfCap h.scratch_cap.toNat).mv32.toNat = _
      rw [hkmv, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have : (kittenLayoutOfCap h.scratch_cap.toNat).maxV =
          kittenMaxVars h.scratch_cap.toNat := rfl; omega)
  refine ⟨hmv_eq, hk6, BitVec.eq_of_toNat_eq (by
      simp only [BitVec.signExtend, BitVec.toInt_eq_toNat_cond, hklt, ↓reduceIte,
        BitVec.toNat_ofInt, BitVec.toNat_setWidth]; omega), ?_, ?_⟩ <;>
    · rw [hk6']; have h1 : (11#64 : BitVec 64).toNat = 11 := rfl; have h2 : (24#64 :
        BitVec 64).toNat = 24 := rfl; dsimp only [L, KittenLayout.k6Base] at hle32 ⊢; omega

private theorem vars_bv64_shl1_add {v : BitVec 64} {cv mv : Nat}
    (hv : v.toNat < cv) (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    (v <<< (BitVec.setWidth 64 (1#32))).toNat = 2 * v.toNat ∧
    ((v <<< (BitVec.setWidth 64 (1#32))) ||| 1#64).toNat = 2 * v.toNat + 1 ∧
    ((v <<< (BitVec.setWidth 64 (1#32))).setWidth 32).toNat = 2 * v.toNat ∧
    (((v <<< (BitVec.setWidth 64 (1#32))) ||| 1#64).setWidth 32).toNat = 2 * v.toNat + 1 ∧
    (v + 1#64).toNat = v.toNat + 1 ∧ 2 * v.toNat + 1 < 2 * mv := by
  have hmx := hmv; unfold dimacsBound at hmx
  have hsh : (v <<< (BitVec.setWidth 64 (1#32))).toNat = 2 * v.toNat := by
    rw [show (v <<< (BitVec.setWidth 64 (1#32)) : BitVec 64) = v <<< 1 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have hor : ((v <<< (BitVec.setWidth 64 (1#32))) ||| 1#64).toNat = 2 * v.toNat + 1 := by
    rw [BitVec.toNat_or, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq; intro k; rcases k with _ | k
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (1 : Nat) / 2 = 0 by omega, show (2 * v.toNat + 1) / 2 = v.toNat by omega]
  refine ⟨hsh, hor, by rw [BitVec.toNat_setWidth, hsh, Nat.mod_eq_of_lt (by omega)], by
      rw [BitVec.toNat_setWidth, hor, Nat.mod_eq_of_lt (by omega)], by rw [BitVec.toNat_add,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)], by omega⟩

private theorem vars_bv32_shl1 {v : BitVec 32} {cv mv : Nat}
    (hv : v.toNat < cv) (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    (BitVec.setWidth 64 (v <<< 1#32)).toNat = 2 * v.toNat ∧
    (BitVec.setWidth 64 v).toNat = v.toNat ∧ 2 * v.toNat < 2 * mv := by
  have hmx := hmv; unfold dimacsBound at hmx
  have hsh : (v <<< 1#32 : BitVec 32).toNat = 2 * v.toNat := by
    rw [show (v <<< 1#32 : BitVec 32) = v <<< 1 from rfl, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [BitVec.toNat_setWidth, hsh, Nat.mod_eq_of_lt (by omega)],
    by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)], by omega⟩

private theorem vars_clamp_wp {Γ Q X} (c0 : BitVec 32) {m : Mem 64}
    (k : Tup Val [i32] → Expr Val Cont [i64]) (hk : ∀ c, wp Γ Q X (k (c, ())) m) :
    wp Γ Q X (swVarsClampAst c0 k) m :=
  wp_join_state1 (fun x : BitVec 32 => x) (fun _ m' => m' = m)
    (fun _ c _ hm' => by subst hm'; rw [Blocks.get_here]; exact hk c)
    (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))

private theorem vars_occ2_wp {Γ Q X F0 F_cur h vs hp R m}
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec) (hb : SweepHdrBounds h)
    (dw : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarsArrs vs)
    (v mo : BitVec 64) (hv : v.toNat < h.cur_vars.toNat) (hm : VarsMem hp h vs R m)
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ dp dn, VarsMem hp h vs R m → wp Γ Q X (k dp dn) m) :
    wp Γ Q X (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences"
      (Arg.var hp, Arg.var ((v <<< BitVec.setWidth 64 1#32).setWidth 32), Arg.var mo, ()) fun dp =>
      swSext32 (Arg.imm 1) fun p2 => swShl64 (Arg.var v) (Arg.var p2.1) fun pln =>
      swO64 (Arg.var pln.1) (Arg.imm 1) fun pln1 => swTr32 (Arg.var pln1.1) fun ln =>
      Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences"
        (Arg.var hp, Arg.var ln.1, Arg.var mo, ()) fun dn => k dp dn) m := by
  obtain ⟨_, _, hlp, hln, _, _⟩ := vars_bv64_shl1_add hv hb.dense.cur_vars_le hb.dense.max_vars_lt
  refine vars_count_occ_wp hOcc hb.dense dw hlens _ mo (by rw [hlp]; omega) hm fun dp hm1 => by
    sym => fsteps_nogrp; ftactic =>
      refine vars_count_occ_wp hOcc hb.dense dw hlens _ mo ?_ hm1 fun dn hm2 =>
        hk (dp, ()) (dn, ()) hm2
      change (BitVec.setWidth 32 (v <<< (BitVec.setWidth 64 1#32) ||| 1#64)).toNat <
        2 * h.cur_vars.toNat; rw [hln]; omega

private theorem vars_clear_fl64_wp {Γ Q X F0 F_cur h₀ h vs hp R m}
    (hst : VarsState F0 F_cur hp h₀ h vs) (v : BitVec 64) (hv : v.toNat < h.cur_vars.toNat)
    (hm : VarsMem hp h vs R m) (k : Expr Val Cont [i64]) (hk : ∀ vs' m', VarsState F0 F_cur hp h₀
      h vs' → vs'.glue_used = vs.glue_used → vs'.scratch_buf = vs.scratch_buf →
      VarsMem hp h vs' R m' → wp Γ Q X k m') : wp Γ Q X (swVarsClearFl64Ast h.flags v k) m := by
  have hfl_len := hst.fl_len; have hmx := hst.khdr.toBounds.dense.max_vars_lt
  unfold dimacsBound at hmx; have hv_bd : v.toNat < vs.flags.length := hst.fl_lt hv
  have hv4_lt : 4 * v.toNat < 2 ^ 64 := by rw [hfl_len] at hv_bd; omega
  have hm' := vars_ext .flags (by decide) (array _ _) rfl hm; clear hm
  dsimp only [swVarsClearFl64Ast, swOff4_64, swLoad32_64]; sym => fsteps_nogrp; ftactic =>
    rename_i pk hpk _ hm'; obtain ⟨hst', hgu', hsb', hm''⟩ := vars_set_fl R hst pk
      (by rw [hpk]; exact List.length_set.trans hfl_len) (sep_cast hm' (by ac_rfl))
    exact hk _ _ hst' hgu' hsb' hm''

private theorem vars_clear_fl64_j0_wp {Γ Q X F0 F_cur hp h₀ h gu sb R} {J : Cont []} {vs m}
    (hJ : ∀ vs' m', VarsGuInv F0 F_cur hp h₀ h gu sb R vs' m' → J () m')
    (hst : VarsState F0 F_cur hp h₀ h vs) (hgu : vs.glue_used = gu) (hsb : vs.scratch_buf = sb)
    (v : BitVec 64) (hv : v.toNat < h.cur_vars.toNat) (hm : VarsMem hp h vs R m) :
    wp Γ Q X (swVarsClearFl64Ast h.flags v (Expr.jump J ())) m :=
  vars_clear_fl64_wp hst v hv hm _ fun vs' m' hst' hgu' hsb' hm' => by
    sym => fstep; exact hJ vs' m' ⟨hst', hgu'.trans hgu, hsb'.trans hsb, hm'⟩

private theorem vars_clear_fl64_j1_wp {Γ Q X F0 F_cur hp h₀ h gu sb R} {J : Cont [i64]}
    {x : Val i64} {vs m} (hJ : ∀ vs' m', VarsGuInv F0 F_cur hp h₀ h gu sb R vs' m' → J (x, ()) m')
    (hst : VarsState F0 F_cur hp h₀ h vs) (hgu : vs.glue_used = gu) (hsb : vs.scratch_buf = sb)
    (v : BitVec 64) (hv : v.toNat < h.cur_vars.toNat) (hm : VarsMem hp h vs R m) :
    wp Γ Q X (swVarsClearFl64Ast h.flags v (Expr.jump J (Arg.var x, ()))) m :=
  vars_clear_fl64_wp hst v hv hm _ fun vs' m' hst' hgu' hsb' hm' => by
    sym => fstep; exact hJ vs' m' ⟨hst', hgu'.trans hgu, hsb'.trans hsb, hm'⟩

/-! ## 3. Phase Helpers (`Post`, `Recollect`, `MainLoop`, `InitRepr`, `Mark`, `RemInc`) -/

private theorem vars_post_loop_wp {Γ Q X F0 F_cur hp h₀ h vs mo R m} {Jli : Cont [i64, i64]}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hm : VarsMem hp h vs R m)
    (hJli : ∀ r pv st' m', VarsState F0 F_cur hp h₀ h st' ∧ VarsMem hp h st' R m' →
      Jli (r, pv, ()) m') :
    wp Γ Q X (swVarsPostLoopAst hp h.cur_vars h.flags h.values mo Jli) m := by
  dsimp only [swVarsPostLoopAst]
  refine wp_while_state (ts := [i64]) (α := BitVec 64 × ArrVals) (fun st => (st.1, ()))
    (fun st => h.cur_vars.toNat - st.1.toNat) (fun (pv, st) mp => pv.toNat ≤ h.cur_vars.toNat ∧
      VarsState F0 F_cur hp h₀ h st ∧ VarsMem hp h st R mp)
    (fun _ hJl => by sym => (fstep; exact hJl (0#64, vs) m ⟨Nat.zero_le _, hst, hm⟩)) ?_
  rintro Jl ⟨pv, st⟩ mp ⟨hpv_le, hst_p, hmp⟩ hJl; rw [Blocks.get_here]; dsimp only; sym =>
    fsteps_nogrp
    · ftactic =>
      have hpv_lt : pv.toNat < h.cur_vars.toNat := by assumption
      obtain ⟨h2pv, _, _, _, hpv1, _⟩ := vars_bv64_shl1_add hpv_lt
        hst_p.khdr.toBounds.dense.cur_vars_le hst_p.khdr.toBounds.dense.max_vars_lt
      have hpv_fl := hst_p.fl_lt hpv_lt; refine wp_join_state1 (fun x : BitVec 64 => x)
        (fun _ m' => ∃ st', VarsState F0 F_cur hp h₀ h st' ∧ VarsMem hp h st' R m') ?_ ?_
      · rintro _ _ m' ⟨st', hst', hm'⟩; sym => fsteps_nogrp; ftactic =>
          exact hJl (pv + 1#64, st') _ (by dsimp only; rw [hpv1]; omega)
            ⟨by rw [hpv1]; exact hpv_lt, hst', hm'⟩
      · intro _ hJn; have hmp_fl := vars_ext .flags (by decide) (array _ _) rfl hmp
        sym =>
          fsteps_nogrp
          · ftactic =>
            refine wp_join_state1 (fun x : BitVec 64 => x) (fun _ m' =>
              ∃ st', VarsState F0 F_cur hp h₀ h st' ∧ VarsMem hp h st' R m') ?_ ?_
            · rintro _ d m' ⟨st', hst', hm'⟩; exact vars_clear_fl64_wp hst' pv hpv_lt hm' _
                fun st2 m2 hst2 _ _ hm2 => hJn d m2 ⟨st2, hst2, hm2⟩
            · intro _ _; have hmp_va := vars_ext .values (by decide) (array _ _) rfl hmp
              have hpv_va : (pv <<< (BitVec.setWidth 64 (1#32))).toNat < st.values.length := by
                rw [hst_p.va_len, h2pv]; omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                  refine vars_occ2_wp ctx.occ hst_p.khdr.toBounds hst_p.dw hst_p.lens pv mo
                    hpv_lt hmp fun dp dn _ => ?_
                  sym =>
                    fsteps_nogrp
                    · exact hJli 1#64 pv st mp ⟨hst_p, hmp⟩
                    all_goals exact ⟨st, hst_p, hmp⟩
                · ftactic => exact ⟨st, hst_p, hmp⟩
          · ftactic => exact ⟨st, hst_p, hmp⟩
    · ftactic => exact hJli 0#64 pv st mp ⟨hst_p, hmp⟩

private theorem vars_post_wp {Γ Q X F0 F_cur h₀ h hp budget mo rb vs R m} (ctx : VarsCtx Γ F0 h₀ hp
    R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hm : VarsMem hp h vs R m) :
    wp Γ Q X (swVarsPostAst hp budget h.glue_used h.cur_vars h.flags h.values mo rb) m := by
  dsimp only [swVarsPostAst]; sym =>
    fsteps_nogrp
    · ftactic =>
      have hinc : h.inconsistent ≠ 0#64 := by assumption
      exact hst.ret ctx.post ctx.geom 20#64 (Or.inr rfl) (fun _ =>
        sweepDenseInvW_unsat_of_inconsistent hst.dw hinc) hm
    · ftactic =>
      have h28 := hst.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
      have h29 := hst.gu_lt (i := (29#64 : BitVec 64).toNat) (by decide)
      have h30 := hst.gu_lt (i := (30#64 : BitVec 64).toNat) (by decide)
      have h32 := hst.gu_lt (i := (32#64 : BitVec 64).toNat) (by decide)
      refine wp_join_state (ts := [i64, i64]) (fun st : BitVec 64 × BitVec 64 × ArrVals =>
        (st.1, st.2.1, ())) (fun (_, _, st) mi => VarsState F0 F_cur hp h₀ h st ∧
        VarsMem hp h st R mi) ?_ fun _ hJli => vars_post_loop_wp ctx hst hm fun r pv st' m' h =>
          hJli (r, pv, st') m' h
      rintro _ ⟨_, _, st⟩ mi ⟨hst', hmi⟩; rw [Blocks.get_here]; dsimp only; refine wp_join0
        (fun m' => ∃ st2, VarsState F0 F_cur hp h₀ h st2 ∧ VarsMem hp h st2 R m') ?_ ?_
      · intro _ _ ⟨st2, hst2, hm2⟩; rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic =>
          have h32' := hst2.gu_lt (i := (32#64 : BitVec 64).toNat) (by decide)
          refine wp_join_state1 (fun x : BitVec 32 => x) (fun _ m' => ∃ st3, VarsState F0 F_cur hp
            h₀ h st3 ∧ VarsMem hp h st3 R m') ?_ (fun _ _ => by sym => (fsteps_nogrp; all_goals
              exact ⟨st2, hst2, hm2⟩))
          rintro _ sw32 m' ⟨st3, hst3, hm3⟩; have hgu3 := hst3.gu_len
          have hm3' := vars_ext .glue_used (by decide) (array _ _) rfl hm3
          sym => fsteps_nogrp; ftactic =>
            rename_i pk hpk _ hm_sw; obtain ⟨st4, hst4, hm4⟩ := vars_gu_upd_mem (R := R)
              (xs := pk) hst3 (sep_cast hm_sw (by ac_rfl)) (by rw [hpk, List.length_set, hgu3])
            exact hst4.ret ctx.post ctx.geom 1#64 (Or.inl rfl) (fun hc => by cases hc) hm4
      · intro _ hJend; have hgu_s : st.glue_used.length = 64 := hst'.gu_len
        have h29' := hst'.gu_lt (i := (29#64 : BitVec 64).toNat) (by decide)
        have h30' := hst'.gu_lt (i := (30#64 : BitVec 64).toNat) (by decide)
        have h28' := hst'.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
        have hmi_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmi; sym =>
          fsteps_nogrp
          · ftactic =>
            clear hmi; refine wp_join0 (fun m' => ∃ st2, VarsState F0 F_cur hp h₀ h st2 ∧
              VarsMem hp h st2 R m') (fun _ _ ⟨st2, hst2, hm2⟩ => by
                rw [Blocks.get_here]; exact hJend _ ⟨st2, hst2, hm2⟩) fun _ _ => by
              sym =>
                fsteps_nogrp <;> ftactic =>
                  exact vars_gu_upd_mem hst' (sep_cast (by assumption) (by ac_rfl)) (by omega)
          · ftactic => exact ⟨st, hst', hmi⟩

private theorem vars_rec_flag_wp {Γ Q X F0 F_cur h₀ h} {vs_r vs0 : ArrVals} {hp R mr}
    {nc_base nc_i rv : BitVec 32} {Jr : Cont [i32]} (hst_r : VarsState F0 F_cur hp h₀ h vs_r)
    (hrep_r : CongReprInv F_cur (2 * h.cur_vars.toNat) vs_r.repr)
    (hmr_gu : vs_r.glue_used = vs0.glue_used) (hmr_sb : vs_r.scratch_buf = vs0.scratch_buf)
    (hlo : nc_base.toNat ≤ nc_i.toNat) (hhi : nc_i.toNat ≤ 2 * h.cur_vars.toNat)
    (hbd_i : ∀ i < nc_i.toNat, (vs_r.tarjan_reach[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hrv_lt : rv.toNat < h.cur_vars.toNat) (hmr : VarsMem hp h vs_r R mr) (hJr : ∀ nc2 m2,
      VarsRecInv F0 F_cur hp h₀ h nc_base.toNat vs0.glue_used vs0.scratch_buf R nc2 m2 →
      Jr (nc2, ()) m2) : wp Γ Q X (swVarsRecFlagAst h.cur_vars h.flags h.tarjan_reach rv nc_i Jr)
      mr := by
  dsimp only [swVarsRecFlagAst]; have hnl_eq := vars_nlits_eq hst_r
  have hrv_fl := hst_r.fl_lt32 hrv_lt; refine wp_join_state1 (fun x : BitVec 32 => x)
    (VarsRecInv F0 F_cur hp h₀ h nc_base.toNat vs0.glue_used vs0.scratch_buf R) ?_ ?_
  · rintro _ nc3 m3 ⟨vs3, hst3, hrep3, hlo3, hhi3, hbd3, hgu3, hsb3, hm3⟩
    have hrv_fl3 := hst3.fl_lt32 hrv_lt; have hm3_f := vars_ext .flags (by decide) (array _ _) rfl
      hm3; clear hm3; rw [Blocks.get_here]; dsimp only; sym => fsteps_nogrp; ftactic =>
      rename_i fl3' hfl3' _ hm_f; have hfl3_rw : fl3' = vs3.flags.set (BitVec.setWidth 64 rv).toNat
          (vs3.flags[(BitVec.setWidth 64 rv).toNat] ||| 1024#32 ||| 536870912#32) := by
        rw [hfl3']; congr 1
      obtain ⟨hst3', hgu3', hsb3', hm3'⟩ := vars_set_fl R hst3 fl3'
        (hfl3_rw ▸ List.length_set.trans hst3.fl_len) (sep_cast hm_f (by ac_rfl))
      exact ⟨vs3.set .flags fl3', hst3', hrep3, hlo3, hhi3, hbd3, hgu3'.trans hgu3,
        hsb3'.trans hsb3, hm3'⟩
  · intro _ _; have hmr_fl := vars_ext .flags (by decide) (array _ _) rfl hmr
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hnc_lt : nc_i.toNat < 2 * h.cur_vars.toNat := by
          have := vars_lt_of_mod (by assumption : nc_i.toNat % 2 ^ 64 < _)
          change nc_i.toNat < (h.cur_vars <<< (BitVec.setWidth 64 1#32)).toNat at this
          rwa [hnl_eq] at this
        have hnc1 := vars_bv32_add1 hst_r hnc_lt; have hnc_w : (BitVec.setWidth 64 nc_i).toNat =
          nc_i.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans nc_i.isLt (by
            decide))]
        have hnc_bd : (BitVec.setWidth 64 nc_i).toNat < vs_r.tarjan_reach.length := by
          have := hst_r.khdr.toBounds.dense.cur_vars_le; rw [hst_r.tr_len, hnc_w]; omega
        have hm_t := vars_ext .tarjan_reach (by decide) (array _ _) rfl hmr; clear hmr_fl hmr
        sym => fsteps_nogrp; ftactic =>
          rename_i pk_t hpk_t _ hm_t2; let trc' := vs_r.tarjan_reach.set (BitVec.setWidth 64
            nc_i).toNat rv
          have htrc_eq : trc' = pk_t := by dsimp [trc']; rw [hnc_w]; exact hpk_t.symm
          have hst_t := vars_set_arr hst_r .tarjan_reach (xs := trc')
            (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (List.length_set.trans hst_r.tr_len)
          have hbd_t : ∀ i < (nc_i + 1#32).toNat, ((vs_r.set .tarjan_reach
              trc').tarjan_reach[i]?.getD 0#32).toNat < h.cur_vars.toNat := fun i hi => by
            rw [hnc1] at hi; change (trc'[i]?.getD 0#32).toNat < h.cur_vars.toNat
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt' | rfl
            · rw [List.getElem?_set_ne (by omega)]; exact hbd_i i hlt'
            · rw [← hnc_w, List.getElem?_set_self hnc_bd, Option.getD_some]; exact hrv_lt
          have hnc1' : (nc_i + 1 : BitVec 32).toNat = nc_i.toNat + 1 := hnc1
          refine ⟨vs_r.set .tarjan_reach trc', hst_t, hrep_r, by rw [hnc1']; omega,
            by rw [hnc1']; omega, hbd_t,
            (@ArrVals.get_set_ne vs_r .tarjan_reach .glue_used (by decide) trc').trans
              hmr_gu, (@ArrVals.get_set_ne vs_r .tarjan_reach .scratch_buf (by decide) trc').trans
              hmr_sb, vars_arr_reasm .tarjan_reach (by decide) (by decide) trc' (array (t := i32) _
              trc') rfl (sep_cast (htrc_eq ▸ hm_t2) (by ac_rfl))⟩
      all_goals exact ⟨vs_r, hst_r, hrep_r, hlo, hhi, hbd_i, hmr_gu, hmr_sb, hmr⟩

private theorem vars_recollect_step_wp {Γ Q X F0 F_cur h₀ h vs R m}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec) {hp : BitVec 64}
    {nc_base nc_i lit : BitVec 32} {Jn : Cont [i32]} (hst_i : VarsState F0 F_cur hp h₀ h vs)
    (hrep_i : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr) (hlo : nc_base.toNat ≤ nc_i.toNat)
    (hhi : nc_i.toNat ≤ 2 * h.cur_vars.toNat) (hbd_i : ∀ i < nc_i.toNat,
      (vs.tarjan_reach[i]?.getD 0#32).toNat < h.cur_vars.toNat) (hmi : VarsMem hp h vs R m)
    (hJn : ∀ nc1 m1, VarsRecInv F0 F_cur hp h₀ h nc_base.toNat vs.glue_used vs.scratch_buf R nc1
      m1 → Jn (nc1, ()) m1) : wp Γ Q X (swVarsRecollectLitAst h.cur_vars h.flags h.values h.repr
      (h.cur_vars <<< (BitVec.setWidth 64 (1#32))) h.tarjan_reach nc_i lit Jn) m := by
  dsimp only [swVarsRecollectLitAst]; have hcv_le := hst_i.khdr.toBounds.dense.cur_vars_le
  have hmv_lt := hst_i.khdr.toBounds.dense.max_vars_lt; have hnl_eq := vars_nlits_eq hst_i; sym =>
    fsteps_nogrp
    · ftactic =>
      have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
        have := vars_lt_of_mod (by assumption : lit.toNat % 2 ^ 64 < _); rwa [hnl_eq] at this
      have hmi_rp := vars_ext .repr (by decide) (array _ _) rfl hmi; c0_hcall hFind
      refine ⟨F_cur, 2 * h.cur_vars.toNat, vs.repr, _, hrep_i, hlit_lt, by framecalc using hmi_rp,
        fun r rp' mr hlen_r hrep_r _ _ _ _ => ?_⟩
      let vs_r := vs.set .repr rp'; have hst_r := vars_set_arr hst_i .repr (Or.inr (Or.inr (Or.inl
        rfl))) (hlen_r.trans (hst_i.lens .repr (by decide)))
      have hmr : VarsMem hp h vs_r R mr := vars_arr_reasm .repr (by decide) (by decide) rp'
        (array (t := i32) _ rp') rfl (by framecalc)
      have hmr_gu : vs_r.glue_used = vs.glue_used := @ArrVals.get_set_ne vs .repr .glue_used (by
        decide) _
      have hmr_sb : vs_r.scratch_buf = vs.scratch_buf :=
        @ArrVals.get_set_ne vs .repr .scratch_buf (by decide) _
      sym => fsteps_nogrp; ftactic =>
        let rv := r >>> 1#32; refine wp_join_state1 (fun x : BitVec 32 => x) (VarsRecInv F0 F_cur hp
          h₀ h nc_base.toNat vs.glue_used vs.scratch_buf R) (fun _ nc2 m2 hst2 => hJn nc2 m2 hst2)
          fun Jr hJr => by
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hrv_lt := vars_lt_of_mod (by assumption : rv.toNat % 2 ^ 64 < h.cur_vars.toNat)
              have hrv_fl := hst_r.fl_lt32 hrv_lt; have hmr_fl := vars_ext .flags (by decide) (array
                _ _) rfl hmr
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hmr_va := vars_ext .values (by decide) (array _ _) rfl hmr
                  obtain ⟨h2rv, _, _⟩ := vars_bv32_shl1 hrv_lt hcv_le hmv_lt
                  have hrv_va : (BitVec.setWidth 64 (rv <<< 1#32)).toNat < vs_r.values.length := by
                    rw [hst_r.va_len, h2rv]; omega
                  clear hmr_fl; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      clear hmr_va; exact vars_rec_flag_wp hst_r hrep_r hmr_gu hmr_sb hlo hhi hbd_i
                        hrv_lt hmr hJr
                    · ftactic => exact ⟨vs_r, hst_r, hrep_r, hlo, hhi, hbd_i, hmr_gu, hmr_sb, hmr⟩
                · ftactic => exact ⟨vs_r, hst_r, hrep_r, hlo, hhi, hbd_i, hmr_gu, hmr_sb, hmr⟩
            · ftactic => exact ⟨vs_r, hst_r, hrep_r, hlo, hhi, hbd_i, hmr_gu, hmr_sb, hmr⟩
    · ftactic => exact ⟨vs, hst_i, hrep_i, hlo, hhi, hbd_i, rfl, rfl, hmi⟩

private theorem vars_recollect_wp {Γ Q X F0 F_cur h₀ h hp} {rt rb : BitVec 64} {nc : BitVec 32}
    {sw0 : BitVec 64} {Jn : Cont [i64, i64, i32]} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec) (hst : VarsState F0 F_cur hp h₀ h vs)
    (hrep : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr) (hbd : ∀ i < nc.toNat,
      (vs.tarjan_reach[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hnc_le : nc.toNat ≤ 2 * h.cur_vars.toNat) (hm : VarsMem hp h vs R m) (hJn : ∀ rt' nc' vs' m',
      VarsState F0 F_cur hp h₀ h vs' → CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr →
      nc.toNat ≤ nc'.toNat → nc'.toNat ≤ 2 * h.cur_vars.toNat → (∀ i < nc'.toNat,
        (vs'.tarjan_reach[i]?.getD 0#32).toNat < h.cur_vars.toNat) → vs'.glue_used = vs.glue_used →
      vs'.scratch_buf = vs.scratch_buf → VarsMem hp h vs' R m' → Jn (rt', rb, nc', ()) m') :
    wp Γ Q X (swVarsRecollectAst hp h.cur_vars h.flags h.values h.repr
      (h.cur_vars <<< (BitVec.setWidth 64 (1#32))) h.tarjan_reach (h.scratch_buf + BitVec.setWidth
        64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1) * 4#64)
      h.work_stk2 rt rb nc sw0 Jn) m := by
  dsimp only [swVarsRecollectAst]; obtain ⟨_, hk6, _, hk11, hk24⟩ := vars_k6_bounds hst.khdr
    hst.lens; have hm_sb := vars_ext .scratch_buf (by decide) (array _ _) rfl hm
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state1 (fun x : Val i64 => x) (fun _ m' => m' = m) ?_
      (fun _ _ => by clear hm_sb; sym => (fsteps_nogrp; all_goals exact rfl))
    intro _ rt' m' hm'; subst hm'; refine wp_join_state1 (fun x : BitVec 32 => x)
      (VarsRecInv F0 F_cur hp h₀ h nc.toNat vs.glue_used vs.scratch_buf R) ?_ ?_
    · rintro _ nc' m' ⟨vs', hst', hrep', hlo, hhi, hbd', hgu', hsb', hm'⟩; rw [Blocks.get_here]
      exact hJn rt' nc' vs' m' hst' hrep' hlo hhi hbd' hgu' hsb' hm'
    · intro _ _; clear hm; sym =>
        fsteps_nogrp
        · ftactic =>
          have hm : VarsMem hp h vs R m' := vars_arr_reasm .scratch_buf (by decide) (by decide)
            vs.scratch_buf (array (t := i32) _ vs.scratch_buf) rfl hm_sb
          clear hm_sb; have hk24_bd : (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<<
            1).toNat + 24 < vs.scratch_buf.length := Nat.add_comm _ 24 ▸ hk24
          refine wp_while_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32 × ArrVals)
            (fun st => (st.1, st.2.1, ())) (fun st => h.cur_vars.toNat - st.2.1.toNat)
            (fun (nc_i, ei_i, vs_i) mi => nc.toNat ≤ nc_i.toNat ∧ nc_i.toNat ≤ 2 * h.cur_vars.toNat
              ∧ ei_i.toNat ≤ h.cur_vars.toNat ∧ VarsState F0 F_cur hp h₀ h vs_i ∧ CongReprInv F_cur
              (2 * h.cur_vars.toNat) vs_i.repr ∧ (∀ i < nc_i.toNat,
                (vs_i.tarjan_reach[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧ vs_i.glue_used =
              vs.glue_used ∧ vs_i.scratch_buf = vs.scratch_buf ∧ VarsMem hp h vs_i R mi) ?_ ?_
          · intro _ hJe; sym => (fstep; exact hJe (nc, 0#32, vs) _ ⟨Nat.le_refl _, hnc_le,
              Nat.zero_le _, hst, hrep, hbd, rfl, rfl, hm⟩)
          · rintro Je ⟨nc_i, ei_i, vs_i⟩ mi ⟨hlo, hhi, hei_le, hst_i, hrep_i, hbd_i, hgu_i,
              hsb_i, hmi⟩ hJe; rw [Blocks.get_here]; dsimp only
            have hcv_le := hst_i.khdr.toBounds.dense.cur_vars_le
            have hmv_lt := hst_i.khdr.toBounds.dense.max_vars_lt; have hmx := hmv_lt
            unfold dimacsBound at hmx; sym =>
              fsteps_nogrp
              · ftactic =>
                have hei_lt :=
                  vars_lt_of_mod (by assumption : ei_i.toNat % 2 ^ 64 < h.cur_vars.toNat)
                obtain ⟨h2ei, _, _⟩ := vars_bv32_shl1 hei_lt hcv_le hmv_lt
                have hei1 := vars_bv32_add1 hst_i (Nat.lt_of_lt_of_le hei_lt (by omega))
                have h2ei_bd : (BitVec.setWidth 64 (ei_i <<< 1#32)).toNat <
                    vs_i.work_stk2.length := by rw [hst_i.ws2_len, h2ei]; omega
                have hmi_ws2 := vars_ext .work_stk2 (by decide) (array _ _) rfl hmi
                sym => fsteps_nogrp; ftactic =>
                  clear hmi_ws2; refine wp_join_state1 (fun x : BitVec 32 => x) (VarsRecInv F0
                    F_cur hp h₀ h nc.toNat vs_i.glue_used vs_i.scratch_buf R) ?_ ?_
                  · rintro _ nc1 m1 ⟨vs1, hst1, hrep1, hlo1, hhi1, hbd1, hgu1, hsb1, hm1⟩
                    rw [Blocks.get_here]; dsimp only; sym => fsteps_nogrp; ftactic =>
                      exact hJe (nc1, ei_i + 1#32, vs1) _ (by dsimp only; rw [hei1]; omega) ⟨hlo1,
                        hhi1, by rw [hei1]; exact hei_lt, hst1, hrep1, hbd1, hgu1.trans hgu_i,
                        hsb1.trans hsb_i, hm1⟩
                  · intro _ hJn_i; exact vars_recollect_step_wp hFind hst_i hrep_i hlo hhi hbd_i
                      hmi hJn_i
              all_goals exact ⟨vs_i, hst_i, hrep_i, hlo, hhi, hbd_i, hgu_i, hsb_i, hmi⟩
        · ftactic => exact ⟨vs, hst, hrep, Nat.le_refl _, hnc_le, hbd, rfl, rfl, vars_arr_reasm
            .scratch_buf (by decide) (by decide) vs.scratch_buf (array _ _) rfl hm_sb⟩

private theorem vars_main_dp_wp {Γ Q X F0 F_cur} {h₀ h hi hv_o : FullHdr} {vv_o : ArrVals}
    {hp budget : BitVec 64} {R mv_o} (ctx : VarsCtx Γ F0 h₀ hp R Q) (hcfg : h.CfgEq hi)
    (hcfg_v : hi.CfgEq hv_o) (hst_h : h.cur_vars = h₀.cur_vars) {rt rb sw0 : BitVec 64}
    {nc ci : BitVec 32} {Jn : Cont [i64, i64, i32]} (hst_v : VarsState F0 F_cur hp h₀ hv_o vv_o)
    (hrep_v : CongReprInv F_cur (2 * hv_o.cur_vars.toNat) vv_o.repr) (hhwm_v : VarsHwm hv_o vv_o)
    (hbd_v : ∀ i < nc.toNat, (vv_o.tarjan_reach[i]?.getD 0#32).toNat < hv_o.cur_vars.toNat)
    (hnc_hi : nc.toNat ≤ 2 * hi.cur_vars.toNat) (hci1 : (ci + 1#32).toNat ≤ nc.toNat)
    (hcv_v : hv_o.cur_vars = hi.cur_vars) (hrb_lt : (rb - 1#64).toNat < rb.toNat) (hrb_le :
      (rb - 1#64).toNat ≤ budget.toNat) (hm_vm : VarsMem hp hv_o vv_o R mv_o) (hJn : ∀ nx_rt nx_rb
      nx_nc hx vx m_nx, VarsStepInv F0 F_cur hp budget h₀ hi rb ci R nx_rt nx_rb nx_nc hx vx
      m_nx → Jn (nx_rt, nx_rb, nx_nc, ()) m_nx) : wp Γ Q X (swVarsMainDpAst hp h.cur_vars hi.flags
      hi.values h.repr (h.cur_vars <<< (BitVec.setWidth 64 (1#32))) h.tarjan_reach (h.scratch_buf +
        BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1) * 4#64)
      h.work_stk2 rt (rb - 1#64) sw0 nc Jn) mv_o := by
  dsimp only [swVarsMainDpAst]; refine wp_join0 (fun m_dp => ∃ h_dp v_dp, hv_o.CfgEq h_dp ∧
    h_dp.cur_vars = hv_o.cur_vars ∧ VarsState F0 F_cur hp h₀ h_dp v_dp ∧ CongReprInv F_cur (2 *
    h_dp.cur_vars.toNat) v_dp.repr ∧ VarsHwm h_dp v_dp ∧ (∀ i < nc.toNat,
    (v_dp.tarjan_reach[i]?.getD 0#32).toNat < h_dp.cur_vars.toNat) ∧ VarsMem hp h_dp v_dp R m_dp)
    ?_ ?_
  · rintro _ m_dp ⟨h_dp, v_dp, hcfg_dp, hcv_dp, hst_dp, hrep_dp, hhwm_dp, hbd_dp, hm_dp⟩
    rw [Blocks.get_here]; have hcf_i := Eq.trans hcfg_dp hcfg_v; have hcf := Eq.trans hcf_i hcfg
    rw [show h.cur_vars = h_dp.cur_vars from hst_h.trans hst_dp.cv_eq.symm, show hi.flags =
      h_dp.flags from (congrArg FullHdrCfg.flags hcf_i).symm, show hi.values = h_dp.values from
      (congrArg FullHdrCfg.values hcf_i).symm, show h.repr = h_dp.repr from (congrArg
      FullHdrCfg.repr hcf).symm, show h.tarjan_reach = h_dp.tarjan_reach from (congrArg
      FullHdrCfg.tarjan_reach hcf).symm, show h.scratch_cap = h_dp.scratch_cap from (congrArg
      FullHdrCfg.scratch_cap hcf).symm, show h.scratch_buf = h_dp.scratch_buf from (congrArg
      FullHdrCfg.scratch_buf hcf).symm, show h.work_stk2 = h_dp.work_stk2 from (congrArg
      FullHdrCfg.work_stk2 hcf).symm]
    refine vars_recollect_wp ctx.find hst_dp hrep_dp hbd_dp (by rw [hcv_dp, hcv_v]; exact hnc_hi)
      hm_dp fun rt' nc' vs' m' hst' hrep' hlo' hhi' hbd' hgu_rc hsb_rc hm' => ?_
    have hhwm' : VarsHwm h_dp vs' := by dsimp only [VarsHwm]; rw [hgu_rc, hsb_rc]; exact hhwm_dp
    exact hJn rt' (rb - 1#64) nc' h_dp vs' m' ⟨Or.inl hrb_lt, hcf_i, Nat.le_trans hci1 hlo', hhi',
      hrb_le, hst', hrep', hhwm', hbd', hm'⟩
  · intro _ _; sym =>
      fsteps_nogrp
      · ftactic =>
        refine vars_denseProp_wp ctx.dp hst_v hm_vm fun ok hv_dp vv_dp mv_dp _ hcfg_dp hst_dp hok1
          hok0 hout_dp hm_dp => ?_
        sym =>
          fsteps_nogrp
          · ftactic =>
            refine ⟨hv_dp, vv_dp, hcfg_dp, hst_dp.cv_eq.trans hst_v.cv_eq.symm, hst_dp, ?_, ?_, ?_,
              hm_dp⟩
            · rw [hst_dp.cv_eq, show vv_dp.repr = vv_o.repr from hout_dp .repr (by decide),
                ← hst_v.cv_eq]; exact hrep_v
            · have hsc : hv_dp.scratch_cap = hv_o.scratch_cap := congrArg FullHdrCfg.scratch_cap
                hcfg_dp
              rw [hsc, show vv_dp.glue_used = vv_o.glue_used from hout_dp .glue_used (by decide),
                show vv_dp.scratch_buf = vv_o.scratch_buf from hout_dp .scratch_buf (by decide)]
              exact hhwm_v
            · rw [hst_dp.cv_eq, show vv_dp.tarjan_reach = vv_o.tarjan_reach from
                hout_dp .tarjan_reach (by decide), ← hst_v.cv_eq]; exact hbd_v
          · ftactic => exact hst_dp.ret ctx.post ctx.geom 20#64 (Or.inr rfl) (fun _ => hok0 (by
              cases ok <;> first | rfl | contradiction | exact absurd rfl (by assumption))) hm_dp
      · ftactic => exact ⟨hv_o, vv_o, rfl, rfl, hst_v, hrep_v, hhwm_v, hbd_v, hm_vm⟩

private theorem vars_main_step_wp {Γ Q X F0 F_cur} {h₀ h hi : FullHdr} {v_gu : ArrVals}
    {hp : BitVec 64} {R m} (ctx : VarsCtx Γ F0 h₀ hp R Q) (hcfg : h.CfgEq hi)
    (hst_h : h.cur_vars = h₀.cur_vars) {budget rt rb : BitVec 64} {nc ci v : BitVec 32}
    {Jn : Cont [i64, i64, i32]} (hst_gu : VarsState F0 F_cur hp h₀ hi v_gu) (hrep_gu : CongReprInv
      F_cur (2 * hi.cur_vars.toNat) v_gu.repr) (hhwm_gu : VarsHwm hi v_gu) (hbd_gu : ∀ i < nc.toNat,
      (v_gu.tarjan_reach[i]?.getD 0#32).toNat < hi.cur_vars.toNat) (hv_lt : v.toNat <
      hi.cur_vars.toNat) (hci_lt : ci.toNat < nc.toNat) (hnc_hi : nc.toNat ≤ 2 * hi.cur_vars.toNat)
    (hrb_le : rb.toNat ≤ budget.toNat) (hrb_pos : 0 < rb.toNat) (hm_gu : VarsMem hp hi v_gu R m)
    (hJn : ∀ nx_rt nx_rb nx_nc hx vx m_nx, VarsStepInv F0 F_cur hp budget h₀ hi rb ci R nx_rt
      nx_rb nx_nc hx vx m_nx → Jn (nx_rt, nx_rb, nx_nc, ()) m_nx) : wp Γ Q X (swVarsMainStepAst hp
      h.cur_vars h.flags h.values h.repr (h.cur_vars <<< (BitVec.setWidth 64 (1#32))) h.tarjan_reach
      (h.scratch_buf + BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap
        h.scratch_cap.toNat).mv32 <<< 1) * 4#64) h.work_stk2 rt rb nc v Jn) m := by
  dsimp only [swVarsMainStepAst]; have hcfg' : hi.cfg = h.cfg := hcfg
  have hfl_eq : h.flags = hi.flags := (congrArg FullHdrCfg.flags hcfg').symm
  have hva_eq : h.values = hi.values := (congrArg FullHdrCfg.values hcfg').symm
  have hci1 := vars_bv32_add1 hst_gu (Nat.lt_of_lt_of_le hci_lt hnc_hi)
  have hskip := hJn rt rb nc hi v_gu m ⟨Or.inr rfl, rfl, by rw [hci1]; omega, hnc_hi, hrb_le,
    hst_gu, hrep_gu, hhwm_gu, hbd_gu, hm_gu⟩; have hv_fl := hst_gu.fl_lt32 hv_lt
  have hm_fl := vars_ext .flags (by decide) (array _ _) rfl hm_gu; rw [hfl_eq]; sym =>
    fsteps_nogrp
    · ftactic =>
      rw [hva_eq]; have hm_va := vars_ext .values (by decide) (array _ _) rfl hm_gu
      obtain ⟨h2v, _, _⟩ := vars_bv32_shl1 hv_lt hst_gu.khdr.toBounds.dense.cur_vars_le
        hst_gu.khdr.toBounds.dense.max_vars_lt
      have hv_va : (BitVec.setWidth 64 (v <<< 1#32)).toNat < v_gu.values.length := by
        rw [hst_gu.va_len, h2v]; omega
      sym =>
        fsteps_nogrp
        · ftactic =>
          rename_i m_cl fl_cl hfl_cl _ hm_cl
          have hvw : (BitVec.setWidth 64 v).toNat = v.toNat := by
            have := hst_gu.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at this
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
          let v_cl := v_gu.set .flags fl_cl; obtain ⟨hst_cl, hgu_cl, hsb_cl, hm_cl'⟩ := vars_set_fl
            R hst_gu fl_cl (by rw [hfl_cl, List.length_set, hst_gu.fl_len]) (sep_cast hm_cl (by
              ac_rfl))
          have hrep_cl : v_cl.repr = v_gu.repr := @ArrVals.get_set_ne v_gu .flags .repr
            (by decide) _; have htr_cl : v_cl.tarjan_reach = v_gu.tarjan_reach :=
            @ArrVals.get_set_ne v_gu .flags .tarjan_reach (by decide) _
          have hrb1 : (rb - 1#64).toNat = rb.toNat - 1 := by rw [BitVec.toNat_sub_of_le
            (BitVec.le_def.mpr (by exact hrb_pos : (1#64 : BitVec 64).toNat ≤ rb.toNat))]; rfl
          have hcarve :=
            vars_carve sweepVarArrs sweepVarArrs_sub_sweepVars sweepVarArrs_nodup hm_cl'
          c0_hcall ctx.var; refine ⟨hi, F0.1, F_cur, v_cl, _, hst_cl.khdr, hst_cl.dw,
            arrLensOk_subset sweepVarArrs_sub_sweepVars hst_cl.lens, hv_lt, hst_cl.tmk,
            hrep_cl ▸ hrep_gu, hgu_cl ▸ hsb_cl ▸ hhwm_gu, by framecalc using hcarve,
            fun rv hv_o vv_o mv_o hfr_v hcv_v hfl_v hkh_v hdw_v hlen_v hout_v hrefs_v htmk_v
              hrep_v hgu_v hhwm_v hrv huns_v hm_v => ?_⟩
          have hm_vm := vars_merge_eq (hp := hp) (R := R) (vs := v_cl) (m := mv_o)
            sweepVarArrs_sub_sweepVars sweepVarArrs_nodup hfr_v.hdr.cfg hout_v (by framecalc)
          clear hm_v hm_cl hm_cl' hm_fl hm_va hm_gu hcarve; have hst_v : VarsState F0 F_cur hp h₀
            hv_o vv_o := ⟨hst_cl.fr.trans hfr_v, hcv_v.trans hst_cl.cv_eq, Nat.le_trans hfl_v
              hst_cl.fl_le, hkh_v, hdw_v, arrLensOk_merge hfr_v.hdr.cfg hst_cl.lens hlen_v hout_v,
              htmk_v, hrefs_v.trans hst_cl.refs⟩; have hbd_v : ∀ i < nc.toNat,
              (vv_o.tarjan_reach[i]?.getD 0#32).toNat < hv_o.cur_vars.toNat := by
            rw [hcv_v, show vv_o.tarjan_reach = v_cl.tarjan_reach from
              hout_v .tarjan_reach (by decide), htr_cl]; exact hbd_gu
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hst_v.ret ctx.post ctx.geom 20#64 (Or.inr rfl) (fun _ => huns_v (by
                  assumption)) hm_vm
            · ftactic =>
                exact vars_main_dp_wp ctx hcfg' hfr_v.hdr.cfg hst_h hst_v hrep_v hhwm_v
                  hbd_v hnc_hi (by rw [hci1]; omega) hcv_v (by rw [hrb1]; omega)
                  (by rw [hrb1]; omega) hm_vm hJn
        · ftactic => exact hskip
    · ftactic => exact hskip

private def VarsMainInv (F0 : VarsF0) (F_cur : List (List Nat)) (hp budget : BitVec 64)
    (h₀ h : FullHdr) (R : Mem 64 → Prop) (st : BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
      FullHdr × ArrVals) (mi : Mem 64) : Prop :=
  let (_rt, rb, nc, ci, hi, vi) := st
  h.CfgEq hi ∧ ci.toNat ≤ nc.toNat ∧ nc.toNat ≤ 2 * hi.cur_vars.toNat ∧ rb.toNat ≤ budget.toNat
  ∧ VarsState F0 F_cur hp h₀ hi vi ∧ CongReprInv F_cur (2 * hi.cur_vars.toNat) vi.repr ∧
  VarsHwm hi vi ∧ (∀ i < nc.toNat, (vi.tarjan_reach[i]?.getD 0#32).toNat < hi.cur_vars.toNat) ∧
  VarsMem hp hi vi R mi

private theorem vars_main_loop_wp {Γ Q X F0 F_cur h₀ h vs hp R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) {budget mo rt0 : BitVec 64} {nc0 : BitVec 32}
    (hst : VarsState F0 F_cur hp h₀ h vs) (hnc_le : nc0.toNat ≤ 2 * h.cur_vars.toNat)
    (hrep : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr) (hhwm : VarsHwm h vs)
    (hbd : ∀ i < nc0.toNat, (vs.tarjan_reach[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hm : VarsMem hp h vs R m) :
    wp Γ Q X (swVarsMainLoopAst hp budget h.glue_used h.cur_vars h.flags h.values h.repr
      (h.cur_vars <<< (BitVec.setWidth 64 (1#32))) h.tarjan_reach (h.scratch_buf + BitVec.setWidth
        64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1) * 4#64)
      h.work_stk2 mo rt0 nc0) m := by
  dsimp only [swVarsMainLoopAst]; refine wp_while_state (ts := [i64, i64, i32, i32]) (α :=
      BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 × FullHdr × ArrVals)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ())) (fun (_, rb, _, ci, _, _) =>
      (2 * h₀.cur_vars.toNat + 1) * rb.toNat + (2 * h₀.cur_vars.toNat - ci.toNat))
    (VarsMainInv F0 F_cur hp budget h₀ h R)
    (fun _ hJl => by sym =>
      (fstep; exact hJl (rt0, budget, nc0, 0#32, h, vs) m ⟨rfl, Nat.zero_le _, hnc_le,
        Nat.le_refl _, hst, hrep, hhwm, hbd, hm⟩)) ?_
  rintro Jl ⟨rt, rb, nc, ci, hi, vi⟩ mi ⟨hcfg, hci_le, hnc_hi, hrb_le, hst_i, hrep_i, hhwm_i,
    hbd_i, hmi⟩ hJl; rw [Blocks.get_here]; dsimp only [Blocks.get]
  have hcfg' : hi.cfg = h.cfg := hcfg; have hgu_eq : h.glue_used = hi.glue_used :=
    (congrArg FullHdrCfg.glue_used hcfg').symm
  have hca_eq : h.tarjan_reach = hi.tarjan_reach := (congrArg FullHdrCfg.tarjan_reach hcfg').symm
  refine wp_join0 (fun m_ex => ∃ v_ex, VarsState F0 F_cur hp h₀ hi v_ex ∧
    VarsMem hp hi v_ex R m_ex) (fun _ m_ex ⟨v_ex, hst_ex, hm_ex⟩ => by
      rw [Blocks.get_here, hgu_eq, show h.cur_vars = hi.cur_vars from hst.cv_eq.trans
        hst_i.cv_eq.symm, show h.flags = hi.flags from (congrArg FullHdrCfg.flags hcfg').symm,
        show h.values = hi.values from (congrArg FullHdrCfg.values hcfg').symm]
      exact vars_post_wp ctx hst_ex hm_ex) ?_; intro _ _; sym =>
    fsteps_nogrp
    · ftactic =>
      have hci_lt : ci.toNat < nc.toNat := by assumption
      have hci_bd : (BitVec.setWidth 64 ci).toNat < vi.tarjan_reach.length := by
        rw [hst_i.tr_len, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ci.isLt (by
          decide))]; have := hst_i.khdr.toBounds.dense.cur_vars_le; omega
      have hci1 := vars_bv32_add1 hst_i (Nat.lt_of_lt_of_le hci_lt hnc_hi)
      have hmi_tr := vars_ext .tarjan_reach (by decide) (array _ _) rfl hmi; rw [hca_eq, hgu_eq]
      sym => fsteps_nogrp; ftactic =>
        clear hmi_tr; let v := vi.tarjan_reach[(BitVec.setWidth 64 ci).toNat]'hci_bd
        have hv_lt : v.toNat < hi.cur_vars.toNat := by
          have hw : (BitVec.setWidth 64 ci).toNat = ci.toNat := by rw [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans ci.isLt (by decide))]
          have h1 := hbd_i ci.toNat hci_lt; have hbd2 : ci.toNat < vi.tarjan_reach.length :=
            hw ▸ hci_bd; rw [List.getElem?_eq_getElem hbd2, Option.getD_some] at h1
          rwa [show v = vi.tarjan_reach[ci.toNat]'hbd2 by dsimp only [v]; congr 1]
        refine wp_join_state_pure (ts := [i32]) (fun cur : BitVec 32 => (cur, ())) (fun _ => True)
          ?_ (fun _ _ => by sym => (fsteps_nogrp; all_goals exact trivial))
        intro _ cur _; rw [Blocks.get_here]; dsimp only; have hgu_len := hst_i.gu_len
        have h30_bd := hst_i.gu_lt (i := (BitVec.signExtend 64 30#32).toNat) (by decide)
        have hm_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmi; clear hmi
        sym => fsteps_nogrp; ftactic =>
          rename_i gu' hgu' _ hm'; have hgu_v : vi.glue_used.set 30 cur = gu' := hgu'.symm
          have hst_gu := vars_set_arr hst_i .glue_used (xs := vi.glue_used.set 30 cur)
            (Or.inr (Or.inl rfl)) (List.length_set.trans hgu_len)
          let v_gu := vi.set .glue_used (vi.glue_used.set 30 cur)
          have hrep_gu : CongReprInv F_cur (2 * hi.cur_vars.toNat) v_gu.repr := by
            rw [show v_gu.repr = vi.repr from @ArrVals.get_set_ne vi .glue_used .repr
              (by decide) _]; exact hrep_i
          have hhwm_gu : VarsHwm hi v_gu := by
            dsimp only [VarsHwm]; rw [show v_gu.scratch_buf = vi.scratch_buf from
              @ArrVals.get_set_ne vi .glue_used .scratch_buf (by decide) _,
              show v_gu.glue_used = vi.glue_used.set 30 cur from rfl, List.getElem?_set_ne
                (by decide)]; exact hhwm_i
          have hbd_gu : ∀ i < nc.toNat,
              (v_gu.tarjan_reach[i]?.getD 0#32).toNat < hi.cur_vars.toNat := by
            rw [show v_gu.tarjan_reach = vi.tarjan_reach from @ArrVals.get_set_ne vi .glue_used
              .tarjan_reach (by decide) _]; exact hbd_i
          refine wp_join_state (ts := [i64, i64, i32]) (α := BitVec 64 × BitVec 64 × BitVec 32 ×
            FullHdr × ArrVals) (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun (nx_rt, nx_rb,
            nx_nc, hx, vx) m_nx => VarsStepInv F0 F_cur hp budget h₀ hi rb ci R nx_rt nx_rb nx_nc
              hx vx m_nx) ?_ fun _ hJn => by
            rw [← hca_eq]; have hrb_pos : 0 < rb.toNat := by
              have h1 : (0#64 : BitVec 64).toNat < rb.toNat := by assumption
              simpa using h1
            refine vars_main_step_wp ctx hcfg hst.cv_eq hst_gu hrep_gu hhwm_gu hbd_gu hv_lt hci_lt
              hnc_hi hrb_le hrb_pos (vars_arr_reasm .glue_used (by decide) (by decide)
                (vi.glue_used.set 30 cur) (array (t := i32) _ (vi.glue_used.set 30 cur)) rfl
                (by rw [hgu_v]; framecalc)) fun nx_rt nx_rb nx_nc hx vx m_nx hs =>
              hJn (nx_rt, nx_rb, nx_nc, hx, vx) m_nx hs
          rintro _ ⟨nx_rt, nx_rb, nx_nc, hx, vx⟩ m_nx ⟨hrb_d, hcfg_x, hci_nx, hnc_nx, hrb_nx,
            hst_x, hrep_x, hhwm_x, hbd_x, hm_x⟩; rw [Blocks.get_here]; dsimp only
          refine hJl (nx_rt, nx_rb, nx_nc, ci + 1#32, hx, vx) m_nx ?_ ⟨Eq.trans hcfg_x hcfg',
            hci_nx, hnc_nx, hrb_nx, hst_x, hrep_x, hhwm_x, hbd_x, hm_x⟩
          dsimp only; have hcv_hx : hx.cur_vars.toNat = h₀.cur_vars.toNat := by rw [hst_x.cv_eq]
          rcases hrb_d with hlt | rfl
          · have h2 : (2 * h₀.cur_vars.toNat + 1) * (nx_rb.toNat + 1) ≤ (2 * h₀.cur_vars.toNat + 1)
              * rb.toNat := Nat.mul_le_mul_left (2 * h₀.cur_vars.toNat + 1) hlt
            rw [Nat.mul_succ] at h2; omega
          · have : nc.toNat ≤ 2 * h₀.cur_vars.toNat := by rw [← hst_i.cv_eq]; exact hnc_hi
            rw [hci1]; omega
    all_goals exact ⟨vi, hst_i, hmi⟩

private theorem vars_init_repr_wp {Γ Q X F0 F_cur h₀ h vs hp R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) {budget tlim mo : BitVec 64}
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs) (hm : VarsMem hp h vs R m) :
    wp Γ Q X (swVarsInitReprAst hp budget tlim h.glue_used h.cur_vars h.flags h.values
      (kittenLayoutOfCap h.scratch_cap.toNat).mv32 mo) m := by
  dsimp only [swVarsInitReprAst]; have hcv_le := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hnl_eq := vars_nlits_eq hst; have hm_rp := vars_ext .repr (by decide) (array _ _) rfl hm
  clear hm; sym => fsteps_nogrp; ftactic =>
    refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 32) => st.1)
      (fun st => 2 * h.cur_vars.toNat - st.1.toNat) (fun (ri, rp_i) mi => ri.toNat ≤ 2 *
        h.cur_vars.toNat ∧ rp_i.length = 2 * h.max_vars.toNat ∧ (∀ l < ri.toNat, rp_i[l]?.getD 0#32
          = BitVec.ofNat 32 l) ∧ (Eq (h.At hp) ⋆ array (t := i32) h.repr rp_i ⋆
            ArrSet h (sweepVarsArrs.erase .repr) vs ⋆ R) mi)
      (fun _ hJl => by sym =>
        (fstep; exact hJl (0#64, vs.repr) m ⟨Nat.zero_le _, hst.lens .repr (by decide),
          fun _ h0 => absurd h0 (Nat.not_lt_zero _), by framecalc⟩)) ?_
    rintro Jl ⟨ri, rp_i⟩ mi ⟨hri_le, hrp_len, hid, hmi⟩ hJl; rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hri_lt : ri.toNat < 2 * h.cur_vars.toNat := by
          have h1 : ri.toNat < (h.cur_vars <<< (BitVec.setWidth 64 (1#32))).toNat := by assumption
          rwa [hnl_eq] at h1
        have hri_bd : ri.toNat < rp_i.length := by rw [hrp_len]; omega
        have hri1 : (ri + 1#64).toNat = ri.toNat + 1 := by rw [BitVec.toNat_add,
          show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        sym => fsteps_nogrp; ftactic =>
          refine hJl (ri + 1#64, rp_i.set ri.toNat (ri.setWidth 32)) _ (by
            dsimp only; rw [hri1]; omega) ⟨by omega, List.length_set.trans hrp_len, fun l hl => ?_,
            by framecalc⟩
          rw [hri1] at hl; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hlt | rfl
          · rw [List.getElem?_set_ne (by omega)]; exact hid l hlt
          · rw [List.getElem?_set_self hri_bd, Option.getD_some]
            exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
      · ftactic =>
        have hri_eq : ri.toNat = 2 * h.cur_vars.toNat := by
          have h1 : ¬ (ri.toNat < (h.cur_vars <<< (BitVec.setWidth 64 (1#32))).toNat) :=
            (by assumption); rw [hnl_eq] at h1; omega
        let vs1 := vs.set .repr rp_i; have hst1 := vars_set_arr hst .repr (Or.inr (Or.inr
          (Or.inl rfl))) hrp_len; have hrep1 := congReprInv_init_id F_cur (2 * h.cur_vars.toNat)
            rp_i (by rw [hrp_len]; omega) (by omega) (fun l hl => hid l (hri_eq ▸ hl))
        have hm1 : VarsMem hp h vs1 R mi := vars_arr_reasm .repr (by decide) (by decide) rp_i
          (array (t := i32) _ rp_i) rfl hmi
        clear hmi; obtain ⟨_, _, hse, _, _⟩ := vars_k6_bounds hst1.khdr hst1.lens
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state_pure (ts := [i64]) (fun x : BitVec 64 => (x, ())) (fun _ => True)
            ?_ (fun _ _ => by sym => (fsteps_nogrp; all_goals exact trivial))
          intro _ rt0 _; rw [Blocks.get_here]; dsimp only
          have hcm := vars_carve sweepCollectCandsArrs sweepCollectCandsArrs_sub_sweepVars
            sweepCollectCandsArrs_nodup hm1; c0_hcall ctx.cands
          refine ⟨h, vs1, _, hst1.khdr.toBounds,
            arrLensOk_subset sweepCollectCandsArrs_sub_sweepVars hst1.lens,
            vars_watch_layout hst1.dw, by framecalc using hcm,
            fun nc0 trc' ws2' m2 htr_len hws_len hnc_le hbd hm2 => ?_⟩
          let vs2 : ArrVals := { vs1 with tarjan_reach := trc', work_stk2 := ws2' }
          have hout : ∀ a, a ∉ sweepCollectCandsArrs → vs2 a = vs1 a := fun a ha => by
            cases a <;> first | exact absurd (by decide : _ ∈ sweepCollectCandsArrs) ha | rfl
          have hm2' := vars_merge_eq (hp := hp) (R := R) (vs := vs1) (m := m2)
            sweepCollectCandsArrs_sub_sweepVars sweepCollectCandsArrs_nodup rfl hout (by framecalc)
          have hdw2 : SweepDenseInvW F0.1 F_cur h vs2 := sweepDenseInvW_congr hst1.dw rfl rfl rfl
            rfl hst1.dw.cur_level_zero rfl hst1.dw.witness.inconsistent_sound rfl rfl rfl rfl rfl
            rfl rfl rfl rfl fun l hl => hst1.dw.lit_marks_clear l hl
          have hlen2 : ArrLensOk h sweepVarsArrs vs2 := arrLensOk_merge rfl hst1.lens
            (fun a ha => by
              cases a <;> first | exact htr_len | exact hws_len |
                exact hst1.lens _ (sweepCollectCandsArrs_sub_sweepVars ha)) hout
          refine vars_main_loop_wp ctx ⟨hst1.fr, hst1.cv_eq, hst1.fl_le, hst1.khdr, hdw2, hlen2,
            hst1.tmk, hst1.refs⟩ (Nat.le_trans hnc_le (Nat.le_mul_of_pos_left _ (by decide)))
            hrep1 hhwm hbd hm2'

private theorem vars_mark_step_wp {Γ Q X F0 F_cur hp h₀ h gu0 sb0 R}
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec)
    {vs_i : ArrVals} {pv mo : BitVec 64} {Jv0 Jv1 : Cont []} {mi : Mem 64}
    (hst_i : VarsState F0 F_cur hp h₀ h vs_i) (hgu_i : vs_i.glue_used = gu0)
    (hsb_i : vs_i.scratch_buf = sb0) (hpv_lt : pv.toNat < h.cur_vars.toNat)
    (hmi : VarsMem hp h vs_i R mi) (hJv0 : ∀ m0, (∃ vs0, VarsGuInv F0 F_cur hp h₀ h gu0 sb0 R
      vs0 m0) → Jv0 () m0) (hJv1 : ∀ m1, (∃ vs1, VarsGuInv F0 F_cur hp h₀ h gu0 sb0 R vs1 m1) →
      Jv1 () m1) : wp Γ Q X (swVarsMarkStepAst hp h.flags h.values pv mo Jv0 Jv1) mi := by
  dsimp only [swVarsMarkStepAst]; have hcv_le := hst_i.khdr.toBounds.dense.cur_vars_le
  have hfl_len := hst_i.fl_len; have hmv_lt := hst_i.khdr.toBounds.dense.max_vars_lt
  have hpv_fl := hst_i.fl_lt hpv_lt
  have hmi_fl := vars_ext .flags (by decide) (array (t := i32) h.flags vs_i.flags) rfl hmi
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hmi_va := vars_ext .values (by decide) (array _ _) rfl hmi
      have hpv_va : 2 * pv.toNat < vs_i.values.length := by rw [hst_i.va_len]; omega
      clear hmi_fl; sym =>
        fsteps_nogrp
        · ftactic =>
          clear hmi_va; refine vars_occ2_wp hOcc hst_i.khdr.toBounds hst_i.dw hst_i.lens pv mo
            hpv_lt hmi fun dp dn _ => ?_
          refine wp_join0 (fun m6 => ∃ vs6, VarsGuInv F0 F_cur hp h₀ h gu0 sb0 R vs6 m6)
            (fun _ m6 ⟨vs6, hst6, hgu6, hsb6, hm6⟩ => by
              rw [Blocks.get_here]; sym => (fstep; exact hJv1 m6 ⟨vs6, hst6, hgu6, hsb6, hm6⟩))
            fun _ hJ6 => wp_join0 (fun m7 => ∃ vs7, VarsGuInv F0 F_cur hp h₀ h gu0 sb0 R vs7 m7)
              (fun _ m7 ⟨vs7, hst7, hgu7, hsb7, hm7⟩ => by
                rw [Blocks.get_here]; exact vars_clear_fl64_j0_wp (fun _ m' h => hJ6 m' ⟨_, h⟩)
                  hst7 hgu7 hsb7 pv hpv_lt hm7) fun _ _ => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hmi_f := vars_ext .flags (by decide) (array _ _) rfl hmi; clear hmi
                  sym => fsteps_nogrp; ftactic =>
                    rename_i fl' hfl' _ hm'; obtain ⟨hst', hgu', hsb', hm''⟩ := vars_set_fl R hst_i
                      fl' (by rw [hfl']; exact List.length_set.trans hfl_len) (sep_cast hm' (by
                        ac_rfl))
                    exact ⟨vs_i.set .flags fl', hst', hgu'.trans hgu_i, hsb'.trans hsb_i, hm''⟩
                all_goals exact ⟨vs_i, hst_i, hgu_i, hsb_i, hmi⟩
        · ftactic => exact ⟨vs_i, hst_i, hgu_i, hsb_i, hmi⟩
    · ftactic => exact ⟨vs_i, hst_i, hgu_i, hsb_i, hmi⟩

private theorem vars_mark_wp {Γ Q X F0 F_cur h₀ h vs hp R m} (ctx : VarsCtx Γ F0 h₀ hp R Q)
    {budget tlim mo : BitVec 64} {nm : Bool} (hst : VarsState F0 F_cur hp h₀ h vs)
    (hhwm : VarsHwm h vs) (hm : VarsMem hp h vs R m) : wp Γ Q X (swVarsMarkAst hp budget tlim
      h.glue_used h.cur_vars h.flags h.values (kittenLayoutOfCap h.scratch_cap.toNat).mv32 mo nm) m
    := by
  dsimp only [swVarsMarkAst]
  refine wp_join0 (fun m_a => ∃ vs_a, VarsHwmInv F0 F_cur hp h₀ h R vs_a m_a)
    (fun _ m_a ⟨vs_a, hst_a, hhwm_a, hm_a⟩ => by
      rw [Blocks.get_here]; exact vars_init_repr_wp ctx hst_a hhwm_a hm_a) fun _ _ => by
    sym =>
      fsteps_nogrp
      · ftactic =>
        refine wp_while_state1 (fun st : BitVec 64 × ArrVals => st.1)
          (fun st => h.cur_vars.toNat - st.1.toNat) (fun (pv, vs_i) mi => pv.toNat ≤
            h.cur_vars.toNat ∧ VarsGuInv F0 F_cur hp h₀ h vs.glue_used vs.scratch_buf R vs_i mi)
          (fun _ hJl => by sym =>
            (fstep; exact hJl (0#64, vs) m ⟨Nat.zero_le _, hst, rfl, rfl, hm⟩)) ?_
        rintro Jl ⟨pv, vs_i⟩ mi ⟨hpv_le, hst_i, hgu_i, hsb_i, hmi⟩ hJl; rw [Blocks.get_here]
        dsimp only; sym =>
          fsteps_nogrp
          · ftactic =>
            have hpv_lt : pv.toNat < h.cur_vars.toNat := by assumption
            obtain ⟨_, _, _, _, hpv1, _⟩ := vars_bv64_shl1_add hpv_lt
              hst_i.khdr.toBounds.dense.cur_vars_le hst_i.khdr.toBounds.dense.max_vars_lt
            refine wp_join0 (fun m1 => ∃ vs1,
              VarsGuInv F0 F_cur hp h₀ h vs.glue_used vs.scratch_buf R vs1 m1) ?_ ?_
            · rintro _ m1 ⟨vs1, hst1, hgu1, hsb1, hm1⟩; rw [Blocks.get_here]; sym =>
                fsteps_nogrp; ftactic =>
                  exact hJl (pv + 1#64, vs1) _ (by dsimp only; rw [hpv1]; omega)
                    ⟨by rw [hpv1]; exact hpv_lt, hst1, hgu1, hsb1, hm1⟩
            · intro _ hJv1
              refine wp_join0 (fun m0 => ∃ vs0, VarsGuInv F0 F_cur hp h₀ h vs.glue_used
                vs.scratch_buf R vs0 m0) (fun _ m0 ⟨vs0, hst0, hgu0, hsb0, hm0⟩ => by
                  rw [Blocks.get_here]; exact vars_clear_fl64_j0_wp (fun _ m' h => hJv1 m' ⟨_, h⟩)
                    hst0 hgu0 hsb0 pv hpv_lt hm0) fun _ hJv0 =>
                vars_mark_step_wp ctx.occ hst_i hgu_i hsb_i hpv_lt hmi hJv0 fun m1 h1 => hJv1 m1 h1
          · ftactic =>
            have hgu_len := hst_i.gu_len
            have h29_bd := hst_i.gu_lt (i := (BitVec.signExtend 64 29#32).toNat) (by decide)
            have h30_bd : (BitVec.signExtend 64 30#32).toNat <
                (vs_i.glue_used.set (BitVec.signExtend 64 29#32).toNat 1#32).length := by
              rw [List.length_set, hgu_len]; decide
            have hmi_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmi; clear hmi
            sym => fsteps_nogrp; ftactic =>
              rename_i hpk _ _ _ gu' hgu' _ hm'; exact vars_set_gu_hwm R hst_i gu'
                (by rw [hgu', hpk]; exact List.length_set.trans (List.length_set.trans hgu_len))
                (by
                  rw [hgu', List.getElem?_set_ne (by decide), hpk, List.getElem?_set_ne (by decide),
                    hgu_i, hsb_i]; exact hhwm) (sep_cast hm' (by ac_rfl))
      · ftactic => exact ⟨vs, hst, hhwm, hm⟩

private theorem vars_rem_step_wp {Γ Q X F0 F_cur hp h₀ h gu0 sb0 R}
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec) {vs_i : ArrVals} {rem v mo :
      BitVec 64} {Jv1 : Cont [i64]} {mi : Mem 64} (hst_i : VarsState F0 F_cur hp h₀ h vs_i)
    (hgu_i : vs_i.glue_used = gu0) (hsb_i : vs_i.scratch_buf = sb0)
    (hv_lt : v.toNat < h.cur_vars.toNat) (hmi : VarsMem hp h vs_i R mi) (hJv1 : ∀ r1 m1,
      (∃ vs1, VarsGuInv F0 F_cur hp h₀ h gu0 sb0 R vs1 m1) → Jv1 (r1, ()) m1) :
    wp Γ Q X (swVarsRemStepAst hp h.flags h.values rem v mo Jv1) mi := by
  dsimp only [swVarsRemStepAst]; have hmi_va := vars_ext .values (by decide) (array _ _) rfl hmi
  have hcv_le := hst_i.khdr.toBounds.dense.cur_vars_le
  have hv_va : 2 * v.toNat < vs_i.values.length := by rw [hst_i.va_len]; omega
  refine wp_join_group (ts := [i64]) (fun _ m2 =>
    ∃ vs2, VarsGuInv F0 F_cur hp h₀ h gu0 sb0 R vs2 m2) ?_ ?_
  · rintro _ ⟨r28, _⟩ m2 ⟨vs2, hst2, hgu2, hsb2, hm2⟩; rw [Blocks.get_here]
    sym => (fstep; exact hJv1 r28 m2 ⟨vs2, hst2, hgu2, hsb2, hm2⟩)
  · intro _ hJ28; sym =>
      fsteps_nogrp
      · ftactic =>
        clear hmi_va; refine vars_occ2_wp hOcc hst_i.khdr.toBounds hst_i.dw hst_i.lens v mo hv_lt
          hmi fun dp dn _ => ?_
        refine wp_join_group (ts := [i64]) (fun _ m3 =>
          ∃ vs3, VarsGuInv F0 F_cur hp h₀ h gu0 sb0 R vs3 m3) ?_ ?_
        · rintro _ ⟨r34, _⟩ m3 ⟨vs3, hst3, hgu3, hsb3, hm3⟩; rw [Blocks.get_here]
          sym => (fstep; exact hJ28 _ _ ⟨vs3, hst3, hgu3, hsb3, hm3⟩)
        · intro _ hJ34
          refine wp_join0 (fun mc => ∃ vsc, VarsGuInv F0 F_cur hp h₀ h gu0 sb0 R vsc mc) ?_ ?_
          · rintro _ mc ⟨vsc, hstc, hguc, hsbc, hmc⟩; rw [Blocks.get_here]
            exact vars_clear_fl64_j1_wp (fun _ m' h => hJ34 _ m' ⟨_, h⟩) hstc hguc hsbc v hv_lt hmc
          · intro _ _; sym => (fsteps_nogrp; all_goals exact ⟨vs_i, hst_i, hgu_i, hsb_i, hmi⟩)
      · ftactic =>
          exact vars_clear_fl64_j1_wp (fun _ m' h => hJ28 _ m' ⟨_, h⟩) hst_i hgu_i
            hsb_i v hv_lt hmi

private theorem vars_rem_inc_wp {Γ Q X F0 F_cur h₀ h vs hp R m} (ctx : VarsCtx Γ F0 h₀ hp R Q)
    {budget tlim : BitVec 64} {comp : BitVec 32} {mo : BitVec 64} {nm : Bool}
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs) (hm : VarsMem hp h vs R m) :
    wp Γ Q X (swVarsRemIncAst hp budget tlim h.glue_used h.cur_vars h.flags h.values
      (kittenLayoutOfCap h.scratch_cap.toNat).mv32 comp mo nm) m := by
  dsimp only [swVarsRemIncAst]; refine wp_join_group (ts := [i32, i64, .bool])
    (fun _ m_a => ∃ vs_a, VarsHwmInv F0 F_cur hp h₀ h R vs_a m_a) ?_ ?_
  · rintro _ ⟨comp', mo', nm'⟩ m_a ⟨vs_a, hst_a, hhwm_a, hm_a⟩
    rw [Blocks.get_here]; dsimp only; exact vars_mark_wp ctx hst_a hhwm_a hm_a
  · intro _ hJnm; sym =>
      fsteps_nogrp
      · ftactic => exact ⟨vs, hst, hhwm, hm⟩
      · ftactic =>
        refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × ArrVals)
          (fun st => (st.1, st.2.1, ())) (fun st => h.cur_vars.toNat - st.2.1.toNat)
          (fun (_, v, vs_i) mi => v.toNat ≤ h.cur_vars.toNat ∧ VarsGuInv F0 F_cur hp h₀ h
            vs.glue_used vs.scratch_buf R vs_i mi)
          (fun _ hJl => by sym =>
            (fstep; exact hJl (0#64, 0#64, vs) m ⟨Nat.zero_le _, hst, rfl, rfl, hm⟩)) ?_
        rintro Jl ⟨rem, v, vs_i⟩ mi ⟨hv_le, hst_i, hgu_i, hsb_i, hmi⟩ hJl; rw [Blocks.get_here]
        dsimp only; sym =>
          fsteps_nogrp
          · ftactic =>
            have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
            obtain ⟨_, _, _, _, hv1, _⟩ := vars_bv64_shl1_add hv_lt
              hst_i.khdr.toBounds.dense.cur_vars_le hst_i.khdr.toBounds.dense.max_vars_lt
            refine wp_join_group (ts := [i64]) (fun _ m1 =>
              ∃ vs1, VarsGuInv F0 F_cur hp h₀ h vs.glue_used vs.scratch_buf R vs1 m1) ?_ ?_
            · rintro _ ⟨rem', _⟩ m1 ⟨vs1, hst1, hgu1, hsb1, hm1⟩; rw [Blocks.get_here]; sym =>
                fsteps_nogrp; ftactic =>
                  exact hJl (rem', v + 1#64, vs1) _ (by dsimp only; rw [hv1]; omega)
                    ⟨by rw [hv1]; exact hv_lt, hst1, hgu1, hsb1, hm1⟩
            · intro _ hJv1; have hv_fl := hst_i.fl_lt hv_lt
              have hmi_fl := vars_ext .flags (by decide) (array _ _) rfl hmi; sym =>
                fsteps_nogrp
                · ftactic =>
                    exact vars_rem_step_wp ctx.occ hst_i hgu_i hsb_i hv_lt hmi
                      fun r1 m1 h1 => hJv1 (r1, ()) m1 h1
                · ftactic => exact ⟨vs_i, hst_i, hgu_i, hsb_i, hmi⟩
          · ftactic =>
            have h28_bd := hst_i.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
            refine wp_join_group (ts := [i32, i64, .bool])
              (fun _ m3 => ∃ vs3, VarsHwmInv F0 F_cur hp h₀ h R vs3 m3) ?_ ?_
            · rintro _ ⟨c3, mo3, nm3⟩ m3 ⟨vs3, hst3, hhwm3, hm3⟩; rw [Blocks.get_here]; dsimp only
              sym => (fstep; exact hJnm _ _ ⟨vs3, hst3, hhwm3, hm3⟩)
            · intro _ _; sym =>
                fsteps_nogrp
                · ftactic =>
                  refine wp_join0 (fun mg => ∃ vsg, VarsHwmInv F0 F_cur hp h₀ h R vsg mg) ?_ ?_
                  · rintro _ mg ⟨vsg, hstg, hhwmg, hmg⟩; rw [Blocks.get_here]
                    have h28_g := hstg.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
                    have hmg_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmg
                    sym => fsteps_nogrp; ftactic =>
                      refine vars_clamp_wp _ _ fun _ => by
                        sym => fsteps_nogrp; ftactic => exact ⟨vsg, hstg, hhwmg, hmg⟩
                  · intro _ _; have hmi_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmi
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        clear hmi; rename_i gu' hgu' _ hm'; exact vars_set_gu_hwm R hst_i gu'
                          (by rw [hgu']; exact List.length_set.trans hst_i.gu_len)
                          (by
                            rw [hgu', List.getElem?_set_ne (by decide), hgu_i, hsb_i]; exact hhwm)
                          (sep_cast hm' (by ac_rfl))
                      · ftactic => refine ⟨vs_i, hst_i, ?_, hmi⟩; rw [hgu_i, hsb_i]; exact hhwm
                · ftactic => refine ⟨vs_i, hst_i, ?_, hmi⟩; rw [hgu_i, hsb_i]; exact hhwm

/-! ## 4. Top-Level `kissat_sweep_variables_wp` -/

/-- FrameCalc `Func.wp` soundness proof for `kissat_sweep_variables`. -/
public theorem kissat_sweep_variables_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec)
    (hCands : Γ.Has "kissat_sweep_collect_candidates" sweepCollectCandsSpec)
    (hVar : Γ.Has "kissat_sweep_variable" sweepVarSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec) :
    ∀ args m Q X, sweepVarsSpec args m Q X → Func.wp Γ kissat_sweep_variables_body args m Q X := by
  rintro ⟨hp, budget, tlim, ⟨⟩⟩ m Q X ⟨h₀, F0, vs₀, R, hg₀, ⟨F_cur, hdw₀⟩, hlen₀, htmk₀, hm₀, hQ⟩
  let P0 : VarsF0 := (F0, arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
  let ctx : VarsCtx Γ P0 h₀ hp R Q := ⟨hDenseProp, hOcc, hCands, hVar, hFind, hQ, hg₀⟩
  unfold Func.wp; rw [swVarsTopAst_rfl]; dsimp only [swVarsTopAst]
  have hgu_len : vs₀.glue_used.length = 64 := hlen₀ .glue_used (by decide)
  have h33_bd : (BitVec.signExtend 64 33#32 * 4#64) = BitVec.ofNat 64 (33 * 4) := rfl
  have h33_lt : (BitVec.signExtend 64 33#32).toNat < vs₀.glue_used.length := by rw [hgu_len]; decide
  have h32_lt : (BitVec.signExtend 64 32#32).toNat <
      (vs₀.glue_used.set (BitVec.signExtend 64 33#32).toNat 4294967295#32).length := by
    rw [List.length_set, hgu_len]; decide
  have hm_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm₀; clear hm₀
  sym => fsteps_nogrp; ftactic =>
    rename_i hpk _ _ _ gu' hgu' _ hm'; have hgu_len' : gu'.length = 64 := by
      rw [hgu', hpk]; exact List.length_set.trans (List.length_set.trans hgu_len)
    let vs1 := vs₀.set .glue_used gu'; have hdw1 : SweepDenseInvW F0 F_cur h₀ vs1 :=
      sweepDenseInvW_congr hdw₀ rfl rfl rfl rfl hdw₀.cur_level_zero rfl
        hdw₀.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl fun l hl =>
        hdw₀.lit_marks_clear l hl
    have hlen1 := arrLensOk_set hlen₀ .glue_used gu' hgu_len'; have hm1' : VarsMem hp h₀ vs1 R _ :=
      vars_arr_reasm .glue_used (by decide) (by decide) gu' (array (t := i32) _ gu') rfl
        (sep_cast hm' (by ac_rfl))
    clear hm_gu; have hret1 : Q (1#64, ()) _ := hQ 1#64 h₀ vs1 _ (SweepDenseFrame.refl
      hdw1.cur_level_zero) rfl (Nat.le_refl _) hg₀ ⟨F_cur, hdw1⟩ hlen1 rfl htmk₀
      (Or.inl rfl) (fun h => by cases h) hm1'
    refine wp_call_of_spec _ _ (hMaxV (h₀.scratch_cap, ()) _ _ X ?_); dsimp only [kittenMaxVarsSpec]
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
          rfl, Nat.le_refl _, hkh₀, hdw1, hlen1, htmk₀, rfl⟩
        have hmv_eq := (vars_k6_bounds hkh₀ hlen1).1
        refine vars_denseProp_wp ctx.dp hst₀ hm1' fun ok h₁ vs₂ m₂ _ hcfg₁ hst₁ hok1 hok0 hout₁
          hm₂ => ?_
        have h28_bd := hst₁.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
        have h29_bd := hst₁.gu_lt (i := (29#64 : BitVec 64).toNat) (by decide)
        have hgu_eq₁ : h₀.glue_used = h₁.glue_used := (congrArg FullHdrCfg.glue_used hcfg₁).symm
        have hhwm₁ : VarsHwm h₁ vs₂ := by refine Or.inl ?_; unfold swpGuHwm; rw [show
          vs₂.glue_used = vs1.glue_used from hout₁ .glue_used (by decide), show vs1.glue_used = gu'
          from rfl, hgu', List.getElem?_set_ne (by decide), hpk, List.getElem?_set_self (by
          rw [hgu_len]; decide), Option.getD_some]
        have hmv_eq₁ : (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 =
            (kittenLayoutOfCap h₁.scratch_cap.toNat).mv32 := by rw [← hmv_eq, show h₁.scratch_cap
          = h₀.scratch_cap from congrArg FullHdrCfg.scratch_cap hcfg₁]
        sym =>
          fsteps_nogrp
          · ftactic => exact hst₁.ret hQ hg₀ 1#64 (Or.inl rfl) (fun h => by cases h) hm₂
          · ftactic =>
            rw [hgu_eq₁]; have hm₂_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm₂
            sym => fsteps_nogrp; ftactic =>
              refine vars_clamp_wp _ _ fun comp => by
                sym => fsteps_nogrp; ftactic =>
                  rw [hmv_eq₁]; exact vars_rem_inc_wp ctx hst₁ hhwm₁ hm₂
          · ftactic =>
              exact hst₁.ret hQ hg₀ 20#64 (Or.inr rfl) (fun _ => hok0 (by
                cases ok <;> first | rfl | contradiction | exact absurd rfl (by assumption))) hm₂

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
