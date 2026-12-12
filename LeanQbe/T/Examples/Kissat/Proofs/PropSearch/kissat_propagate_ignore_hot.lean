/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_ignore_hot
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerState
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerExprs
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfExprs
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlushBase
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.OuterHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerBin
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLargeHelpers
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLoop
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfHandle
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfTail
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.OpsLemmas
/-! # FrameCalc WP Soundness Proof for `kissat_propagate_ignore_hot` -/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch
open Std Std.ExtHashMap Std.Sat LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64 LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Backtrack LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Src.PropSearch LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
noncomputable section
public abbrev nLd32 (b idx : Arg Val i64) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.mul i64) (idx, Arg.imm 4, ()) fun o =>
  cLet (OpCode.add i64) (b, Arg.var o.1, ()) fun a => cLd i32 (Arg.var a.1) k
public abbrev nSt32 (b idx : Arg Val i64) (v : Arg Val i32) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.mul i64) (idx, Arg.imm 4, ()) fun o =>
  cLet (OpCode.add i64) (b, Arg.var o.1, ()) fun a => cSt i32 v (Arg.var a.1) k
public abbrev nLd8 (b : BitVec 64) (lit : Arg Val i32) (k : Val i8 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.zext 32 64) (lit, ()) fun z =>
  cLet (OpCode.add i64) (Arg.var b, Arg.var z.1, ()) fun a => cLd i8 (Arg.var a.1) k
public abbrev nSgn0 (op : CmpOp) (v : BitVec 8) (k : Bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ()) fun z8 =>
  cLet (OpCode.sext 8 32) (Arg.var v, ()) fun v32 =>
  cLet (OpCode.sext 8 32) (Arg.var z8.1, ()) fun z32 =>
  cLet (OpCode.cmp op i32 Ty.bool (by decide)) (Arg.var v32.1, Arg.var z32.1, ()) fun c => k c.1
public abbrev nAdd64 (a b : Arg Val i64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := cLet (OpCode.add i64) (a, b, ()) fun r => k r.1
public abbrev nZext (a : Arg Val i32) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := cLet (OpCode.zext 32 64) (a, ()) fun r => k r.1
@[expose] public def unitAssignPrefetchExpr (wvecPtr wstkPtr : BitVec 64) (lit : BitVec 32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.xor i32) (Arg.var lit, Arg.imm 1, ()) fun nl => nZext (Arg.var nl.1) fun nl64 =>
  cLet (OpCode.sext 32 64) (Arg.imm 1, ()) fun sh =>
  cLet (OpCode.shl i64) (Arg.var nl64, Arg.var sh.1, ()) fun idx =>
  nLd32 (Arg.var wvecPtr) (Arg.var idx.1) fun o32 => nZext (Arg.var o32) fun o64 =>
  cLet (OpCode.mul i64) (Arg.var o64, Arg.imm 4, ()) fun pfo =>
  nAdd64 (Arg.var wstkPtr) (Arg.var pfo.1) fun pfp =>
  cLet (OpCode.prefetch .t0) (Arg.var pfp, ()) fun _ => k
@[expose] public def innerBinStepNewExpr (dynProb stopOnConfl : Bool) (ctx : PropStaticCtx)
    (wstkPtr : BitVec 64) (notLit32 w0 nl_lvl : BitVec 32) (st : PropInnerState)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConfl : BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  nAdd64 (Arg.var st.p) (Arg.imm 1) fun p1 =>
  cLet (OpCode.and i32) (Arg.var w0, Arg.imm 2147483647, ()) fun other =>
  nLd8 ctx.valsPtr (Arg.var other.1) fun ov =>
  nSt32 (Arg.var wstkPtr) (Arg.var st.q) (Arg.var w0) <|
  nAdd64 (Arg.var st.q) (Arg.imm 1) fun q1 => nSgn0 CmpOp.sgt ov fun csgt =>
  Expr.jnz (Arg.var csgt) (Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
    Arg.var st.ticks, Arg.var p1, Arg.var q1, Arg.var st.di, ()))
    (nSgn0 CmpOp.slt ov fun cslt => Expr.jnz (Arg.var cslt)
      (if stopOnConfl then
         outerSt i64 ctx.hp 528 (Arg.imm 1) <| nZext (Arg.var notLit32) fun nl64 =>
         outerSt i64 ctx.hp 536 (Arg.var nl64) <| nZext (Arg.var other.1) fun o64 =>
         outerSt i64 ctx.hp 544 (Arg.var o64) (kConfl other.1 p1 q1)
       else Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var st.ticks,
         Arg.var p1, Arg.var q1, Arg.var st.di, ()))
      (nAdd64 (Arg.var st.ticks) (Arg.imm 1) fun tk1 =>
       assignCoreExpr dynProb true ctx other.1 notLit32 0#32 nl_lvl st.tend st.unass st.unfl
         fun ua1 te1 uf' => unitAssignPrefetchExpr ctx.wvecPtr wstkPtr other.1 <|
       Expr.jump jLp (Arg.var te1, Arg.var ua1, Arg.var uf', Arg.var tk1, Arg.var p1, Arg.var q1,
         Arg.var st.di, ())))
@[expose] public def innerScanSubNewExpr (rInit : Arg Val i64) (limit : BitVec 64)
    (defLit : Arg Val i32) (defOk : Arg Val Ty.bool) (ctx : PropStaticCtx) (clits : BitVec 64)
    (kBreak : Arg Val i64 → Arg Val i32 → Arg Val Ty.bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Jlp => Blocks.cons (fun b =>
    outerCmp64 CmpOp.ult (Arg.var b.1) (Arg.var limit) fun c => Expr.jnz (Arg.var c)
      (nLd32 (Arg.var clits) (Arg.var b.1) fun lit => nLd8 ctx.valsPtr (Arg.var lit) fun lv =>
       nSgn0 CmpOp.sge lv fun cge => Expr.jnz (Arg.var cge)
         (kBreak (Arg.var b.1) (Arg.var lit) (Arg.imm true))
         (nAdd64 (Arg.var b.1) (Arg.imm 1) fun r1 => Expr.jump Jlp.1 (Arg.var r1, ())))
      (kBreak (Arg.var b.1) defLit defOk)) Blocks.nil)
    fun Jlp => Expr.jump Jlp.1 (rInit, ())
@[expose] public def innerScanWrapNewExpr (ctx : PropStaticCtx) (clits csz64 pos64 : BitVec 64)
    (kFound : BitVec 64 → BitVec 32 → Expr Val Cont [i64]) (kNotFound : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i32, Ty.bool]]) (fun _ => Blocks.cons (fun b1 =>
    Expr.group (sig := [[i64, i32, Ty.bool]]) (fun _ => Blocks.cons (fun b2 =>
      Expr.jnz (Arg.var b2.2.2.1) (kFound b2.1 b2.2.1) kNotFound) Blocks.nil) fun J2 =>
    Expr.jnz (Arg.var b1.2.2.1)
      (Expr.jump J2.1 (Arg.var b1.1, Arg.var b1.2.1, Arg.var b1.2.2.1, ()))
      (Expr.group (sig := [[i64, i32, Ty.bool]]) (fun _ => Blocks.cons (fun b3 =>
        Expr.jump J2.1 (Arg.var b3.1, Arg.var b3.2.1, Arg.var b3.2.2.1, ())) Blocks.nil) fun J3 =>
       innerScanSubNewExpr (Arg.imm 2) pos64 (Arg.var b1.2.1) (Arg.var b1.2.2.1) ctx clits
         (fun r lit ok => Expr.jump J3.1 (r, lit, ok, ())))) Blocks.nil) fun J1 =>
  innerScanSubNewExpr (Arg.var pos64) csz64 (Arg.imm 0) (Arg.imm false) ctx clits
    (fun r lit ok => Expr.jump J1.1 (r, lit, ok, ()))
@[expose] public def maxLvlExactNewExpr (clits lvlPtr : BitVec 64)
    (nl_lvl cur_lvl other : BitVec 32) (csz64 : BitVec 64)
    (kAlvl : BitVec 32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun b => kAlvl b.1) Blocks.nil) fun Js =>
  cLet (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide)) (Arg.var nl_lvl, Arg.var cur_lvl, ()) fun c =>
  Expr.jnz (Arg.var c.1)
    (Expr.group (sig := [[i32, i64]]) (fun Jlp => Blocks.cons (fun b =>
      outerCmp64 CmpOp.ult (Arg.var b.2.1) (Arg.var csz64) fun cond => Expr.jnz (Arg.var cond)
        (nLd32 (Arg.var clits) (Arg.var b.2.1) fun litk =>
         Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun bmax =>
           nAdd64 (Arg.var b.2.1) (Arg.imm 1) fun bi1 =>
           Expr.jump Jlp.1 (Arg.var bmax.1, Arg.var bi1, ())) Blocks.nil) fun Jmax =>
         cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide)) (Arg.var litk, Arg.var other, ())
           fun cne => Expr.jnz (Arg.var cne.1)
           (cLet (OpCode.lshr i32) (Arg.var litk, Arg.imm 1, ()) fun v =>
            nZext (Arg.var v.1) fun v64 => nLd32 (Arg.var lvlPtr) (Arg.var v64) fun klvl =>
            Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun bres =>
              Expr.jump Jmax.1 (Arg.var bres.1, ())) Blocks.nil) fun Jugt =>
            cLet (OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide)) (Arg.var klvl, Arg.var b.1, ())
              fun cgt => Expr.jnz (Arg.var cgt.1) (Expr.jump Jugt.1 (Arg.var klvl, ()))
              (Expr.jump Jugt.1 (Arg.var b.1, ())))
           (Expr.jump Jmax.1 (Arg.var b.1, ())))
        (Expr.jump Js.1 (Arg.var b.1, ()))) Blocks.nil)
      fun Jlp => Expr.jump Jlp.1 (Arg.imm 0, Arg.imm 0, ()))
    (Expr.jump Js.1 (Arg.var nl_lvl, ()))
@[expose] public def clitsSwapExpr (clits : BitVec 64) (v0 v1 v2 : BitVec 32) (ri : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  nSt32 (Arg.var clits) (Arg.imm 0) (Arg.var v0) <|
  nSt32 (Arg.var clits) (Arg.imm 1) (Arg.var v1) <|
  nSt32 (Arg.var clits) (Arg.var ri) (Arg.var v2) k
@[expose] public def innerReplDelOvfNewExpr (clits delPtr dlim : BitVec 64)
    (other repl notLit32 cref : BitVec 32) (ri di : BitVec 64)
    (kAfterDi : BitVec 64 → Expr Val Cont [i64]) (kOvf : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  outerCmp64 CmpOp.ult (Arg.var di) (Arg.var dlim) fun colt => Expr.jnz (Arg.var colt)
    (clitsSwapExpr clits other repl notLit32 ri <|
     nSt32 (Arg.var delPtr) (Arg.var di) (Arg.var repl) <|
     nAdd64 (Arg.var di) (Arg.imm 1) fun d => nSt32 (Arg.var delPtr) (Arg.var d) (Arg.var other) <|
     nAdd64 (Arg.var di) (Arg.imm 2) fun d => nSt32 (Arg.var delPtr) (Arg.var d) (Arg.var cref) <|
     nAdd64 (Arg.var di) (Arg.imm 3) fun d => kAfterDi d) kOvf
@[expose] public def innerReplDelNewExpr (hasReplSelf : Bool) (ctx : PropStaticCtx)
    (wstkPtr : BitVec 64) (other repl notLit32 cref : BitVec 32) (clits ri : BitVec 64)
    (st : PropInnerState) (tk2 p2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64]) (kOvf : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  if hasReplSelf then
    Expr.group (sig := [[i64, i64, Ty.bool, i32, i32, i32, i64]]) (fun _ => Blocks.cons (fun b =>
      Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var tk2, Arg.var p2,
        Arg.var b.1, Arg.var b.2.1, ())) Blocks.nil) fun J160 =>
    cLet (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide)) (Arg.var repl, Arg.var notLit32, ()) fun c =>
    Expr.jnz (Arg.var c.1)
      (clitsSwapExpr clits other repl notLit32 ri <|
       nSt32 (Arg.var wstkPtr) (Arg.var st.q) (Arg.var other) <|
       nAdd64 (Arg.var st.q) (Arg.imm 1) fun q1 =>
       nSt32 (Arg.var wstkPtr) (Arg.var q1) (Arg.var cref) <|
       nAdd64 (Arg.var st.q) (Arg.imm 2) fun q2 => Expr.jump J160.1 (Arg.var q2, Arg.var st.di,
         Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
      (innerReplDelOvfNewExpr clits ctx.delPtr ctx.dlim other repl notLit32 cref ri st.di
        (fun di' => Expr.jump J160.1 (Arg.var st.q, Arg.var di', Arg.imm false, Arg.imm 0,
          Arg.imm 0, Arg.imm 0, Arg.imm 0, ())) kOvf)
  else
    innerReplDelOvfNewExpr clits ctx.delPtr ctx.dlim other repl notLit32 cref ri st.di
      (fun di' => Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var tk2,
        Arg.var p2, Arg.var st.q, Arg.var di', ())) kOvf
@[expose] public def innerNoReplBodyNewExpr (dynProb stopOnConfl : Bool) (ctx : PropStaticCtx)
    (wstkPtr : BitVec 64) (ov : BitVec 8) (other notLit32 cref : BitVec 32)
    (clits csz64 : BitVec 64) (nl_lvl : BitVec 32) (st : PropInnerState) (p2 q2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConfl : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  nSgn0 CmpOp.slt ov fun cslt => Expr.jnz (Arg.var cslt)
    (if stopOnConfl then
       outerSt i64 ctx.hp 528 (Arg.imm 2) <| nZext (Arg.var cref) fun cr64 =>
       outerSt i64 ctx.hp 176 (Arg.var cr64) (kConfl st.ticks p2 q2)
     else Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var st.ticks,
       Arg.var p2, Arg.var q2, Arg.var st.di, ()))
    (nAdd64 (Arg.var st.ticks) (Arg.imm 1) fun tk2 =>
     maxLvlExactNewExpr clits ctx.lvlPtr nl_lvl ctx.cur_lvl32 other csz64 fun alvl =>
     assignCoreExpr dynProb false ctx other notLit32 cref alvl st.tend st.unass st.unfl
       fun ua1 te1 uf' => unitAssignPrefetchExpr ctx.wvecPtr wstkPtr other <|
     Expr.jump jLp (Arg.var te1, Arg.var ua1, Arg.var uf', Arg.var tk2, Arg.var p2, Arg.var q2,
       Arg.var st.di, ()))
@[expose] public def innerNoReplNewExpr (dynProb hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (ov : BitVec 8) (w0 other notLit32 cref : BitVec 32) (clits csz64 : BitVec 64)
    (nl_lvl : BitVec 32) (st : PropInnerState) (p2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConfl : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  nSt32 (Arg.var wstkPtr) (Arg.var st.q) (Arg.var w0) <|
  nAdd64 (Arg.var st.q) (Arg.imm 1) fun q1 => nSt32 (Arg.var wstkPtr) (Arg.var q1) (Arg.var cref) <|
  nAdd64 (Arg.var st.q) (Arg.imm 2) fun q2 =>
  if hasIgnoreCheck then
    nZext (Arg.var cref) fun cr64 => outerCmp64 CmpOp.eq (Arg.var cr64) ignoreArg fun cign =>
    Expr.jnz (Arg.var cign)
      (Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var st.ticks,
        Arg.var p2, Arg.var q2, Arg.var st.di, ()))
      (innerNoReplBodyNewExpr dynProb stopOnConfl ctx wstkPtr ov other notLit32 cref clits csz64
        nl_lvl st p2 q2 jLp kConfl)
  else innerNoReplBodyNewExpr dynProb stopOnConfl ctx wstkPtr ov other notLit32 cref clits csz64
    nl_lvl st p2 q2 jLp kConfl
@[expose] public def lookaheadClausePrefetchExpr (arenaPtr wstkPtr p2 ed : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => k) Blocks.nil) fun Jpf =>
  nAdd64 (Arg.var p2) (Arg.imm 1) fun p2p1 =>
  outerCmp64 CmpOp.ult (Arg.var p2p1) (Arg.var ed) fun hlt => Expr.jnz (Arg.var hlt)
    (nLd32 (Arg.var wstkPtr) (Arg.var p2) fun nw0 =>
     Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Jpf.1 ()) Blocks.nil)
       fun Jpf2 =>
     cLet (OpCode.and i32) (Arg.var nw0, Arg.imm 2147483648, ()) fun nb =>
     cLet (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide)) (Arg.var nb.1, Arg.imm 0, ()) fun hlg =>
     Expr.jnz (Arg.var hlg.1)
       (nAdd64 (Arg.var p2) (Arg.imm 1) fun np1 => nLd32 (Arg.var wstkPtr) (Arg.var np1) fun ncr =>
        nZext (Arg.var ncr) fun nc64 => cLet (OpCode.mul i64) (Arg.var nc64, Arg.imm 4, ()) fun o =>
        nAdd64 (Arg.var arenaPtr) (Arg.var o.1) fun ncp =>
        cLet (OpCode.prefetch .t0) (Arg.var ncp, ()) fun _ => Expr.jump Jpf2.1 ())
       (Expr.jump Jpf2.1 ())) (Expr.jump Jpf.1 ())
@[expose] public def innerLargeStepNewExpr (dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr ed : BitVec 64)
    (notLit32 w0 nl_lvl : BitVec 32) (st : PropInnerState)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConfl : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  nAdd64 (Arg.var st.p) (Arg.imm 1) fun p1 => nLd32 (Arg.var wstkPtr) (Arg.var p1) fun cref =>
  nAdd64 (Arg.var st.p) (Arg.imm 2) fun p2 => nLd8 ctx.valsPtr (Arg.var w0) fun wv =>
  nSgn0 CmpOp.sgt wv fun wsgt =>
  Expr.jnz (Arg.var wsgt) (innerStorePairContExpr wstkPtr w0 cref st st.ticks p2 jLp)
    (lookaheadClausePrefetchExpr ctx.arenaPtr wstkPtr p2 ed <|
     nAdd64 (Arg.var st.ticks) (Arg.imm 1) fun tk1 => nZext (Arg.var cref) fun cr64 =>
     nLd32 (Arg.var ctx.arenaPtr) (Arg.var cr64) fun hdrW =>
     cLet (OpCode.and i32) (Arg.var hdrW, Arg.imm 524288, ()) fun gb =>
     cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide)) (Arg.var gb.1, Arg.imm 0, ()) fun cg =>
     Expr.jnz (Arg.var cg.1)
       (Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var tk1,
         Arg.var p2, Arg.var st.q, Arg.var st.di, ()))
       (nZext (Arg.var cref) fun cr64a => nAdd64 (Arg.var cr64a) (Arg.imm 3) fun cb3 =>
        cLet (OpCode.mul i64) (Arg.var cb3, Arg.imm 4, ()) fun cbo =>
        nAdd64 (Arg.var ctx.arenaPtr) (Arg.var cbo.1) fun clits =>
        nLd32 (Arg.var clits) (Arg.imm 0) fun l0 => nLd32 (Arg.var clits) (Arg.imm 1) fun l1 =>
        cLet (OpCode.xor i32) (Arg.var l0, Arg.var l1, ()) fun lxor =>
        cLet (OpCode.xor i32) (Arg.var lxor.1, Arg.var notLit32, ()) fun other =>
        nLd8 ctx.valsPtr (Arg.var other.1) fun ov => nSgn0 CmpOp.sgt ov fun osgt =>
        Expr.jnz (Arg.var osgt) (innerStorePairContExpr wstkPtr other.1 cref st tk1 p2 jLp)
          (nZext (Arg.var cref) fun c64b => nAdd64 (Arg.var c64b) (Arg.imm 2) fun szi =>
           nLd32 (Arg.var ctx.arenaPtr) (Arg.var szi) fun csz32 => nZext (Arg.var csz32) fun csz =>
           nZext (Arg.var cref) fun c64c => nAdd64 (Arg.var c64c) (Arg.imm 1) fun si =>
           nLd32 (Arg.var ctx.arenaPtr) (Arg.var si) fun pos32 => nZext (Arg.var pos32) fun pos =>
           innerScanWrapNewExpr ctx clits csz pos
             (fun ri repl => nAdd64 (Arg.var tk1) (Arg.imm 1) fun tk2 =>
               nZext (Arg.var cref) fun cr64d => nAdd64 (Arg.var cr64d) (Arg.imm 1) fun sidx2 =>
               cLet (OpCode.mul i64) (Arg.var sidx2, Arg.imm 4, ()) fun soff2 =>
               nAdd64 (Arg.var ctx.arenaPtr) (Arg.var soff2.1) fun saddr2 =>
               cLet (OpCode.trunc 64 32) (Arg.var ri, ()) fun ri32 =>
               cSt i32 (Arg.var ri32.1) (Arg.var saddr2)
                 (innerReplDelNewExpr hasReplSelf ctx wstkPtr other.1 repl notLit32 cref clits
                   ri st tk2 p2 jLp (kOvf tk2 p2 other.1 repl cref ri)))
             (innerNoReplNewExpr dynProb hasIgnoreCheck stopOnConfl ignoreArg ctx wstkPtr ov w0
               other.1 notLit32 cref clits csz nl_lvl { st with ticks := tk1 } p2 jLp kConfl))))
@[expose] public def innerLoopNewExpr (dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr end_v : BitVec 64)
    (notLit32 nl_lvl : BitVec 32) (st0 : PropInnerState)
    (kEnd : PropInnerState → Expr Val Cont [i64])
    (kConflBin : PropInnerState → BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kConflLarge : PropInnerState → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kOvf : PropInnerState → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]]) (fun jLp => Blocks.cons (fun b =>
    let st : PropInnerState :=
      ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1⟩
    outerCmp64 CmpOp.ult (Arg.var st.p) (Arg.var end_v) fun c => Expr.jnz (Arg.var c)
      (nLd32 (Arg.var wstkPtr) (Arg.var st.p) fun w0 =>
       cLet (OpCode.and i32) (Arg.var w0, Arg.imm 2147483648, ()) fun bbit =>
       cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide)) (Arg.var bbit.1, Arg.imm 0, ()) fun isB =>
       Expr.jnz (Arg.var isB.1)
         (innerBinStepNewExpr dynProb stopOnConfl ctx wstkPtr notLit32 w0 nl_lvl st jLp.1
           (kConflBin st))
         (innerLargeStepNewExpr dynProb hasReplSelf hasIgnoreCheck stopOnConfl ignoreArg ctx
           wstkPtr end_v notLit32 w0 nl_lvl st jLp.1 (kConflLarge st) (kOvf st)))
      (kEnd st)) Blocks.nil)
    fun jLp => Expr.jump jLp.1 (Arg.var st0.tend, Arg.var st0.unass, Arg.var st0.unfl,
      Arg.var st0.ticks, Arg.var st0.p, Arg.var st0.q, Arg.var st0.di, ())
@[expose] public def ovfFlushHandleNewExpr (ctx : PropStaticCtx) (wstkPtr nl64 : BitVec 64)
    (notLit32 : BitVec 32) (te unass unfl tk2 off p2 q ed di : BitVec 64)
    (brkOut : Arg Val i64) (ovf' : Bool) (repl other cref : BitVec 32) (ri : BitVec 64)
    (j4 : Cont [i64, i64, i64, i64, i64, i64])
    (j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) :
    Expr Val Cont [i64] :=
  Expr.jnz (Arg.var ovf')
    (Expr.group (sig := [[i64, Ty.bool]]) (fun _ => Blocks.cons (fun b5 =>
      Expr.group (sig := [[Ty.bool]]) (fun _ => Blocks.cons (fun b6 =>
        nLd32 (Arg.var ctx.wvecPtr) (Arg.var nl64) fun noff32 => nZext (Arg.var noff32) fun noff =>
        Expr.group (sig := [[i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun b7 =>
          Expr.jnz (Arg.var b6.1)
            (nZext (Arg.var cref) fun oc64 => nAdd64 (Arg.var oc64) (Arg.imm 3) fun obase =>
             cLet (OpCode.mul i64) (Arg.var obase, Arg.imm 4, ()) fun obo =>
             nAdd64 (Arg.var ctx.arenaPtr) (Arg.var obo.1) fun oclits =>
             clitsSwapExpr oclits other repl notLit32 ri
               (Expr.jump j4 (Arg.var b7.1, Arg.var b7.2.1,
               Arg.var b7.2.2.1, Arg.var b7.2.2.2.1, Arg.var b5.1, brkOut, ())))
            (nSt32 (Arg.var wstkPtr) (Arg.var b7.2.2.1) (Arg.var other) <|
             nAdd64 (Arg.var b7.2.2.1) (Arg.imm 1) fun q11 =>
             nSt32 (Arg.var wstkPtr) (Arg.var q11) (Arg.var cref) <|
             nAdd64 (Arg.var b7.2.2.1) (Arg.imm 2) fun q12 =>
             Expr.jump j1 (Arg.var te, Arg.var unass, Arg.var unfl, Arg.var tk2, Arg.var b7.1,
               Arg.var b7.2.1, Arg.var q12, Arg.var b7.2.2.2.1, Arg.var b5.1, Arg.imm 2,
               Arg.var ovf', ()))) Blocks.nil) fun j7 =>
        outerCmp64 CmpOp.ne (Arg.var noff) (Arg.var off) fun reloc => Expr.jnz (Arg.var reloc)
          (cLet (OpCode.sub i64) (Arg.var q, Arg.var off, ()) fun dq =>
           nAdd64 (Arg.var noff) (Arg.var dq.1) fun q1 =>
           cLet (OpCode.sub i64) (Arg.var p2, Arg.var off, ()) fun dp =>
           nAdd64 (Arg.var noff) (Arg.var dp.1) fun p1 =>
           cLet (OpCode.sub i64) (Arg.var ed, Arg.var off, ()) fun de =>
           nAdd64 (Arg.var noff) (Arg.var de.1) fun ed1 =>
           Expr.jump j7.1 (Arg.var noff, Arg.var p1, Arg.var q1, Arg.var ed1, ()))
          (Expr.jump j7.1 (Arg.var off, Arg.var p2, Arg.var q, Arg.var ed, ()))) Blocks.nil)
      fun j6 => Expr.jnz (Arg.var b5.2.1)
        (@Expr.call _ _ [i64] "kissat_propagate_watch_overflow" [i64, i32, i32, i32] [.bool]
          (Arg.var ctx.hp, Arg.var repl, Arg.var other, Arg.var cref, ()) (fun ok =>
         Expr.jump j6.1 (Arg.var ok.1, ())) .auto) (Expr.jump j6.1 (Arg.imm false, ()))) Blocks.nil)
      fun j5 => outerCmp64 CmpOp.ugt (Arg.var di) (Arg.imm 0) fun hasDi => Expr.jnz (Arg.var hasDi)
        (@Expr.call _ _ [i64] "kissat_flush_delayed_watches" [i64, i64] [.bool]
          (Arg.var ctx.hp, Arg.var di, ()) (fun fok =>
          Expr.jump j5.1 (Arg.imm 0, Arg.var fok.1, ())) .auto)
        (Expr.jump j5.1 (Arg.var di, Arg.imm true, ())))
    (Expr.jump j4 (Arg.var off, Arg.var p2, Arg.var q, Arg.var ed, Arg.var di, brkOut, ()))
@[expose] public def lookaheadFlushPrefetchExpr (delPtr wvecPtr wstkPtr j di : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => k) Blocks.nil) fun Jdpf =>
  nAdd64 (Arg.var j) (Arg.imm 3) fun jp3 => outerCmp64 CmpOp.ult (Arg.var jp3) (Arg.var di) fun c =>
  Expr.jnz (Arg.var c)
    (nAdd64 (Arg.var j) (Arg.imm 3) fun j3 => nLd32 (Arg.var delPtr) (Arg.var j3) fun nrw =>
     nZext (Arg.var nrw) fun nrw64 => cLet (OpCode.sext 32 64) (Arg.imm 1, ()) fun nsh1 =>
     cLet (OpCode.shl i64) (Arg.var nrw64, Arg.var nsh1.1, ()) fun nidx =>
     nLd32 (Arg.var wvecPtr) (Arg.var nidx.1) fun no32 => nZext (Arg.var no32) fun no64 =>
     nAdd64 (Arg.var nidx.1) (Arg.imm 1) fun nidx1 =>
     nLd32 (Arg.var wvecPtr) (Arg.var nidx1) fun ns32 => nZext (Arg.var ns32) fun ns64 =>
     nAdd64 (Arg.var no64) (Arg.var ns64) fun nsum =>
     cLet (OpCode.mul i64) (Arg.var nsum, Arg.imm 4, ()) fun npfo =>
     nAdd64 (Arg.var wstkPtr) (Arg.var npfo.1) fun npfp =>
     cLet (OpCode.prefetch .t0) (Arg.var npfp, ()) fun _ => Expr.jump Jdpf.1 ())
    (Expr.jump Jdpf.1 ())
@[expose] public def flushDelayedTailNewExpr (ctx : PropStaticCtx) (wstkPtr di confl : BitVec 64)
    (kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  outerCmp64 CmpOp.ugt (Arg.var di) (Arg.imm 0) fun hasDi => Expr.jnz (Arg.var hasDi)
    (outerLd i64 ctx.hp 40 fun wcap => outerLd i64 ctx.hp 56 fun wlen0 =>
     outerLd i64 ctx.hp 464 fun wu0 =>
     Expr.group (sig := [[i64, i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun b5 =>
       Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => kExit b5.1 b5.2.1) Blocks.nil)
         fun j6w => outerCmp64 CmpOp.uge (Arg.var b5.2.2.2.2.1) (Arg.var di) fun doneFast =>
       Expr.jnz (Arg.var doneFast) (outerSt i64 ctx.hp 56 (Arg.var b5.2.2.1) <|
         outerSt i64 ctx.hp 464 (Arg.var b5.2.2.2.1) (Expr.jump j6w.1 ())) (Expr.jump j6w.1 ()))
       Blocks.nil) fun j5 =>
     Expr.group (sig := [[i64, i64, i64]]) (fun j6 => Blocks.cons (fun b6 =>
       let wl := b6.1; let wu := b6.2.1; let j := b6.2.2.1
       outerCmp64 CmpOp.ult (Arg.var j) (Arg.var di) fun cond => Expr.jnz (Arg.var cond)
         (nLd32 (Arg.var ctx.delPtr) (Arg.var j) fun rw => nAdd64 (Arg.var j) (Arg.imm 1) fun j1 =>
          nLd32 (Arg.var ctx.delPtr) (Arg.var j1) fun ow => nAdd64 (Arg.var j) (Arg.imm 2) fun j2 =>
          nLd32 (Arg.var ctx.delPtr) (Arg.var j2) fun cr => nZext (Arg.var rw) fun rw64 =>
          cLet (OpCode.sext 32 64) (Arg.imm 1, ()) fun sh1 =>
          cLet (OpCode.shl i64) (Arg.var rw64, Arg.var sh1.1, ()) fun ridx =>
          nLd32 (Arg.var ctx.wvecPtr) (Arg.var ridx.1) fun do32 => nZext (Arg.var do32) fun doff =>
          nAdd64 (Arg.var ridx.1) (Arg.imm 1) fun rsidx =>
          nLd32 (Arg.var ctx.wvecPtr) (Arg.var rsidx) fun ds32 => nZext (Arg.var ds32) fun dsz =>
          lookaheadFlushPrefetchExpr ctx.delPtr ctx.wvecPtr wstkPtr j di <|
          Expr.group (sig := [[i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun b7 =>
            nAdd64 (Arg.var j) (Arg.imm 3) fun j3 =>
            Expr.jump j6.1 (Arg.var b7.2.2.1, Arg.var b7.2.2.2.1, Arg.var j3, ())) Blocks.nil)
            fun j7 => Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun b9 =>
              Expr.jump j7.1 (Arg.var b9.1, Arg.var b9.2.1, Arg.var b9.2.2.1,
                Arg.var b9.2.2.2.1, ())) Blocks.nil) fun j9 =>
            Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                outerSt i64 ctx.hp 56 (Arg.var wl) <| outerSt i64 ctx.hp 464 (Arg.var wu) <|
                Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun b12 =>
                  outerLd i64 ctx.hp 56 fun wlR => outerLd i64 ctx.hp 464 fun wuR =>
                  outerLd i64 ctx.hp 120 fun wpR => Expr.jump j5.1 (Arg.var wpR, Arg.var b12.1,
                    Arg.var wlR, Arg.var wuR, Arg.var j, ())) Blocks.nil) fun j12 =>
                @Expr.call _ _ [i64] "kissat_flush_delayed_slow" [i64, i64, i64] [.bool]
                  (Arg.var ctx.hp, Arg.var j, Arg.var di, ()) (fun ok =>
                Expr.jnz (Arg.var ok.1) (Expr.jump j12.1 (Arg.var confl, ()))
                  (Expr.jump j12.1 (Arg.imm 2, ()))) .auto) Blocks.nil) fun j11 =>
              outerCmp64 CmpOp.eq (Arg.var dsz) (Arg.imm 0) fun e1 => Expr.jnz (Arg.var e1)
                (outerCmp64 CmpOp.ugt (Arg.var wl) (Arg.imm 0) fun e2 => Expr.jnz (Arg.var e2)
                  (nAdd64 (Arg.var wl) (Arg.imm 2) fun wl2 =>
                   outerCmp64 CmpOp.ule (Arg.var wl2) (Arg.var wcap) fun e3 => Expr.jnz (Arg.var e3)
                     (cLet (OpCode.mul i64) (Arg.var ridx.1, Arg.imm 4, ()) fun wo3 =>
                      nAdd64 (Arg.var ctx.wvecPtr) (Arg.var wo3.1) fun wa3 =>
                      cLet (OpCode.trunc 64 32) (Arg.var wl, ()) fun wl32 =>
                      cSt i32 (Arg.var wl32.1) (Arg.var wa3) <|
                      nAdd64 (Arg.var ridx.1) (Arg.imm 1) fun ws3i =>
                      nSt32 (Arg.var ctx.wvecPtr) (Arg.var ws3i) (Arg.imm 2) <|
                      nSt32 (Arg.var wstkPtr) (Arg.var wl) (Arg.var ow) <|
                      nAdd64 (Arg.var wl) (Arg.imm 1) fun kw1i =>
                      nSt32 (Arg.var wstkPtr) (Arg.var kw1i) (Arg.var cr) <|
                      nAdd64 (Arg.var wl) (Arg.imm 2) fun wln =>
                      Expr.jump j9.1 (Arg.var wstkPtr, Arg.var confl, Arg.var wln, Arg.var wu, ()))
                     (Expr.jump j11.1 ())) (Expr.jump j11.1 ())) (Expr.jump j11.1 ())) Blocks.nil)
              fun j10 =>
            flushEndBranchExpr ctx wstkPtr confl wl wu wcap ridx.1 ow cr doff dsz j9.1 j10.1)
            Blocks.nil) fun j8 =>
          flushSentinelBranchExpr ctx wstkPtr confl wl wu ridx.1 ow cr doff dsz j7.1 j8.1)
         (Expr.jump j5.1 (Arg.var wstkPtr, Arg.var confl, Arg.var wl, Arg.var wu, Arg.var j, ())))
       Blocks.nil) fun j6 => Expr.jump j6.1 (Arg.var wlen0, Arg.var wu0, Arg.imm 0, ()))
    (kExit wstkPtr confl)
@[expose] public def postOvfTailNewExpr (ctx : PropStaticCtx)
    (wstkPtr nl64 off p q ed di confl : BitVec 64)
    (kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  compactSliceExpr ctx wstkPtr nl64 off p q ed <|
  Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun b4 => kExit b4.1 b4.2.1) Blocks.nil)
    fun j4 => flushDelayedTailNewExpr ctx wstkPtr di confl (fun wp' cf' =>
      Expr.jump j4.1 (Arg.var wp', Arg.var cf', ()))
@[expose] public def postOvfFlushLoopConflNewExpr (dynProb hasReplSelf hasIgnoreCheck : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr nl64 : BitVec 64)
    (notLit32 nl_lvl : BitVec 32) (te unass unfl ticks off ed : BitVec 64)
    (j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]])
    (fun j2 => Blocks.cons (fun b2 =>
      let (te2, ua2, uf2, tk2) := (b2.1, b2.2.1, b2.2.2.1, b2.2.2.2.1)
      let t := b2.2.2.2.2; let (off2, p2, q2, ed2) := (t.1, t.2.1, t.2.2.1, t.2.2.2.1)
      let (di2, brk2, ovf2) := (t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1)
      Expr.jnz (Arg.var ovf2)
        (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool, i32, i32, i32, i64]])
          (fun _ => Blocks.cons (fun b3 =>
            Expr.group (sig := [[i64, i64, i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun b4 =>
              Expr.jump j2.1 (Arg.var b3.1, Arg.var b3.2.1, Arg.var b3.2.2.1, Arg.var b3.2.2.2.1,
                Arg.var b4.1, Arg.var b4.2.1, Arg.var b4.2.2.1, Arg.var b4.2.2.2.1,
                Arg.var b4.2.2.2.2.1, Arg.var b4.2.2.2.2.2.1, Arg.var b3.2.2.2.2.2.2.2.2.1, ()))
              Blocks.nil) fun j4 =>
            ovfFlushHandleNewExpr ctx wstkPtr nl64 notLit32 b3.1 b3.2.1 b3.2.2.1 b3.2.2.2.1 off2
              b3.2.2.2.2.1 b3.2.2.2.2.2.1 ed2 b3.2.2.2.2.2.2.1 (Arg.var b3.2.2.2.2.2.2.2.1)
              b3.2.2.2.2.2.2.2.2.1 b3.2.2.2.2.2.2.2.2.2.1 b3.2.2.2.2.2.2.2.2.2.2.1
              b3.2.2.2.2.2.2.2.2.2.2.2.1 b3.2.2.2.2.2.2.2.2.2.2.2.2.1 j4.1 j1) Blocks.nil) fun j3 =>
          innerLoopNewExpr dynProb hasReplSelf hasIgnoreCheck true ignoreArg ctx wstkPtr ed2
            notLit32 nl_lvl ⟨te2, ua2, uf2, tk2, p2, q2, di2⟩
            (fun st => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
              Arg.var st.ticks, Arg.var st.p, Arg.var st.q, Arg.var st.di, Arg.var brk2,
              Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
            (fun st _ p1 q1 => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
              Arg.var st.ticks, Arg.var p1, Arg.var q1, Arg.var st.di, Arg.imm 1, Arg.imm false,
              Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
            (fun st tkL pL qL => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
              Arg.var tkL, Arg.var pL, Arg.var qL, Arg.var st.di, Arg.imm 1, Arg.imm false,
              Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
            (fun st tkL pL oth rep cr ri => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass,
              Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var st.q, Arg.var st.di, Arg.var brk2,
              Arg.imm true, Arg.var rep, Arg.var oth, Arg.var cr, Arg.var ri, ())))
        (Expr.jump j1 (Arg.var te2, Arg.var ua2, Arg.var uf2, Arg.var tk2, Arg.var off2,
          Arg.var p2, Arg.var q2, Arg.var ed2, Arg.var di2, Arg.var brk2, Arg.var ovf2, ())))
      Blocks.nil) fun j2 =>
  Expr.jump j2.1 (Arg.var te, Arg.var unass, Arg.var unfl, Arg.var ticks, Arg.var off,
    Arg.var off, Arg.var off, Arg.var ed, Arg.imm 0, Arg.imm 0, Arg.imm true, ())
@[expose] public def postOvfFlushNewExpr (ctx : PropStaticCtx) (wstkPtr nl64 : BitVec 64)
    (loopBody : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool] →
      Expr Val Cont [i64])
    (kExit : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]])
    (fun _ => Blocks.cons (fun b1 =>
      postOvfTailNewExpr ctx wstkPtr nl64 b1.2.2.2.2.1 b1.2.2.2.2.2.1 b1.2.2.2.2.2.2.1
        b1.2.2.2.2.2.2.2.1 b1.2.2.2.2.2.2.2.2.1 b1.2.2.2.2.2.2.2.2.2.1
        (fun wp' cf' => kExit b1.1 b1.2.1 b1.2.2.1 b1.2.2.2.1 wp' cf')) Blocks.nil)
    fun j1 => loopBody j1.1
public abbrev PostOvfLoopBuilder :=
  PropStaticCtx → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
  Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool] → Expr Val Cont [i64]
@[expose] public def outerAfterRecNewExpr (mode : PropSearchMode) (ignoreArg : Arg Val i64)
    (mkLoop : PostOvfLoopBuilder)
    (hp prop0 tend0 wstk vals wvec ar lvl rsns trl tpos fl ph del dlim clvl : BitVec 64)
    (clvl32 : BitVec 32) (recPh : Bool) : Expr Val Cont [i64] :=
  @Expr.call Val Cont [i64] "kissat_get_watermark4" [i64] [i64] (Arg.var hp, ()) (fun wm =>
  outerBin OpCode.and (Arg.var wm.1) (Arg.imm 2) fun wm2 =>
  outerCmp64 CmpOp.ne (Arg.var wm2) (Arg.imm 0) fun bigbig =>
  outerLd i64 hp 168 fun fuel0 => outerLd i64 hp 792 fun unass0 => outerLd i64 hp 512 fun unfl0 =>
  let ctx : PropStaticCtx := ⟨hp, vals, fl, lvl, rsns, trl, tpos, wvec, ar, ph, del, dlim, clvl,
    clvl32, recPh, bigbig, ignoreArg.val⟩
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]]) (fun j0 => Blocks.cons (fun b =>
    let (prop, te, wstkP, fuel) := (b.1, b.2.1, b.2.2.1, b.2.2.2.1)
    let (unass, unfl, ticks) := (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1)
    outerCmp64 CmpOp.ult (Arg.var prop) (Arg.var te) fun hlt => Expr.jnz (Arg.var hlt)
      (outerCmp64 CmpOp.eq (Arg.var fuel) (Arg.imm 0) fun hfeq => Expr.jnz (Arg.var hfeq)
         (outerSt i64 hp 168 (Arg.imm 0) <| outerSt i64 hp 152 (Arg.var prop) <|
          outerSt i64 hp 144 (Arg.var te) <| outerSt i64 hp 792 (Arg.var unass) <|
          outerSt i64 hp 512 (Arg.var unfl) <|
          ticksWrapExpr mode.dynProb hp ticks (Expr.ret (Arg.imm 2, ()))) <|
         outerBin OpCode.sub (Arg.var fuel) (Arg.imm 1) fun fuel1 =>
         nLd32 (Arg.var trl) (Arg.var prop) fun lit =>
         outerBin OpCode.xor (Arg.var lit) (Arg.imm 1) fun nlit => nZext (Arg.var nlit) fun nl64u =>
         cLet (OpCode.sext 32 64) (Arg.imm 1, ()) fun sh1 =>
         outerBin OpCode.shl (Arg.var nl64u) (Arg.var sh1.1) fun nl64 =>
         nLd32 (Arg.var wvec) (Arg.var nl64) fun off32 => nZext (Arg.var off32) fun off =>
         outerBin OpCode.add (Arg.var nl64) (Arg.imm 1) fun nl64p1 =>
         nLd32 (Arg.var wvec) (Arg.var nl64p1) fun sz32 => nZext (Arg.var sz32) fun sz =>
         outerCmp64 CmpOp.eq (Arg.var sz) (Arg.imm 0) fun hsz0 => Expr.jnz (Arg.var hsz0)
           (outerBin OpCode.add (Arg.var ticks) (Arg.imm 1) fun tk1 =>
            outerBin OpCode.add (Arg.var prop) (Arg.imm 1) fun p1 =>
            Expr.jump j0.1 (Arg.var p1, Arg.var te, Arg.var wstkP, Arg.var fuel1,
              Arg.var unass, Arg.var unfl, Arg.var tk1, ())) <|
           outerBin OpCode.mul (Arg.var off) (Arg.imm 4) fun pfOff =>
           outerBin OpCode.add (Arg.var wstkP) (Arg.var pfOff) fun pfPtr =>
           cLet (OpCode.prefetch .t0) (Arg.var pfPtr, ()) fun _ =>
           outerBin OpCode.add (Arg.var ticks) (Arg.imm 1) fun tk1 =>
           outerBin OpCode.add (Arg.var sz) (Arg.imm 31) fun sz31 =>
           outerBin OpCode.lshr (Arg.var sz31) (Arg.imm 5) fun szs =>
           outerBin OpCode.add (Arg.var tk1) (Arg.var szs) fun tk' =>
           outerBin OpCode.lshr (Arg.var nlit) (Arg.imm 1) fun nlvar =>
           nZext (Arg.var nlvar) fun nlv64 => nLd32 (Arg.var lvl) (Arg.var nlv64) fun nl_lvl =>
           nAdd64 (Arg.var off) (Arg.var sz) fun ed =>
           postOvfFlushNewExpr ctx wstkP nl64
             (mkLoop ctx wstkP nl64 nlit nl_lvl te unass unfl tk' off ed)
             (fun te1 ua1 uf1 tk1 wp' cf' =>
               outerCmp64 CmpOp.ne (Arg.var cf') (Arg.imm 0) fun hcf =>
               let onBrk := Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                 outerSt i64 hp 168 (Arg.var fuel1) <|
                 outerBin OpCode.add (Arg.var prop) (Arg.imm 1) fun p1 =>
                 outerSt i64 hp 152 (Arg.var p1) <| outerSt i64 hp 144 (Arg.var te1) <|
                 outerSt i64 hp 792 (Arg.var ua1) <| outerSt i64 hp 512 (Arg.var uf1) <|
                 ticksWrapExpr mode.dynProb hp tk1 (Expr.ret (Arg.var cf', ()))) Blocks.nil)
                 (fun j => outerCmp64 CmpOp.eq (Arg.var cf') (Arg.imm 2) fun hcf2 =>
                   Expr.jnz (Arg.var hcf2) (outerSt i64 hp 760 (Arg.imm 1) (Expr.jump j.1 ()))
                     (Expr.jump j.1 ()))
               Expr.jnz (Arg.var hcf)
                 (if !mode.dynProb then searchBreakExtDecrExpr hp cf' onBrk else onBrk)
                 (outerBin OpCode.add (Arg.var prop) (Arg.imm 1) fun p1 =>
                  Expr.jump j0.1 (Arg.var p1, Arg.var te1, Arg.var wp', Arg.var fuel1,
                    Arg.var ua1, Arg.var uf1, Arg.var tk1, ()))))
      (outerSt i64 hp 168 (Arg.var fuel) <| outerSt i64 hp 152 (Arg.var prop) <|
       outerSt i64 hp 144 (Arg.var te) <| outerSt i64 hp 792 (Arg.var unass) <|
       outerSt i64 hp 512 (Arg.var unfl) <| ticksWrapExpr mode.dynProb hp ticks
         (if !mode.dynProb then searchRootFlushExpr false unfl hp else Expr.ret (Arg.imm 0, ()))))
    Blocks.nil) fun j0 => Expr.jump j0.1 (Arg.var prop0, Arg.var tend0, Arg.var wstk, Arg.var fuel0,
    Arg.var unass0, Arg.var unfl0, Arg.imm 0, ())) .auto
@[expose] public def outerLoopBodyNewExpr (mode : PropSearchMode) (ignoreArg : Arg Val i64)
    (mkLoop : PostOvfLoopBuilder) (hp prop0 tend0 : BitVec 64) : Expr Val Cont [i64] :=
  outerLd i64 hp 64 fun vals => outerLd i64 hp 104 fun wvec => outerLd i64 hp 120 fun wstk =>
  outerLd i64 hp 112 fun ar => outerLd i64 hp 80 fun lvl => outerLd i64 hp 88 fun rsns =>
  outerLd i64 hp 96 fun trl => outerLd i64 hp 360 fun tpos => outerLd i64 hp 800 fun fl =>
  outerLd i64 hp 224 fun ph => outerLd i64 hp 128 fun del => outerLd i64 hp 448 fun dcap =>
  outerBin OpCode.mul (Arg.var dcap) (Arg.imm 3) fun dlim => outerLd i64 hp 160 fun clvl =>
  cLet (OpCode.trunc 64 32) (Arg.var clvl, ()) fun clvl32 =>
  if mode.dynProb then
    outerLd i64 hp 520 fun prob => outerCmp64 CmpOp.eq (Arg.var prob) (Arg.imm 0) fun recPh =>
    outerAfterRecNewExpr mode ignoreArg mkLoop hp prop0 tend0 wstk vals wvec ar lvl rsns trl
      tpos fl ph del dlim clvl clvl32.1 recPh
  else outerAfterRecNewExpr mode ignoreArg mkLoop hp prop0 tend0 wstk vals wvec ar lvl rsns trl
    tpos fl ph del dlim clvl clvl32.1 true
@[expose] public def propEntryNewExpr (mode : PropSearchMode) (ignoreArg : Arg Val i64)
    (mkLoop : PostOvfLoopBuilder) (hp : BitVec 64) : Expr Val Cont [i64] :=
  outerLd i64 hp 152 fun prop0 => outerLd i64 hp 144 fun tend0 =>
  outerCmp64 CmpOp.uge (Arg.var prop0) (Arg.var tend0) fun hge =>
  Expr.jnz (Arg.var hge) (Expr.ret (Arg.imm 0, ())) <| outerLd i64 hp 760 fun oom0 =>
  outerCmp64 CmpOp.ne (Arg.var oom0) (Arg.imm 0) fun hoom =>
  Expr.jnz (Arg.var hoom) (Expr.ret (Arg.imm 2, ())) <|
  outerLoopBodyNewExpr mode ignoreArg mkLoop hp prop0 tend0
end
private theorem clits_addr_eq (ar : BitVec 64) (cref : BitVec 32) (r : BitVec 64) : ar +
    (cref.setWidth 64 + 3#64) * 4#64 + r * 4#64 = ar + (cref.setWidth 64 + 3#64 + r) * 4#64 := by
  rw [BitVec.add_assoc, ← BitVec.add_mul]
private theorem bv64_mul4_eq (idx : BitVec 64) : idx * 4#64 = BitVec.ofNat 64 (i32.bytes *
    idx.toNat) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  change (idx.toNat * (4 % 2 ^ 64)) % 2 ^ 64 = (4 * idx.toNat) % 2 ^ 64; omega
private theorem bv64_shl1_u32_toNat (x : BitVec 32) : (x.setWidth 64 <<< (((1#32).signExtend
    64).toNat % 64)).toNat = 2 * x.toNat := by
  have h1 : ((1#32).signExtend 64).toNat % 64 = 1 := by decide
  rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
section
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem wp_drop_pf1 {ar : BitVec 64} {cr : BitVec 32} {k : Expr Val Cont [i64]} (h : wp Γ Q
  X (cLet (OpCode.zext 32 64) (Arg.var cr, ()) fun p => cLet (OpCode.mul i64) (Arg.var p.1, Arg.imm
  4, ()) fun o => cLet (OpCode.add i64) (Arg.var ar, Arg.var o.1, ()) fun a => cLet (OpCode.prefetch
  .t1) (Arg.var a.1, ()) fun _ => k) m) : wp Γ Q X k m := h
private theorem wp_let {bs : List Ty} {op : Op Val bs} {kS kR : Tup Val bs → Expr Val Cont [i64]} (h
  : wp Γ Q X (Expr.let_ op kS) m) (hk : ∀ r, wp Γ Q X (kS r) m → wp Γ Q X (kR r) m) : wp Γ Q X
  (Expr.let_ op kR) m := Op.wp_mono (fun r hr => hk r hr) h
private theorem wp_cLd {t : Ty} {a : Arg Val i64} {kS kR : Val t → Expr Val Cont [i64]}
    (h : wp Γ Q X (cLd t a kS) m)
    (hk : ∀ v, loadVal m t a.val = some v → wp Γ Q X (kS v) m → wp Γ Q X (kR v) m) :
    wp Γ Q X (cLd t a kR) m := let ⟨v, hv, h⟩ := h; ⟨v, hv, hk v hv h⟩
private theorem wp_st32 {b idx : Arg Val i64} {v : Arg Val i32} {kS kR : Expr Val Cont [i64]} (h :
    wp Γ Q X (nSt32 b idx v kS) m) (hk : wp Γ Q X kS (storeMem m i32 (b.val + idx.val * 4#64) v.val)
    → wp Γ Q X kR (storeMem m i32 (b.val + idx.val * 4#64) v.val)) : wp Γ Q X (nSt32 b idx v kR) m
    := by
  dsimp only [nSt32, wp, cLet, cSt, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64] at h ⊢
  exact ⟨h.1, hk h.2⟩
private theorem wp_jnz {c : Arg Val Ty.bool} {tS tR fS fR : Expr Val Cont [i64]} (h : wp Γ Q X
  (Expr.jnz c tS fS) m) (ht : c.val = true → wp Γ Q X tS m → wp Γ Q X tR m) (hf : c.val = false → wp
  Γ Q X fS m → wp Γ Q X fR m) : wp Γ Q X (Expr.jnz c tR fR) m := ⟨fun hc => ht hc (h.1 hc), fun hc
  => hf hc (h.2 hc)⟩
private theorem wp_group1 {ts : List Ty} {bS bR : Tup Cont [ts] → Tup Val ts → Expr Val Cont [i64]}
  {initS initR : Tup Cont [ts] → Expr Val Cont [i64]} (I : Tup Val ts → Mem 64 → Prop) (h : wp Γ Q X
  (Expr.group (sig := [ts]) (fun j => Blocks.cons (bS j) Blocks.nil) initS) m) (hInit : ∀ JR : Cont
  ts, wp Γ Q X (initS (fun xs m' => I xs m' → JR xs m', ())) m → wp Γ Q X (initR (JR, ())) m) (hBody
  : ∀ (JR : Cont ts) xs m', I xs m' → wp Γ Q X (bS (fun ys m'' => I ys m'' → JR ys m'', ()) xs) m' →
  wp Γ Q X (bR (JR, ()) xs) m') : wp Γ Q X (Expr.group (sig := [ts]) (fun j => Blocks.cons (bR j)
  Blocks.nil) initR) m := fun JR hClR => hInit JR.1 (h (fun xs m' => I xs m' → JR.1 xs m', ()) ⟨fun
  xs m' hb hI => hClR.1 xs m' (hBody JR.1 xs m' hI hb), trivial⟩)
private theorem wp_group1_id {ts : List Ty}
  {bS bR : Tup Cont [ts] → Tup Val ts → Expr Val Cont [i64]}
  {init : Tup Cont [ts] → Expr Val Cont [i64]} (h : wp Γ Q X (Expr.group (sig := [ts]) (fun j =>
  Blocks.cons (bS j) Blocks.nil) init) m) (hBody : ∀ (JR : Cont ts) xs m', wp Γ Q X (bS (JR, ()) xs)
  m' → wp Γ Q X (bR (JR, ()) xs) m') : wp Γ Q X (Expr.group (sig := [ts]) (fun j => Blocks.cons (bR
  j) Blocks.nil) init) m := fun JR hClR => h JR ⟨fun xs m' hb => hClR.1 xs m' (hBody JR.1 xs m' hb),
  trivial⟩
private theorem wp_group1_init {ts : List Ty} {b : Tup Cont [ts] → Tup Val ts → Expr Val Cont [i64]}
  {initS initR : Tup Cont [ts] → Expr Val Cont [i64]} (h : wp Γ Q X (Expr.group (sig := [ts]) (fun j
  => Blocks.cons (b j) Blocks.nil) initS) m) (hInit : ∀ JR : Cont ts, wp Γ Q X (initS (JR, ())) m →
  wp Γ Q X (initR (JR, ())) m) : wp Γ Q X (Expr.group (sig := [ts]) (fun j => Blocks.cons (b j)
  Blocks.nil) initR) m := fun JR hClR => hInit JR.1 (h JR hClR)
private theorem wp_call_mono {f : String} {as bs : List Ty} {args : Tup (Arg Val) as}
    {kS kR : Tup Val bs → Expr Val Cont [i64]} (h : wp Γ Q X (Expr.call f args kS) m) (hk : ∀ r m',
    wp Γ Q X (kS r) m' → wp Γ Q X (kR r) m') : wp Γ Q X (Expr.call f args kR) m :=
  let ⟨P, E, hΓ, hP, hE⟩ := h; ⟨P, E, hΓ, fun r m' hp => hk r m' (hP r m' hp), hE⟩
private theorem wp_ld32 {b idx : BitVec 64} {kS kR : Val i32 → Expr Val Cont [i64]} (h : wp Γ Q X
    (nLd32 (Arg.var b) (Arg.var idx) kS) m) (hk : ∀ v, loadVal m i32 (b + idx * 4#64) = some v → wp
    Γ Q X (kS v) m → wp Γ Q X (kR v) m) : wp Γ Q X (nLd32 (Arg.var b) (Arg.var idx) kR) m := by
  dsimp only [nLd32, wp, cLet, cLd, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64] at h ⊢
  obtain ⟨v, hlv, hkS⟩ := h; exact ⟨v, hlv, hk v hlv hkS⟩
private theorem wp_ld64_hdr {hp : BitVec 64} {off : Nat} {kS kR : Val i64 → Expr Val Cont [i64]} (h
    : wp Γ Q X (outerLd i64 hp off kS) m) (hk : ∀ v, loadVal m i64 (hp + BitVec.ofNat 64 off) = some
    v → wp Γ Q X (kS v) m → wp Γ Q X (kR v) m) : wp Γ Q X (outerLd i64 hp off kR) m := by
  dsimp only [outerLd, wp, cLet, cLd, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64] at h ⊢
  obtain ⟨v, hlv, hkS⟩ := h; exact ⟨v, hlv, hk v hlv hkS⟩
private theorem wp_nSgn0 {op : CmpOp} {hcmp : Ty.bool = i32.mask} {v : BitVec 8}
  {kS : Tup Val [Ty.bool] → Expr Val Cont [i64]} {kR : Bool → Expr Val Cont [i64]} (h : wp Γ Q X
  (cLet (OpCode.trunc 32 8) (Arg.imm 0, ()) fun z8 => cLet (OpCode.sext 8 32) (Arg.var v, ()) fun sv
  => cLet (OpCode.sext 8 32) (Arg.var z8.1, ()) fun sz => cLet (OpCode.cmp op i32 Ty.bool hcmp)
  (Arg.var sv.1, Arg.var sz.1, ()) kS) m) (hk : ∀ c : Tup Val [Ty.bool], wp Γ Q X (kS c) m → wp Γ Q
  X (kR c.1) m) : wp Γ Q X (nSgn0 op v kR) m := wp_let h fun _ h => wp_let h fun _ h => wp_let h fun
  _ h => wp_let h fun c h => hk c h
private theorem wp_clits_ld32 {ar : BitVec 64} {cref : BitVec 32} {r : BitVec 64}
    {kS kR : Val i32 → Expr Val Cont [i64]} (h : wp Γ Q X (nLd32 (Arg.var ar) (Arg.var
    (cref.setWidth 64 + 3#64 + r)) kS) m) (hk : ∀ v, loadVal m i32 (ar + (cref.setWidth 64 + 3#64 +
    r) * 4#64) = some v → wp Γ Q X (kS v) m → wp Γ Q X (kR v) m) : wp Γ Q X (nLd32 (Arg.var (ar +
    (cref.setWidth 64 + 3#64) * 4#64)) (Arg.var r) kR) m := by
  dsimp only [nLd32, wp, cLet, cLd, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64] at h ⊢
  obtain ⟨v, hlv, hkS⟩ := h
  change loadVal m i32 (ar + (cref.setWidth 64 + 3#64 + r) * 4#64) = some v at hlv
  refine ⟨v, ?_, hk v hlv hkS⟩
  change loadVal m i32 (ar + (cref.setWidth 64 + 3#64) * 4#64 + r * 4#64) = some v
  rw [clits_addr_eq]; exact hlv
private theorem wp_clits_ld32_0 {ar : BitVec 64} {cref : BitVec 32}
    {kS kR : Val i32 → Expr Val Cont [i64]} (h : wp Γ Q X (nLd32 (Arg.var ar) (Arg.var
    (cref.setWidth 64 + 3#64)) kS) m) (hk : ∀ v, loadVal m i32 (ar + (cref.setWidth 64 + 3#64) *
    4#64) = some v → wp Γ Q X (kS v) m → wp Γ Q X (kR v) m) : wp Γ Q X (nLd32 (Arg.var (ar +
    (cref.setWidth 64 + 3#64) * 4#64)) (Arg.imm 0) kR) m := by
  have h' : wp Γ Q X (nLd32 (Arg.var ar) (Arg.var (cref.setWidth 64 + 3#64 + 0#64)) kS) m := by
    rw [BitVec.add_zero]; exact h
  exact wp_clits_ld32 (r := 0#64) h' fun v hv hs => hk v (by rwa [BitVec.add_zero] at hv) hs
private theorem wp_clits_st32 {ar : BitVec 64} {cref v : BitVec 32} {r : BitVec 64}
    {kS kR : Expr Val Cont [i64]} (h : wp Γ Q X (nSt32 (Arg.var ar) (Arg.var (cref.setWidth 64 +
    3#64 + r)) (Arg.var v) kS) m) (hk : wp Γ Q X kS (storeMem m i32 (ar + (cref.setWidth 64 + 3#64 +
    r) * 4#64) v) → wp Γ Q X kR (storeMem m i32 (ar + (cref.setWidth 64 + 3#64 + r) * 4#64) v)) : wp
    Γ Q X (nSt32 (Arg.var (ar + (cref.setWidth 64 + 3#64) * 4#64)) (Arg.var r) (Arg.var v) kR) m :=
    by
  dsimp only [nSt32, wp, cLet, cSt, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64] at h ⊢
  change storeOk m i32 (ar + (cref.setWidth 64 + 3#64 + r) * 4#64) ∧ _ at h
  change storeOk m i32 (ar + (cref.setWidth 64 + 3#64) * 4#64 + r * 4#64) ∧
    wp Γ Q X kR (storeMem m i32 (ar + (cref.setWidth 64 + 3#64) * 4#64 + r * 4#64) v)
  rw [clits_addr_eq]; exact ⟨h.1, hk h.2⟩
private theorem wp_clitsSwap {ar : BitVec 64} {cref v0 v1 v2 : BitVec 32} {ri : BitVec 64}
    {kS kR : Expr Val Cont [i64]} (h : wp Γ Q X (nSt32 (Arg.var ar) (Arg.var (cref.setWidth 64 +
    3#64)) (Arg.var v0) <| cLet (OpCode.add i64) (Arg.var (cref.setWidth 64 + 3#64), Arg.imm 1, ())
    fun c1 => nSt32 (Arg.var ar) (Arg.var c1.1) (Arg.var v1) <| cLet (OpCode.add i64) (Arg.var
    (cref.setWidth 64 + 3#64), Arg.var ri, ()) fun cr => nSt32 (Arg.var ar) (Arg.var cr.1) (Arg.var
    v2) kS) m) (hk : ∀ m', wp Γ Q X kS m' → wp Γ Q X kR m') : wp Γ Q X (clitsSwapExpr (ar +
    (cref.setWidth 64 + 3#64) * 4#64) v0 v1 v2 ri kR) m := by
  dsimp only [clitsSwapExpr]
  have h0 : wp Γ Q X (nSt32 (Arg.var ar) (Arg.var (cref.setWidth 64 + 3#64 + 0#64)) (Arg.var v0) <|
      nSt32 (Arg.var ar) (Arg.var (cref.setWidth 64 + 3#64 + 1#64)) (Arg.var v1) <|
      nSt32 (Arg.var ar) (Arg.var (cref.setWidth 64 + 3#64 + ri)) (Arg.var v2) kS) m := by
    rw [BitVec.add_zero]; exact h
  exact wp_clits_st32 h0 fun h1 => wp_clits_st32 h1 fun h2 => wp_clits_st32 h2 fun h3 => hk _ h3
private theorem wp_unitAssignPrefetch {wvecPtr wstkPtr : BitVec 64} {lit : BitVec 32}
    {k : Expr Val Cont [i64]} (hld : ∃ v : BitVec 32, loadVal m i32 (wvecPtr + ((lit ^^^
    1#32).setWidth 64 <<< 1) * 4#64) = some v) (hk : wp Γ Q X k m) : wp Γ Q X
    (unitAssignPrefetchExpr wvecPtr wstkPtr lit k) m := by
  dsimp only [unitAssignPrefetchExpr, nLd32, wp, cLet, cLd, Op.wp, OpCode.wp, vals, Arg.val,
    lift1, lift2, i64]
  obtain ⟨v, hv⟩ := hld; have h1 : (((1#32).signExtend 64).toNat % 64) = 1 := by decide
  refine ⟨v, ?_, hk⟩
  change loadVal m i32 (wvecPtr + ((lit ^^^ 1#32).setWidth 64 <<<
    (((1#32).signExtend 64).toNat % 64)) * 4#64) = some v; rw [h1]; exact hv
private theorem wp_shl1_u32 {x : BitVec 32} {kS kR : Tup Val [i64] → Expr Val Cont [i64]} (h : wp Γ
    Q X (cLet (OpCode.zext 32 64) (Arg.var x, ()) fun x64 => cLet (OpCode.sext 32 64) (Arg.imm 1,
    ()) fun sh1 => cLet (OpCode.shl i64) (Arg.var x64.1, Arg.var sh1.1, ()) kS) m) (hk : ∀ idx :
    BitVec 64, idx.toNat = 2 * x.toNat → wp Γ Q X (kS (idx, ())) m → wp Γ Q X (kR (idx, ())) m) : wp
    Γ Q X (cLet (OpCode.zext 32 64) (Arg.var x, ()) fun x64 => cLet (OpCode.sext 32 64) (Arg.imm 1,
    ()) fun sh1 => cLet (OpCode.shl i64) (Arg.var x64.1, Arg.var sh1.1, ()) kR) m := by
  dsimp only [wp, cLet, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64] at h ⊢
  exact hk _ (bv64_shl1_u32_toNat x) h
private theorem wp_assignCore {dynProb isBin : Bool} {ctx : PropStaticCtx}
    {lit other rsn lv : BitVec 32} {tend unass unfl : BitVec 64}
    {kS kR : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]} (h : wp Γ Q X (assignCoreExpr
    dynProb isBin ctx lit other rsn lv tend unass unfl kS) m) (hk : ∀ u t f m', wp Γ Q X (kS u t f)
    m' → wp Γ Q X (kR u t f) m') : wp Γ Q X (assignCoreExpr dynProb isBin ctx lit other rsn lv tend
    unass unfl kR) m := by
  dsimp only [assignCoreExpr] at h ⊢
  refine wp_let h fun _ h => wp_let h fun _ h => wp_let h fun _ h => wp_let h fun _ h => wp_let h
    fun _ h => ⟨h.1, wp_let h.2 fun _ h => wp_let h fun _ h => wp_let h fun _ h => wp_let h fun _ h
    => wp_let h fun _ h => ⟨h.1, wp_let h.2 fun _ h => wp_group1_id (bS := fun _ _ => _) (bR := fun
    _ _ => _) h fun _ _ _ hb => wp_let hb fun _ hb => wp_let hb fun _ hb => ⟨hb.1, wp_group1_id (bS
    := fun _ _ => _) (bR := fun _ _ => _) hb.2 fun _ _ _ hb => wp_let hb fun _ hb => wp_let hb fun _
    hb => wp_let hb fun _ hb => ⟨hb.1, wp_let hb.2 fun _ hb => wp_let hb fun _ hb => ⟨hb.1, wp_let
    hb.2 fun _ hb => hk _ _ _ _ hb⟩⟩⟩⟩⟩
private theorem wp_innerStorePairCont {wstkPtr : BitVec 64} {w0 cref : BitVec 32}
    {st : PropInnerState} {tk p2 : BitVec 64} {jS jR : Cont [i64, i64, i64, i64, i64, i64, i64]} (h
    : wp Γ Q X (innerStorePairContExpr wstkPtr w0 cref st tk p2 jS) m) (hj : ∀ b m', jS b m' → jR b
    m') : wp Γ Q X (innerStorePairContExpr wstkPtr w0 cref st tk p2 jR) m := by
  dsimp only [innerStorePairContExpr, wp, cLet, cSt, Op.wp, OpCode.wp, vals, Arg.val, lift2,
    i64] at h ⊢; exact ⟨h.1, h.2.1, hj _ _ h.2.2⟩
private theorem wp_innerScanSub {rInit : Arg Val i64} {limit : BitVec 64} {defLit : Arg Val i32}
    {defOk : Arg Val Ty.bool} {ctx : PropStaticCtx} {cref : BitVec 32}
    {kS kR : Arg Val i64 → Arg Val i32 → Arg Val Ty.bool → Expr Val Cont [i64]} (h : wp Γ Q X
    (innerScanSubExpr rInit limit defLit defOk ctx (cref.setWidth 64 + 3#64) kS) m) (hk : ∀ r l ok
    m', wp Γ Q X (kS r l ok) m' → wp Γ Q X (kR r l ok) m') : wp Γ Q X (innerScanSubNewExpr rInit
    limit defLit defOk ctx (ctx.arenaPtr + (cref.setWidth 64 + 3#64) * 4#64) kR) m := by
  dsimp only [innerScanSubExpr, innerScanSubNewExpr, nLd8] at h ⊢
  refine wp_group1 (fun _ _ => True) h (fun _ hI => hI trivial) fun _ b _ _ hb => wp_let hb fun _ hb
    => wp_jnz hb (fun _ ht => wp_clits_ld32 (r := b.1) ht fun _ _ ht => wp_let ht fun _ ht => wp_let
    ht fun _ ht => wp_cLd ht fun _ _ ht => wp_nSgn0 ht fun _ ht => wp_jnz ht (fun _ t => hk _ _ _ _
    t) (fun _ f => wp_let f fun _ f => f trivial)) (fun _ hf => hk _ _ _ _ hf)
private theorem wp_innerScanWrap {ctx : PropStaticCtx} {cref : BitVec 32} {csz64 pos64 : BitVec 64}
    {kFS kFR : BitVec 64 → BitVec 32 → Expr Val Cont [i64]} {kNS kNR : Expr Val Cont [i64]} (h : wp
    Γ Q X (innerScanWrapExpr ctx (cref.setWidth 64 + 3#64) csz64 pos64 kFS kNS) m) (hkF : ∀ ri repl
    m', wp Γ Q X (kFS ri repl) m' → wp Γ Q X (kFR ri repl) m') (hkN : ∀ m', wp Γ Q X kNS m' → wp Γ Q
    X kNR m') : wp Γ Q X (innerScanWrapNewExpr ctx (ctx.arenaPtr + (cref.setWidth 64 + 3#64) * 4#64)
    csz64 pos64 kFR kNR) m := by
  dsimp only [innerScanWrapExpr, innerScanWrapNewExpr] at h ⊢
  refine wp_group1 (fun _ _ => True) h (fun _ hI => wp_innerScanSub hI fun _ _ _ _ h1 => h1 trivial)
    fun _ _ _ _ hb1 => wp_group1 (fun _ _ => True) hb1 (fun _ hI2 => wp_jnz hI2 (fun _ ht => ht
    trivial) fun _ hf => wp_group1 (fun _ _ => True) hf (fun _ hI3 => wp_innerScanSub hI3 fun _ _ _
    _ h2 => h2 trivial) fun _ _ _ _ hb3 => hb3 trivial) fun _ _ _ _ hb2 => wp_jnz hb2 (fun _ ht =>
    hkF _ _ _ ht) (fun _ hf => hkN _ hf)
private theorem wp_maxLvlExact {ar lvlPtr : BitVec 64} {nl_lvl cur_lvl cref other : BitVec 32}
    {csz64 : BitVec 64} {kS kR : BitVec 32 → Expr Val Cont [i64]} (h : wp Γ Q X (maxLvlExactExpr ar
    lvlPtr nl_lvl cur_lvl other (cref.setWidth 64 + 3#64) csz64 kS) m) (hk : ∀ mx m', wp Γ Q X (kS
    mx) m' → wp Γ Q X (kR mx) m') : wp Γ Q X (maxLvlExactNewExpr (ar + (cref.setWidth 64 + 3#64) *
    4#64) lvlPtr nl_lvl cur_lvl other csz64 kR) m := by
  dsimp only [maxLvlExactExpr, maxLvlExactNewExpr, outerCmp64] at h ⊢
  refine wp_group1 (fun _ _ => True) h (fun _ hI => wp_let hI fun _ hI => wp_jnz hI (fun _ ht =>
    wp_group1 (fun _ _ => True) ht (fun _ hI2 => hI2 trivial) fun _ b _ _ hb => wp_let hb fun _ hb
    => wp_jnz hb (fun _ ht2 => wp_clits_ld32 (r := b.2.1) ht2 fun _ _ ht2 => wp_group1 (fun _ _ =>
    True) ht2 (fun _ hI3 => wp_let hI3 fun _ hI3 => wp_jnz hI3 (fun _ ht3 => wp_let ht3 fun _ ht3 =>
    wp_let ht3 fun _ ht3 => wp_let ht3 fun _ ht3 => wp_let ht3 fun _ ht3 => wp_cLd ht3 fun _ _ ht3
    => wp_group1 (fun _ _ => True) ht3 (fun _ hI4 => wp_let hI4 fun _ hI4 => wp_jnz hI4 (fun _ t =>
    t trivial) (fun _ f => f trivial)) fun _ _ _ _ hb3 => hb3 trivial) (fun _ f => f trivial)) fun _
    _ _ _ hb2 => wp_let hb2 fun _ hb2 => hb2 trivial) (fun _ f => f trivial)) (fun _ f => f
    trivial)) fun _ b m' _ hb => hk b.1 m' hb
private theorem wp_and32 {a b : Arg Val i32} {kS kR : Tup Val [i32] → Expr Val Cont [i64]} (h : wp Γ
  Q X (cLet (OpCode.and i32) (a, b, ()) kS) m) (hk : wp Γ Q X (kS (a.val &&& b.val, ())) m → wp Γ Q
  X (kR (a.val &&& b.val, ())) m) : wp Γ Q X (cLet (OpCode.and i32) (a, b, ()) kR) m := hk h
private theorem wp_add64 {a b : Arg Val i64} {kS kR : Tup Val [i64] → Expr Val Cont [i64]} (h : wp Γ
  Q X (cLet (OpCode.add i64) (a, b, ()) kS) m) (hk : wp Γ Q X (kS (a.val + b.val, ())) m → wp Γ Q X
  (kR (a.val + b.val, ())) m) : wp Γ Q X (cLet (OpCode.add i64) (a, b, ()) kR) m := hk h
private theorem wp_zext32 {a : Arg Val i32} {kS kR : Tup Val [i64] → Expr Val Cont [i64]} (h : wp Γ
  Q X (cLet (OpCode.zext 32 64) (a, ()) kS) m) (hk : wp Γ Q X (kS (a.val.setWidth 64, ())) m → wp Γ
  Q X (kR (a.val.setWidth 64, ())) m) : wp Γ Q X (cLet (OpCode.zext 32 64) (a, ()) kR) m := hk h
private theorem wp_ult64 {a b : Arg Val i64} {kS kR : Tup Val [Ty.bool] → Expr Val Cont [i64]} (h :
  wp Γ Q X (cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (a, b, ()) kS) m) (hk : wp Γ Q X
  (kS (a.val.ult b.val, ())) m → wp Γ Q X (kR (a.val.ult b.val, ())) m) : wp Γ Q X (cLet (OpCode.cmp
  CmpOp.ult i64 Ty.bool (by decide)) (a, b, ()) kR) m := hk h
private theorem wp_ule64 {a b : Arg Val i64} {kS kR : Tup Val [Ty.bool] → Expr Val Cont [i64]} (h :
  wp Γ Q X (cLet (OpCode.cmp CmpOp.ule i64 Ty.bool (by decide)) (a, b, ()) kS) m) (hk : wp Γ Q X
  (kS (a.val.ule b.val, ())) m → wp Γ Q X (kR (a.val.ule b.val, ())) m) : wp Γ Q X (cLet (OpCode.cmp
  CmpOp.ule i64 Ty.bool (by decide)) (a, b, ()) kR) m := hk h
private theorem wp_xor32 {a b : Arg Val i32} {kS kR : Tup Val [i32] → Expr Val Cont [i64]} (h : wp Γ
  Q X (cLet (OpCode.xor i32) (a, b, ()) kS) m) (hk : wp Γ Q X (kS (a.val ^^^ b.val, ())) m → wp Γ Q
  X (kR (a.val ^^^ b.val, ())) m) : wp Γ Q X (cLet (OpCode.xor i32) (a, b, ()) kR) m := hk h
private theorem wp_ne32 {a b : Arg Val i32} {kS kR : Tup Val [Ty.bool] → Expr Val Cont [i64]} (h :
  wp Γ Q X (cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide)) (a, b, ()) kS) m) (hk : wp Γ Q X (kS
  (a.val != b.val, ())) m → wp Γ Q X (kR (a.val != b.val, ())) m) : wp Γ Q X (cLet (OpCode.cmp
  CmpOp.ne i32 Ty.bool (by decide)) (a, b, ()) kR) m := hk h
end
private theorem prop_sep4_extract {P0 A Rest R : Mem 64 → Prop} {m : Mem 64} (hm : (P0 ⋆ (A ⋆ Rest)
  ⋆ R) m) : (A ⋆ (P0 ⋆ Rest ⋆ R)) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem wvec_load_of_arrSet {hMem h : FullHdr} {hp wvecPtr : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {lit : BitVec 32} (hwv_ptr : wvecPtr = h.watch_vec) (hl :
    ArrLensOk h propSearchArrs vs) (hmv_lt : h.max_vars.toNat < 2 * dimacsBound) (hcv_le :
    h.cur_vars.toNat ≤ h.max_vars.toNat) (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hm : (Eq
    (hMem.At hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) : ∃ v : BitVec 32, loadVal m i32 (wvecPtr +
    ((lit ^^^ 1#32).setWidth 64 <<< 1) * 4#64) = some v := by
  unfold dimacsBound at hmv_lt
  have hlen : vs.watch_vec.length = 4 * h.max_vars.toNat := hl .watch_vec (by decide)
  have hnl : (lit ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := (bv32_xor1_props hlit).1
  have hsh : ((lit ^^^ 1#32).setWidth 64 <<< 1).toNat = 2 * (lit ^^^ 1#32).toNat := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hidx : ((lit ^^^ 1#32).setWidth 64 <<< 1).toNat < vs.watch_vec.length := by omega
  rw [ArrSet.extract (a := .watch_vec) (by decide), arrAtom_eq_array] at hm
  dsimp only [ArrayFieldTag.ptr] at hm; rw [← hwv_ptr] at hm
  exact ⟨vs.watch_vec[((lit ^^^ 1#32).setWidth 64 <<< 1).toNat]'hidx,
    by rw [bv64_mul4_eq]; exact loadVal_array (by decide) hidx (prop_sep4_extract hm)⟩
private theorem hdr_load_of_slice {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {off : Nat} {val : BitVec 64} (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 =
    Int.toBytes 8 val.toInt) (hm : (Eq (h.At p) ⋆ R) m) : loadVal m i64 (p + BitVec.ofNat 64 off) =
    some val := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (by omega) (by omega); rw [hslice] at hsp
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1; exact loadVal_cell64 hm1
private theorem le_of_sub_eq_succ_add {e p m : Nat} (h : e - p = m + 2) : p + 2 ≤ e := by omega
private theorem inner_large_p_facts {p end_v : BitVec 64} {wcap : Nat} (hwc : wcap < 2 *
    dimacsBound) (hp_lt2 : p.toNat + 2 ≤ end_v.toNat) (hend : end_v.toNat ≤ wcap) : (p + 1#64).toNat
    = p.toNat + 1 ∧ (p + 2#64).toNat = p.toNat + 2 ∧ (p + 2#64 + 1#64).toNat = p.toNat + 3 ∧ p.toNat
    + 1 < wcap ∧ end_v.toNat - p.toNat = (end_v.toNat - p.toNat - 2) + 2 := by
  unfold dimacsBound at hwc; have hp2 := bv64_add2_toNat (a := p) (by omega)
  refine ⟨bv64_add1_toNat (by omega), hp2, ?_, by omega, by omega⟩
  rw [BitVec.toNat_add, hp2, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
private theorem inner_large_cref_facts {cref cref0 : BitVec 32} {csz ac : Nat} (_hac : ac < 2 *
    dimacsBound) (heq : cref = cref0) (hcsz3 : 3 ≤ csz) (hfit : cref0.toNat + 3 + csz ≤ ac) :
    (cref.setWidth 64).toNat = cref0.toNat ∧ cref0.toNat < ac ∧ (cref.setWidth 64 + 3#64).toNat =
    cref0.toNat + 3 ∧ cref0.toNat + 3 < ac ∧ (cref.setWidth 64 + 3#64 + 1#64).toNat = cref0.toNat +
    4 ∧ cref0.toNat + 4 < ac ∧ 0 < csz ∧ 1 < csz := by
  unfold dimacsBound at _hac; subst heq
  have hc64 : (cref.setWidth 64).toNat = cref.toNat := Common.bv32_setWidth64_toNat cref
  have hcb : (cref.setWidth 64 + 3#64).toNat = cref.toNat + 3 := by
    rw [BitVec.toNat_add, hc64, show (3#64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcb1 : (cref.setWidth 64 + 3#64 + 1#64).toNat = cref.toNat + 4 := by
    rw [BitVec.toNat_add, hcb, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hc64, by omega, hcb, by omega, hcb1, by omega, by omega, by omega⟩
private theorem lookaheadClausePrefetchExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {arenaPtr wstkPtr p end_v : BitVec 64} {wstk : List (BitVec 32)} (hend : end_v.toNat ≤
    wstk.length) (hp2_n : (p + 2#64).toNat = p.toNat + 2) (hp3_n : (p + 2#64 + 1#64).toNat = p.toNat
    + 3) (hwstk_ld : ∀ (idx : BitVec 64) (hlt : idx.toNat < wstk.length), loadVal m i32 (wstkPtr +
    idx * 4#64) = some (wstk[idx.toNat]'hlt)) {k : Expr Val Cont [i64]} (hk : wp Γ Q X k m) : wp Γ Q
    X (lookaheadClausePrefetchExpr arenaPtr wstkPtr (p + 2#64) end_v k) m := by
  dsimp only [lookaheadClausePrefetchExpr, nLd32, wp, cLet, cLd, Op.wp, OpCode.wp, vals, Arg.val,
    lift1, lift2, liftCmp, CmpOp.evalBits, i64, i32, Ty.hasFloat]
  intro Jpf hClPf; refine ⟨fun hlt => ?_, fun _ => hClPf.1 () m hk⟩
  have hp3_lt : p.toNat + 3 < end_v.toNat := by
    have : (p + 2#64 + 1#64).ult end_v = true := hlt; rwa [BitVec.ult_iff_toNat_lt, hp3_n] at this
  have h2_lt : (p + 2#64).toNat < wstk.length := by
    rw [hp2_n]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) hp3_lt) hend
  have h3_lt : (p + 2#64 + 1#64).toNat < wstk.length := by
    rw [hp3_n]; exact Nat.lt_of_lt_of_le hp3_lt hend
  exact ⟨_, hwstk_ld (p + 2#64) h2_lt, fun Jpf2 hClPf2 => ⟨fun _ => ⟨_, hwstk_ld (p + 2#64 + 1#64)
    h3_lt, hClPf2.1 () m (hClPf.1 () m hk)⟩, fun _ => hClPf2.1 () m (hClPf.1 () m hk)⟩⟩
private theorem innerLargeStepNewExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hasIgnoreCheck : Bool} {ignoreVal : BitVec 64} {ignoreArg : Arg Val i64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice : FullHdr} {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals} {wstkPtr end_v : BitVec 64}
    {notLit32 w0 nl_lvl : BitVec 32} {off : Nat} {st : PropInnerState} {R : Mem 64 → Prop}
    {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConfl : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]} {kOvf : BitVec 64 → BitVec 64
    → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 → Expr Val Cont [i64]} (hDeact : Γ.Has
    "kissat_deactivate_variable" kissatDeactivateVariableSpec) (inv : PropInnerInv mode F0 F_cur ctx
    hSlice vs0 hMem notLit32 off end_v.toNat h vs st) (hwstk : wstkPtr = h.watch_stk) (hp_lt :
    st.p.toNat < end_v.toNat) (hp0 : vs.watch_stk[st.p.toNat]? = some w0) (hfl : w0 &&& pwBinFlag =
    0#32) (hnl_lvl : nl_lvl = vs.level[notLit32.toNat / 2]?.getD 0#32) (hign_arg : ignoreArg =
    Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal) (hign_mode : hasIgnoreCheck = true →
    (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧ (mode.useIgnore = false → ignoreVal =
    0xFFFFFFFF#64)) (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false) (hm : (Eq (hMem.At
    ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) (hk_loop : ∀ (hMem' h' : FullHdr) (vs' : ArrVals)
    (st' : PropInnerState) (m' : Mem 64), PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32
    off end_v.toNat h' vs' st' → hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 =
    hMem.confl_lit1 → PropInnerState.measure end_v.toNat st' < PropInnerState.measure end_v.toNat st
    → (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m' → jLp st'.proj m') (hk_confl : ∀
    (hMem' h' : FullHdr) (vs' : ArrVals) (m' : Mem 64), mode.stopOnConfl = true → PropConflictExit
    mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs' st.tend st.unass st.unfl (st.ticks +
    1#64) (st.p + 2#64) (st.q + 2#64) st.di R m' → end_v.toNat = off + watchSize vs'.watch_vec
    notLit32.toNat → wp Γ Q X (kConfl (st.ticks + 1#64) (st.p + 2#64) (st.q + 2#64)) m') (hk_ovf : ∀
    (tk2 : BitVec 64) (other repl cref : BitVec 32) (ri : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
    PropOvfExit mode F0 F_cur ctx hSlice vs0 hMem h vs' notLit32 w0 cref other repl off end_v.toNat
    ri { st with ticks := tk2, p := st.p + 2#64 } R m' → wp Γ Q X (kOvf tk2 (st.p + 2#64) other repl
    cref ri) m') : wp Γ Q X (innerLargeStepNewExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck
    mode.stopOnConfl ignoreArg ctx wstkPtr end_v notLit32 w0 nl_lvl st jLp kConfl kOvf) m := by
  have hwl_le := inv.bounds.dense.wlen_le; have hal_le := inv.bounds.dense.arena_len_le
  have hend_le := SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt
  have hwlen : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
  have harlen : vs.arena.length = h.arena_cap.toNat := inv.lens .arena (by decide)
  have hp_lt2 : st.p.toNat + 2 ≤ end_v.toNat := by
    have hrem := inv.split_w.rem_slice; generalize hrl : end_v.toNat - st.p.toNat = remLen at hrem
    cases hrem with
    | empty => exact absurd (Nat.sub_pos_of_lt hp_lt) (by rw [hrl]; decide)
    | bin hw0' hbin _ _ _ _ =>
      rw [hp0, Option.some.injEq] at hw0'; subst hw0'; exact absurd hfl hbin
    | large _ _ _ _ _ _ => exact le_of_sub_eq_succ_add hrl
  have hwstk_ld : ∀ (idx : BitVec 64) (hlt : idx.toNat < vs.watch_stk.length),
      loadVal m i32 (wstkPtr + idx * 4#64) = some (vs.watch_stk[idx.toNat]'hlt) := by
    intro idx hlt
    have h1 := hm; rw [ArrSet.extract (a := .watch_stk) (by decide), arrAtom_eq_array] at h1
    dsimp only [ArrayFieldTag.ptr] at h1; rw [← hwstk] at h1
    rw [bv64_mul4_eq]; exact loadVal_array (by decide) hlt (prop_sep4_extract h1)
  have har_ld : ∀ (idx : BitVec 64) (hlt : idx.toNat < vs.arena.length),
      loadVal m i32 (ctx.arenaPtr + idx * 4#64) = some (vs.arena[idx.toNat]'hlt) := by
    intro idx hlt
    have h1 := hm; rw [ArrSet.extract (a := .arena) (by decide), arrAtom_eq_array] at h1
    dsimp only [ArrayFieldTag.ptr] at h1; rw [← inv.ctx_valid.2.2.2.2.2.2.2.1] at h1
    rw [bv64_mul4_eq]; exact loadVal_array (by decide) hlt (prop_sep4_extract h1)
  let jLp' : Cont [i64, i64, i64, i64, i64, i64, i64] := fun proj m' => (∀ l : BitVec 32, l.toNat <
    2 * h.cur_vars.toNat → ∃ v : BitVec 32, loadVal m' i32 (ctx.wvecPtr + ((l ^^^ 1#32).setWidth 64
    <<< 1) * 4#64) = some v) ∧ jLp proj m'
  have hold : wp Γ Q X (innerLargeStepExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck
    mode.stopOnConfl ignoreArg ctx wstkPtr notLit32 w0 nl_lvl st jLp' kConfl kOvf) m :=
    innerLargeStepExpr_wp hDeact inv hwstk hp_lt hp0 hfl hnl_lvl hign_arg hign_mode hno_ign hm (fun
    _ _ _ _ _ inv' hc0 hc1 hmeas hm' => ⟨fun l hl => wvec_load_of_arrSet
    inv'.ctx_valid.2.2.2.2.2.2.1 inv'.lens inv'.bounds.dense.max_vars_lt
    inv'.bounds.dense.cur_vars_le (by rw [inv'.hdr_sync.2.1.trans inv.hdr_sync.2.1.symm]; exact hl)
    hm', hk_loop _ _ _ _ _ inv' hc0 hc1 hmeas hm'⟩) hk_confl hk_ovf
  obtain ⟨hp1_n, hp2_n, hp3_n, hp1_wcap, hsub2_eq⟩ :=
    inner_large_p_facts inv.bounds.dense.wcap_lt hp_lt2 (Nat.le_trans hend_le hwl_le)
  have hp1_lt_w : st.p.toNat + 1 < vs.watch_stk.length := hwlen.symm ▸ hp1_wcap
  let cref0 := vs.watch_stk[st.p.toNat + 1]'hp1_lt_w
  have hp1 : vs.watch_stk[st.p.toNat + 1]? = some cref0 := List.getElem?_eq_getElem hp1_lt_w
  have hcref_ref : cref0.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
    have hrem := inv.split_w.rem_slice; generalize hrl : end_v.toNat - st.p.toNat = remLen at hrem
    cases hrem with
    | empty => exact absurd (Nat.sub_pos_of_lt hp_lt) (by rw [hrl]; decide)
    | bin hw0' hbin _ _ _ _ =>
      rw [hp0, Option.some.injEq] at hw0'; subst hw0'; exact absurd hfl hbin
    | large _ hw1 _ _ hmem _ => rw [hp1, Option.some.injEq] at hw1; subst hw1; exact hmem
  have hpair_prop := inv.split_pairs.2 (w0, cref0) (List.mem_append_right _ (by
    rw [hsub2_eq, arenaWatchLargePairs]
    simp [hp0, hp1, show (w0 &&& 0x80000000#32) = 0#32 from hfl]))
  dsimp only [innerLargeStepExpr, innerLargeStepNewExpr, nLd8] at hold ⊢
  refine wp_add64 hold fun hold => wp_ld32 hold fun cref hld_cr hold => ?_
  have hcref_eq : cref = cref0 := by
    have heq := Option.some.inj (hld_cr.symm.trans (hwstk_ld (st.p + 1#64) (hp1_n.symm ▸ hp1_lt_w)))
    dsimp only [cref0]; rw [heq]; congr 1
  refine wp_add64 hold fun hold => wp_let hold fun _ hold => wp_let hold fun _ hold =>
    wp_cLd hold fun _ _ hold => wp_nSgn0 hold fun _ hold =>
      wp_jnz hold (fun _ ht => wp_innerStorePairCont ht fun _ _ h => h.2) fun _ hf => ?_
  refine lookaheadClausePrefetchExpr_wp (hwlen.symm ▸ Nat.le_trans hend_le hwl_le) hp2_n hp3_n
    hwstk_ld (wp_let (wp_drop_pf1 hf) fun tk1 hf' => wp_zext32 hf' fun hf' =>
    wp_ld32 hf' fun hdrWord hld_hdr hf' => wp_and32 hf' fun hf' => wp_ne32 hf' fun hf' =>
    wp_jnz hf' (fun _ ht => ht.2) fun hng_b hf' => ?_)
  have hng_w : (hdrWord &&& 524288#32) = 0#32 := by
    have hb : (hdrWord &&& 524288#32 != 0#32) = false := hng_b
    exact Classical.byContradiction fun hne => absurd (bne_iff_ne.mpr hne) (by rw [hb]; decide)
  have hwf := inv.nw.arena.refs_wf cref0.toNat hcref_ref
  have hfit : cref0.toNat + 3 + arenaClauseSize vs.arena cref0.toNat ≤ vs.arena.length :=
    harlen.symm ▸ Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hal_le
  obtain ⟨hcr64_n, hcr_lt_ar, hcb_n, hcb_lt_ar, hcb1_n, hcb1_lt_ar, hcsz0, hcsz1⟩ :=
    inner_large_cref_facts (harlen.symm ▸ inv.bounds.dense.arena_cap_lt) hcref_eq hwf.2.1 hfit
  have hng_ar : arenaClauseGarb vs.arena cref0.toNat = false := by
    have h1 := har_ld (cref.setWidth 64) (hcr64_n.symm ▸ hcr_lt_ar)
    have heq := Option.some.inj (hld_hdr.symm.trans h1)
    have h2 : vs.arena[cref0.toNat]?.getD 0#32 = hdrWord := by
      rw [heq, List.getElem?_eq_getElem hcr_lt_ar, Option.getD_some]; congr 1; exact hcr64_n.symm
    simp [arenaClauseGarb, arenaHdr, h2, hng_w]
  dsimp only [innerLargeNonGarbExpr] at hf'; refine wp_zext32 hf' fun hf' => wp_add64 hf' fun hf' =>
    wp_clits_ld32_0 hf' fun l0 hld_l0 hf' => wp_clits_ld32 (r := 1#64) hf' fun l1 hld_l1 hf' => ?_
  have hoth_lt : (l0 ^^^ l1 ^^^ notLit32).toNat < 2 * h.cur_vars.toNat := by
    have hl0_eq : l0 = vs.arena[cref0.toNat + 3]?.getD 0#32 := by
      have h1 := har_ld (cref.setWidth 64 + 3#64) (hcb_n.symm ▸ hcb_lt_ar)
      rw [Option.some.inj (hld_l0.symm.trans h1), List.getElem?_eq_getElem hcb_lt_ar,
        Option.getD_some]; congr 1
    have hl1_eq : l1 = vs.arena[cref0.toNat + 4]?.getD 0#32 := by
      have h1 := har_ld (cref.setWidth 64 + 3#64 + 1#64) (hcb1_n.symm ▸ hcb1_lt_ar)
      rw [Option.some.inj (hld_l1.symm.trans h1), List.getElem?_eq_getElem hcb1_lt_ar,
        Option.getD_some]; congr 1
    have hlt0 : l0.toNat < 2 * h.cur_vars.toNat := by
      rw [hl0_eq]; exact inv.nw.arena.lits_lt cref0.toNat hcref_ref hng_ar _
        (arena_lit_mem (r := 0) hcsz0 hfit)
    have hlt1 : l1.toNat < 2 * h.cur_vars.toNat := by
      rw [hl1_eq]; exact inv.nw.arena.lits_lt cref0.toNat hcref_ref hng_ar _
        (arena_lit_mem (r := 1) hcsz1 hfit)
    have hng' : arenaClauseGarb vs.arena cref0.toNat = false := hng_ar
    rcases hpair_prop.2.2 rfl (by simp only [arenaClauseGarb, arenaHdr] at hng'; simp [hng']) with
        h3 | h4
    · have : l0 = notLit32 := BitVec.eq_of_toNat_eq (by rw [hl0_eq, h3])
      rw [this, BitVec.xor_comm notLit32 l1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      exact hlt1
    · have : l1 = notLit32 := BitVec.eq_of_toNat_eq (by rw [hl1_eq, h4])
      rw [this, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]; exact hlt0
  refine wp_xor32 hf' fun hf' => wp_xor32 hf' fun hf' => wp_let hf' fun _ hf' =>
    wp_let hf' fun _ hf' => wp_cLd hf' fun ov _ hf' => wp_nSgn0 hf' fun _ hf' =>
    wp_jnz hf' (fun _ ht => wp_innerStorePairCont ht fun _ _ h => h.2) fun _ hf' => ?_
  dsimp only [innerLargeScanExpr] at hf'
  refine wp_let hf' fun _ hf' => wp_let hf' fun _ hf' => wp_let hf' fun _ hf' => wp_let hf' fun _
    hf' => wp_cLd hf' fun _ _ hf' => wp_let hf' fun csz64 hf' => wp_let hf' fun _ hf' => wp_let hf'
    fun _ hf' => wp_let hf' fun _ hf' => wp_let hf' fun _ hf' => wp_cLd hf' fun _ _ hf' => wp_let
    hf' fun pos64 hf' => wp_innerScanWrap hf' (fun ri repl _ hf1 => ?_) (fun _ hf1 => ?_)
  · refine wp_let hf1 fun tk2 hf1 => wp_let hf1 fun _ hf1 => wp_let hf1 fun _ hf1 =>
      wp_let hf1 fun _ hf1 => wp_let hf1 fun _ hf1 => wp_let hf1 fun _ hf1 => ⟨hf1.1, ?_⟩
    dsimp only [innerReplDelExpr, innerReplDelNewExpr] at hf1 ⊢
    have hOvfB : ∀ {kS kR : BitVec 64 → Expr Val Cont [i64]} {m2} , wp Γ Q X (innerReplDelOvfExpr
        ctx.arenaPtr ctx.delPtr ctx.dlim (l0 ^^^ l1 ^^^ notLit32) repl notLit32 cref (cref.setWidth
        64 + 3#64) ri st.di kS (kOvf tk2.1 (st.p + 2#64) (l0 ^^^ l1 ^^^ notLit32) repl cref ri)) m2
        → (∀ d m', wp Γ Q X (kS d) m' → wp Γ Q X (kR d) m') → wp Γ Q X (innerReplDelOvfNewExpr
        (ctx.arenaPtr + (cref.setWidth 64 + 3#64) * 4#64) ctx.delPtr ctx.dlim (l0 ^^^ l1 ^^^
        notLit32) repl notLit32 cref ri st.di kR (kOvf tk2.1 (st.p + 2#64) (l0 ^^^ l1 ^^^ notLit32)
        repl cref ri)) m2 := fun hB hkS => by
        dsimp only [innerReplDelOvfExpr, innerReplDelOvfNewExpr, outerCmp64] at hB ⊢
        exact wp_let hB fun _ hB => wp_jnz hB (fun _ ht => wp_clitsSwap ht fun _ h3 =>
          wp_st32 h3 fun h3 => wp_let h3 fun _ h3 => wp_st32 h3 fun h3 => wp_let h3 fun _ h3 =>
          wp_st32 h3 fun h3 => wp_let h3 fun _ h3 => hkS _ _ h3) (fun _ hf => hf)
    cases hrs : mode.hasReplSelf
    · simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢; exact hOvfB hf1.2 fun _ _ hJ => hJ.2
    · simp only [hrs, ↓reduceIte] at hf1 ⊢
      exact wp_group1 (fun _ _ => True) hf1.2 (fun _ hI => wp_let hI fun _ hI => wp_jnz hI
        (fun _ ht => wp_clitsSwap ht fun _ h3 => wp_st32 h3 fun h3 => wp_let h3 fun _ h3 =>
          wp_st32 h3 fun h3 => wp_let h3 fun _ h3 => h3 trivial)
        (fun _ hf => hOvfB hf fun _ _ hJ => hJ trivial)) (fun _ _ _ _ hb => hb.2)
  · dsimp only [innerNoReplExpr, innerNoReplNewExpr] at hf1 ⊢
    refine wp_st32 hf1 fun hf1 => wp_let hf1 fun _ hf1 => wp_st32 hf1 fun hf1 =>
      wp_let hf1 fun q2 hf1 => ?_
    have hBody : ∀ {m2} , wp Γ Q X (innerNoReplBodyExpr mode.dynProb mode.stopOnConfl ctx ov (l0 ^^^
        l1 ^^^ notLit32) notLit32 cref (cref.setWidth 64 + 3#64) csz64.1 nl_lvl
        { st with ticks := tk1.1 } (st.p + 2#64) q2.1 jLp' kConfl) m2 → wp Γ Q X
        (innerNoReplBodyNewExpr mode.dynProb mode.stopOnConfl ctx wstkPtr ov (l0 ^^^ l1 ^^^
        notLit32) notLit32 cref (ctx.arenaPtr + (cref.setWidth 64 + 3#64) * 4#64) csz64.1 nl_lvl
        { st with ticks := tk1.1 } (st.p + 2#64) q2.1 jLp kConfl) m2 := fun hB => by
        dsimp only [innerNoReplBodyExpr, innerNoReplBodyNewExpr] at hB ⊢
        exact wp_nSgn0 hB fun _ hB => wp_jnz hB
          (fun _ ht => by cases hsc : mode.stopOnConfl <;>
            simp only [hsc, Bool.false_eq_true, ↓reduceIte, outerSt] at ht ⊢; exact ht.2; exact ht)
          (fun _ hf => wp_let hf fun _ hf => wp_maxLvlExact hf fun _ _ hA =>
            wp_assignCore hA fun _ _ _ _ hJ => wp_unitAssignPrefetch (hJ.1 _ hoth_lt) hJ.2)
    cases hic : hasIgnoreCheck
    · simp only [hic, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢; exact hBody hf1
    · simp only [hic, ↓reduceIte, outerCmp64] at hf1 ⊢
      exact wp_let hf1 fun _ hI => wp_let hI fun _ hI =>
        wp_jnz hI (fun _ ht => ht.2) (fun _ hf => hBody hf)
private theorem inner_meas_p_ge {p0 p p' e : Nat} (h0 : p0 ≤ p) (hle : p' ≤ e)
    (hm : e - p' < e - p) : p0 ≤ p' := by omega
private theorem inner_end_eq_off_add {e off sz : Nat} (hsz : e - off = sz) (hpos : 0 < e - off) :
    e = off + sz := by omega
private theorem inner_p_add_ge {p0 : Nat} {p end_v : BitVec 64} (h0 : p0 ≤ p.toNat) (hlt : p.toNat <
    end_v.toNat) : p0 ≤ (p + 1#64).toNat := by
  have := end_v.isLt; rw [bv64_add1_toNat (by omega)]; omega
private theorem inner_p_add2_ge {p0 : Nat} {p end_v : BitVec 64} (h0 : p0 ≤ p.toNat) (hlt2 : p.toNat
    + 2 ≤ end_v.toNat) : p0 ≤ (p + 2#64).toNat := by
  have := end_v.isLt; rw [bv64_add2_toNat (by omega)]; omega
private theorem inner_loop_dispatch_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m' : Mem 64}
    {wstkPtr p end_v : BitVec 64} {wstk : List (BitVec 32)} {R_w : Mem 64 → Prop} (E_bin E_lg :
    BitVec 32 → Expr Val Cont [i64]) (E_end : Expr Val Cont [i64]) (hend_w : end_v.toNat ≤
    wstk.length) (_hm : (array (t := i32) wstkPtr wstk ⋆ R_w) m') (hBin : ∀ (hp_lt : p.toNat <
    end_v.toNat),
      let w0 := wstk[p.toNat]'(Nat.lt_of_lt_of_le hp_lt hend_w)
      w0 &&& pwBinFlag ≠ 0#32 → wp Γ Q X (E_bin w0) m')
    (hLg : ∀ (hp_lt : p.toNat < end_v.toNat),
      let w0 := wstk[p.toNat]'(Nat.lt_of_lt_of_le hp_lt hend_w)
      w0 &&& pwBinFlag = 0#32 → wp Γ Q X (E_lg w0) m')
    (hEnd : ¬ p.toNat < end_v.toNat → wp Γ Q X E_end m') :
    wp Γ Q X (outerCmp64 CmpOp.ult (Arg.var p) (Arg.var end_v) fun c => Expr.jnz (Arg.var c)
      (nLd32 (Arg.var wstkPtr) (Arg.var p) fun w0 => cLet (OpCode.and i32) (Arg.var w0, Arg.imm
        2147483648, ()) fun bbit => cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide)) (Arg.var
        bbit.1, Arg.imm 0, ()) fun isB => Expr.jnz (Arg.var isB.1) (E_bin w0) (E_lg w0))
      E_end) m' := by
  dsimp only [outerCmp64, nLd32, cLet, cLd]; sym =>
    fsteps_nogrp
    · ftactic => exact hBin (by assumption) (by simpa [pwBinFlag] using ‹_›)
    · ftactic => exact hLg (by assumption) (by simpa [pwBinFlag] using ‹_›)
    · ftactic => exact hEnd (by assumption)
/-- WP proof for `innerLoopNewExpr` (reusing `InnerBin` and `InnerLoop`). -/
public theorem innerLoopNewExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hasIgnoreCheck : Bool} {ignoreVal : BitVec 64} {ignoreArg : Arg Val i64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice : FullHdr} {vs0 : ArrVals} {hMem h0 : FullHdr} {vsInit : ArrVals}
    {wstkPtr end_v : BitVec 64} {notLit32 nl_lvl : BitVec 32} {off : Nat} {st0 : PropInnerState}
    {R : Mem 64 → Prop} {kEnd : PropInnerState → Expr Val Cont [i64]} {kConflBin : PropInnerState →
    BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]} {kConflLarge : PropInnerState → BitVec
    64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]} {kOvf : PropInnerState → BitVec 64 → BitVec 64
    → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 → Expr Val Cont [i64]} (hDeact : Γ.Has
    "kissat_deactivate_variable" kissatDeactivateVariableSpec) (inv0 : PropInnerInv mode F0 F_cur
    ctx hSlice vs0 hMem notLit32 off end_v.toNat h0 vsInit st0) (hwstk0 : wstkPtr = h0.watch_stk)
    (hend_eq : end_v.toNat = off + watchSize vsInit.watch_vec notLit32.toNat) (hnl_lvl : nl_lvl =
    vsInit.level[notLit32.toNat / 2]?.getD 0#32) (hnl_on_slice : ∃ k < hSlice.trail_end.toNat,
    (vs0.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1) (hign_arg : ignoreArg = Arg.var
    ignoreVal ∨ ignoreArg = Arg.imm ignoreVal) (hign_mode : hasIgnoreCheck = true → (mode.useIgnore
    = true → ignoreVal = ctx.ignore_ref) ∧ (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false) (hm0 : (Eq (hMem.At ctx.hp) ⋆ ArrSet
    h0 propSearchArrs vsInit ⋆ R) m) (hkEnd : ∀ (hMem' h : FullHdr) (vs : ArrVals) (st :
    PropInnerState) (m' : Mem 64), PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off
    end_v.toNat h vs st → hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
    st.p = end_v → (Eq (hMem'.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m' → wp Γ Q X (kEnd st)
    m') (hkConflBin : mode.stopOnConfl = true → ∀ (st : PropInnerState) (other : BitVec 32) (hMem'
    h' : FullHdr) (vs' : ArrVals) (p1 q1 : BitVec 64) (m' : Mem 64), PropConflictExit mode F0 F_cur
    ctx hSlice vs0 notLit32 off hMem' h' vs' st.tend st.unass st.unfl st.ticks p1 q1 st.di R m' → p1
    = st.p + 1#64 → q1 = st.q + 1#64 → st0.p.toNat ≤ p1.toNat → end_v.toNat = off + watchSize
    vs'.watch_vec notLit32.toNat → wp Γ Q X (kConflBin st other p1 q1) m') (hkConflLarge :
    mode.stopOnConfl = true → ∀ (st : PropInnerState) (hMem' h' : FullHdr) (vs' : ArrVals) (m' : Mem
    64), PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs' st.tend st.unass
    st.unfl (st.ticks + 1#64) (st.p + 2#64) (st.q + 2#64) st.di R m' → st0.p.toNat ≤ (st.p +
    2#64).toNat → end_v.toNat = off + watchSize vs'.watch_vec notLit32.toNat → wp Γ Q X (kConflLarge
    st (st.ticks + 1#64) (st.p + 2#64) (st.q + 2#64)) m') (hkOvf : ∀ (hMem' h : FullHdr) (vs' :
    ArrVals) (st : PropInnerState) (tk2 : BitVec 64) (w0 other repl cref : BitVec 32) (ri : BitVec
    64) (m' : Mem 64), st0.p.toNat ≤ st.p.toNat → st.p.toNat + 2 ≤ end_v.toNat → PropOvfExit mode F0
    F_cur ctx hSlice vs0 hMem' h vs' notLit32 w0 cref other repl off end_v.toNat ri
    { st with ticks := tk2, p := st.p + 2#64 } R m' → hMem'.confl_lit0 = hMem.confl_lit0 →
    hMem'.confl_lit1 = hMem.confl_lit1 → wp Γ Q X (kOvf st tk2 (st.p + 2#64) other repl cref ri) m')
    : wp Γ Q X (innerLoopNewExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck mode.stopOnConfl
    ignoreArg ctx wstkPtr end_v notLit32 nl_lvl st0 kEnd kConflBin kConflLarge kOvf) m := by
  unfold innerLoopNewExpr; have hnl_base : nl_lvl = vs0.level[notLit32.toNat / 2]?.getD 0#32 := by
    obtain ⟨k0, hk0_lt, hk0_eq⟩ := hnl_on_slice; have hpres0 := inv0.trail_ext.level_pres k0 hk0_lt
    dsimp only at hpres0; rw [hk0_eq, nat_xor1_div2] at hpres0; rw [hnl_lvl, hpres0]
  have step_inv_aux : ∀ {hMem' h' : FullHdr} {vs' : ArrVals} {st' : PropInnerState},
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v.toNat h' vs' st' →
      h'.watch_stk = wstkPtr ∧ end_v.toNat = off + watchSize vs'.watch_vec notLit32.toNat ∧
        nl_lvl = vs'.level[notLit32.toNat / 2]?.getD 0#32 := fun {hMem' h' vs' st'} inv' => by
    refine ⟨?_, inner_end_eq_off_add inv'.split_w.sz_eq.symm inv'.split_w.sz_pos, ?_⟩
    · have h0e : h0.watch_stk = hSlice.watch_stk := congrArg FullHdrCfg.watch_stk inv0.cfg_eq
      have h'e : h'.watch_stk = hSlice.watch_stk := congrArg FullHdrCfg.watch_stk inv'.cfg_eq
      exact h'e.trans (h0e.symm.trans hwstk0.symm)
    obtain ⟨k0, hk0_lt, hk0_eq⟩ := hnl_on_slice; have hpres' := inv'.trail_ext.level_pres k0 hk0_lt
    dsimp only at hpres'; rw [hk0_eq, nat_xor1_div2] at hpres'; rw [hnl_base, hpres']
  refine wp_while_state (ts := [i64, i64, i64, i64, i64, i64, i64]) PropInnerState.proj
    (PropInnerState.measure end_v.toNat) (fun st m' => ∃ hMem' h vs, PropInnerInv mode F0 F_cur ctx
    hSlice vs0 hMem' notLit32 off end_v.toNat h vs st ∧ hMem'.confl_lit0 = hMem.confl_lit0 ∧
    hMem'.confl_lit1 = hMem.confl_lit1 ∧ st0.p.toNat ≤ st.p.toNat ∧ h.watch_stk = wstkPtr ∧
    end_v.toNat = off + watchSize vs.watch_vec notLit32.toNat ∧ nl_lvl = vs.level[notLit32.toNat /
    2]?.getD 0#32 ∧ (Eq (hMem'.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m') (fun _ hjLp =>
    (wp_jump _ _).mpr (hjLp st0 m ⟨hMem, h0, vsInit, inv0, rfl, rfl, Nat.le_refl _, hwstk0.symm,
    hend_eq, hnl_lvl, hm0⟩))
    (fun jLp st m' ⟨hMem', h, vs, inv, hc0_m, hc1_m, hp_ge0, hwstk, hend_s, hnl_s, hm⟩ hjLp => by
      rcases st with ⟨tend, unass, unfl, ticks, p, q, di⟩
      have hwlen : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
      have hend_w : end_v.toNat ≤ vs.watch_stk.length := hwlen.symm ▸
        Nat.le_trans (SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt) inv.bounds.dense.wlen_le
      have hstep_cont : ∀ hMem'' h' vs' st' m'', PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem''
          notLit32 off end_v.toNat h' vs' st' → hMem''.confl_lit0 = hMem'.confl_lit0 →
          hMem''.confl_lit1 = hMem'.confl_lit1 → st'.measure end_v.toNat < PropInnerState.measure
          end_v.toNat { tend, unass, unfl, ticks, p, q, di } → (Eq (hMem''.At ctx.hp) ⋆ ArrSet h'
          propSearchArrs vs' ⋆ R) m'' → jLp st'.proj m'' := by
        intro hMem'' h' vs' st' m'' inv' hc0' hc1' hmeas hm''
        obtain ⟨hwstk', hend', hnl'⟩ := step_inv_aux inv'
        exact hjLp st' m'' hmeas ⟨hMem'', h', vs', inv', hc0'.trans hc0_m, hc1'.trans hc1_m,
          inner_meas_p_ge hp_ge0 inv'.split_w.p_le_end hmeas, hwstk', hend', hnl', hm''⟩
      have hm_w : (array (t := i32) wstkPtr vs.watch_stk ⋆
          (Eq (hMem'.At ctx.hp) ⋆ ArrSet h (propSearchArrs.erase .watch_stk) vs ⋆ R)) m' := by
        have h1 := hm; rw [ArrSet.extract (a := .watch_stk) (by decide), arrAtom_eq_array] at h1
        dsimp only [ArrayFieldTag.ptr] at h1; rw [hwstk] at h1; exact prop_sep4_extract h1
      rw [Blocks.get_here]; dsimp only [PropInnerState.proj]
      refine inner_loop_dispatch_wp _ _ _ hend_w hm_w
        (fun hp_lt hbin => ?_) (fun hp_lt hfl => ?_) (fun hnp => ?_)
      · let w0 := vs.watch_stk[p.toNat]'(Nat.lt_of_lt_of_le hp_lt hend_w)
        have hw0 : vs.watch_stk[p.toNat]? = some w0 :=
          List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hp_lt hend_w)
        let blk := w0 &&& 2147483647#32; have hblk_lt : blk.toNat < 2 * h.cur_vars.toNat := by
          have hrem := inv.split_w.rem_slice; generalize hrl : end_v.toNat - p.toNat = rl at hrem
          cases hrem with
          | empty => exact absurd (Nat.sub_pos_of_lt hp_lt) (by rw [hrl]; decide)
          | bin hw0' _ _ hlt _ _ => rw [hw0, Option.some.injEq] at hw0'; subst hw0'; exact hlt
          | large hw0' _ hfl _ _ _ =>
            rw [hw0, Option.some.injEq] at hw0'; subst hw0'; exact absurd hfl hbin
        let jLp' : Cont [i64, i64, i64, i64, i64, i64, i64] := fun proj m'' =>
          (∃ v : BitVec 32, loadVal m'' i32
            (ctx.wvecPtr + ((blk ^^^ 1#32).setWidth 64 <<< 1) * 4#64) = some v) ∧ jLp proj m''
        have hold : wp Γ Q X (innerBinStepExpr mode.dynProb mode.stopOnConfl ctx wstkPtr notLit32 w0
          nl_lvl { tend, unass, unfl, ticks, p, q, di } jLp' (kConflBin
          { tend, unass, unfl, ticks, p, q, di } )) m' := innerBinStepExpr_wp hDeact inv hwstk.symm
          hend_s hp_lt hw0 hbin hnl_s hm (fun _ _ _ _ _ inv' hc0 hc1 hmeas hm'' =>
          ⟨wvec_load_of_arrSet inv'.ctx_valid.2.2.2.2.2.2.1 inv'.lens inv'.bounds.dense.max_vars_lt
          inv'.bounds.dense.cur_vars_le
          (by rw [inv'.hdr_sync.2.1.trans inv.hdr_sync.2.1.symm]; exact hblk_lt) hm'', hstep_cont _
          _ _ _ _ inv' hc0 hc1 hmeas hm''⟩) fun hstop other hMem'' h' vs' p1 q1 m'' hce hp1 hq1
          hend_w => hkConflBin hstop { tend, unass, unfl, ticks, p, q, di } other hMem'' h' vs' p1
          q1 m'' hce hp1 hq1 (hp1.symm ▸ inner_p_add_ge hp_ge0 hp_lt) hend_w
        dsimp only [innerBinStepExpr, innerBinStepNewExpr, nLd8, nSt32] at hold ⊢
        exact wp_let hold fun _ hold => wp_and32 hold fun hold => wp_let hold fun _ hold =>
          wp_let hold fun _ hold => wp_cLd hold fun _ _ hold => wp_let hold fun _ hold =>
          wp_let hold fun _ hold => ⟨hold.1, wp_let hold.2 fun _ hold => wp_nSgn0 hold fun _
          hold => wp_jnz hold (fun _ ht => ht.2) fun _ hf => wp_nSgn0 hf fun _ hf => wp_jnz hf
            (fun _ ht => by
              cases hsc : mode.stopOnConfl <;>
                simp only [hsc, Bool.false_eq_true, ↓reduceIte, outerSt] at ht ⊢
              · exact ht.2
              · exact ht)
            (fun _ hf => wp_let hf fun _ hf => wp_assignCore hf fun _ _ _ _ hJ =>
              wp_unitAssignPrefetch hJ.1 hJ.2)⟩
      · let w0 := vs.watch_stk[p.toNat]'(Nat.lt_of_lt_of_le hp_lt hend_w)
        have hp0 : vs.watch_stk[p.toNat]? = some w0 :=
          List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hp_lt hend_w)
        have hp_lt2_lp : p.toNat + 2 ≤ end_v.toNat := by
          have hrem := inv.split_w.rem_slice; generalize hrl : end_v.toNat - p.toNat = rl at hrem
          cases hrem with
          | empty => exact absurd (Nat.sub_pos_of_lt hp_lt) (by rw [hrl]; decide)
          | bin hw0_r hbin_r _ _ _ _ =>
            rw [hp0, Option.some.injEq] at hw0_r; subst hw0_r; exact absurd hfl hbin_r
          | large _ _ _ _ _ _ => exact le_of_sub_eq_succ_add hrl
        exact innerLargeStepNewExpr_wp hDeact inv hwstk.symm hp_lt hp0 hfl hnl_s hign_arg hign_mode
          hno_ign hm hstep_cont (fun hMem'' h' vs' m'' hstop hce hend_w => hkConflLarge hstop
          { tend, unass, unfl, ticks, p, q, di } hMem'' h' vs' m'' hce (inner_p_add2_ge hp_ge0
          hp_lt2_lp) hend_w) (fun tk2 other repl cref ri vs' m'' hox => hkOvf hMem' h vs'
          { tend, unass, unfl, ticks, p, q, di } tk2 w0 other repl cref ri m'' hp_ge0 hp_lt2_lp hox
          hc0_m hc1_m)
      · exact hkEnd hMem' h vs { tend, unass, unfl, ticks, p, q, di } m' inv hc0_m hc1_m
          (BitVec.eq_of_toNat_eq (Nat.le_antisymm inv.split_w.p_le_end (Nat.not_lt.mp hnp))) hm)
/-- Pure `clits` transport from `ovfFlushHandleExpr` to `ovfFlushHandleNewExpr`. -/
public theorem ovfFlushHandleNew_of_old {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {ctx : PropStaticCtx} {wstkPtr nl64 : BitVec 64} {notLit32 : BitVec 32}
    {te unass unfl tk2 off p2 q ed di : BitVec 64} {brkOut : Arg Val i64} {ovf' : Bool}
    {repl other cref : BitVec 32} {ri : BitVec 64} {j4 : Cont [i64, i64, i64, i64, i64, i64]}
    {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]} (h : wp Γ Q X
    (ovfFlushHandleExpr ctx wstkPtr nl64 notLit32 te unass unfl tk2 off p2 q ed di brkOut ovf' repl
    other cref ri j4 j1) m) : wp Γ Q X (ovfFlushHandleNewExpr ctx wstkPtr nl64 notLit32 te unass
    unfl tk2 off p2 q ed di brkOut ovf' repl other cref ri j4 j1) m := by
  dsimp only [ovfFlushHandleExpr, ovfFlushHandleNewExpr, ovfRebaseStepExpr, ovfRebaseTailExpr,
    outerCmp64, nLd32] at h ⊢
  refine wp_jnz h (fun _ ht => wp_group1 (fun _ _ => True) ht (fun _ hI => wp_let hI fun _ hI =>
    wp_jnz hI (fun _ t => wp_call_mono t fun _ _ hc => hc trivial) (fun _ f => f trivial)) fun _ _ _
    _ hb5 => wp_group1 (fun _ _ => True) hb5 (fun _ hI => wp_jnz hI (fun _ t => wp_call_mono t fun _
    _ hc => hc trivial) (fun _ f => f trivial)) fun _ _ _ _ hb6 => wp_let hb6 fun _ hb6 => wp_let
    hb6 fun _ hb6 => wp_cLd hb6 fun _ _ hb6 => wp_let hb6 fun _ hb6 => wp_group1 (fun _ _ => True)
    hb6 (fun _ hI => wp_let hI fun _ hI => wp_jnz hI (fun _ t => wp_let t fun _ t => wp_let t fun _
    t => wp_let t fun _ t => wp_let t fun _ t => wp_let t fun _ t => wp_let t fun _ t => t trivial)
    (fun _ f => f trivial)) fun _ _ _ _ hb7 => wp_jnz hb7 (fun _ ht7 => wp_zext32 ht7 fun ht7 =>
    wp_add64 ht7 fun ht7 => wp_clitsSwap ht7 fun _ hJ => hJ) (fun _ hf7 => hf7)) (fun _ hf => hf)
section
variable {hp wstkP wvecP delP : BitVec 64} {wcap mv : Nat} {del : List (BitVec 32)} {m : Mem 64}
private def TailMem (hp wstkP wvecP delP : BitVec 64) (wcap mv : Nat) (del : List (BitVec 32)) (m :
  Mem 64) : Prop := ∃ (hM : FullHdr) (wstk wvec : List (BitVec 32)) (R' : Mem 64 → Prop),
  hM.wcap.toNat = wcap ∧ hM.wlen.toNat ≤ wcap ∧ wstk.length = wcap ∧ wvec.length = 4 * mv ∧ (Eq
  (hM.At hp) ⋆ array (t := i32) wstkP wstk ⋆ array (t := i32) wvecP wvec ⋆ array (t := i32) delP del
  ⋆ R') m
private theorem tail_sep5_to_1 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} (hm : (P0 ⋆ P1 ⋆ P2 ⋆
  P3 ⋆ P4) m) : (P1 ⋆ (P0 ⋆ P2 ⋆ P3 ⋆ P4)) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem tail_sep5_from_1 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} (hm : (P1 ⋆ (P0 ⋆ P2
  ⋆ P3 ⋆ P4)) m) : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem tail_sep5_to_2 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} (hm : (P0 ⋆ P1 ⋆ P2 ⋆
  P3 ⋆ P4) m) : (P2 ⋆ (P0 ⋆ P1 ⋆ P3 ⋆ P4)) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem tail_sep5_from_2 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} (hm : (P2 ⋆ (P0 ⋆ P1
  ⋆ P3 ⋆ P4)) m) : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem tail_sep5_to_3 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} (hm : (P0 ⋆ P1 ⋆ P2 ⋆
  P3 ⋆ P4) m) : (P3 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P4)) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem tail_sep5_to_0 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} (hm : (P0 ⋆ P1 ⋆ P2 ⋆
  P3 ⋆ P4) m) : (P0 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4)) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem tail_sep5_from_0 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} (hm : (P0 ⋆ (P1 ⋆ P2
  ⋆ P3 ⋆ P4)) m) : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem tail_sep_carve3 {P0 A B C Rest R : Mem 64 → Prop} {m : Mem 64} (hm : (P0 ⋆ ((A ⋆ (B
  ⋆ C)) ⋆ Rest) ⋆ R) m) : (P0 ⋆ A ⋆ B ⋆ C ⋆ (Rest ⋆ R)) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem tailMem_store_wstk {idx : BitVec 64} {v : BitVec 32} (ht : TailMem hp wstkP wvecP
    delP wcap mv del m) (hidx : idx.toNat < wcap) : TailMem hp wstkP wvecP delP wcap mv del
    (storeMem m i32 (wstkP + idx * 4#64) v) := by
  obtain ⟨hM, wstk, wvec, R', hwcE, hwlE, hwsL, hwvL, hm⟩ := ht
  have ⟨_, hst⟩ := store_array (t := i32) (i := idx.toNat) v (by decide) (hwsL.symm ▸ hidx)
    (tail_sep5_to_1 hm); rw [← bv64_mul4_eq] at hst
  exact ⟨hM, wstk.set idx.toNat v, wvec, R', hwcE, hwlE, List.length_set.trans hwsL, hwvL,
    tail_sep5_from_1 hst⟩
private theorem tailMem_store_wvec {idx : BitVec 64} {v : BitVec 32} (ht : TailMem hp wstkP wvecP
    delP wcap mv del m) (hidx : idx.toNat < 4 * mv) : TailMem hp wstkP wvecP delP wcap mv del
    (storeMem m i32 (wvecP + idx * 4#64) v) := by
  obtain ⟨hM, wstk, wvec, R', hwcE, hwlE, hwsL, hwvL, hm⟩ := ht
  have ⟨_, hst⟩ := store_array (t := i32) (i := idx.toNat) v (by decide) (hwvL.symm ▸ hidx)
    (tail_sep5_to_2 hm); rw [← bv64_mul4_eq] at hst
  exact ⟨hM, wstk, wvec.set idx.toNat v, R', hwcE, hwlE, hwsL, List.length_set.trans hwvL,
    tail_sep5_from_2 hst⟩
private theorem tailMem_store_wusable {v : BitVec 64} (ht : TailMem hp wstkP wvecP delP wcap mv del
    m) : TailMem hp wstkP wvecP delP wcap mv del (storeMem m i64 (hp + 464#64) v) := by
  obtain ⟨hM, wstk, wvec, R', hwcE, hwlE, hwsL, hwvL, hm⟩ := ht
  have hblen := FullHdr.toBytes_length hM
  have hsp := bytes_slice hp hM.toBytes 464 8 (by omega) (by omega)
  rw [FullHdr.slice_wusable hM] at hsp
  have hm0 : (bytes hp hM.toBytes ⋆ (array (t := i32) wstkP wstk ⋆ array (t := i32) wvecP wvec ⋆
      array (t := i32) delP del ⋆ R')) m := tail_sep5_to_0 hm
  rw [hsp, sep_assoc] at hm0; obtain ⟨_, hst⟩ := store_cell64 v hm0
  have hrp := bytes_slice_replace hp hM.toBytes (Int.toBytes 8 v.toInt) 464 8 (by omega)
    (Int.toBytes_length 8 v.toInt) (by omega); rw [FullHdr.set_wusable_toBytes hM v] at hrp
  have hm' : (Eq ((hM.set_wusable v).At hp) ⋆ (array (t := i32) wstkP wstk ⋆ array (t := i32) wvecP
      wvec ⋆ array (t := i32) delP del ⋆ R')) (storeMem m i64 (hp + 464#64) v) := by
    show (bytes hp (hM.set_wusable v).toBytes ⋆ _) _; rw [hrp, sep_assoc]; exact hst
  exact ⟨hM.set_wusable v, wstk, wvec, R', hwcE, hwlE, hwsL, hwvL, tail_sep5_from_0 hm'⟩
private theorem tailMem_ld_del {idx : BitVec 64} (ht : TailMem hp wstkP wvecP delP wcap mv del m)
    (hidx : idx.toNat < del.length) : loadVal m i32 (delP + idx * 4#64) = some (del[idx.toNat]'hidx)
    := by
  obtain ⟨hM, wstk, wvec, R', _, _, _, _, hm⟩ := ht
  rw [bv64_mul4_eq]; exact loadVal_array (by decide) hidx (tail_sep5_to_3 hm)
private theorem tailMem_ld_wvec {idx : BitVec 64} (ht : TailMem hp wstkP wvecP delP wcap mv del m)
    (hidx : idx.toNat < 4 * mv) : ∃ v : BitVec 32, loadVal m i32 (wvecP + idx * 4#64) = some v := by
  obtain ⟨hM, wstk, wvec, R', _, _, _, hwvL, hm⟩ := ht
  exact ⟨wvec[idx.toNat]'(hwvL.symm ▸ hidx),
    by rw [bv64_mul4_eq]; exact loadVal_array (by decide) (hwvL.symm ▸ hidx) (tail_sep5_to_2 hm)⟩
end
private theorem tail_di_facts {d dc : Nat} (hb : d / 3 ≤ dc) (hm : d % 3 = 0) : d ≤ 3 * dc ∧ ∀ k, 3
  * k < d → k < d / 3 := ⟨by omega, fun _ _ => by omega⟩
private theorem tail_j_div3_facts {j d : Nat} (hj : j < d) (hm : j % 3 = 0) : 3 * (j / 3) = j ∧ 3 *
  (j / 3) < d := ⟨by omega, by omega⟩
private theorem tail_compact_step_facts {q1 p1 ed : BitVec 64} {wcap : Nat} (hwc : wcap < 2 ^ 30)
    (hed : ed.toNat ≤ wcap) (hqp : q1.toNat ≤ p1.toNat) (hlt : p1.toNat < ed.toNat) : (q1 +
    1#64).toNat ≤ (p1 + 1#64).toNat ∧ q1.toNat < wcap := by
  rw [bv64_add1_toNat (by omega), bv64_add1_toNat (by omega)]; omega
private theorem tail_nl64_p1_lt {nl64 : BitVec 64} {nlit : BitVec 32} {cv mv : Nat} (_hmv : mv < 2 ^
    30) (hcv : cv ≤ mv) (hnot : nlit.toNat < 2 * cv) (hnl64 : nl64.toNat = 2 * nlit.toNat) : (nl64 +
    1#64).toNat < 4 * mv := by rw [bv64_add1_toNat (by omega)]; omega
private theorem tail_flush_iter_facts {wl j di ridx : BitVec 64} {rw_ : BitVec 32}
    {wcap mv dc : Nat} (hwc : wcap < 2 ^ 30) (_hmv : mv < 2 ^ 30) (hdc : dc < 2 ^ 30) (hdi_bd :
    di.toNat ≤ 3 * dc) (hdi3 : di.toNat % 3 = 0) (hwl : wl.toNat ≤ wcap) (hj_lt : j.toNat <
    di.toNat) (hj3 : j.toNat % 3 = 0) (hrw_lt : rw_.toNat < 2 * mv) (hridx_n : ridx.toNat = 2 *
    rw_.toNat) : ridx.toNat < 4 * mv ∧ (ridx + 1#64).toNat = 2 * rw_.toNat + 1 ∧ (ridx + 1#64).toNat
    < 4 * mv ∧ (wl + 1#64).toNat = wl.toNat + 1 ∧ (wl + 2#64).toNat = wl.toNat + 2 ∧ (j +
    3#64).toNat = j.toNat + 3 ∧ (j + 3#64).toNat ≤ di.toNat ∧ (j + 3#64).toNat % 3 = 0 := by
  have hj3_n : (j + 3#64).toNat = j.toNat + 3 := by
    rw [BitVec.toNat_add, show (3#64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hr1 : (ridx + 1#64).toNat = 2 * rw_.toNat + 1 := by rw [bv64_add1_toNat (by omega), hridx_n]
  exact ⟨by omega, hr1, by omega, bv64_add1_toNat (by omega) , bv64_add2_toNat (by omega) , hj3_n,
    by rw [hj3_n]; omega, by rw [hj3_n]; omega⟩
private theorem tail_sent_facts {do32 ds32 : BitVec 32} {wl : BitVec 64} {wcap : Nat} (hwl :
    wl.toNat ≤ wcap) (hle : (do32.setWidth 64 + ds32.setWidth 64 + 2#64).ule wl = true) :
    (do32.setWidth 64 + ds32.setWidth 64).toNat < wcap ∧ (do32.setWidth 64 + ds32.setWidth 64 +
    1#64).toNat < wcap := by
  have hdo : (do32.setWidth 64).toNat < 2 ^ 32 := by rw [BitVec.toNat_setWidth]; omega
  have hds : (ds32.setWidth 64).toNat < 2 ^ 32 := by rw [BitVec.toNat_setWidth]; omega
  have hsum : (do32.setWidth 64 + ds32.setWidth 64).toNat =
      (do32.setWidth 64).toNat + (ds32.setWidth 64).toNat := by rw [BitVec.toNat_add]; omega
  have hsum1 : (do32.setWidth 64 + ds32.setWidth 64 + 1#64).toNat =
      (do32.setWidth 64).toNat + (ds32.setWidth 64).toNat + 1 := by
    rw [bv64_add1_toNat (by omega), hsum]
  rw [BitVec.ule_iff_toNat_le, bv64_add2_toNat (by omega), hsum] at hle; omega
private theorem tail_end_facts {wl wcapV : BitVec 64} {wcap : Nat} (hwcapV : wcapV.toNat = wcap)
    (hwl1_n : (wl + 1#64).toNat = wl.toNat + 1) (hwl2_n : (wl + 2#64).toNat = wl.toNat + 2) (hle :
    (wl + 2#64).ule wcapV = true) : wl.toNat < wcap ∧ (wl + 1#64).toNat < wcap ∧ (wl + 2#64).toNat ≤
    wcap := by rw [BitVec.ule_iff_toNat_le, hwcapV] at hle; exact ⟨by omega, by omega, hle⟩
private theorem lookaheadFlushPrefetchExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp wstkPtr wvecPtr delPtr j di : BitVec 64} {wcap mv : Nat} {del : List (BitVec 32)}
    {m6 : Mem 64} (_hmv : mv < 2 ^ 30) (hdi_le : di.toNat ≤ del.length) (hj3 : j.toNat % 3 = 0)
    (hj3_n : (j + 3#64).toNat = j.toNat + 3) (hdel_ok : ∀ k, 3 * k < di.toNat → (del[3 * k]?.getD
    0#32).toNat < 2 * mv) (htm6 : TailMem hp wstkPtr wvecPtr delPtr wcap mv del m6)
    {k : Expr Val Cont [i64]} (hk : wp Γ Q X k m6) : wp Γ Q X (lookaheadFlushPrefetchExpr delPtr
    wvecPtr wstkPtr j di k) m6 := by
  dsimp only [lookaheadFlushPrefetchExpr, nLd32, wp, cLet, cLd, Op.wp, OpCode.wp, vals,
    Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i64, Ty.hasFloat]
  intro Jp hClp; refine ⟨fun hltp => ?_, fun _ => hClp.1 () m6 hk⟩
  have hj3_lt : j.toNat + 3 < di.toNat := by
    have : (j + 3#64).ult di = true := hltp; rwa [BitVec.ult_iff_toNat_lt, hj3_n] at this
  have hj3_del : (j + 3#64).toNat < del.length := by
    rw [hj3_n]; exact Nat.lt_of_lt_of_le hj3_lt hdi_le
  let nrw := del[(j + 3#64).toNat]'hj3_del; have hnrw_lt : nrw.toNat < 2 * mv := by
    have hmul : 3 * (j.toNat / 3 + 1) = (j + 3#64).toNat := by omega
    have h2 := hdel_ok (j.toNat / 3 + 1) (by omega)
    rw [hmul, List.getElem?_eq_getElem hj3_del, Option.getD_some] at h2; exact h2
  let nidx : BitVec 64 := nrw.setWidth 64 <<< (((1#32).signExtend 64).toNat % 64)
  have hnidx_n : nidx.toNat = 2 * nrw.toNat := bv64_shl1_u32_toNat nrw
  obtain ⟨no32, hno32⟩ := tailMem_ld_wvec htm6 (idx := nidx) (by omega)
  obtain ⟨ns32, hns32⟩ := tailMem_ld_wvec htm6 (idx := nidx + 1#64)
    (by rw [bv64_add1_toNat (a := nidx) (by omega)]; omega)
  exact ⟨nrw, tailMem_ld_del htm6 (idx := j + 3#64) hj3_del,
    no32, hno32, ns32, hns32, hClp.1 () m6 hk⟩
private theorem ovf_tail_bridge_new {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hOuter : FullHdr} {vsOuter : ArrVals} {notLit32 : BitVec 32}
    {wstkPtr nl64 te ua uf tk off p q ed di brk : BitVec 64} {hMem h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]} (hFlushSlow : Γ.Has
    "kissat_flush_delayed_slow" flushDelayedSlowSpec) (hm_ctx : ctx.wvecPtr = hOuter.watch_vec)
    (hctx_del : ctx.delPtr = hOuter.delayed) (hnl64 : nl64.toNat = 2 * notLit32.toNat) (hwstk :
    wstkPtr = hOuter.watch_stk) (hj1 : PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32 te ua
    uf tk off p q ed di brk hMem h vs R m) (hk : ∀ wp' cf' hMem' h' vs' m', PropOvfFlushExit mode F0
    F_cur ctx hOuter vsOuter te ua uf tk wp' cf' hMem' h' vs' R m' → wp Γ Q X (kExit wp' cf') m') :
    wp Γ Q X (postOvfTailNewExpr ctx wstkPtr nl64 off p q ed di brk kExit) m := by
  let wcap := h.wcap.toNat; let mv := h.max_vars.toNat; let del := vs.delayed
  have hwc : wcap < 2 ^ 30 := Nat.lt_trans hj1.bounds.dense.wcap_lt (by decide)
  have hmv : mv < 2 ^ 30 := Nat.lt_trans hj1.bounds.dense.max_vars_lt (by decide)
  have hdc_lt : h.delayed_cap.toNat < 2 ^ 30 := Nat.lt_trans hj1.bounds.delayed_cap_lt (by decide)
  have hcv_le := hj1.bounds.dense.cur_vars_le; have hnot := hj1.not_lt
  have hed : ed.toNat ≤ wcap :=
    Nat.le_trans (SplitWatchesInv.end_le_wlen hj1.split_w hnot) hj1.bounds.dense.wlen_le
  have hdel_len : del.length = 3 * h.delayed_cap.toNat := hj1.lens .delayed (by decide)
  have hws_len : vs.watch_stk.length = wcap := hj1.lens .watch_stk (by decide)
  have hwv_len : vs.watch_vec.length = 4 * mv := hj1.lens .watch_vec (by decide)
  have hdi3 : di.toNat % 3 = 0 := hj1.del_mul3
  obtain ⟨hdi_bd, hdi_div3⟩ := tail_di_facts hj1.del_bound hdi3
  have hdi_le : di.toNat ≤ del.length := hdel_len.symm ▸ hdi_bd
  have hdel_ok : ∀ k, 3 * k < di.toNat → (del[3 * k]?.getD 0#32).toNat < 2 * mv := fun k hk =>
    Nat.lt_of_lt_of_le (hj1.del_ok k (hdi_div3 k hk)).1 (Nat.mul_le_mul_left 2 hcv_le)
  have htm : TailMem ctx.hp wstkPtr ctx.wvecPtr ctx.delPtr wcap mv del m := by
    have hwsP : wstkPtr = h.watch_stk := hwstk.trans (congrArg FullHdrCfg.watch_stk hj1.cfg_eq).symm
    have hwvP : ctx.wvecPtr = h.watch_vec :=
      hm_ctx.trans (congrArg FullHdrCfg.watch_vec hj1.cfg_eq).symm
    have hdlP : ctx.delPtr = h.delayed :=
      hctx_del.trans (congrArg FullHdrCfg.delayed hj1.cfg_eq).symm; have hm1 := hj1.mem
    rw [ArrSet.carve [.watch_stk, .watch_vec, .delayed] (by decide) propSearchArrs_nodup (by decide)
      , ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm1
    simp only [arrset_simp, ← hwsP, ← hwvP, ← hdlP] at hm1; exact ⟨hMem, vs.watch_stk, vs.watch_vec,
      ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk, .watch_vec, .delayed])) vs ⋆ R,
      congrArg (fun x => x.wcap.toNat) (FullHdr.CfgEq.trans hj1.cfg_eq.symm hj1.cfg_mem).symm.symm,
      hj1.mem_sync.1 ▸ hj1.bounds.dense.wlen_le, hws_len, hwv_len, tail_sep_carve3 hm1⟩
  have h := ovf_tail_bridge (kExit := fun _ _ _ _ => kExit) hFlushSlow hm_ctx hctx_del hnl64 hwstk
    hj1 hk
  dsimp only [postOvfTailExpr, postOvfTailNewExpr, compactSliceExpr] at h ⊢
  refine wp_group1 (fun b m' => b.2.1.toNat ≤ b.1.toNat ∧
      TailMem ctx.hp wstkPtr ctx.wvecPtr ctx.delPtr wcap mv del m') h
    (fun _ hI => hI ⟨hj1.split_w.q_le_p, htm⟩) (fun _ b m1 ⟨hqp1, htm1⟩ hb1 => ?_)
  refine wp_ult64 hb1 fun hb1 => wp_jnz hb1 (fun hlt ht1 => ?_) (fun _ hf1 => ?_)
  · have hp1_lt : b.1.toNat < ed.toNat := by rwa [← BitVec.ult_iff_toNat_lt]
    dsimp only [wp, cLet, cLd, cSt, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64] at ht1 ⊢
    obtain ⟨v, hlv, hok, hJ⟩ := ht1
    obtain ⟨hle', hq_wc⟩ := tail_compact_step_facts hwc hed hqp1 hp1_lt
    exact ⟨v, hlv, hok, hJ ⟨hle', tailMem_store_wstk htm1 hq_wc⟩⟩
  · refine wp_add64 hf1 fun hf1 => ?_
    have htm2 := tailMem_store_wvec (v := (b.2.1 - off).setWidth 32) htm1
      (tail_nl64_p1_lt hmv hcv_le hnot hnl64)
    refine ⟨hf1.1, wp_group1 (fun _ m' =>
        TailMem ctx.hp wstkPtr ctx.wvecPtr ctx.delPtr wcap mv del m')
      hf1.2 (fun _ hI3 => wp_let hI3 fun _ hI3 => wp_jnz hI3 (fun _ ht3 =>
        wp_ld64_hdr ht3 fun _ _ ht3 => wp_let ht3 fun _ ht3 => wp_let ht3 fun wu1 ht3 =>
        (⟨ht3.1, by
          have hfill := ht3.2; have htm3 := tailMem_store_wusable (v := wu1.1) htm2
          dsimp only [fillSentinelExpr] at hfill ⊢
          refine wp_group1 (fun _ m' => TailMem ctx.hp wstkPtr ctx.wvecPtr ctx.delPtr wcap mv del
            m') hfill (fun _ hI4 => hI4 htm3) fun _ b4 _ htm4 hb4 => wp_ult64 hb4 fun hb4 => wp_jnz
            hb4 (fun hlt4 ht4 => ?_) (fun _ hf4 => hf4 htm4)
          have hb4_lt : b4.1.toNat < ed.toNat := by rwa [← BitVec.ult_iff_toNat_lt]
          dsimp only [wp, cLet, cSt, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64] at ht4 ⊢
          exact ⟨ht4.1, ht4.2 (tailMem_store_wstk (idx := b4.1) htm4
            (Nat.lt_of_lt_of_le hb4_lt hed))⟩⟩))
        (fun _ hf3 => hf3 htm2))
      (fun _ _ m3 htm3 hb3 => wp_group1_init hb3 fun _ hI4 => ?_)⟩
    dsimp only [flushDelayedTailExpr, flushDelayedTailNewExpr, outerCmp64] at hI4 ⊢
    refine wp_let hI4 fun _ hI4 => wp_jnz hI4 (fun _ ht4 => ?_) (fun _ hf4 => hf4)
    obtain ⟨hM, wstk, wvec, R', hwcE, hwlE, hwsL, hwvL, hm3⟩ := htm3
    have hm3_hdr := tail_sep5_to_0 hm3
    refine wp_ld64_hdr ht4 fun wcapV hlw_wc ht4 => wp_ld64_hdr ht4 fun wlen0 hlw_wl ht4 =>
      wp_ld64_hdr ht4 fun _ _ ht4 => wp_group1_init ht4 fun _ hI5 => ?_
    have hwcapV : wcapV.toNat = wcap := by
      have := Option.some.inj (hlw_wc.symm.trans (hdr_load_of_slice (off := 40) (by decide)
        (FullHdr.slice_wcap hM) hm3_hdr)); rw [this, hwcE]
    have hwlen0 : wlen0.toNat ≤ wcap := by
      have := Option.some.inj (hlw_wl.symm.trans (hdr_load_of_slice (off := 56) (by decide)
        (FullHdr.slice_wlen hM) hm3_hdr)); rw [this]; exact hwlE
    refine wp_group1 (fun b6 m' => b6.1.toNat ≤ wcap ∧ b6.2.2.1.toNat ≤ di.toNat ∧ b6.2.2.1.toNat %
      3 = 0 ∧ TailMem ctx.hp wstkPtr ctx.wvecPtr ctx.delPtr wcap mv del m') hI5 (fun _ hI6 => hI6
      ⟨hwlen0, Nat.zero_le _, rfl, ⟨hM, wstk, wvec, R', hwcE, hwlE, hwsL, hwvL, hm3⟩⟩) (fun _ b6 m6
      ⟨hwl6, _hj6_le, hj6_3, htm6⟩ hb6 => ?_)
    let wl := b6.1; let j := b6.2.2.1
    refine wp_ult64 hb6 fun hb6 => wp_jnz hb6 (fun hlt6 ht6 => ?_) (fun _ hf6 => hf6)
    have hj_lt : j.toNat < di.toNat := by rwa [← BitVec.ult_iff_toNat_lt]
    refine wp_ld32 ht6 fun rw_ hld_rw ht6 => ?_
    have hj_del : j.toNat < del.length := Nat.lt_of_lt_of_le hj_lt hdi_le
    have hrw_lt : rw_.toNat < 2 * mv := by
      have heq := Option.some.inj (hld_rw.symm.trans (tailMem_ld_del (idx := j) htm6 hj_del))
      obtain ⟨h3div, h3lt⟩ := tail_j_div3_facts hj_lt hj6_3; have h2 := hdel_ok (j.toNat / 3) h3lt
      rw [h3div, List.getElem?_eq_getElem hj_del, Option.getD_some, ← heq] at h2; exact h2
    refine wp_let ht6 fun _ ht6 => wp_ld32 ht6 fun ow _ ht6 => wp_let ht6 fun _ ht6 =>
      wp_ld32 ht6 fun cr _ ht6 => wp_shl1_u32 ht6 fun ridx hridx_n ht6 =>
      wp_ld32 ht6 fun do32 _ ht6 => wp_zext32 ht6 fun ht6 => wp_let ht6 fun _ ht6 =>
      wp_ld32 ht6 fun ds32 _ ht6 => wp_zext32 ht6 fun ht6 => ?_
    obtain ⟨hridx_lt, hr1_n, hr1_lt, hwl1_n, hwl2_n, hj3_n_b, hj3_le, hj3_mod⟩ :=
      tail_flush_iter_facts hwc hmv hdc_lt hdi_bd hdi3 hwl6 hj_lt hj6_3 hrw_lt hridx_n
    let I7 : Tup Val [i64, i64, i64, i64] → Mem 64 → Prop := fun b7 m' =>
      b7.2.2.1.toNat ≤ wcap ∧ TailMem ctx.hp wstkPtr ctx.wvecPtr ctx.delPtr wcap mv del m'
    refine lookaheadFlushPrefetchExpr_wp hmv hdi_le hj6_3 hj3_n_b hdel_ok htm6
      (wp_group1 I7 ht6 (fun _ hI7 => ?_) (fun _ _ _ ⟨hwl7, htm7⟩ hb7 =>
        wp_add64 hb7 fun hb7 => hb7 ⟨hwl7, hj3_le, hj3_mod, htm7⟩))
    refine wp_group1 (fun _ m' => m' = m6) hI7 (fun _ hI8 => ?_) (fun _ _ m8 hm8 hb8 => ?_)
    · dsimp only [flushSentinelBranchExpr] at hI8 ⊢
      refine wp_let hI8 fun _ hI8 => wp_jnz hI8 (fun _ h1 => wp_add64 h1 fun h1 =>
        wp_add64 h1 fun h1 => wp_ule64 h1 fun h1 => wp_jnz h1 (fun hle h2 => ?_)
          (fun _ hf => hf rfl)) (fun _ hf => hf rfl)
      obtain ⟨hds_wc, hds1_wc⟩ := tail_sent_facts hwl6 hle
      refine wp_let h2 fun _ h2 => wp_let h2 fun _ h2 => wp_let h2 fun _ h2 => wp_cLd h2 fun _ _ h2
        => wp_let h2 fun _ h2 => wp_jnz h2 (fun _ h3 => wp_let h3 fun _ h3 => wp_let h3 fun _ h3 =>
        wp_let h3 fun _ h3 => wp_let h3 fun _ h3 => wp_cLd h3 fun _ _ h3 => wp_let h3 fun _ h3 =>
        wp_jnz h3 (fun _ h4 => ?_) (fun _ hf => hf rfl)) (fun _ hf => hf rfl)
      have htm_s3 := tailMem_store_wvec (v := (ds32.setWidth 64 + 2#64).setWidth 32)
        (tailMem_store_wstk (v := cr) (tailMem_store_wstk (v := ow) htm6 hds_wc) hds1_wc) hr1_lt
      refine ⟨h4.1, h4.2.1, h4.2.2.1, ?_⟩
      exact wp_group1 (fun _ m' => m' = _) h4.2.2.2
        (fun _ hI9 => wp_let hI9 fun _ hI9 => wp_jnz hI9
          (fun _ t => wp_let t fun _ t => t rfl) (fun _ f => f rfl))
        (fun _ _ _ hm9 hb9 => by rw [hm9] at hb9 ⊢; exact hb9 ⟨hwl6, htm_s3⟩)
    · rw [hm8] at hb8 ⊢; refine wp_group1 I7 hb8 (fun _ hI9 => wp_group1 (fun _ m' => m' = m6) hI9
        (fun _ hI10 => ?_) (fun _ _ m10 hm10 hb10 => ?_)) (fun _ _ _ hI9 hb9 => hb9 hI9)
      · dsimp only [flushEndBranchExpr] at hI10 ⊢
        refine wp_let hI10 fun _ hI10 => wp_jnz hI10 (fun _ h1 => wp_let h1 fun _ h1 => wp_let h1
          fun _ h1 => wp_jnz h1 (fun _ h2 => wp_add64 h2 fun h2 => wp_ule64 h2 fun h2 => wp_jnz h2
          (fun hle h3 => ?_) (fun _ hf => hf rfl)) (fun _ hf => hf rfl)) (fun _ hf => hf rfl)
        obtain ⟨hwl_lt, hwl1_lt, hwl2_le⟩ := tail_end_facts hwcapV hwl1_n hwl2_n hle
        have htm_s3 := tailMem_store_wvec (idx := ridx + 1#64) (v := (ds32.setWidth 64 +
          2#64).setWidth 32) (tailMem_store_wstk (idx := wl + 1#64) (v := cr) (tailMem_store_wstk
          (idx := wl) (v := ow) htm6 hwl_lt) hwl1_lt) hr1_lt
        exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2 ⟨hwl2_le, htm_s3⟩⟩
      · rw [hm10] at hb10 ⊢
        refine wp_group1_init hb10 fun _ hI11 => wp_let hI11 fun _ hI11 => wp_jnz hI11 (fun _ h1 =>
          wp_let h1 fun _ h1 => wp_jnz h1 (fun _ h2 => wp_add64 h2 fun h2 => wp_ule64 h2 fun h2 =>
          wp_jnz h2 (fun hle h3 => ?_) (fun _ hf => hf)) (fun _ hf => hf)) (fun _ hf => hf)
        obtain ⟨hwl_lt, hwl1_lt, hwl2_le⟩ := tail_end_facts hwcapV hwl1_n hwl2_n hle
        have htm_s3 := tailMem_store_wstk (idx := wl + 1#64) (v := cr) (tailMem_store_wstk (idx :=
          wl) (v := ow) (tailMem_store_wvec (idx := ridx + 1#64) (v := 2#32) (tailMem_store_wvec
          (idx := ridx) (v := wl.setWidth 32) htm6 hridx_lt) hr1_lt) hwl_lt) hwl1_lt
        exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2 ⟨hwl2_le, htm_s3⟩⟩
private theorem ovf_meas_false_lt {ed2 s3p p2 : BitVec 64} (h1 : p2.toNat ≤ s3p.toNat) (h2 :
    s3p.toNat ≤ ed2.toNat) : ovfMeasure ed2 s3p false < ovfMeasure ed2 p2 true := by
  simp only [ovfMeasure, Bool.false_eq_true, ↓reduceIte]; omega
private theorem ovf_meas_true_lt {ed1 p1 ed2 p2 stp : BitVec 64} {wcap : Nat} (hwc : wcap < 2 ^ 31)
    (hend : ed2.toNat ≤ wcap) (hp_ge : p2.toNat ≤ stp.toNat) (hlt2 : stp.toNat + 2 ≤ ed2.toNat)
    (hsub : ed1.toNat - p1.toNat = ed2.toNat - (stp + 2#64).toNat) : ovfMeasure ed1 p1 true <
    ovfMeasure ed2 p2 true := by
  have hp3 : (stp + 2#64).toNat = stp.toNat + 2 := bv64_add2_toNat (by omega)
  dsimp only [ovfMeasure]; rw [hp3] at hsub; omega
/-- WP proof for `postOvfFlushLoopConflNewExpr` (`stopOnConfl = true`). -/
public theorem postOvfFlushLoopConflNewExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {hasIgnoreCheck : Bool}
    {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64} {ctx : PropStaticCtx}
    {hOuter hMem0 h0 : FullHdr} {vsOuter vs0 : ArrVals} {notLit32 nl_lvl : BitVec 32}
    {wstkPtr nl64 te ua uf tk off ed : BitVec 64} {R : Mem 64 → Prop}
    {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]} (hFlushWatches : Γ.Has
    "kissat_flush_delayed_watches" flushDelayedWatchesSpec) (hPushOvf : Γ.Has
    "kissat_propagate_watch_overflow" propagateWatchOverflowSpec) (hDeact : Γ.Has
    "kissat_deactivate_variable" kissatDeactivateVariableSpec) (hm_ctx : ctx.wvecPtr =
    hOuter.watch_vec) (hctx_ar : ctx.arenaPtr = hOuter.arena) (hwstk : wstkPtr = hOuter.watch_stk)
    (hnl64 : nl64.toNat = 2 * notLit32.toNat) (hstop : mode.stopOnConfl = true) (inv0 : PropInnerInv
    mode F0 F_cur ctx hOuter vsOuter hMem0 notLit32 off.toNat ed.toNat h0 vs0 ⟨te, ua, uf, tk, off,
    off, 0#64⟩) (hpM : PropSearchHdrPres hOuter hMem0) (hM_c0 : hMem0.confl_lit0 =
    hOuter.confl_lit0) (hM_c1 : hMem0.confl_lit1 = hOuter.confl_lit1) (hM_st : hMem0.search_ticks =
    hOuter.search_ticks) (hnl_lvl : nl_lvl = vsOuter.level[notLit32.toNat / 2]?.getD 0#32) (hnl_on :
    ∃ k < hOuter.trail_end.toNat, (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal) (hign_mode :
    hasIgnoreCheck = true → (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧ (mode.useIgnore =
    false → ignoreVal = 0xFFFFFFFF#64)) (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hm0 : (Eq (hMem0.At ctx.hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆ R) m) (hJ1 : ∀ te' ua' uf' tk'
    off' p' q' ed' di' brk' (ovf' : Bool) hMem' h' vs' m', PropOvfJ1Inv mode F0 F_cur ctx hOuter
    vsOuter notLit32 te' ua' uf' tk' off' p' q' ed' di' brk' hMem' h' vs' R m' → j1 (te', ua', uf',
    tk', off', p', q', ed', di', brk', ovf', ()) m') : wp Γ Q X (postOvfFlushLoopConflNewExpr
    mode.dynProb mode.hasReplSelf hasIgnoreCheck ignoreArg ctx wstkPtr nl64 notLit32 nl_lvl te ua uf
    tk off ed j1) m := by
  unfold postOvfFlushLoopConflNewExpr
  let Inv2 : OvfJ2ConflSt → Mem 64 → Prop := fun s m' => PropOvfJ2Inv mode F0 F_cur ctx hOuter
    vsOuter notLit32 s.te s.ua s.uf s.tk s.off s.p s.q s.ed s.di s.brk s.ovf R m'
  refine wp_while_state (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool])
    OvfJ2ConflSt.proj (fun s => ovfMeasure s.ed s.p s.ovf) Inv2
    (fun _ hJ => hJ ⟨te, ua, uf, tk, off, off, off, ed, 0#64, 0#64, true⟩ m (by
      dsimp only [Inv2]
      exact ⟨hnl_on, (fun hf => by cases hf), fun _ => ⟨rfl, hOuter, vsOuter, hMem0, h0, vs0,
        inv0, PropSearchHdrPres.refl hOuter, hpM, inv0.hdr_pres, rfl, rfl, rfl,
        fun _ => by rw [BitVec.sub_self, BitVec.add_zero], by rw [BitVec.sub_self, BitVec.sub_zero],
        hM_c0, hM_c1, rfl, rfl, rfl, hM_st, rfl, rfl, fun _ => rfl,
        ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩, propTrailExt_refl hOuter vsOuter,
        propTrailRsnsPres_refl hOuter vsOuter, propValsLvlPres_refl hOuter vsOuter, id,
        fun _ _ => rfl, hm0⟩⟩))
    (fun _ s2 m2 hinv2 hj2 => by
      rcases s2 with ⟨te2, ua2, uf2, tk2, off2, p2, q2, ed2, di2, brk2, ovf2⟩
      rw [Blocks.get_here]; dsimp only [OvfJ2ConflSt.proj, Inv2] at hinv2 ⊢; cases ovf2
      · obtain ⟨hMem1, h1, vs1, hj1, _⟩ := hinv2.on_false rfl
        exact ⟨(fun ht => by cases ht), fun _ =>
          hJ1 te2 ua2 uf2 tk2 off2 p2 q2 ed2 di2 brk2 false hMem1 h1 vs1 m2 hj1⟩
      · refine ⟨fun _ => ?_, fun hf => by cases hf⟩
        obtain ⟨hbrk2, hSlice0, vsInit0, hMemL, hL, vsL, invL, hpS, _, hpH_L, hSl_al, hSl_cv,
          hSl_cl, hSl_uf, hSl_ua, hM_c0L, hM_c1L, hSl_c0L, hSl_c1L, hSl_stL, _, hSl_ctL, hSl_crL,
          hI_dz, hI_perm, hI_ext, hI_rsn, hI_vlp, hI_nl, hI_un, hmL⟩ := hinv2.on_true rfl
        have hwsL : wstkPtr = hL.watch_stk :=
          hwstk.trans (congrArg FullHdrCfg.watch_stk hpH_L.cfg).symm
        have hendL : ed2.toNat = off2.toNat + watchSize vsL.watch_vec notLit32.toNat :=
          inner_end_eq_off_add invL.split_w.sz_eq.symm invL.split_w.sz_pos
        have hnl_on_sl : ∃ k < hSlice0.trail_end.toNat,
            (vsInit0.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 := by
          obtain ⟨k, hk, heq⟩ := hnl_on; exact ⟨k, Nat.lt_of_lt_of_le hk hI_ext.trail_end_ge,
            trail_getD_congr (hI_ext.trail_pres k hk) heq⟩
        have hnl_lvlL : nl_lvl = vsL.level[notLit32.toNat / 2]?.getD 0#32 := by
          obtain ⟨k, hk, heq⟩ := hnl_on; have hpres1 := hI_ext.level_pres k hk
          have hpres2 := invL.trail_ext.level_pres k (Nat.lt_of_lt_of_le hk hI_ext.trail_end_ge)
          have heq2 : (vsInit0.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 := by
            rw [hI_ext.trail_pres k hk]; exact heq
          rw [heq, nat_xor1_div2] at hpres1; rw [heq2, nat_xor1_div2] at hpres2
          rw [hnl_lvl, ← hpres1, ← hpres2]
        let Inv3 : OvfJ3ConflSt → Mem 64 → Prop := fun s m3 => if s.ovf then ∃ (w0 : BitVec 32)
          (st_p : PropInnerState) (hM_o h_o : FullHdr) (vs_o : ArrVals), p2.toNat ≤ st_p.p.toNat ∧
          st_p.p.toNat + 2 ≤ ed2.toNat ∧ s.te = st_p.tend ∧ s.ua = st_p.unass ∧ s.uf = st_p.unfl ∧
          s.p = st_p.p + 2#64 ∧ s.q = st_p.q ∧ s.di = st_p.di ∧ s.brk = brk2 ∧ hM_o.confl_lit0 =
          hMemL.confl_lit0 ∧ hM_o.confl_lit1 = hMemL.confl_lit1 ∧ PropOvfExit mode F0 F_cur ctx
          hSlice0 vsInit0 hM_o h_o vs_o notLit32 w0 s.cr s.oth s.rep off2.toNat ed2.toNat s.ri
          { st_p with ticks := s.tk, p := st_p.p + 2#64 } R m3 else p2.toNat ≤ s.p.toNat ∧ s.p.toNat
          ≤ ed2.toNat ∧ s.brk ≠ 2#64 ∧ ∃ hMem' h' vs', PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter
          notLit32 s.te s.ua s.uf s.tk off2 s.p s.q ed2 s.di s.brk hMem' h' vs' R m3
        refine wp_join_state (ts := [i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool, i32, i32, i32,
          i64]) OvfJ3ConflSt.proj Inv3 ?_ ?_
        · intro _ s3 m3 hinv3; rw [Blocks.get_here]
          let Inv4 : OvfJ4St → Mem 64 → Prop := fun s4 m4 => ovfMeasure s4.ed s4.p s3.ovf <
            ovfMeasure ed2 p2 true ∧ PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32 s3.te
            s3.ua s3.uf s3.tk s4.off s4.p s4.q s4.ed s4.di s4.brk s3.ovf R m4
          refine wp_join_state (ts := [i64, i64, i64, i64, i64, i64]) OvfJ4St.proj Inv4
            (fun _ s4 m4 ⟨hmeas4, hinv4⟩ => by
              rw [Blocks.get_here]
              exact hj2 ⟨s3.te, s3.ua, s3.uf, s3.tk, s4.off, s4.p, s4.q, s4.ed, s4.di, s4.brk,
                s3.ovf⟩ m4 hmeas4 hinv4)
            (fun _ hJ4 => by
              dsimp only [OvfJ3ConflSt.proj, Prod.fst, Prod.snd, Inv3] at hinv3 ⊢
              cases hovf3 : s3.ovf <;> rw [hovf3] at hinv3
              · obtain ⟨h1_p, h2_p, hne2, hMem', h', vs', hj1'⟩ := hinv3
                unfold ovfFlushHandleNewExpr; have hlt_m := ovf_meas_false_lt h1_p h2_p
                exact ⟨fun h => absurd h (by decide), fun _ =>
                  hJ4 ⟨off2, s3.p, s3.q, ed2, s3.di, s3.brk⟩ m3 (by
                    dsimp only [Inv4]; rw [hovf3]
                    exact ⟨hlt_m, ⟨hnl_on, fun _ => ⟨hMem', h', vs', hj1', hne2⟩,
                      fun ht => by cases ht⟩⟩)⟩
              · obtain ⟨w0, st_p, hM_o, h_o, vs_o, hp_ge, hlt2, hte, hua, huf, hp3, hq3, hdi3,
                  hbrk3, hc0_o, hc1_o, hox⟩ := hinv3
                let st3 : PropInnerState := { st_p with ticks := s3.tk, p := st_p.p + 2#64 }
                have hpM_o := hpS.trans hox.inv_ovf.mem_pres
                have hM_st_o := hox.inv_ovf.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_stL
                have hpH_o := hpS.trans hox.inv_ovf.hdr_pres; rw [hte, hua, huf, hp3, hq3, hdi3]
                refine ovfFlushHandleNew_of_old (ovfFlushHandleExpr_wp (st := st3) hFlushWatches
                  hPushOvf (hctx_ar.trans (congrArg FullHdrCfg.arena hpH_o.cfg).symm)
                  (hm_ctx.trans (congrArg FullHdrCfg.watch_vec hpH_o.cfg).symm)
                  (hwstk.trans (congrArg FullHdrCfg.watch_stk hpH_o.cfg).symm)
                  hnl64 rfl rfl rfl rfl rfl (fun _ => hox) (fun hf => by cases hf)
                  (fun hM2 h2 vs3 m4 off1 p1 q1 ed1 _ hi3 hp02 hp0s hpM_2 heqh2 heqM2 hpm3 hte3
                      hrs3 hvlp3 hun3 hdl3 hsub4 hm4 => by
                    have hstep := ovf_j2_step_ok hnl_on hox.inv_ovf hpS hpM_o hpH_o hSl_al hSl_cv
                      hSl_cl hSl_uf hSl_ua (hc0_o.trans hM_c0L) (hc1_o.trans hM_c1L) hSl_c0L hSl_c1L
                      hSl_stL hM_st_o hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl
                      hox.no_large_absurd hI_un hi3 hp02 hp0s hpM_2 heqh2 heqM2 hpm3 hte3 hrs3
                      hvlp3 hun3 hdl3 hm4
                    have hmeas4 := ovf_meas_true_lt (propSearchHdrBounds_wcap_lt32
                      hox.inv_ovf.bounds) (Nat.le_trans (SplitWatchesInv.end_le_wlen
                      hox.inv_ovf.split_w hox.inv_ovf.not_lt) hox.inv_ovf.bounds.dense.wlen_le)
                      hp_ge hlt2 hsub4
                    exact hJ4 ⟨off1, p1, q1, ed1, 0#64, s3.brk⟩ m4 (by
                      dsimp only [Inv4]; rw [hovf3]
                      exact ⟨hmeas4, by rw [hte, hua, huf, hbrk3, hbrk2]; exact hstep⟩))
                  (fun hM2 h2 vs3 m4 off1 p1 q1 ed1 _ heqh2 heqM2 hb2 hl3 hsw3 hsp3 hwlp3 hun3 har3
                      hdl3 htrl3 hval3 hlvl3 hrsn3 htp3 hgu3 hq2 hm4 =>
                    hJ1 st3.tend st3.unass st3.unfl st3.ticks off1 p1 (q1 + 2#64) ed1 0#64 2#64
                      true hM2 h2 vs3 m4 (ovf_j1_from_oom hox.inv_ovf hpS hpM_o hpH_o hSl_al hSl_cv
                        hSl_cl hSl_uf hSl_ua (hc0_o.trans hM_c0L) (hc1_o.trans hM_c1L) hSl_c0L
                        hSl_c1L hSl_stL hM_st_o hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp
                        hI_nl hox.no_large_absurd hI_un heqh2 heqM2 hb2 hl3 hsw3 hsp3 hwlp3 hun3
                        har3 hdl3 htrl3 hval3 hlvl3 hrsn3 htp3 hgu3 hq2 hm4))))
        · intro _ hJ3; rw [← hstop]
          refine innerLoopNewExpr_wp hDeact invL hwsL hendL hnl_lvlL hnl_on_sl hign_arg hign_mode
            hno_ign hmL ?_ ?_ ?_ ?_
          · intro hMem' h' vs' st' m' inv' hc0' hc1' hp_eq hm'
            have hj1_e := ovf_j1_from_inner rfl rfl inv' hpS (hpS.trans inv'.mem_pres) (hpS.trans
              inv'.hdr_pres) hSl_al hSl_cv hSl_cl hSl_uf hSl_ua (hc0'.trans hM_c0L) (hc1'.trans
              hM_c1L) hSl_c0L hSl_c1L hSl_stL (inv'.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_stL)
              hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl hI_un hm'
            exact hJ3 ⟨st'.tend, st'.unass, st'.unfl, st'.ticks, st'.p, st'.q, st'.di, brk2, false,
              0#32, 0#32, 0#32, 0#64⟩ m' (by
                dsimp only [Inv3]
                exact ⟨hp_eq ▸ invL.split_w.p_le_end, by rw [hp_eq]; exact Nat.le_refl _,
                  by rw [hbrk2]; decide, hMem', h', vs', hbrk2 ▸ hj1_e⟩)
          · intro _ st' other hMem' h' vs' p1 q1 m' hce hp1 hq1 hp1_ge hend_w
            exact hJ3 ⟨st'.tend, st'.unass, st'.unfl, st'.ticks, p1, q1, st'.di, 1#64, false,
              0#32, 0#32, 0#32, 0#64⟩ m' (by dsimp only [Inv3]; exact ⟨hp1_ge,
                hend_w ▸ hce.split_w.p_le_end, by decide, hMem', h', vs',
                ovf_j1_from_confl rfl hend_w invL hce hstop hpS hSl_cv hSl_al hSl_cl hSl_uf hSl_ua
                  hSl_stL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl hI_un⟩)
          · intro _ st' hMem' h' vs' m' hce hp2_ge hend_w
            exact hJ3 ⟨st'.tend, st'.unass, st'.unfl, st'.ticks + 1#64, st'.p + 2#64, st'.q + 2#64,
              st'.di, 1#64, false, 0#32, 0#32, 0#32, 0#64⟩ m' (by dsimp only [Inv3]; exact ⟨hp2_ge,
                hend_w ▸ hce.split_w.p_le_end, by decide, hMem', h', vs',
                ovf_j1_from_confl rfl hend_w invL hce hstop hpS hSl_cv hSl_al hSl_cl hSl_uf hSl_ua
                  hSl_stL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl hI_un⟩)
          · intro hM_o h' vs' st_p tk2 w0 other repl cref ri m' hp_ge hlt2 hox hc0_o hc1_o
            rw [hstop]
            exact hJ3 ⟨st_p.tend, st_p.unass, st_p.unfl, tk2, st_p.p + 2#64, st_p.q, st_p.di, brk2,
              true, repl, other, cref, ri⟩ m' (by dsimp only [Inv3]; exact ⟨w0, st_p, hM_o, h', vs',
                hp_ge, hlt2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc0_o, hc1_o, hox⟩))
section
variable {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
  {h0 : FullHdr} {ext : List (BitVec 64)} {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals}
  {st : PropOuterState} {R : Mem 64 → Prop}
private theorem outer_init_inner_inv {m : Mem 64} (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0
    hMem h vs st R m) {lit : BitVec 32} {off sz ed tk' : BitVec 64} (hprop_lt : st.prop.toNat <
    st.tend.toNat) (hlit_eq : vs.trail[st.prop.toNat]? = some lit) (hoff_eq : off.toNat = watchOff
    vs.watch_vec (lit ^^^ 1#32).toNat) (hsz_eq : sz.toNat = watchSize vs.watch_vec (lit ^^^
    1#32).toNat) (hsz_nz : sz ≠ 0#64) (hed_eq : ed = off + sz) :
    let notLit32 := lit ^^^ 1#32
    let stIn : PropInnerState :=
      { tend := st.tend, unass := st.unass, unfl := st.unfl, ticks := tk', p := off, q := off,
        di := 0#64 }
    PropInnerInv mode F0 F_cur ctx h vs hMem notLit32 off.toNat ed.toNat h vs stIn := by
  intro notLit32 stIn
  have hte_eq : st.tend.toNat = h.trail_end.toNat := by rw [inv.hdr_sync.1]
  have hprop_h : st.prop.toNat < h.trail_end.toNat := by omega
  have hlit_get : (vs.trail[st.prop.toNat]?.getD 0#32).toNat = lit.toNat := by
    rw [hlit_eq, Option.getD_some]
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
    have := inv.core.trail_lits_lt st.prop.toNat hprop_h; rwa [hlit_get] at this
  have hx := bv32_xor1_props hlit_lt; have hnot_lt := hx.1
  have hsplit := SplitWatchesInv.of_init (coreWitnessInv_toWatchesInv inv.core
    inv.hdr_sync.2.2.2.2.2.2.2.1) hnot_lt (by rw [← hsz_eq]; exact bv64_toNat_pos_of_ne_zero hsz_nz)
  have hed_toNat : ed.toNat = off.toNat + sz.toNat := by
    have := SplitWatchesInv.end_le_wlen hsplit hnot_lt; have := inv.bounds.dense.wlen_le
    have := propSearchHdrBounds_wcap_lt32 inv.bounds; rw [hed_eq, bv64_add_toNat (by omega)]
  obtain ⟨mwl, mwu, moom, mpr, mdm, minc, mcl, mcv, mmv, mal, mst, mct, mcr, _, _⟩ := inv.mem_sync
  obtain ⟨hte, huf, hua, hcv, hmv, hal, hcl, hdm, hinc, hoom, hpr, hct, hcr, _, _, hst, _, _, _⟩ :=
    inv.hdr_sync
  exact
    { ctx_valid := inv.ctx_valid, cfg_mem := inv.cfg_eq.symm.trans inv.cfg_mem
      mem_sync := ⟨mwl, mwu, moom, mct.trans hct.symm, mpr.trans hpr.symm, mdm,
        minc.trans hinc.symm, mcl.trans hcl.symm, mcv.trans hcv.symm, mmv.trans hmv.symm,
        mal.trans hal.symm, mst.trans hst.symm, mcr.trans hcr.symm⟩
      cfg_eq := FullHdr.CfgEq.refl h
      hdr_sync := ⟨hte, rfl, rfl, rfl, rfl, rfl, rfl, hdm, rfl, hoom, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hdr_pres := PropSearchHdrPres.refl h
      mem_pres := propSearchHdrPres_of_common inv.hdr_pres inv.mem_pres
      mem_tp := inv.mem_tp, bounds := inv.bounds, lens := inv.lens, unowned := fun _ _ => rfl
      nw := coreWitnessInv_to_emptyWatches inv.core hdm, nd := inv.nodup
      srch_ok := inv.core.srch_ok
      perm_eq := arenaPermEq_refl h.arena_len.toNat vs.arena, trail_ext := propTrailExt_refl h vs
      rsns_pres := propTrailRsnsPres_refl h vs, vals_lvl_pres := propValsLvlPres_refl h vs
      no_large := fun hnol => innerNoLarge_init hnol hnot_lt hoff_eq.symm
        (by rw [hed_toNat, Nat.add_sub_cancel_left, ← hsz_eq])
      split_w := by rw [hed_toNat, hoff_eq, hsz_eq]; exact hsplit
      split_pairs := by
        apply splitLargePairsOk_init; have hlo := inv.large_pairs hdm notLit32.toNat hnot_lt
        rw [hoom, ← hoff_eq, ← hsz_eq] at hlo; rw [hed_toNat, Nat.add_sub_cancel_left]; exact hlo
      other_wlp := fun l hl _ => by have hlo := inv.large_pairs hdm l hl; rwa [hoom] at hlo
      del_ok := fun _ hj => by simp [stIn] at hj
      del_pairs := ⟨by simp [stIn], fun _ _ hj => by simp [stIn] at hj⟩
      del_zero := fun _ => rfl, not_lt := hnot_lt
      not_false := (inv.core.vals_neg_iff notLit32.toNat hnot_lt).mpr (by
        have ht := inv.core.trail_vals_true st.prop.toNat hprop_h; rw [hlit_get] at ht
        dsimp only [notLit32]; rw [hx.2.2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; exact ht)
      not_lvl_ok := by
        have hl := inv.core.vals_lvl_le _ (inv.core.trail_lits_lt st.prop.toNat hprop_h)
          (inv.core.trail_vals_true st.prop.toNat hprop_h); rwa [hlit_get, ← hx.2.1] at hl
      not_on_trail := ⟨st.prop.toNat, hprop_lt, by
        rw [hlit_get, hx.2.2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
      unfl_eq := fun _ => by dsimp only [stIn]; rw [hte, huf, BitVec.sub_self, BitVec.add_zero]
      unass_eq := by dsimp only [stIn]; rw [hte, hua, BitVec.sub_self, BitVec.sub_zero]
      del_mul3 := rfl, del_bound := Nat.zero_le _, del_not_rem := fun _ hj => by simp [stIn] at hj }
private theorem outer_step_cont_inv {te1 ua1 uf1 tk1 wp' : BitVec 64} {hMem' h' : FullHdr}
    {vs' : ArrVals} {m m' : Mem 64} (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R
    m) (hprop_lt : st.prop.toNat < st.tend.toNat) (hfuel_nz : st.fuel ≠ 0#64) (ho : PropOvfFlushExit
    mode F0 F_cur ctx h vs te1 ua1 uf1 tk1 wp' 0#64 hMem' h' vs' (array64 (ctx.hp - 2304#64) ext ⋆
    R) m') :
    let st' : PropOuterState :=
      { prop := st.prop + 1#64, tend := te1, wstk := wp', fuel := st.fuel - 1#64,
        unass := ua1, unfl := uf1, ticks := tk1 }
    let hNext := (h'.set_unflushed uf1).set_unassigned ua1
    PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem' hNext vs' st' R m' ∧
      st'.measure < st.measure := by
  intro st' hNext
  obtain ⟨ih_te, _, _, ih_cv, ih_mv, ih_al, ih_cl, _, ih_inc, _, ih_pr, ih_ct, ih_cr, ih_c0, ih_c1,
    ih_st, ih_dc, _, _⟩ := inv.hdr_sync
  obtain ⟨om_wl, om_wu, om_oom, om_pr, om_dm, om_inc, om_cl, om_cv, om_mv, om_al, om_st⟩ :=
    ho.mem_sync
  obtain ⟨oh_te, oh_cv, oh_mv, oh_al, oh_cl, oh_dm, oh_inc, oh_oom, oh_pr, oh_ct, oh_cr, oh_c0,
    oh_c1, oh_st⟩ := ho.hdr_sync; have hte_lt32 : st.tend.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (ih_te ▸ Nat.le_trans inv.bounds.dense.trail_end_le
      inv.bounds.dense.cur_vars_le) (Nat.lt_trans inv.bounds.dense.max_vars_lt (by decide))
  have hp1 := bv64_add1_toNat (a := st.prop) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hprop_lt)
    (Nat.lt_trans hte_lt32 (by decide)))
  have hf_pos := bv64_toNat_pos_of_ne_zero hfuel_nz; have hf1 := bv64_sub1_toNat hfuel_nz
  have hte1_ge : st.tend.toNat ≤ te1.toNat := by
    have := ho.trail_ext.trail_end_ge; rwa [ih_te, oh_te] at this
  have hconfl_0 := ho.confl_pres.2 rfl; have hnext_pres_0 : PropSearchHdrPres h0 hNext :=
    inv.hdr_pres.trans (ho.hdr_pres.trans (propSearchHdrPres_set_unfl_unass h' uf1 ua1))
  refine ⟨{
    ctx_valid := PropStaticCtx.valid_congr inv.ctx_valid ho.cfg_eq oh_cl oh_pr
    cfg_mem := inv.cfg_eq.trans ho.cfg_mem, cfg_eq := inv.cfg_eq.trans ho.cfg_eq
    mem_pres := inv.hdr_pres.trans ho.mem_pres, mem_tp := ho.mem_tp
    mem_sync := ⟨om_wl, om_wu, om_oom, om_pr.trans ih_pr, om_dm, om_inc.trans ih_inc,
      om_cl.trans ih_cl, om_cv.trans ih_cv, om_mv.trans ih_mv, om_al.trans ih_al, om_st.trans ih_st,
      oh_ct.symm.trans (hconfl_0.1.trans ih_ct), oh_cr.symm.trans (hconfl_0.2.1.trans ih_cr),
      oh_c0.symm.trans (hconfl_0.2.2.1.trans ih_c0), oh_c1.symm.trans (hconfl_0.2.2.2.trans ih_c1)⟩
    hdr_pres := hnext_pres_0
    hdr_sync := ⟨oh_te, rfl, rfl, oh_cv.trans ih_cv, oh_mv.trans ih_mv, oh_al.trans ih_al,
      oh_cl.trans ih_cl, oh_dm, oh_inc.trans ih_inc, oh_oom, oh_pr.trans ih_pr,
      hconfl_0.1.trans ih_ct, hconfl_0.2.1.trans ih_cr, hconfl_0.2.2.1.trans ih_c0,
      hconfl_0.2.2.2.trans ih_c1, oh_st.trans ih_st,
      by rw [hnext_pres_0.exact_eq]; rfl,
      by rw [hnext_pres_0.exact_eq]; rfl,
      by rw [hnext_pres_0.exact_eq]; rfl⟩
    wstk_eq := ho.wp_eq
    prop_ge := by dsimp only [st']; rw [hp1]; exact Nat.le_trans inv.prop_ge (Nat.le_succ _)
    prop_le := by
      dsimp only [st']; rw [hp1]; exact Nat.le_trans (Nat.succ_le_of_lt hprop_lt) hte1_ge
    tend_ge := Nat.le_trans inv.tend_ge hte1_ge
    fuel_le := by dsimp only [st']; rw [hf1]; exact Nat.le_trans (Nat.sub_le _ 1) inv.fuel_le
    fuel_lt := fun _ => by
      dsimp only [st']; rw [hf1]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt hf_pos (by decide)) inv.fuel_le
    bounds := propSearchHdrBounds_of_eqs ho.bounds rfl rfl rfl rfl rfl rfl rfl rfl rfl
    lens := fun a ha => by have := ho.lens a ha; cases a <;> exact this
    unowned := fun a ha => (ho.unowned a ha).trans (inv.unowned a ha)
    core := coreWitnessInv_set_unfl_unass (coreWitnessInv_restore_watches ho.nw oh_dm ho.watches)
      uf1 ua1
    large_pairs := fun _ l hl => by
      have hlo := ho.large_pairs l hl
      simp only [show (0#64 = 2#64) = False by decide, ↓reduceIte] at hlo
      dsimp only [hNext]; simp only [FullHdr.set_unassigned, FullHdr.set_unflushed, oh_oom, oh_al,
        oh_cv]; rw [← oh_al, ← oh_cv]; exact hlo
    nodup := ho.nodup, arena_perm := arenaPermEq_trans inv.arena_perm (ih_al ▸ ho.perm_eq)
    trail_ext := propTrailExt_trans ih_cv inv.trail_ext ⟨ho.trail_ext.trail_end_ge,
      ho.trail_ext.trail_pres, ho.trail_ext.values_pres, ho.trail_ext.level_pres,
      ho.trail_ext.trail_pos_pres⟩
    rsns_pres := propTrailRsnsPres_trans inv.trail_ext inv.rsns_pres ho.rsns_pres
    vals_lvl_pres := propValsLvlPres_trans ih_cv inv.vals_lvl_pres ho.vals_lvl_pres
    no_large := fun hnol => ho.no_large (inv.no_large hnol)
    delayed_zero := fun hz => (ho.delayed_zero (ih_dc.symm ▸ hz)).trans (inv.delayed_zero hz)
    mem := by
      rw [← ArrSet.congr_hdr (h := h') (h' := hNext) rfl (as := propSearchArrs) (vs := vs')]
      exact ho.mem },
    by dsimp only [PropOuterState.measure, st']; rw [hf1]
       exact Nat.sub_lt (bv64_toNat_pos_of_ne_zero hfuel_nz) (by decide)⟩
private theorem prop_sep_m6_to_wm {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} (hm : ((P0 ⋆ P1 ⋆ P2) ⋆
  P3) m) : (P1 ⋆ (P0 ⋆ P2 ⋆ P3)) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem prop_sep_wm_to_hdr {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} (hm : (P1 ⋆ (P0 ⋆ P2 ⋆
  P3)) m) : (P0 ⋆ (P2 ⋆ (P1 ⋆ P3))) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem prop_sep_m6_to_hdr {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} (hm : ((P0 ⋆ P1 ⋆ P2)
  ⋆ P3) m) : (P0 ⋆ (P1 ⋆ P2 ⋆ P3)) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem prop_sep_m6_to_inv {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} (hm : ((P0 ⋆ P1 ⋆ P2)
  ⋆ P3) m) : (P0 ⋆ P2 ⋆ (P1 ⋆ P3)) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem prop_sep_inv_to_hdr {P0 P2 P13 : Mem 64 → Prop} {m : Mem 64} (hm : (P0 ⋆ P2 ⋆ P13)
  m) : (P0 ⋆ (P2 ⋆ P13)) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem prop_sep_hdr_to_exit {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} (hm : (P0 ⋆ (P2 ⋆
  (P1 ⋆ P3))) m) : (P0 ⋆ P1 ⋆ P2 ⋆ P3) m := Eq.mp (congrFun (by ac_rfl) m) hm
private theorem prop_sep_carve3 {P0 A B C Rest ExtR : Mem 64 → Prop} {m : Mem 64} (hm : (P0 ⋆ ((A ⋆
  (B ⋆ (C ⋆ emp))) ⋆ Rest) ⋆ ExtR) m) : (A ⋆ B ⋆ C ⋆ (P0 ⋆ Rest ⋆ ExtR)) m := Eq.mp (congrFun
  (by simp only [sep_emp]; ac_rfl) m) hm
private theorem outer_store5_wp {Γ : Env} {Q : Post [i64]} {X : XPost} (fuelArg : Arg Val i64)
    (fuelV : BitVec 64) {hp propV teV uaV ufV : BitVec 64} {hM : FullHdr} {R_hdr : Mem 64 → Prop} (K
    : Expr Val Cont [i64]) {m0 : Mem 64} (hf : fuelArg.val = fuelV) (_hm0 : (Eq (hM.At hp) ⋆ R_hdr)
    m0) (hK : ∀ m1, (Eq ((((((hM.set_fuel fuelV).set_propagated propV).set_trail_end
    teV).set_unassigned uaV).set_unflushed ufV).At hp) ⋆ R_hdr) m1 → wp Γ Q X K m1) : wp Γ Q X
    (outerSt i64 hp 168 fuelArg <| outerSt i64 hp 152 (Arg.var propV) <| outerSt i64 hp 144 (Arg.var
    teV) <| outerSt i64 hp 792 (Arg.var uaV) <| outerSt i64 hp 512 (Arg.var ufV) K) m0 := by
  dsimp only [outerSt, cLet, cSt]; sym =>
    fsteps_nogrp
    ftactic => rename_i m1 hm1; dsimp only [Arg.val] at hf; rw [hf] at hm1; exact hK m1 hm1
private theorem outer_store5_inc_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp fuelV propV teV uaV ufV : BitVec 64} {hM : FullHdr} {R_hdr : Mem 64 → Prop} (K : Expr Val
    Cont [i64]) {m0 : Mem 64} (_hm0 : (Eq (hM.At hp) ⋆ R_hdr) m0) (hK : ∀ m1, (Eq ((((((hM.set_fuel
    fuelV).set_propagated (propV + 1#64)).set_trail_end teV).set_unassigned uaV).set_unflushed
    ufV).At hp) ⋆ R_hdr) m1 → wp Γ Q X K m1) : wp Γ Q X (outerSt i64 hp 168 (Arg.var fuelV) <|
    outerBin OpCode.add (Arg.var propV) (Arg.imm 1) fun p1 => outerSt i64 hp 152 (Arg.var p1) <|
    outerSt i64 hp 144 (Arg.var teV) <| outerSt i64 hp 792 (Arg.var uaV) <| outerSt i64 hp 512
    (Arg.var ufV) K) m0 := by
  dsimp only [outerSt, outerBin, cLet, cSt]
  sym => fsteps_nogrp; ftactic => rename_i m1 hm1; exact hK m1 hm1
private theorem outer_oom_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {hp cf' : BitVec 64}
    {hMem' : FullHdr} {R_brk : Mem 64 → Prop} {J : Cont []} {mBreak : Mem 64} (om_oom : hMem'.oom =
    0#64) (hmB : (Eq (hMem'.At hp) ⋆ R_brk) mBreak) (_hJ : ∀ m'', (Eq ((hMem'.set_oom (if cf' = 2#64
    then 1#64 else 0#64)).At hp) ⋆ R_brk) m'' → J () m'') : wp Γ Q X (outerCmp64 CmpOp.eq (Arg.var
    cf') (Arg.imm 2) fun hcf2 => Expr.jnz (Arg.var hcf2) (outerSt i64 hp 760 (Arg.imm 1) (Expr.jump
    J ())) (Expr.jump J ())) mBreak := by
  dsimp only [outerCmp64, outerSt, cLet, cSt]; sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m1 hm1
        have h2 : cf' = 2#64 := by assumption
        simpa only [h2, ↓reduceIte] using hm1
    · ftactic =>
        have hn2 : cf' ≠ 2#64 := by assumption
        have heq : hMem'.set_oom 0#64 = hMem' := by rw [← om_oom]; rfl
        simpa only [hn2, ↓reduceIte, heq] using hmB
private theorem outer_onBrk_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ignoreVal te1 ua1 uf1 tk1 wp' cf' : BitVec 64} {hMem' h' : FullHdr} {vs' : ArrVals}
    {mOld m' mBreak : Mem 64} {gu' : List (BitVec 32)} (hAddTicks : mode.dynProb = true → Γ.Has
    "kissat_add_ticks" addTicksSpec) (hm6 : M6Geom ctx.hp ext) (hdyn : mode.dynProb = false →
    h0.probing = 0#64) (hmode_cb : (!mode.dynProb) = true → (!mode.stopOnConfl) = false) (hign_val :
    mode.useIgnore = true → ctx.ignore_ref = ignoreVal) (hno_ign : mode.useIgnore = false →
    ignoreVal = 4294967295#64) (hprop_lt_entry : h0.propagated.toNat < h0.trail_end.toNat) (inv :
    PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R mOld) (_hprop_lt : st.prop.toNat <
    st.tend.toNat) (hfuel_nz : st.fuel ≠ 0#64) (ho : PropOvfFlushExit mode F0 F_cur ctx h vs te1 ua1
    uf1 tk1 wp' cf' hMem' h' vs' (array64 (ctx.hp - 2304#64) ext ⋆ R) m') (hcf0 : cf' ≠ 0#64)
    (hlen_gu : gu'.length = 64) (h23_gu : gu'[23]? = vs'.glue_used[23]?) (hmBreak : (Eq (hMem'.At
    ctx.hp) ⋆ ArrSet h' propSearchArrs (vs'.set .glue_used gu') ⋆ (array64 (ctx.hp - 2304#64) ext ⋆
    R)) mBreak) (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals)
    (mFin : Mem 64), SearchPropPost (!mode.dynProb) (!mode.stopOnConfl) ignoreVal F0 F_cur ctx.hp h0
    hFin ext ext' vs0 vsFin r → (PropSearchM6Mem ctx.hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin)
    : wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => outerSt i64 ctx.hp 168
    (Arg.var (st.fuel - 1#64)) <| outerBin OpCode.add (Arg.var st.prop) (Arg.imm 1) fun p1 =>
    outerSt i64 ctx.hp 152 (Arg.var p1) <| outerSt i64 ctx.hp 144 (Arg.var te1) <| outerSt i64
    ctx.hp 792 (Arg.var ua1) <| outerSt i64 ctx.hp 512 (Arg.var uf1) <| ticksWrapExpr mode.dynProb
    ctx.hp tk1 (Expr.ret (Arg.var cf', ()))) Blocks.nil) (fun j => outerCmp64 CmpOp.eq (Arg.var cf')
    (Arg.imm 2) fun hcf2 => Expr.jnz (Arg.var hcf2) (outerSt i64 ctx.hp 760 (Arg.imm 1) (Expr.jump
    j.1 ())) (Expr.jump j.1 ()))) mBreak := by
  obtain ⟨ih_te, _, _, ih_cv, ih_mv, ih_al, ih_cl, _, ih_inc, _, ih_pr, ih_ct, ih_cr, ih_c0,
    ih_c1, ih_st, ih_dc, _, _⟩ := inv.hdr_sync
  obtain ⟨om_wl, om_wu, om_oom, om_pr, _, _, _, _, _, _, om_st⟩ := ho.mem_sync
  obtain ⟨oh_te, oh_cv, oh_mv, oh_al, oh_cl, oh_dm, oh_inc, _, oh_pr, oh_ct, oh_cr, oh_c0,
    oh_c1, oh_st⟩ := ho.hdr_sync; have hcf_cases := ho.cf_cases
  have hp1_le : (st.prop + 1#64).toNat ≤ te1.toNat := by
    have h1 := inv.bounds.dense.trail_end_le; have h2 := inv.bounds.dense.cur_vars_le
    have hmv := Nat.lt_trans inv.bounds.dense.max_vars_lt (by decide : 2 * dimacsBound < 2 ^ 31)
    have h3 := ho.trail_ext.trail_end_ge; rw [ih_te] at h1; rw [ih_te, oh_te] at h3
    rw [bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt _hprop_lt)
      (Nat.le_trans h1 h2)) (Nat.lt_trans hmv (by decide)))]
    exact Nat.le_trans (Nat.succ_le_of_lt _hprop_lt) h3
  have hf1_lt : (st.fuel - 1#64).toNat < h0.fuel.toNat := by
    rw [bv64_sub1_toNat hfuel_nz]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (bv64_toNat_pos_of_ne_zero hfuel_nz) (by decide))
      inv.fuel_le
  let oomOut : BitVec 64 := if cf' = 2#64 then 1#64 else 0#64
  let hMemOom := hMem'.set_oom oomOut; let vsFin : ArrVals := { vs' with glue_used := gu' }
  have hvsFin_set : vs'.set .glue_used gu' = vsFin := by cases vs'; rfl
  have hmBreak_box : (Eq (hMem'.At ctx.hp) ⋆
      (ArrSet h' propSearchArrs vsFin ⋆ (array64 (ctx.hp - 2304#64) ext ⋆ R))) mBreak := by
    rw [← hvsFin_set]; exact prop_sep_inv_to_hdr hmBreak
  clear hmBreak; have hvlp_out := propValsLvlPres_trans ih_cv inv.vals_lvl_pres ho.vals_lvl_pres
  refine wp_join0 (fun m'' => (Eq (hMemOom.At ctx.hp) ⋆
    (ArrSet h' propSearchArrs vsFin ⋆ (array64 (ctx.hp - 2304#64) ext ⋆ R))) m'') ?_ ?_
  · intro _ m'' hm''; rw [Blocks.get_here]; refine outer_store5_inc_wp _ hm'' fun m1 hm1 => ?_
    let hMemFin := ((((hMemOom.set_fuel (st.fuel - 1#64)).set_propagated
      (st.prop + 1#64)).set_trail_end te1).set_unassigned ua1).set_unflushed uf1
    have hnwFin : CoreWitnessInv F0 F_cur (emptyWatchHdr h') (emptyWatchArrs h' vsFin) := by
      rw [← hvsFin_set, show emptyWatchArrs h' (vs'.set .glue_used gu') =
        (emptyWatchArrs h' vs').set .glue_used gu' from by cases vs'; rfl]
      exact coreWitnessInv_set_glue_used ho.nw gu'
    have hpres_mem : PropSearchHdrPres h0 hMemFin := (inv.hdr_pres.trans ho.mem_pres).trans ((⟨rfl⟩
      : PropSearchHdrPres hMem' hMemOom).trans (propSearchHdrPres_set_five hMemOom _ _ _ _ _))
    exact outerExitToPost_wp (doFlush := false) hAddTicks hm6 hdyn hmode_cb (by simp [hcf0])
      hpres_mem (inv.hdr_pres.trans ho.hdr_pres) ⟨rfl, rfl, om_wl, om_wu, rfl, oh_ct.symm,
      oh_cr.symm, oh_c0.symm, oh_c1.symm, (rfl : hMemFin.oom = oomOut), rfl, rfl, om_st.trans ih_st,
      om_pr.trans ih_pr⟩ ⟨rfl, rfl, oh_te, oh_dm, oh_inc.trans ih_inc, oh_cl.trans ih_cl,
      oh_cv.trans ih_cv, oh_mv.trans ih_mv, oh_al.trans ih_al⟩ ho.bounds
      (by rw [← hvsFin_set]; exact propArrLensOk_set ho.lens hlen_gu)
      (fun a ha => by
        have hne : a ≠ .glue_used := fun heq => by subst heq; exact ha (by decide)
        rw [← hvsFin_set, ArrVals.get_set_ne vs' hne gu']
        exact (ho.unowned a ha).trans (inv.unowned a ha))
      (h23_gu.trans (congrArg (·[23]?) hvlp_out.2.2)) hnwFin ho.watches ho.large_pairs
      ho.nodup (arenaPermEq_trans inv.arena_perm (ih_al ▸ ho.perm_eq)) hvlp_out.1
      hvlp_out.2.1 (propTrailExt_trans ih_cv inv.trail_ext ⟨ho.trail_ext.trail_end_ge,
        ho.trail_ext.trail_pres, ho.trail_ext.values_pres, ho.trail_ext.level_pres,
        ho.trail_ext.trail_pos_pres⟩)
      (propTrailRsnsPres_trans inv.trail_ext inv.rsns_pres ho.rsns_pres)
      (fun hnol => ho.no_large (inv.no_large hnol))
      (fun hz => (ho.delayed_zero (ih_dc.symm ▸ hz)).trans (inv.delayed_zero hz))
      hp1_le hprop_lt_entry (Nat.le_of_lt hf1_lt)
      (by cases hb : mode.stopOnConfl <;> simp only [hb, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] at hcf_cases ⊢ <;> exact hcf_cases)
      (fun hbd => by
        obtain ⟨c1, c2, c3, c4⟩ := ho.confl_pres.1 (by cases h : mode.stopOnConfl <;>
          simp [h] at hbd ⊢)
        exact ⟨c1.trans ih_ct, c2.trans ih_cr, c3.trans ih_c0, c4.trans ih_c1⟩)
      (fun h0z => absurd h0z hcf0)
      (fun _ h1 => by
        obtain ⟨_, hcok, hlg⟩ := ho.on_confl h1
        refine ⟨hf1_lt, by show oomOut = 0#64; simp [oomOut, h1],
          ⟨hcok.type_ok, hcok.bin, hcok.large⟩, fun ht => ?_⟩
        have h2 := hlg ht; by_cases hu : mode.useIgnore = true
        · rw [← hign_val hu]; exact h2.2 hu
        · rw [hno_ign (Bool.eq_false_iff.mpr hu)]; intro heq
          exact absurd (heq ▸ h2.1) (by decide))
      (fun h2 => by left; show oomOut ≠ 0#64; simp [oomOut, h2]) rfl
      (prop_sep_hdr_to_exit hm1) hQ
  · intro J hJ; exact outer_oom_branch_wp om_oom hmBreak_box hJ
private theorem outer_early_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {mOld mNew : Mem 64}
    {ignoreVal retVal fuelOut : BitVec 64} {doFlush : Bool} (hAddTicks : mode.dynProb = true → Γ.Has
    "kissat_add_ticks" addTicksSpec) (hm6 : M6Geom ctx.hp ext) (hdyn : mode.dynProb = false →
    h0.probing = 0#64) (hmode_cb : (!mode.dynProb) = true → (!mode.stopOnConfl) = false) (hdoFl :
    doFlush = (!mode.dynProb && decide (retVal = 0#64))) (hprop_lt_entry : h0.propagated.toNat <
    h0.trail_end.toNat) (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R mOld) (hf_eq
    : fuelOut = st.fuel) (hret : (retVal = 0#64 ∧ st.prop = st.tend) ∨ (retVal = 2#64 ∧ fuelOut =
    0#64)) (hm'' : (Eq ((((((hMem.set_fuel fuelOut).set_propagated st.prop).set_trail_end
    st.tend).set_unassigned st.unass).set_unflushed st.unfl).At ctx.hp) ⋆ array64 (ctx.hp - 2304#64)
    ext ⋆ ArrSet h propSearchArrs vs ⋆ R) mNew) (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' :
    List (BitVec 64)) (vsFin : ArrVals) (mFin : Mem 64), SearchPropPost (!mode.dynProb)
    (!mode.stopOnConfl) ignoreVal F0 F_cur ctx.hp h0 hFin ext ext' vs0 vsFin r → (PropSearchM6Mem
    ctx.hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) : wp Γ Q X (ticksWrapExpr mode.dynProb ctx.hp
    st.ticks (if doFlush then searchRootFlushExpr false st.unfl ctx.hp else Expr.ret (Arg.imm
    retVal, ()))) mNew := by
  obtain ⟨mwl, mwu, moom, mpr, _, _, _, _, _, _, mst, mct, mcr, mc0, mc1⟩ := inv.mem_sync
  obtain ⟨ih_te, _, _, ih_cv, ih_mv, ih_al, ih_cl, ih_dm, ih_inc, ih_oom, _, ih_ct, ih_cr, ih_c0,
    ih_c1, _, _, _, _⟩ := inv.hdr_sync
  exact outerExitToPost_wp hAddTicks hm6 hdyn hmode_cb hdoFl (inv.mem_pres.trans
    (propSearchHdrPres_set_five hMem _ _ _ _ _)) inv.hdr_pres ⟨rfl, rfl, mwl, mwu, rfl, mct.trans
    ih_ct.symm, mcr.trans ih_cr.symm, mc0.trans ih_c0.symm, mc1.trans ih_c1.symm, moom, rfl, rfl,
    mst, mpr⟩ ⟨rfl, rfl, ih_te, ih_dm, ih_inc, ih_cl, ih_cv, ih_mv, ih_al⟩ inv.bounds inv.lens
    inv.unowned (congrArg (·[23]?) inv.vals_lvl_pres.2.2) (coreWitnessInv_to_emptyWatches inv.core
    ih_dm) (coreWitnessInv_toWatchesInv inv.core ih_dm)
    (fun l hl => by have hlo := inv.large_pairs ih_dm l hl; rwa [ih_oom] at hlo)
    inv.nodup inv.arena_perm inv.vals_lvl_pres.1 inv.vals_lvl_pres.2.1
    inv.trail_ext inv.rsns_pres inv.no_large inv.delayed_zero inv.prop_le hprop_lt_entry
    (by rw [hf_eq]; exact inv.fuel_le)
    (by cases mode.stopOnConfl <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;> rcases hret with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
    (fun _ => ⟨ih_ct, ih_cr, ih_c0, ih_c1⟩)
    (fun hr0 => by
      rcases hret with ⟨rfl, hpeq⟩ | ⟨rfl, _⟩
      · exact ⟨hpeq, fun _ => ih_ct, fun _ => rfl, fun _ => by
          rw [hf_eq]
          exact inv.fuel_lt (by rw [hpeq]; exact Nat.lt_of_lt_of_le hprop_lt_entry inv.tend_ge)⟩
      · cases hr0)
    (fun _ hr1 => by rcases hret with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hr1)
    (fun hr2 => by rcases hret with ⟨rfl, _⟩ | ⟨rfl, hfz⟩; cases hr2; exact Or.inr hfz)
    rfl hm'' hQ
end
public abbrev PostOvfLoopWp (Γ : Env) (Q : Post [i64]) (X : XPost) (mode : PropSearchMode)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hasIgnoreCheck : Bool) (ignoreVal : BitVec 64)
    (ext : List (BitVec 64)) (R : Mem 64 → Prop) (mkLoop : PostOvfLoopBuilder) : Prop :=
  ∀ {ctx : PropStaticCtx} {hOuter hMem0 h1 : FullHdr} {vsOuter vs1 : ArrVals}
    {notLit32 nl_lvl : BitVec 32} {wstkPtr nl64 te ua uf tk off ed : BitVec 64}
    {m' : Mem 64} {j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]},
    ctx.wvecPtr = hOuter.watch_vec → ctx.arenaPtr = hOuter.arena → wstkPtr = hOuter.watch_stk →
    nl64.toNat = 2 * notLit32.toNat →
    PropInnerInv mode F0 F_cur ctx hOuter vsOuter hMem0 notLit32 off.toNat ed.toNat h1 vs1
      ⟨te, ua, uf, tk, off, off, 0#64⟩ →
    PropSearchHdrPres hOuter hMem0 → hMem0.confl_lit0 = hOuter.confl_lit0 →
    hMem0.confl_lit1 = hOuter.confl_lit1 → hMem0.search_ticks = hOuter.search_ticks →
    nl_lvl = vsOuter.level[notLit32.toNat / 2]?.getD 0#32 →
    (∃ k < hOuter.trail_end.toNat, (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1) →
    (hasIgnoreCheck = true → (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64)) →
    (hasIgnoreCheck = false → mode.useIgnore = false) →
    (Eq (hMem0.At ctx.hp) ⋆ ArrSet h1 propSearchArrs vs1 ⋆
      (array64 (ctx.hp - 2304#64) ext ⋆ R)) m' →
    (∀ te' ua' uf' tk' off' p' q' ed' di' brk' (ovf' : Bool) hMem' h' vs' m'',
      PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32 te' ua' uf' tk' off' p' q' ed' di'
        brk' hMem' h' vs' (array64 (ctx.hp - 2304#64) ext ⋆ R) m'' →
      j1 (te', ua', uf', tk', off', p', q', ed', di', brk', ovf', ()) m'') →
    wp Γ Q X (mkLoop ctx wstkPtr nl64 notLit32 nl_lvl te ua uf tk off ed j1) m'
private theorem outer_wm_and_3loads_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {hp wm : BitVec 64}
    {h0 : FullHdr} {R_hdr : Mem 64 → Prop} (K : Bool → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val
    Cont [i64]) {mA : Mem 64} (_hmA : (Eq (h0.At hp) ⋆ R_hdr) mA) (hK : wp Γ Q X (K (wm &&& 2#64 !=
    0#64) h0.fuel h0.unassigned h0.unflushed) mA) : wp Γ Q X (outerBin OpCode.and (Arg.var wm)
    (Arg.imm 2) fun wm2 => outerCmp64 CmpOp.ne (Arg.var wm2) (Arg.imm 0) fun bigbig => outerLd i64
    hp 168 fun fuel0 => outerLd i64 hp 792 fun unass0 => outerLd i64 hp 512 fun unfl0 => K bigbig
    fuel0 unass0 unfl0) mA := by
  dsimp only [outerBin, outerCmp64, outerLd, cLet, cLd]
  sym => fsteps_nogrp; ftactic => exact hK
private theorem outer_entry_loads_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {dynProb : Bool}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop} (K : BitVec 64 → BitVec 64 → BitVec 64 →
    BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
    BitVec 64 → BitVec 64 → BitVec 32 → Bool → Expr Val Cont [i64]) {m : Mem 64} (_hm : (Eq (h0.At
    hp) ⋆ R_hdr) m) (hK : ∀ recPh, (dynProb = true → recPh = decide (h0.probing = 0#64)) → (dynProb
    = false → recPh = true) → wp Γ Q X (K h0.watch_stk h0.values h0.watch_vec h0.arena h0.level
    h0.reason h0.trail h0.trail_pos h0.flags h0.phases h0.delayed (h0.delayed_cap * 3#64)
    h0.cur_level (BitVec.truncate 32 h0.cur_level) recPh) m) : wp Γ Q X (outerLd i64 hp 64 fun vals
    => outerLd i64 hp 104 fun wvec => outerLd i64 hp 120 fun wstk => outerLd i64 hp 112 fun ar =>
    outerLd i64 hp 80 fun lvl => outerLd i64 hp 88 fun rsns => outerLd i64 hp 96 fun trl => outerLd
    i64 hp 360 fun tpos => outerLd i64 hp 800 fun fl => outerLd i64 hp 224 fun ph => outerLd i64 hp
    128 fun del => outerLd i64 hp 448 fun dcap => outerBin OpCode.mul (Arg.var dcap) (Arg.imm 3) fun
    dlim => outerLd i64 hp 160 fun clvl => cLet (OpCode.trunc 64 32) (Arg.var clvl, ()) fun clvl32
    => if dynProb then outerLd i64 hp 520 fun prob => outerCmp64 CmpOp.eq (Arg.var prob) (Arg.imm 0)
    fun recPh => K wstk vals wvec ar lvl rsns trl tpos fl ph del dlim clvl clvl32.1 recPh else K
    wstk vals wvec ar lvl rsns trl tpos fl ph del dlim clvl clvl32.1 true) m := by
  cases dynProb
  · simp only [Bool.false_eq_true, ↓reduceIte, outerLd, outerBin, cLet, cLd]
    sym => fsteps_nogrp; ftactic => exact hK true (fun h => absurd h (by decide)) (fun _ => rfl)
  · simp only [↓reduceIte, outerLd, outerBin, outerCmp64, cLet, cLd]
    sym => fsteps_nogrp; ftactic =>
      exact hK _ (fun _ => by rw [Bool.eq_iff_iff]; simp [beq_iff_eq])
        (fun h => absurd h (by decide))
private theorem outer_iter_idx_facts {prop : BitVec 64} {nlit : BitVec 32} {cv mv : Nat} (hmv : mv <
    2 * dimacsBound) (hcv : cv ≤ mv) (hp_lt : prop.toNat < mv) (hnl_lt : nlit.toNat < 2 * cv) :
    (prop * 4#64).toNat = prop.toNat * 4 ∧
    let nl64 := BitVec.zeroExtend 64 nlit <<< BitVec.signExtend 64 1#32
    nl64.toNat = 2 * nlit.toNat ∧
    (nl64 * 4#64).toNat = nl64.toNat * 4 ∧ (nl64 + 1#64).toNat = nl64.toNat + 1 ∧
    ((nl64 + 1#64) * 4#64).toNat = (nl64.toNat + 1) * 4 ∧
    2 * nlit.toNat < 4 * mv ∧ 2 * nlit.toNat + 1 < 4 * mv ∧
    (BitVec.zeroExtend 64 (nlit >>> 1#32)).toNat = nlit.toNat / 2 ∧ nlit.toNat / 2 < mv ∧
    (BitVec.zeroExtend 64 (nlit >>> 1#32) * 4#64).toNat =
      (BitVec.zeroExtend 64 (nlit >>> 1#32)).toNat * 4 ∧
    (prop + 1#64).toNat = prop.toNat + 1 := by
  unfold dimacsBound at hmv; have h4 : (4#64).toNat = 4 := rfl
  let nl64 := BitVec.zeroExtend 64 nlit <<< BitVec.signExtend 64 1#32
  have hnl64 : nl64.toNat = 2 * nlit.toNat := by
    dsimp only [nl64]; rw [show BitVec.signExtend 64 1#32 = 1#64 by decide]
    exact bv64_shl1_u32 nlit
  have hnl64p1 := bv64_add1_toNat (a := nl64) (by rw [hnl64]; omega)
  have hnv_eq := bv32_lshr1_zext64_toNat nlit
  refine ⟨by rw [BitVec.toNat_mul, h4, Nat.mod_eq_of_lt (by omega)], hnl64,
    by rw [BitVec.toNat_mul, h4, Nat.mod_eq_of_lt (by rw [hnl64]; omega)], hnl64p1,
    by rw [BitVec.toNat_mul, hnl64p1, h4, Nat.mod_eq_of_lt (by rw [hnl64]; omega)],
    by omega, by omega, hnv_eq, by omega,
    by rw [BitVec.toNat_mul, h4, Nat.mod_eq_of_lt (by rw [hnv_eq]; omega)],
    bv64_add1_toNat (by omega)⟩
private theorem outer_prop_fuel_guard_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {prop te fuel : BitVec 64} {E_oom E_body E_done : Expr Val Cont [i64]} {M : Mem 64 → Prop}
    {m' : Mem 64} (_hm : M m') (hOom : prop.toNat < te.toNat → fuel = 0#64 → wp Γ Q X E_oom m')
    (hBody : prop.toNat < te.toNat → fuel ≠ 0#64 → wp Γ Q X E_body m') (hDone : ¬ prop.toNat <
    te.toNat → wp Γ Q X E_done m') : wp Γ Q X (outerCmp64 CmpOp.ult (Arg.var prop) (Arg.var te) fun
    hlt => Expr.jnz (Arg.var hlt) (outerCmp64 CmpOp.eq (Arg.var fuel) (Arg.imm 0) fun hfeq =>
    Expr.jnz (Arg.var hfeq) E_oom E_body) E_done) m' := by
  dsimp only [outerCmp64, cLet]; sym =>
    fsteps_nogrp
    · ftactic => exact hOom (by assumption) (by assumption)
    · ftactic => exact hBody (by assumption) (by assumption)
    · ftactic => exact hDone (by assumption)
private theorem outer_cf_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cf' prop te1 wp' fuel1 ua1 uf1 tk1 : BitVec 64} {E_brk : Expr Val Cont [i64]}
    {j0 : Cont [i64, i64, i64, i64, i64, i64, i64]} {M : Mem 64 → Prop} {m'' : Mem 64} (_hm : M m'')
    (hBrk : cf' ≠ 0#64 → wp Γ Q X E_brk m'') (_hCont : cf' = 0#64 → j0 (prop + 1#64, te1, wp',
    fuel1, ua1, uf1, tk1, ()) m'') : wp Γ Q X (outerCmp64 CmpOp.ne (Arg.var cf') (Arg.imm 0) fun hcf
    => Expr.jnz (Arg.var hcf) E_brk (outerBin OpCode.add (Arg.var prop) (Arg.imm 1) fun p1 =>
    Expr.jump j0 (Arg.var p1, Arg.var te1, Arg.var wp', Arg.var fuel1, Arg.var ua1, Arg.var uf1,
    Arg.var tk1, ()))) m'' := by
  dsimp only [outerCmp64, outerBin, cLet]; sym =>
    fsteps_nogrp
    · ftactic => exact hBrk (by assumption)
    · ftactic => assumption
private theorem outer_trail_wvec_lvl_loads_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {trlP wvecP lvlP prop te wstkP fuel ticks unass unfl : BitVec 64} {lit nlit : BitVec 32}
    {trl wvec lvl : List (BitVec 32)} {R_carve : Mem 64 → Prop}
    {j0 : Cont [i64, i64, i64, i64, i64, i64, i64]} (K : BitVec 64 → BitVec 64 → BitVec 32 → BitVec
    32 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]) {m' : Mem 64} (htrl_idx :
    prop.toNat < trl.length) (hlit_def : trl[prop.toNat]'htrl_idx = lit) (hnlit_def : lit ^^^ 1#32 =
    nlit) (hnl64_eq : (BitVec.zeroExtend 64 nlit <<< BitVec.signExtend 64 1#32).toNat = 2 *
    nlit.toNat) (hwv0 : 2 * nlit.toNat < wvec.length) (hwv1 : 2 * nlit.toNat + 1 < wvec.length)
    (hnv_eq : (BitVec.zeroExtend 64 (nlit >>> 1#32)).toNat = nlit.toNat / 2) (hlv_idx : nlit.toNat /
    2 < lvl.length) (hnl64p1 : ((BitVec.zeroExtend 64 nlit <<< BitVec.signExtend 64 1#32) +
    1#64).toNat = 2 * nlit.toNat + 1) (_hm : (array (t := i32) trlP trl ⋆ array (t := i32) wvecP
    wvec ⋆ array (t := i32) lvlP lvl ⋆ R_carve) m') (_hZero : j0 (prop + 1#64, te, wstkP, fuel -
    1#64, unass, unfl, ticks + 1#64, ()) m') (hNz : ∀ (nl64 tk' : BitVec 64), nl64.toNat = 2 *
    nlit.toNat → BitVec.zeroExtend 64 (wvec[2 * nlit.toNat + 1]'hwv1) ≠ 0#64 → wp Γ Q X (K (fuel -
    1#64) nl64 nlit (lvl[nlit.toNat / 2]'hlv_idx) tk' (BitVec.zeroExtend 64 (wvec[2 *
    nlit.toNat]'hwv0)) (BitVec.zeroExtend 64 (wvec[2 * nlit.toNat]'hwv0) + BitVec.zeroExtend 64
    (wvec[2 * nlit.toNat + 1]'hwv1))) m') : wp Γ Q X (outerBin OpCode.sub (Arg.var fuel) (Arg.imm 1)
    fun fuel1 => nLd32 (Arg.var trlP) (Arg.var prop) fun lit0 => outerBin OpCode.xor (Arg.var lit0)
    (Arg.imm 1) fun nlit0 => nZext (Arg.var nlit0) fun nl64u => cLet (OpCode.sext 32 64) (Arg.imm 1,
    ()) fun sh1 => outerBin OpCode.shl (Arg.var nl64u) (Arg.var sh1.1) fun nl64 => nLd32 (Arg.var
    wvecP) (Arg.var nl64) fun off32 => nZext (Arg.var off32) fun off => outerBin OpCode.add (Arg.var
    nl64) (Arg.imm 1) fun nl64p1 => nLd32 (Arg.var wvecP) (Arg.var nl64p1) fun sz32 => nZext
    (Arg.var sz32) fun sz => outerCmp64 CmpOp.eq (Arg.var sz) (Arg.imm 0) fun hsz0 => Expr.jnz
    (Arg.var hsz0) (outerBin OpCode.add (Arg.var ticks) (Arg.imm 1) fun tk1 => outerBin OpCode.add
    (Arg.var prop) (Arg.imm 1) fun p1 => Expr.jump j0 (Arg.var p1, Arg.var te, Arg.var wstkP,
    Arg.var fuel1, Arg.var unass, Arg.var unfl, Arg.var tk1, ())) <| outerBin OpCode.mul (Arg.var
    off) (Arg.imm 4) fun pfOff => outerBin OpCode.add (Arg.var wstkP) (Arg.var pfOff) fun pfPtr =>
    cLet (OpCode.prefetch .t0) (Arg.var pfPtr, ()) fun _ => outerBin OpCode.add (Arg.var ticks)
    (Arg.imm 1) fun tk1 => outerBin OpCode.add (Arg.var sz) (Arg.imm 31) fun sz31 => outerBin
    OpCode.lshr (Arg.var sz31) (Arg.imm 5) fun szs => outerBin (t := i64) OpCode.add (Arg.var tk1)
    (Arg.var szs) fun tk' => outerBin OpCode.lshr (Arg.var nlit0) (Arg.imm 1) fun nlvar => nZext
    (Arg.var nlvar) fun nlv64 => nLd32 (Arg.var lvlP) (Arg.var nlv64) fun nl_lvl => nAdd64 (Arg.var
    off) (Arg.var sz) fun ed => K fuel1 nl64 nlit0 nl_lvl tk' off ed) m' := by
  subst hlit_def; subst hnlit_def
  have _ : (BitVec.zeroExtend 64 (trl[prop.toNat]'htrl_idx ^^^ 1#32) <<<
      BitVec.signExtend 64 1#32).toNat < wvec.length := hnl64_eq.symm ▸ hwv0
  have _ : ((BitVec.zeroExtend 64 (trl[prop.toNat]'htrl_idx ^^^ 1#32) <<<
      BitVec.signExtend 64 1#32) + 1#64).toNat < wvec.length := hnl64p1.symm ▸ hwv1
  have _ : (BitVec.zeroExtend 64 ((trl[prop.toNat]'htrl_idx ^^^ 1#32) >>> 1#32)).toNat <
      lvl.length := hnv_eq.symm ▸ hlv_idx
  dsimp only [outerBin, outerCmp64, nLd32, nZext, nAdd64, cLet, cLd]; sym =>
    fsteps_nogrp
    ftactic =>
      simp only [hnl64_eq, hnl64p1, hnv_eq] at *
      exact hNz _ _ (bv64_shl1_u32_toNat _) (by assumption)
private noncomputable def outerLoopIterExpr (mode : PropSearchMode) (mkLoop : PostOvfLoopBuilder)
    (ctx : PropStaticCtx) (trl wvec lvl : BitVec 64) (prop te wstkP fuel unass unfl ticks : BitVec
    64) (j0 : Cont [i64, i64, i64, i64, i64, i64, i64]) : Expr Val Cont [i64] := outerCmp64
    CmpOp.ult (Arg.var prop) (Arg.var te) fun hlt => Expr.jnz (Arg.var hlt) (outerCmp64 CmpOp.eq
    (Arg.var fuel) (Arg.imm 0) fun hfeq => Expr.jnz (Arg.var hfeq) (outerSt i64 ctx.hp 168 (Arg.imm
    0) <| outerSt i64 ctx.hp 152 (Arg.var prop) <| outerSt i64 ctx.hp 144 (Arg.var te) <| outerSt
    i64 ctx.hp 792 (Arg.var unass) <| outerSt i64 ctx.hp 512 (Arg.var unfl) <| ticksWrapExpr
    mode.dynProb ctx.hp ticks (Expr.ret (Arg.imm 2, ()))) <| outerBin OpCode.sub (Arg.var fuel)
    (Arg.imm 1) fun fuel1 => nLd32 (Arg.var trl) (Arg.var prop) fun lit => outerBin OpCode.xor
    (Arg.var lit) (Arg.imm 1) fun nlit => nZext (Arg.var nlit) fun nl64u => cLet (OpCode.sext 32 64)
    (Arg.imm 1, ()) fun sh1 => outerBin OpCode.shl (Arg.var nl64u) (Arg.var sh1.1) fun nl64 => nLd32
    (Arg.var wvec) (Arg.var nl64) fun off32 => nZext (Arg.var off32) fun off => outerBin OpCode.add
    (Arg.var nl64) (Arg.imm 1) fun nl64p1 => nLd32 (Arg.var wvec) (Arg.var nl64p1) fun sz32 => nZext
    (Arg.var sz32) fun sz => outerCmp64 CmpOp.eq (Arg.var sz) (Arg.imm 0) fun hsz0 => Expr.jnz
    (Arg.var hsz0) (outerBin OpCode.add (Arg.var ticks) (Arg.imm 1) fun tk1 => outerBin OpCode.add
    (Arg.var prop) (Arg.imm 1) fun p1 => Expr.jump j0 (Arg.var p1, Arg.var te, Arg.var wstkP,
    Arg.var fuel1, Arg.var unass, Arg.var unfl, Arg.var tk1, ())) <| outerBin OpCode.mul (Arg.var
    off) (Arg.imm 4) fun pfOff => outerBin OpCode.add (Arg.var wstkP) (Arg.var pfOff) fun pfPtr =>
    cLet (OpCode.prefetch .t0) (Arg.var pfPtr, ()) fun _ => outerBin OpCode.add (Arg.var ticks)
    (Arg.imm 1) fun tk1 => outerBin OpCode.add (Arg.var sz) (Arg.imm 31) fun sz31 => outerBin
    OpCode.lshr (Arg.var sz31) (Arg.imm 5) fun szs => outerBin (t := i64) OpCode.add (Arg.var tk1)
    (Arg.var szs) fun tk' => outerBin OpCode.lshr (Arg.var nlit) (Arg.imm 1) fun nlvar => nZext
    (Arg.var nlvar) fun nlv64 => nLd32 (Arg.var lvl) (Arg.var nlv64) fun nl_lvl => nAdd64 (Arg.var
    off) (Arg.var sz) fun ed => postOvfFlushNewExpr ctx wstkP nl64 (mkLoop ctx wstkP nl64 nlit
    nl_lvl te unass unfl tk' off ed) (fun te1 ua1 uf1 tk1 wp' cf' => outerCmp64 CmpOp.ne (Arg.var
    cf') (Arg.imm 0) fun hcf =>
             let onBrk := Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => outerSt i64
               ctx.hp 168 (Arg.var fuel1) <| outerBin OpCode.add (Arg.var prop) (Arg.imm 1) fun p1
               => outerSt i64 ctx.hp 152 (Arg.var p1) <| outerSt i64 ctx.hp 144 (Arg.var te1) <|
               outerSt i64 ctx.hp 792 (Arg.var ua1) <| outerSt i64 ctx.hp 512 (Arg.var uf1) <|
               ticksWrapExpr mode.dynProb ctx.hp tk1 (Expr.ret (Arg.var cf', ()))) Blocks.nil) (fun
               j => outerCmp64 CmpOp.eq (Arg.var cf') (Arg.imm 2) fun hcf2 => Expr.jnz (Arg.var
               hcf2) (outerSt i64 ctx.hp 760 (Arg.imm 1) (Expr.jump j.1 ())) (Expr.jump j.1 ()))
             Expr.jnz (Arg.var hcf)
               (if !mode.dynProb then searchBreakExtDecrExpr ctx.hp cf' onBrk else onBrk)
               (outerBin OpCode.add (Arg.var prop) (Arg.imm 1) fun p1 =>
                Expr.jump j0 (Arg.var p1, Arg.var te1, Arg.var wp', Arg.var fuel1,
                  Arg.var ua1, Arg.var uf1, Arg.var tk1, ()))))
    (outerSt i64 ctx.hp 168 (Arg.var fuel) <| outerSt i64 ctx.hp 152 (Arg.var prop) <| outerSt i64
      ctx.hp 144 (Arg.var te) <| outerSt i64 ctx.hp 792 (Arg.var unass) <| outerSt i64 ctx.hp 512
      (Arg.var unfl) <| ticksWrapExpr mode.dynProb ctx.hp ticks (if !mode.dynProb then
      searchRootFlushExpr false unfl ctx.hp else Expr.ret (Arg.imm 0, ())))
private theorem outer_loop_iter_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {mode : PropSearchMode}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hasIgnoreCheck : Bool} {ignoreVal : BitVec 64}
    {mkLoop : PostOvfLoopBuilder} {ctx : PropStaticCtx} {h0 : FullHdr} {ext : List (BitVec 64)}
    {vs0 : ArrVals} {R : Mem 64 → Prop} {st : PropOuterState} {hMem h : FullHdr} {vs : ArrVals}
    {j0 : Cont [i64, i64, i64, i64, i64, i64, i64]} {m' : Mem 64} (hAddTicks : mode.dynProb = true →
    Γ.Has "kissat_add_ticks" addTicksSpec) (hFlushSlow : Γ.Has "kissat_flush_delayed_slow"
    flushDelayedSlowSpec) (hExtGet : mode.dynProb = false → Γ.Has "kissat_ext_get64" extGet64Spec)
    (hExtSet : mode.dynProb = false → Γ.Has "kissat_ext_set64" extSet64Spec) (hLoop : PostOvfLoopWp
    Γ Q X mode F0 F_cur hasIgnoreCheck ignoreVal ext R mkLoop) (hmode_cb : (!mode.dynProb) = true →
    (!mode.stopOnConfl) = false) (hm6 : M6Geom ctx.hp ext) (hlt0 : h0.propagated.toNat <
    h0.trail_end.toNat) (hdyn0 : mode.dynProb = false → h0.probing = 0#64) (hig64 : ctx.ignore_ref =
    ignoreVal) (hign_mode_in : hasIgnoreCheck = true → (mode.useIgnore = true → ignoreVal =
    ctx.ignore_ref) ∧ (mode.useIgnore = false → ignoreVal = 4294967295#64)) (hno_ign_use :
    mode.useIgnore = false → ignoreVal = 4294967295#64) (hno_ign_fc : hasIgnoreCheck = false →
    mode.useIgnore = false) (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R m')
    (hRec : ∀ st' m'', st'.measure < st.measure → (∃ hMem' h' vs', PropOuterInv mode F0 F_cur ctx h0
    ext vs0 hMem' h' vs' st' R m'') → j0 st'.proj m'') (hQ : ∀ (r : BitVec 64) (hFin : FullHdr)
    (ext' : List (BitVec 64)) (vsFin : ArrVals) (mFin : Mem 64), SearchPropPost (!mode.dynProb)
    (!mode.stopOnConfl) ignoreVal F0 F_cur ctx.hp h0 hFin ext ext' vs0 vsFin r → (PropSearchM6Mem
    ctx.hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) : wp Γ Q X (outerLoopIterExpr mode mkLoop ctx
    h0.trail h0.watch_vec h0.level st.prop st.tend st.wstk st.fuel st.unass st.unfl st.ticks j0) m'
    := by
  unfold outerLoopIterExpr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, om_st, _, _, om_c0, om_c1⟩ := inv.mem_sync
  obtain ⟨ih_te, _, _, _, _, _, _, _, _, _, _, _, _, ih_c0, ih_c1, ih_st, _, _, _⟩ := inv.hdr_sync
  obtain ⟨_, _, _, _, _, _, hwv_c, har_c, _, hdel_c, _, _, _, _, _⟩ := inv.ctx_valid
  have hm_hdr_box : (Eq (hMem.At ctx.hp) ⋆ (ArrSet h propSearchArrs vs ⋆ (array64 (ctx.hp - 2304#64)
    ext ⋆ R))) m' := prop_sep_inv_to_hdr inv.mem
  refine outer_prop_fuel_guard_wp hm_hdr_box
    (fun _ hfeq => by
      refine outer_store5_wp (Arg.imm 0) 0#64
        (ticksWrapExpr mode.dynProb ctx.hp st.ticks (Expr.ret (Arg.imm 2, ()))) rfl hm_hdr_box ?_
      intro m1 hm1
      exact outer_early_exit_wp (doFlush := false) hAddTicks hm6 hdyn0 hmode_cb (by simp)
        (hprop_lt_entry := hlt0) inv hfeq.symm (Or.inr ⟨rfl, rfl⟩) (prop_sep_hdr_to_exit hm1) hQ)
    (fun hlt_st hfeq => ?_)
    (fun hnlt_st => by
      have hpeq := BitVec.eq_of_toNat_eq (Nat.le_antisymm inv.prop_le (Nat.le_of_not_lt hnlt_st))
      refine outer_store5_wp (Arg.var st.fuel) st.fuel (ticksWrapExpr mode.dynProb ctx.hp st.ticks
        (if !mode.dynProb then searchRootFlushExpr false st.unfl ctx.hp else Expr.ret (Arg.imm 0,
        ()))) rfl hm_hdr_box ?_; intro m1 hm1
      exact outer_early_exit_wp (doFlush := !mode.dynProb) hAddTicks hm6 hdyn0 hmode_cb (by simp)
        (hprop_lt_entry := hlt0) inv rfl (Or.inl ⟨rfl, hpeq⟩) (prop_sep_hdr_to_exit hm1) hQ)
  clear hm_hdr_box; have hmem_m' := inv.mem
  have htrl_len : vs.trail.length = h.max_vars.toNat := inv.lens .trail (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := inv.lens .watch_vec (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := inv.lens .level (by decide)
  have hprop_h : st.prop.toNat < h.trail_end.toNat := ih_te ▸ hlt_st
  have hprop_mv : st.prop.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hprop_h (Nat.le_trans
    inv.bounds.dense.trail_end_le inv.bounds.dense.cur_vars_le)
  have htrl_idx : st.prop.toNat < vs.trail.length := htrl_len.symm ▸ hprop_mv
  let lit := vs.trail[st.prop.toNat]'htrl_idx
  have hlit_eq : vs.trail[st.prop.toNat]? = some lit := List.getElem?_eq_getElem htrl_idx
  have hlit_get : (vs.trail[st.prop.toNat]?.getD 0#32).toNat = lit.toNat := by
    rw [hlit_eq, Option.getD_some]
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat :=
    hlit_get ▸ inv.core.trail_lits_lt st.prop.toNat hprop_h; let nlit := lit ^^^ 1#32
  have hx := bv32_xor1_props hlit_lt
  obtain ⟨_, hnl64, _, hnl64p1, _, hwv_i0, hwv_i1, hnv_eq, hnv_mv, _, hp1⟩ :=
    outer_iter_idx_facts inv.bounds.dense.max_vars_lt inv.bounds.dense.cur_vars_le hprop_mv hx.1
  have htr_h : h0.trail = h.trail := (congrArg FullHdrCfg.trail inv.cfg_eq).symm
  have hwv_h : h0.watch_vec = h.watch_vec := (congrArg FullHdrCfg.watch_vec inv.cfg_eq).symm
  have hlv_h : h0.level = h.level := (congrArg FullHdrCfg.level inv.cfg_eq).symm
  obtain ⟨R_carve, hm_carve⟩ : ∃ R_carve : Mem 64 → Prop,
      (array (t := i32) h0.trail vs.trail ⋆ array (t := i32) h0.watch_vec vs.watch_vec ⋆
        array (t := i32) h0.level vs.level ⋆ R_carve) m' := by
    rw [ArrSet.carve [.trail, .watch_vec, .level] (by decide)
      propSearchArrs_nodup (by decide)] at hmem_m'
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp] at hmem_m'
    rw [← htr_h, ← hwv_h, ← hlv_h] at hmem_m'; exact ⟨_, prop_sep_carve3 hmem_m'⟩
  clear hmem_m'; have hf1 := bv64_sub1_toNat hfeq
  have hZero : j0 (st.prop + 1#64, st.tend, st.wstk, st.fuel - 1#64, st.unass, st.unfl,
      st.ticks + 1#64, ()) m' := by
    let st' : PropOuterState := ⟨st.prop + 1#64, st.tend, st.wstk,
      st.fuel - 1#64, st.unass, st.unfl, st.ticks + 1#64⟩
    have hinv' : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st' R m' :=
      { inv with
        prop_ge := by dsimp only [st']; rw [hp1]; exact Nat.le_trans inv.prop_ge (Nat.le_succ _)
        prop_le := by dsimp only [st']; rw [hp1]; exact Nat.succ_le_of_lt hlt_st
        fuel_le := by dsimp only [st']; rw [hf1]; exact Nat.le_trans (Nat.sub_le _ 1) inv.fuel_le
        fuel_lt := fun _ => by
          dsimp only [st']; rw [hf1]
          exact Nat.lt_of_lt_of_le
            (Nat.sub_lt (bv64_toNat_pos_of_ne_zero hfeq) (by decide)) inv.fuel_le }
    exact hRec st' m' (by
      dsimp only [PropOuterState.measure, st']; rw [hf1]
      exact Nat.sub_lt (bv64_toNat_pos_of_ne_zero hfeq) (by decide)) ⟨_, _, _, hinv'⟩
  apply @outer_trail_wvec_lvl_loads_wp Γ Q X h0.trail h0.watch_vec h0.level st.prop st.tend st.wstk
    st.fuel st.ticks st.unass st.unfl lit nlit vs.trail vs.watch_vec vs.level R_carve j0 (fun fuel1
    nl64 nlit_v nl_lvl tk' off ed => postOvfFlushNewExpr ctx st.wstk nl64 (mkLoop ctx st.wstk nl64
    nlit_v nl_lvl st.tend st.unass st.unfl tk' off ed) (fun te1 ua1 uf1 tk1 wp' cf' => outerCmp64
    CmpOp.ne (Arg.var cf') (Arg.imm 0) fun hcf =>
          let onBrk := Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => outerSt i64 ctx.hp
            168 (Arg.var fuel1) <| outerBin OpCode.add (Arg.var st.prop) (Arg.imm 1) fun p1 =>
            outerSt i64 ctx.hp 152 (Arg.var p1) <| outerSt i64 ctx.hp 144 (Arg.var te1) <| outerSt
            i64 ctx.hp 792 (Arg.var ua1) <| outerSt i64 ctx.hp 512 (Arg.var uf1) <| ticksWrapExpr
            mode.dynProb ctx.hp tk1 (Expr.ret (Arg.var cf', ()))) Blocks.nil) (fun j => outerCmp64
            CmpOp.eq (Arg.var cf') (Arg.imm 2) fun hcf2 => Expr.jnz (Arg.var hcf2) (outerSt i64
            ctx.hp 760 (Arg.imm 1) (Expr.jump j.1 ())) (Expr.jump j.1 ()))
          Expr.jnz (Arg.var hcf)
            (if !mode.dynProb then searchBreakExtDecrExpr ctx.hp cf' onBrk else onBrk)
            (outerBin OpCode.add (Arg.var st.prop) (Arg.imm 1) fun p1 =>
             Expr.jump j0 (Arg.var p1, Arg.var te1, Arg.var wp', Arg.var fuel1,
               Arg.var ua1, Arg.var uf1, Arg.var tk1, ()))))
    m' htrl_idx rfl rfl hnl64 (hwv_len.symm ▸ hwv_i0) (hwv_len.symm ▸ hwv_i1) hnv_eq
    (hlvl_len.symm ▸ hnv_mv) (hnl64 ▸ hnl64p1) hm_carve hZero
  intro nl64_v tk'_v hnl64_v hsz_nz'; clear hm_carve R_carve hZero
  dsimp only; let off32' := vs.watch_vec[2 * nlit.toNat]'(hwv_len.symm ▸ hwv_i0)
  let sz32' := vs.watch_vec[2 * nlit.toNat + 1]'(hwv_len.symm ▸ hwv_i1)
  have hnl_lvl_get : vs.level[nlit.toNat / 2]'(hlvl_len.symm ▸ hnv_mv) =
      vs.level[nlit.toNat / 2]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem (hlvl_len.symm ▸ hnv_mv), Option.getD_some]
  have hoff_eq : (BitVec.zeroExtend 64 off32').toNat = watchOff vs.watch_vec nlit.toNat := by
    dsimp only [watchOff, off32']
    rw [Common.bv32_setWidth64_toNat, List.getElem?_eq_getElem (hwv_len.symm ▸ hwv_i0),
      Option.getD_some]
  have hsz_eq : (BitVec.zeroExtend 64 sz32').toNat = watchSize vs.watch_vec nlit.toNat := by
    dsimp only [watchSize, sz32']
    rw [Common.bv32_setWidth64_toNat, List.getElem?_eq_getElem (hwv_len.symm ▸ hwv_i1),
      Option.getD_some]
  have hnl_on : ∃ k < h.trail_end.toNat,
      (vs.trail[k]?.getD 0#32).toNat = nlit.toNat ^^^ 1 :=
    ⟨st.prop.toNat, hprop_h, by rw [hlit_get, hx.2.2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
  unfold postOvfFlushNewExpr
  let Inv1 : OvfJ1St → Mem 64 → Prop := fun s m1 =>
    PropOvfJ1Inv mode F0 F_cur ctx h vs nlit s.te s.ua s.uf s.tk
      s.off s.p s.q s.ed s.di s.brk s.hMem s.h s.vs (array64 (ctx.hp - 2304#64) ext ⋆ R) m1
  refine wp_join_state (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool])
    OvfJ1St.proj Inv1 (fun _ s m1 hj1 => by
      rw [Blocks.get_here]; dsimp only [OvfJ1St.proj, Prod.fst, Prod.snd, Inv1] at hj1 ⊢
      refine ovf_tail_bridge_new hFlushSlow hwv_c hdel_c hnl64_v inv.wstk_eq hj1 ?_
      intro wp' cf' hMem' h' vs' m'' ho
      refine outer_cf_branch_wp ho.mem (fun hcf0 => ?_) (fun hcf0 => ?_)
      · have hm_m' := ho.mem; by_cases hdp_f : mode.dynProb = false
        · rw [show (!mode.dynProb) = true by simp [hdp_f]]; simp only [↓reduceIte]
          refine searchBreakExtDecrExpr_wp (hExtGet hdp_f) (hExtSet hdp_f) ((inv.hdr_pres.trans
            ho.hdr_pres).cfg.symm.trans (inv.hdr_pres.trans ho.mem_pres).cfg) (ho.lens .glue_used
            (by decide)) hm_m' fun gu' mBreak hlen_gu h23_gu hmBreak => outer_onBrk_wp hAddTicks
            hm6 hdyn0 hmode_cb (fun _ => hig64) hno_ign_use hlt0 inv hlt_st hfeq ho hcf0 hlen_gu
            h23_gu hmBreak hQ
        · rw [show (!mode.dynProb) = false by revert hdp_f; cases mode.dynProb <;> simp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hs : vs'.set .glue_used vs'.glue_used = vs' := by cases vs'; rfl
          exact outer_onBrk_wp (gu' := vs'.glue_used) hAddTicks hm6 hdyn0 hmode_cb
            (fun _ => hig64) hno_ign_use hlt0 inv hlt_st hfeq ho hcf0
            (ho.lens .glue_used (by decide)) rfl (by rw [hs]; exact hm_m') hQ
      · subst hcf0; obtain ⟨inv', hm'⟩ := outer_step_cont_inv inv hlt_st hfeq ho
        exact hRec _ m'' hm' ⟨_, _, _, inv'⟩)
    (fun _ hJ1 => hLoop hwv_c har_c inv.wstk_eq hnl64_v (outer_init_inner_inv inv hlt_st hlit_eq
      hoff_eq hsz_eq hsz_nz' rfl) (propSearchHdrPres_of_common inv.hdr_pres inv.mem_pres)
      (om_c0.trans ih_c0.symm) (om_c1.trans ih_c1.symm) (om_st.trans ih_st.symm) hnl_lvl_get hnl_on
      hign_mode_in hno_ign_fc inv.mem fun te1 ua1 uf1 tk1 off1 p1 q1 ed1 di1 brk1 ovf1 hMem1 h1 vs1
      m1 hj1 => hJ1 ⟨te1, ua1, uf1, tk1, off1, p1, q1, ed1, di1, brk1, ovf1, hMem1, h1, vs1⟩ m1 hj1)
public theorem outerLoopBodyNewExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {hasIgnoreCheck : Bool}
    {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64} {mkLoop : PostOvfLoopBuilder} {h0 : FullHdr}
    {ext : List (BitVec 64)} {vs0 : ArrVals} {hp prop0 tend0 : BitVec 64} {R : Mem 64 → Prop} (hWm :
    Γ.Has "kissat_get_watermark4" getWatermark4Spec) (hAddTicks : mode.dynProb = true → Γ.Has
    "kissat_add_ticks" addTicksSpec) (hFlushSlow : Γ.Has "kissat_flush_delayed_slow"
    flushDelayedSlowSpec) (hExtGet : mode.dynProb = false → Γ.Has "kissat_ext_get64" extGet64Spec)
    (hExtSet : mode.dynProb = false → Γ.Has "kissat_ext_set64" extSet64Spec) (hLoop : PostOvfLoopWp
    Γ Q X mode F0 F_cur hasIgnoreCheck ignoreVal ext R mkLoop) (hmode_cb : (!mode.dynProb) = true →
    (!mode.stopOnConfl) = false) (hm6 : M6Geom hp ext) (hb0 : PropSearchHdrBounds h0) (hl0 :
    ArrLensOk h0 propSearchArrs vs0) (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hwat0 :
    DenseWatchLargeOk h0 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena) (hdm0 :
    h0.dense_mode = 0#64) (hlt0 : h0.propagated.toNat < h0.trail_end.toNat) (hdyn0 : mode.dynProb =
    false → h0.probing = 0#64) (hprop0 : prop0 = h0.propagated) (htend0 : tend0 = h0.trail_end)
    (hoom0 : h0.oom = 0#64) (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm
    ignoreVal) (hign_mode : hasIgnoreCheck = true → mode.useIgnore = false → ignoreVal =
    4294967295#64) (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false ∧ ignoreVal =
    4294967295#64) (hm : (PropSearchM6Mem hp h0 ext vs0 ⋆ R) m) (hQ : ∀ (r : BitVec 64) (hFin :
    FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals) (mFin : Mem 64), SearchPropPost
    (!mode.dynProb) (!mode.stopOnConfl) ignoreVal F0 F_cur hp h0 hFin ext ext' vs0 vsFin r →
    (PropSearchM6Mem hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) : wp Γ Q X (outerLoopBodyNewExpr
    mode ignoreArg mkLoop hp prop0 tend0) m := by
  subst hprop0 htend0; unfold outerLoopBodyNewExpr
  refine outer_entry_loads_wp (fun wstk vals wvec ar lvl rsns trl tpos fl ph del dlim clvl clvl32
    recPh => outerAfterRecNewExpr mode ignoreArg mkLoop hp h0.propagated h0.trail_end wstk vals wvec
    ar lvl rsns trl tpos fl ph del dlim clvl clvl32 recPh) (prop_sep_m6_to_hdr hm) fun recPh hrec_t
    hrec_f => ?_
  have hrec : (mode.dynProb = true → recPh = decide (h0.probing = 0#64)) ∧ (mode.dynProb = false →
    recPh = true ∧ h0.probing = 0#64) := ⟨hrec_t, fun hf => ⟨hrec_f hf, hdyn0 hf⟩⟩
  unfold outerAfterRecNewExpr
  have hig64 : ignoreArg.val = ignoreVal := by cases hign_arg with | inl h | inr h => rw [h]; rfl
  have hign_mode_in : hasIgnoreCheck = true → (mode.useIgnore = true → ignoreVal = ignoreArg.val) ∧
    (mode.useIgnore = false → ignoreVal = 4294967295#64) := fun hc => ⟨fun _ => hig64.symm,
    hign_mode hc⟩
  have hno_ign_use : mode.useIgnore = false → ignoreVal = 4294967295#64 := by
    cases hc : hasIgnoreCheck; exact fun _ => (hno_ign hc).2; exact hign_mode hc
  c0_hcall hWm
  let Rwm := Eq (h0.At hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆ R
  refine ⟨ext, Rwm, hm6, prop_sep_m6_to_wm hm, fun wm _ hm_wm' => ?_⟩
  refine outer_wm_and_3loads_wp
    (fun bigbig fuel0 unass0 unfl0 =>
      let ctx : PropStaticCtx := ⟨hp, h0.values, h0.flags, h0.level, h0.reason, h0.trail,
        h0.trail_pos, h0.watch_vec, h0.arena, h0.phases, h0.delayed, h0.delayed_cap * 3#64,
        h0.cur_level, BitVec.truncate 32 h0.cur_level, recPh, bigbig, ignoreArg.val⟩
      Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]]) (fun j0 => Blocks.cons (fun b =>
        outerLoopIterExpr mode mkLoop ctx h0.trail h0.watch_vec h0.level
          b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2.1 j0.1)
        Blocks.nil) fun j0 => Expr.jump j0.1 (Arg.var h0.propagated, Arg.var h0.trail_end,
        Arg.var h0.watch_stk, Arg.var fuel0, Arg.var unass0, Arg.var unfl0, Arg.imm 0, ()))
    (prop_sep_wm_to_hdr hm_wm') ?_
  let ctx : PropStaticCtx := ⟨hp, h0.values, h0.flags, h0.level, h0.reason, h0.trail, h0.trail_pos,
    h0.watch_vec, h0.arena, h0.phases, h0.delayed, h0.delayed_cap * 3#64, h0.cur_level,
    BitVec.truncate 32 h0.cur_level, recPh, wm &&& 2#64 != 0#64, ignoreArg.val⟩
  let Inv0 : PropOuterState → Mem 64 → Prop := fun st m' =>
    ∃ hMem h vs, PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R m'
  refine wp_while_state (ts := [i64, i64, i64, i64, i64, i64, i64])
    PropOuterState.proj PropOuterState.measure Inv0
    (fun _ hJ0 => hJ0 ⟨h0.propagated, h0.trail_end, h0.watch_stk, h0.fuel, h0.unassigned,
      h0.unflushed, 0#64⟩ m ⟨h0, h0, vs0,
      { ctx_valid := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          hrec.1, hrec.2⟩
        cfg_mem := FullHdr.CfgEq.refl h0, cfg_eq := FullHdr.CfgEq.refl h0
        mem_pres := PropSearchHdrPres.refl h0
        mem_tp := ⟨hb0.dense.trail_end_le, hb0.dense.propagated_le⟩
        mem_sync := ⟨rfl, rfl, hoom0, rfl, hdm0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        hdr_pres := PropSearchHdrPres.refl h0
        hdr_sync := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdm0, rfl, hoom0, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl⟩
        wstk_eq := rfl, prop_ge := Nat.le_refl _, prop_le := hb0.dense.propagated_le
        tend_ge := Nat.le_refl _, fuel_le := Nat.le_refl _
        fuel_lt := fun h => absurd h (Nat.lt_irrefl _), bounds := hb0, lens := hl0
        unowned := fun _ _ => rfl, core := hcw0, large_pairs := hwat0, nodup := hnd0
        arena_perm := arenaPermEq_refl h0.arena_len.toNat vs0.arena
        trail_ext := propTrailExt_refl h0 vs0, rsns_pres := propTrailRsnsPres_refl h0 vs0
        vals_lvl_pres := propValsLvlPres_refl h0 vs0, no_large := id
        delayed_zero := fun _ => rfl, mem := prop_sep_m6_to_inv hm }⟩)
    (fun j0 st m' ⟨hMem, h, vs, inv⟩ hRec => by
      rw [Blocks.get_here]; dsimp only [PropOuterState.proj, Prod.fst, Prod.snd]
      exact outer_loop_iter_wp hAddTicks hFlushSlow hExtGet hExtSet hLoop hmode_cb hm6
        hlt0 hdyn0 hig64 hign_mode_in hno_ign_use (fun hfc => (hno_ign hfc).1) inv hRec hQ)
private theorem prop_entry_guard_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {hp : BitVec 64}
    {h : FullHdr} {R_hdr : Mem 64 → Prop} (K : BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    {m : Mem 64} (_hm : (Eq (h.At hp) ⋆ R_hdr) m) (hNoop : h.trail_end.toNat ≤ h.propagated.toNat →
    Q (0#64, ()) m) (hOom : ¬ h.trail_end.toNat ≤ h.propagated.toNat → h.oom ≠ 0#64 → Q (2#64, ())
    m) (hGo : ¬ h.trail_end.toNat ≤ h.propagated.toNat → h.oom = 0#64 → wp Γ Q X (K h.propagated
    h.trail_end) m) : wp Γ Q X (outerLd i64 hp 152 fun prop0 => outerLd i64 hp 144 fun tend0 =>
    outerCmp64 CmpOp.uge (Arg.var prop0) (Arg.var tend0) fun hge => Expr.jnz (Arg.var hge) (Expr.ret
    (Arg.imm 0, ())) <| outerLd i64 hp 760 fun oom0 => outerCmp64 CmpOp.ne (Arg.var oom0) (Arg.imm
    0) fun hoom => Expr.jnz (Arg.var hoom) (Expr.ret (Arg.imm 2, ())) <| K prop0 tend0) m := by
  dsimp only [outerLd, outerCmp64, cLet, cLd]; sym =>
    fsteps_nogrp
    · ftactic => exact hNoop (by assumption)
    · ftactic => exact hOom (by assumption) (by assumption)
    · ftactic => exact hGo (by assumption) (by assumption)
/-- Shared entry-wrapper WP theorem for `propEntryNewExpr`. -/
public theorem propEntryNewExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {hasIgnoreCheck : Bool}
    {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64} {mkLoop : PostOvfLoopBuilder} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {hp : BitVec 64} {R : Mem 64 → Prop} (hWm : Γ.Has
    "kissat_get_watermark4" getWatermark4Spec) (hAddTicks : mode.dynProb = true → Γ.Has
    "kissat_add_ticks" addTicksSpec) (hFlushSlow : Γ.Has "kissat_flush_delayed_slow"
    flushDelayedSlowSpec) (hLoop : PostOvfLoopWp Γ Q X mode F0 F_cur hasIgnoreCheck ignoreVal ext R
    mkLoop) (hm6 : M6Geom hp ext) (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs) (hnd : ArenaVarsNodup
    h.arena_len.toNat vs.arena) (hdm : h.dense_mode = 0#64) (hdyn : mode.dynProb = false → h.probing
    = 0#64) (hcd : mode.dynProb = true) (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg =
    Arg.imm ignoreVal) (hign_mode : hasIgnoreCheck = true → mode.useIgnore = false → ignoreVal =
    4294967295#64) (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false ∧ ignoreVal =
    4294967295#64) (hm : (PropSearchM6Mem hp h ext vs ⋆ R) m) (hQ : ∀ (r : BitVec 64) (hFin :
    FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals) (mFin : Mem 64), SearchPropPost false
    (!mode.stopOnConfl) ignoreVal F0 F_cur hp h hFin ext ext' vs vsFin r → (PropSearchM6Mem hp hFin
    ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) : wp Γ Q X (propEntryNewExpr mode ignoreArg mkLoop hp) m
    := by
  have hndp : (!mode.dynProb) = false := by simp [hcd]
  unfold propEntryNewExpr
  refine prop_entry_guard_wp (outerLoopBodyNewExpr mode ignoreArg mkLoop hp) (prop_sep_m6_to_hdr hm)
    (fun hge => hQ 0#64 h ext vs m (searchPropPost_noop hm6 hb hl hcw hwat hnd hge (Or.inl rfl)) hm)
    (fun hnle hoom => hQ 2#64 h ext vs m (searchPropPost_entry_oom hm6 hb hl hcw hwat hnd
    (Nat.lt_of_not_le hnle) hoom) hm) fun hnle hoom0 => ?_
  refine outerLoopBodyNewExpr_wp hWm hAddTicks hFlushSlow (fun hf => absurd (hcd.symm.trans hf)
    (by decide)) (fun hf => absurd (hcd.symm.trans hf) (by decide)) hLoop (fun h => absurd h
    (by simp [hcd]) ) hm6 hb hl hcw hwat hnd hdm (Nat.lt_of_not_le hnle) hdyn rfl rfl hoom0 hign_arg
    hign_mode
    hno_ign hm fun r hFin ext' vsFin mFin hpost hmFin => by
      rw [hndp] at hpost; exact hQ r hFin ext' vsFin mFin hpost hmFin
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem kissat_propagate_ignore_hot_body_eq (hp ignore_ref : BitVec 64) :
    @kissat_propagate_ignore_hot_body Val Cont (hp, ignore_ref, ()) = propEntryNewExpr modeIgnore
    (Arg.var ignore_ref) (postOvfFlushLoopConflNewExpr modeIgnore.dynProb modeIgnore.hasReplSelf
    true (Arg.var ignore_ref)) hp := by rfl
/-- FrameCalc WP soundness theorem for `kissat_propagate_ignore_hot`. -/
public theorem kissat_propagate_ignore_hot_wp (Γ : Env) (hWm : Γ.Has "kissat_get_watermark4"
    getWatermark4Spec) (hAddTicks : Γ.Has "kissat_add_ticks" addTicksSpec) (hFlushSlow : Γ.Has
    "kissat_flush_delayed_slow" flushDelayedSlowSpec) (hFlushWatches : Γ.Has
    "kissat_flush_delayed_watches" flushDelayedWatchesSpec) (hPushOvf : Γ.Has
    "kissat_propagate_watch_overflow" propagateWatchOverflowSpec) (hDeact : Γ.Has
    "kissat_deactivate_variable" kissatDeactivateVariableSpec) : ∀ a m Q X, propagateIgnoreHotSpec a
    m Q X → Func.wp Γ kissat_propagate_ignore_hot_body a m Q X := by
  rintro ⟨hp, ignore_ref, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hcw, hwat, hnd, hdm, hm, hQ⟩
  unfold Func.wp; rw [kissat_propagate_ignore_hot_body_eq]
  exact propEntryNewExpr_wp (mode := modeIgnore) (hasIgnoreCheck := true) (ignoreArg := Arg.var
    ignore_ref) (ignoreVal := ignore_ref) hWm (fun _ => hAddTicks) hFlushSlow (fun hwv har hws hnl
    hinv hpM hc0 hc1 hst hnlv hnon him hni hm0 hj1 => postOvfFlushLoopConflNewExpr_wp hFlushWatches
    hPushOvf hDeact hwv har hws hnl rfl hinv hpM hc0 hc1 hst hnlv hnon (Or.inl rfl) him hni hm0 hj1)
    hm6 hb hl hcw hwat hnd hdm (fun h => absurd h (by decide)) rfl (Or.inl rfl) (fun _ hf => absurd
    hf (by decide)) (fun hf => absurd hf (by decide)) hm hQ
end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
