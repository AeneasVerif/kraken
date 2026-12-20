/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
/-! # FrameCalc WP Soundness Proof for `kissat_propagate_ignore_hot` -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch
open Std Std.ExtHashMap Std.Internal.Sat LeanQbe.T LeanQbe.T.FC FC.Head
open scoped LeanQbe.T.FC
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
private theorem bv64_mul4_eq (idx : BitVec 64) :
    idx * 4#64 = BitVec.ofNat 64 (i32.bytes * idx.toNat) := BitVec.eq_of_toNat_eq (by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), show i32.bytes = 4 from rfl, Nat.mul_comm])
private theorem bv64_shl1_u32_1 (x : BitVec 32) : (x.setWidth 64 <<< 1).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) (by decide))]
private theorem bv64_shl1_u32_toNat (x : BitVec 32) :
    (x.setWidth 64 <<< (((1#32).signExtend 64).toNat % 64)).toNat = 2 * x.toNat := by
  rw [show ((1#32).signExtend 64).toNat % 64 = 1 by decide]; exact bv64_shl1_u32_1 x
private theorem mul2_add1_lt_mul4 {u cv mv : Nat} (hu : u < 2 * cv) (hcv : cv ≤ mv) :
    2 * u + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.succ_le_of_lt hu) (Nat.mul_le_mul_left 2 hcv))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem div3_mul3_eq {n : Nat} (h : n % 3 = 0) : 3 * (n / 3) = n := by
  rw [← Nat.add_zero (3 * (n / 3)), ← h, Nat.div_add_mod]
private theorem sep_focus2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem sep_focus3 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ D))) m) :
    (C ⋆ (A ⋆ (B ⋆ D))) m := sep_focus2 (sep_mono_r (fun _ => sep_focus2) h)
private theorem sep4_l_head {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (A ⋆ ((B ⋆ C) ⋆ D)) m := by rw [sep_assoc A B C, sep_assoc A (B ⋆ C) D] at h; exact h
private theorem sep4_outer_to_m6 {H E A R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ (E ⋆ R))) m) : (H ⋆ E ⋆ A ⋆ R) m := by
  have h1 := sep_mono_r (fun _ => sep_focus2) h; rw [← sep_assoc, ← sep_assoc] at h1; exact h1
private theorem sep4_outer_box {H A ER : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ A ⋆ ER) m) :
    (H ⋆ (A ⋆ ER)) m := by rw [sep_assoc] at h; exact h
private theorem prop_sep4_extract {P0 A Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ (A ⋆ Rest) ⋆ R) m) : (A ⋆ (P0 ⋆ Rest ⋆ R)) m := by
  rw [← sep_assoc P0 A Rest, sep_comm P0 A, sep_assoc A P0 Rest, sep_assoc A (P0 ⋆ Rest) R] at hm
  exact hm
section
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem wp_let {bs : List Ty} {op : Op Val bs} {kS kR : Tup Val bs → Expr Val Cont [i64]} (h
  : wp Γ Q X (Expr.let_ op kS) m) (hk : ∀ r, wp Γ Q X (kS r) m → wp Γ Q X (kR r) m) : wp Γ Q X
  (Expr.let_ op kR) m := Op.wp_mono (fun r hr => hk r hr) h
private theorem wp_cLd {t : Ty} {a : Arg Val i64} {kS kR : Val t → Expr Val Cont [i64]} (h : wp Γ Q
    X (cLd t a kS) m) (hk : ∀ v, loadVal m t a.val = some v → wp Γ Q X (kS v) m → wp Γ Q X (kR v) m)
    : wp Γ Q X (cLd t a kR) m := let ⟨v, hv, h⟩ := h; ⟨v, hv, hk v hv h⟩
private theorem wp_cSt {t : Ty} {v : Arg Val t} {a : Arg Val i64} {kS kR : Expr Val Cont [i64]} (h :
    wp Γ Q X (cSt t v a kS) m) (hk : wp Γ Q X kS (storeMem m t a.val v.val) → wp Γ Q X kR (storeMem
    m t a.val v.val)) : wp Γ Q X (cSt t v a kR) m := ⟨h.1, hk h.2⟩
private theorem wp_st32 {b idx : Arg Val i64} {v : Arg Val i32} {kS kR : Expr Val Cont [i64]} (h :
    wp Γ Q X (nSt32 b idx v kS) m) (hk : ∀ m', wp Γ Q X kS m' → wp Γ Q X kR m') : wp Γ Q X (nSt32 b
    idx v kR) m := wp_let h fun _ h => wp_let h fun _ h => wp_cSt h (hk _)
private theorem wp_ld32 {b idx : BitVec 64} {kS kR : Val i32 → Expr Val Cont [i64]} (h : wp Γ Q X
    (nLd32 (.var b) (.var idx) kS) m) (hk : ∀ v, loadVal m i32 (b + idx * 4#64) = some v → wp Γ Q X
    (kS v) m → wp Γ Q X (kR v) m) : wp Γ Q X (nLd32 (.var b) (.var idx) kR) m :=
  let ⟨v, hlv, hkS⟩ := h; ⟨v, hlv, hk v hlv hkS⟩
private theorem wp_nLd8 {b : BitVec 64} {lit : Arg Val i32} {kS kR : Val i8 → Expr Val Cont [i64]}
    (h : wp Γ Q X (nLd8 b lit kS) m) (hk : ∀ v, wp Γ Q X (kS v) m → wp Γ Q X (kR v) m) : wp Γ Q X
    (nLd8 b lit kR) m := wp_let h fun _ h => wp_let h fun _ h => wp_cLd h fun v _ h => hk v h
private theorem wp_ld64_hdr {hp : BitVec 64} {off : Nat} {kS kR : Val i64 → Expr Val Cont [i64]} (h
    : wp Γ Q X (outerLd i64 hp off kS) m) (hk : ∀ v, loadVal m i64 (hp + BitVec.ofNat 64 off) = some
    v → wp Γ Q X (kS v) m → wp Γ Q X (kR v) m) : wp Γ Q X (outerLd i64 hp off kR) m :=
  let ⟨v, hlv, hkS⟩ := h; ⟨v, hlv, hk v hlv hkS⟩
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
private theorem wp_nSgn0 {op : CmpOp} {hcmp : Ty.bool = i32.mask} {v : BitVec 8}
  {kS : Tup Val [Ty.bool] → Expr Val Cont [i64]} {kR : Bool → Expr Val Cont [i64]} (h : wp Γ Q X
  (cLet (OpCode.trunc 32 8) (Arg.imm 0, ()) fun z8 => cLet (OpCode.sext 8 32) (Arg.var v, ()) fun sv
  => cLet (OpCode.sext 8 32) (Arg.var z8.1, ()) fun sz => cLet (OpCode.cmp op i32 Ty.bool hcmp)
  (Arg.var sv.1, Arg.var sz.1, ()) kS) m) (hk : ∀ c : Tup Val [Ty.bool], wp Γ Q X (kS c) m → wp Γ Q
  X (kR c.1) m) : wp Γ Q X (nSgn0 op v kR) m := wp_let h fun _ h => wp_let h fun _ h => wp_let h fun
  _ h => wp_let h fun c h => hk c h
private theorem wp_clits_ld32 {ar : BitVec 64} {cref : BitVec 32} {r : Arg Val i64}
    {kS kR : Val i32 → Expr Val Cont [i64]}
    (h : wp Γ Q X (nLd32 (.var ar) (.var (cref.setWidth 64 + 3#64 + r.val)) kS) m)
    (hk : ∀ v, loadVal m i32 (ar + (cref.setWidth 64 + 3#64 + r.val) * 4#64) = some v →
      wp Γ Q X (kS v) m → wp Γ Q X (kR v) m) :
    wp Γ Q X (nLd32 (.var (ar + (cref.setWidth 64 + 3#64) * 4#64)) r kR) m :=
  let ⟨v, hlv, hkS⟩ := h
  ⟨v, show loadVal m i32 (ar + (cref.setWidth 64 + 3#64) * 4#64 + r.val * 4#64) = some v from
    (clits_addr_eq ar cref r.val).symm ▸ hlv, hk v hlv hkS⟩
private theorem wp_clits_st32 {ar : BitVec 64} {cref v : BitVec 32} {r : BitVec 64}
    {kS kR : Expr Val Cont [i64]} (h : wp Γ Q X (nSt32 (Arg.var ar) (Arg.var (cref.setWidth 64 +
    3#64 + r)) (Arg.var v) kS) m) (hk : wp Γ Q X kS (storeMem m i32 (ar + (cref.setWidth 64 + 3#64 +
    r) * 4#64) v) → wp Γ Q X kR (storeMem m i32 (ar + (cref.setWidth 64 + 3#64 + r) * 4#64) v)) : wp
    Γ Q X (nSt32 (Arg.var (ar + (cref.setWidth 64 + 3#64) * 4#64)) (Arg.var r) (Arg.var v) kR) m :=
  ⟨show storeOk m i32 (ar + (cref.setWidth 64 + 3#64) * 4#64 + r * 4#64) from
    (clits_addr_eq ar cref r).symm ▸ h.1,
   show wp Γ Q X kR (storeMem m i32 (ar + (cref.setWidth 64 + 3#64) * 4#64 + r * 4#64) v) from
    (clits_addr_eq ar cref r).symm ▸ hk h.2⟩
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
  let ⟨v, hv⟩ := hld; have h1 : (((1#32).signExtend 64).toNat % 64) = 1 := by decide
  exact ⟨v, by change loadVal m i32 (wvecPtr + ((lit ^^^ 1#32).setWidth 64 <<<
    (((1#32).signExtend 64).toNat % 64)) * 4#64) = some v; rw [h1]; exact hv, hk⟩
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
    m') : wp Γ Q X (innerStorePairContExpr wstkPtr w0 cref st tk p2 jR) m :=
  wp_st32 h fun _ h => wp_let h fun _ h => wp_st32 h fun _ h => wp_let h fun _ h => hj _ _ h
private theorem wp_innerScanSub {rInit : Arg Val i64} {limit : BitVec 64} {defLit : Arg Val i32}
    {defOk : Arg Val Ty.bool} {ctx : PropStaticCtx} {cref : BitVec 32}
    {kS kR : Arg Val i64 → Arg Val i32 → Arg Val Ty.bool → Expr Val Cont [i64]} (h : wp Γ Q X
    (innerScanSubExpr rInit limit defLit defOk ctx (cref.setWidth 64 + 3#64) kS) m) (hk : ∀ r l ok
    m', wp Γ Q X (kS r l ok) m' → wp Γ Q X (kR r l ok) m') : wp Γ Q X (innerScanSubNewExpr rInit
    limit defLit defOk ctx (ctx.arenaPtr + (cref.setWidth 64 + 3#64) * 4#64) kR) m := by
  dsimp only [innerScanSubExpr, innerScanSubNewExpr, nLd8] at h ⊢
  refine wp_group1 (fun _ _ => True) h (fun _ hI => hI trivial) fun _ b _ _ hb => wp_let hb fun _ hb
    => wp_jnz hb (fun _ ht => wp_clits_ld32 (r := .var b.1) ht fun _ _ ht => wp_let ht fun _ ht =>
    wp_let ht fun _ ht => wp_cLd ht fun _ _ ht => wp_nSgn0 ht fun _ ht => wp_jnz ht (fun _ t =>
    hk _ _ _ _ t) (fun _ f => wp_let f fun _ f => f trivial)) (fun _ hf => hk _ _ _ _ hf)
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
    => wp_jnz hb (fun _ ht2 => wp_clits_ld32 (r := .var b.2.1) ht2 fun _ _ ht2 => wp_group1
    (fun _ _ => True) ht2 (fun _ hI3 => wp_let hI3 fun _ hI3 => wp_jnz hI3 (fun _ ht3 => wp_let ht3
    fun _ ht3 => wp_let ht3 fun _ ht3 => wp_let ht3 fun _ ht3 => wp_let ht3 fun _ ht3 =>
    wp_cLd ht3 fun _ _ ht3
    => wp_group1 (fun _ _ => True) ht3 (fun _ hI4 => wp_let hI4 fun _ hI4 => wp_jnz hI4 (fun _ t =>
    t trivial) (fun _ f => f trivial)) fun _ _ _ _ hb3 => hb3 trivial) (fun _ f => f trivial)) fun _
    _ _ _ hb2 => wp_let hb2 fun _ hb2 => hb2 trivial) (fun _ f => f trivial)) (fun _ f => f
    trivial)) fun _ b m' _ hb => hk b.1 m' hb
end
private theorem wvec_load_of_arrSet {hMem h : FullHdr} {hp wvecPtr : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {lit : BitVec 32} (hwv_ptr : wvecPtr = h.watch_vec) (hl :
    ArrLensOk h propSearchArrs vs) (_hmv_lt : h.max_vars.toNat < 2 * dimacsBound) (hcv_le :
    h.cur_vars.toNat ≤ h.max_vars.toNat) (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hm : (Eq
    (hMem.At hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) : ∃ v : BitVec 32, loadVal m i32 (wvecPtr +
    ((lit ^^^ 1#32).setWidth 64 <<< 1) * 4#64) = some v := by
  have hlen : vs.watch_vec.length = 4 * h.max_vars.toNat := hl .watch_vec (by decide)
  have hnl : (lit ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := (bv32_xor1_props hlit).1
  have hidx : ((lit ^^^ 1#32).setWidth 64 <<< 1).toNat < vs.watch_vec.length := by
    rw [bv64_shl1_u32_1, hlen]
    exact Nat.lt_trans (Nat.lt_succ_self _) (mul2_add1_lt_mul4 hnl hcv_le)
  rw [ArrSet.extract (a := .watch_vec) (by decide), arrAtom_eq_array] at hm
  dsimp only [ArrayFieldTag.ptr] at hm; rw [← hwv_ptr] at hm
  exact ⟨vs.watch_vec[((lit ^^^ 1#32).setWidth 64 <<< 1).toNat]'hidx,
    by rw [bv64_mul4_eq]; exact loadVal_array (by decide) hidx (prop_sep4_extract hm)⟩
private theorem hdr_load_of_slice {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {off : Nat} {val : BitVec 64} (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 =
    Int.toBytes 8 val.toInt) (hm : (Eq (h.At p) ⋆ R) m) : loadVal m i64 (p + BitVec.ofNat 64 off) =
    some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1; exact loadVal_cell64 hm1
section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem wp_outerLd_hdr {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At p) ⋆ R) m)
    (hk : wp Γ Q X (k val) m) : wp Γ Q X (outerLd i64 p (BitVec.ofNat 64 off) k) m :=
  head_wp_add (va := p) (vb := BitVec.ofNat 64 off) rfl rfl
    (head_wp_load (addr := p + BitVec.ofNat 64 off) rfl (hdr_load_of_slice hoff hslice hm) hk)
private theorem wp_outerSt_hdr {h h' : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At p) ⋆ R) m) (hk : ∀ m', (Eq (h'.At p) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (outerSt i64 p (BitVec.ofNat 64 off) v k) m := by
  dsimp only [outerSt, cLet, cSt]
  refine head_wp_add (va := p) (vb := BitVec.ofNat 64 off) rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [bytes_slice p h.toBytes off 8 hlen hfit, sep_assoc] at hm1
  have hsliceLen : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hlen)
  refine ⟨⟨_, Mem.loadInt_sep _ _ 8 _ m hm1 hsliceLen (by decide)⟩, hk _ ?_⟩
  show (bytes p h'.toBytes ⋆ R) _
  unfold storeMem; dsimp only [toBits, i64, Ty.bytes, Ty.size]
  rw [show (64 + 7) / 8 = 8 from rfl, show 8 * 8 = 64 from rfl, BitVec.setWidth_eq, ← hupd,
    bytes_slice_replace p h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
      (Int.toBytes_length _ _) hfit, sep_assoc]
  exact Mem.storeInt_sep (p + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8) _ m
    ⟨hm1, hsliceLen⟩ v.val.toInt
private theorem wp_nLd32_eq {a i : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {idx : Nat} {k : Val i32 → Expr Val Cont [i64]} (hm : (array (t := i32) a xs ⋆ R) m)
    (hidx : i.toNat = idx) (hi : idx < xs.length) (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (nLd32 (.var a) (.var i) k) m :=
  head_wp_mul (va := i) (vb := 4#64) rfl rfl <|
    head_wp_add (va := a) (vb := i * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide)
      (show a + i * 4#64 = a + BitVec.ofNat 64 (i32.bytes * idx) by rw [bv64_mul4_eq, hidx])
      hi hm hk
private theorem jnz_ult64 {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : ¬ va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (outerCmp64 .ult (.var va) (.var vb) fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ult (va := va) (vb := vb) rfl rfl <| head_wp_jnz (vc := va.ult vb) rfl
    (fun ht => hT (BitVec.ult_iff_toNat_lt.mp ht))
    (fun hf => hF fun hlt => absurd (BitVec.ult_iff_toNat_lt.mpr hlt) (by rw [hf]; decide))
private theorem jnz_uge64 {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (outerCmp64 .uge (.var va) (.var vb) fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_uge (va := va) (vb := vb) rfl rfl <| head_wp_jnz (vc := vb.ule va) rfl
    (fun ht => hT (BitVec.ule_iff_toNat_le.mp ht))
    (fun hf => hF (Nat.lt_of_not_le fun hle =>
      absurd (BitVec.ule_iff_toNat_le.mpr hle) (by rw [hf]; decide)))
private theorem jnz_eq64 {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (outerCmp64 .eq (.var va) (.imm vb) fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_eq (va := va) (vb := vb) rfl rfl <| head_wp_jnz (vc := va == vb) rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem jnz_ne64 {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (outerCmp64 .ne (.var va) (.imm vb) fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ne (va := va) (vb := vb) rfl rfl <| head_wp_jnz (vc := va != vb) rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem jnz_ne32 {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (cLet (.cmp .ne i32 .bool (by decide)) (.var va, .imm vb, ()) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne (va := va) (vb := vb) rfl rfl <| head_wp_jnz (vc := va != vb) rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
end HeadKit
private theorem inner_large_p_facts {p end_v : BitVec 64} {wcap : Nat} (hwc : wcap < 2 *
    dimacsBound) (hp_lt2 : p.toNat + 2 ≤ end_v.toNat) (hend : end_v.toNat ≤ wcap) : (p + 1#64).toNat
    = p.toNat + 1 ∧ (p + 2#64).toNat = p.toNat + 2 ∧ (p + 2#64 + 1#64).toNat = p.toNat + 3 ∧ p.toNat
    + 1 < wcap ∧ end_v.toNat - p.toNat = (end_v.toNat - p.toNat - 2) + 2 := by
  have hwc31 : wcap < 2 ^ 31 := Nat.lt_trans hwc (by decide)
  have hp2_w : p.toNat + 2 ≤ wcap := Nat.le_trans hp_lt2 hend
  have hp1_w : p.toNat + 1 < wcap := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hp2_w
  have hp2 := bv64_add2_toNat (a := p) (Nat.lt_of_le_of_lt hp2_w (Nat.lt_trans hwc31 (by decide)))
  refine ⟨bv64_add1_toNat (Nat.lt_trans hp1_w (Nat.lt_trans hwc31 (by decide))), hp2, ?_, hp1_w,
    (Nat.sub_add_cancel (Nat.le_sub_of_add_le' hp_lt2)).symm⟩
  rw [BitVec.toNat_add, hp2, show (1#64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ hp2_w)
      (Nat.lt_trans (Nat.succ_lt_succ hwc31) (by decide)))]
private theorem inner_large_cref_facts {cref cref0 : BitVec 32} {csz ac : Nat} (hac : ac < 2 *
    dimacsBound) (heq : cref = cref0) (hcsz3 : 3 ≤ csz) (hfit : cref0.toNat + 3 + csz ≤ ac) :
    (cref.setWidth 64).toNat = cref0.toNat ∧ cref0.toNat < ac ∧ (cref.setWidth 64 + 3#64).toNat =
    cref0.toNat + 3 ∧ cref0.toNat + 3 < ac ∧ (cref.setWidth 64 + 3#64 + 1#64).toNat = cref0.toNat +
    4 ∧ cref0.toNat + 4 < ac ∧ 0 < csz ∧ 1 < csz := by
  subst heq; have hac31 : ac < 2 ^ 31 := Nat.lt_trans hac (by decide)
  have h3 : cref.toNat + 3 + 3 ≤ ac := Nat.le_trans (Nat.add_le_add_left hcsz3 _) hfit
  have hlt4 : cref.toNat + 4 < ac :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 6) _) h3
  have hlt3 : cref.toNat + 3 < ac := Nat.lt_trans (Nat.lt_succ_self _) hlt4
  have hlt0 : cref.toNat < ac := Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hlt3
  have hc64 : (cref.setWidth 64).toNat = cref.toNat := Common.bv32_setWidth64_toNat cref
  have hcb : (cref.setWidth 64 + 3#64).toNat = cref.toNat + 3 := by
    rw [BitVec.toNat_add, hc64, show (3#64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hlt3 (Nat.lt_trans hac31 (by decide)))]
  have hcb1 : (cref.setWidth 64 + 3#64 + 1#64).toNat = cref.toNat + 4 := by
    rw [BitVec.toNat_add, hcb, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hlt4 (Nat.lt_trans hac31 (by decide)))]
  exact ⟨hc64, hlt0, hcb, hlt3, hcb1, hlt4, Nat.lt_of_lt_of_le (by decide) hcsz3,
    Nat.lt_of_lt_of_le (by decide) hcsz3⟩
private theorem watchSlice_bin_blk {F_cur : List (List Nat)} {cv al p e : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32}
    (hrem : WatchSliceOk F_cur cv al ar wstk lit p (e - p)) (hp_lt : p < e)
    (hw0 : wstk[p]? = some w0) (hbin : w0 &&& pwBinFlag ≠ 0#32) :
    (w0 &&& 2147483647#32).toNat < 2 * cv := by
  generalize hrl : e - p = rl at hrem
  cases hrem with
  | empty => exact absurd (Nat.sub_pos_of_lt hp_lt) (by rw [hrl]; decide)
  | bin hw0' _ _ hlt _ _ => rw [hw0, Option.some.injEq] at hw0'; subst hw0'; exact hlt
  | large hw0' _ hfl _ _ _ => rw [hw0, Option.some.injEq] at hw0'; subst hw0'; exact absurd hfl hbin
private theorem watchSlice_large_info {F_cur : List (List Nat)} {cv al p e : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32}
    (hrem : WatchSliceOk F_cur cv al ar wstk lit p (e - p)) (hp_lt : p < e)
    (hw0 : wstk[p]? = some w0) (hfl : w0 &&& pwBinFlag = 0#32) :
    p + 2 ≤ e ∧ ∀ cref0, wstk[p + 1]? = some cref0 → cref0.toNat ∈ arenaClauseRefs ar al := by
  generalize hrl : e - p = rl at hrem
  cases hrem with
  | empty => exact absurd (Nat.sub_pos_of_lt hp_lt) (by rw [hrl]; decide)
  | bin hw0' hbin _ _ _ _ => rw [hw0, Option.some.injEq] at hw0'; subst hw0'; exact absurd hfl hbin
  | large _ hw1 _ _ hmem _ =>
    exact ⟨by have hle : p ≤ e := Nat.le_of_lt (Nat.lt_of_sub_pos (hrl ▸ Nat.succ_pos _))
              rw [← Nat.add_sub_of_le hle, hrl]
              exact Nat.add_le_add_left (Nat.le_add_left 2 _) p,
      fun _ h1 => by rw [h1, Option.some.injEq] at hw1; exact hw1 ▸ hmem⟩
private theorem arrSet_ld32 {hMem h : FullHdr} {hp ptr : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {tag : ArrayFieldTag} {xs : List (BitVec 32)}
    (htag : tag ∈ propSearchArrs) (harr : arrAtom h tag vs = array (t := i32) ptr xs)
    (hm : (Eq (hMem.At hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) (idx : BitVec 64)
    (hlt : idx.toNat < xs.length) :
    loadVal m i32 (ptr + idx * 4#64) = some (xs[idx.toNat]'hlt) := by
  have h1 := hm; rw [ArrSet.extract htag, harr] at h1
  rw [bv64_mul4_eq]; exact loadVal_array (by decide) hlt (prop_sep4_extract h1)
section InnerBridge
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem lookaheadClausePrefetchExpr_wp {arenaPtr wstkPtr p end_v : BitVec 64}
    {wstk : List (BitVec 32)} (hend : end_v.toNat ≤ wstk.length) (hp2_n : (p + 2#64).toNat =
    p.toNat + 2) (hp3_n : (p + 2#64 + 1#64).toNat = p.toNat + 3) (hwstk_ld : ∀ (idx : BitVec 64)
    (hlt : idx.toNat < wstk.length), loadVal m i32 (wstkPtr + idx * 4#64) = some
    (wstk[idx.toNat]'hlt)) {k : Expr Val Cont [i64]} (hk : wp Γ Q X k m) : wp Γ Q X
    (lookaheadClausePrefetchExpr arenaPtr wstkPtr (p + 2#64) end_v k) m := by
  dsimp only [lookaheadClausePrefetchExpr, nLd32, wp, cLet, cLd, Op.wp, OpCode.wp, vals, Arg.val,
    lift1, lift2, liftCmp, CmpOp.evalBits, i64, i32, Ty.hasFloat]
  intro Jpf hClPf; refine ⟨fun hlt => ?_, fun _ => hClPf.1 () m hk⟩
  have hp3_lt : p.toNat + 3 < end_v.toNat :=
    hp3_n ▸ BitVec.ult_iff_toNat_lt.mp hlt
  have h2_lt : (p + 2#64).toNat < wstk.length :=
    hp2_n.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) hp3_lt) hend
  exact ⟨_, hwstk_ld (p + 2#64) h2_lt, fun Jpf2 hClPf2 =>
    ⟨fun _ => ⟨_, hwstk_ld (p + 2#64 + 1#64) (hp3_n.symm ▸ Nat.lt_of_lt_of_le hp3_lt hend),
      hClPf2.1 () m (hClPf.1 () m hk)⟩, fun _ => hClPf2.1 () m (hClPf.1 () m hk)⟩⟩
private theorem wp_innerReplDelOvf {ar delPtr dlim : BitVec 64} {other repl notLit32 cref : BitVec
    32} {ri di : BitVec 64} {kS kR : BitVec 64 → Expr Val Cont [i64]} {kOvf : Expr Val Cont [i64]}
    (h : wp Γ Q X (innerReplDelOvfExpr ar delPtr dlim other repl notLit32 cref (cref.setWidth 64 +
    3#64) ri di kS kOvf) m) (hk : ∀ d m', wp Γ Q X (kS d) m' → wp Γ Q X (kR d) m') : wp Γ Q X
    (innerReplDelOvfNewExpr (ar + (cref.setWidth 64 + 3#64) * 4#64) delPtr dlim other repl notLit32
    cref ri di kR kOvf) m := by
  dsimp only [innerReplDelOvfExpr, innerReplDelOvfNewExpr, outerCmp64] at h ⊢
  exact wp_let h fun _ h => wp_jnz h (fun _ ht => wp_clitsSwap ht fun _ h3 =>
    wp_st32 h3 fun _ h3 => wp_let h3 fun _ h3 => wp_st32 h3 fun _ h3 => wp_let h3 fun _ h3 =>
      wp_st32 h3 fun _ h3 => wp_let h3 fun _ h3 => hk _ _ h3) (fun _ hf => hf)
private theorem wp_innerNoRepl {dynProb hasIgnoreCheck stopOnConfl : Bool}
    {ignoreArg : Arg Val i64} {ctx : PropStaticCtx} {wstkPtr : BitVec 64} {ov : BitVec 8}
    {w0 other notLit32 cref : BitVec 32} {csz64 : BitVec 64} {nl_lvl : BitVec 32}
    {st : PropInnerState} {p2 : BitVec 64} {jS jR : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConfl : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]} (h : wp Γ Q X
    (innerNoReplExpr dynProb hasIgnoreCheck stopOnConfl ignoreArg ctx wstkPtr ov w0 other notLit32
    cref (cref.setWidth 64 + 3#64) csz64 nl_lvl st p2 jS kConfl) m) (hj : ∀ b m', jS b m' → jR b
    m') (hpf : ∀ b m', jS b m' → (∃ v : BitVec 32, loadVal m' i32 (ctx.wvecPtr +
    ((other ^^^ 1#32).setWidth 64 <<< 1) * 4#64) = some v) ∧ jR b m') : wp Γ Q X (innerNoReplNewExpr
    dynProb hasIgnoreCheck stopOnConfl ignoreArg ctx wstkPtr ov w0 other notLit32 cref
    (ctx.arenaPtr + (cref.setWidth 64 + 3#64) * 4#64) csz64 nl_lvl st p2 jR kConfl) m := by
  have hBody : ∀ {q2 m2}, wp Γ Q X (innerNoReplBodyExpr dynProb stopOnConfl ctx ov other notLit32
      cref (cref.setWidth 64 + 3#64) csz64 nl_lvl st p2 q2 jS kConfl) m2 → wp Γ Q X
      (innerNoReplBodyNewExpr dynProb stopOnConfl ctx wstkPtr ov other notLit32 cref
      (ctx.arenaPtr + (cref.setWidth 64 + 3#64) * 4#64) csz64 nl_lvl st p2 q2 jR kConfl) m2 :=
    fun hB => by
      dsimp only [innerNoReplBodyExpr, innerNoReplBodyNewExpr] at hB ⊢
      refine wp_nSgn0 hB fun _ hB => wp_jnz hB (fun _ ht => ?_) (fun _ hf => wp_let hf fun _ hf =>
        wp_maxLvlExact hf fun _ _ hA => wp_assignCore hA fun _ _ _ _ hJ =>
          let hp := hpf _ _ hJ; wp_unitAssignPrefetch hp.1 hp.2)
      cases stopOnConfl <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
      · exact hj _ _ ht
      · exact ht
  dsimp only [innerNoReplExpr, innerNoReplNewExpr] at h ⊢
  refine wp_st32 h fun _ h => wp_let h fun _ h => wp_st32 h fun _ h => wp_let h fun _ hf1 => ?_
  cases hasIgnoreCheck
  · exact hBody hf1
  · exact wp_let hf1 fun _ hf1 => wp_let hf1 fun _ hf1 =>
      wp_jnz hf1 (fun _ ht => hj _ _ ht) (fun _ hf => hBody hf)
private theorem wp_innerLargeStep_bridge {dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool}
    {ignoreArg : Arg Val i64} {ctx : PropStaticCtx} {wstkPtr ed : BitVec 64}
    {notLit32 w0 nl_lvl : BitVec 32} {st : PropInnerState} {wstk : List (BitVec 32)}
    {jS jR : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConfl : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    {kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]} (hend : ed.toNat ≤ wstk.length) (hp2_n : (st.p + 2#64).toNat = st.p.toNat
    + 2) (hp3_n : (st.p + 2#64 + 1#64).toNat = st.p.toNat + 3) (hwstk_ld : ∀ (idx : BitVec 64)
    (hlt : idx.toNat < wstk.length), loadVal m i32 (wstkPtr + idx * 4#64) = some
    (wstk[idx.toNat]'hlt)) (h : wp Γ Q X (innerLargeStepExpr dynProb hasReplSelf hasIgnoreCheck
    stopOnConfl ignoreArg ctx wstkPtr notLit32 w0 nl_lvl st jS kConfl kOvf) m) (hj : ∀ b m', jS b m'
    → jR b m') (hpf : ∀ cref hdrW l0 l1, loadVal m i32 (wstkPtr + (st.p + 1#64) * 4#64) = some cref
    → loadVal m i32 (ctx.arenaPtr + cref.setWidth 64 * 4#64) = some hdrW → (hdrW &&& 524288#32) =
    0#32 → loadVal m i32 (ctx.arenaPtr + (cref.setWidth 64 + 3#64) * 4#64) = some l0 → loadVal m i32
    (ctx.arenaPtr + (cref.setWidth 64 + 3#64 + 1#64) * 4#64) = some l1 → ∀ b m', jS b m' → (∃ v :
    BitVec 32, loadVal m' i32 (ctx.wvecPtr + (((l0 ^^^ l1 ^^^ notLit32) ^^^ 1#32).setWidth 64 <<< 1)
    * 4#64) = some v) ∧ jR b m') : wp Γ Q X (innerLargeStepNewExpr dynProb hasReplSelf
    hasIgnoreCheck stopOnConfl ignoreArg ctx wstkPtr ed notLit32 w0 nl_lvl st jR kConfl kOvf) m :=
    by
  dsimp only [innerLargeStepExpr, innerLargeStepNewExpr] at h ⊢
  refine wp_ld32 (b := wstkPtr) (idx := st.p + 1#64) h fun cref hcr h =>
    wp_nLd8 (b := ctx.valsPtr) (lit := .var w0) h fun _ h => wp_nSgn0 h fun _ h =>
    wp_jnz h (fun _ ht => wp_innerStorePairCont ht hj) (fun _ hf =>
      lookaheadClausePrefetchExpr_wp hend hp2_n hp3_n hwstk_ld <|
      wp_ld32 (b := ctx.arenaPtr) (idx := cref.setWidth 64) hf fun hdrW hhdr hf =>
      wp_jnz (c := .var (hdrW &&& 524288#32 != 0#32)) hf (fun _ ht => hj _ _ ht) fun hng hng0 => ?_)
  have hng_w : (hdrW &&& 524288#32) = 0#32 := bne_eq_false_iff_eq.mp hng
  dsimp only [innerLargeNonGarbExpr] at hng0 ⊢
  obtain ⟨l0, hl0, hng0⟩ := hng0
  refine ⟨l0, by change loadVal m i32 (_ + 0#64 * 4#64) = some l0
                 rw [show 0#64 * 4#64 = 0#64 by decide, BitVec.add_zero]; exact hl0, ?_⟩
  refine wp_clits_ld32 (ar := ctx.arenaPtr) (cref := cref) (r := .imm 1) hng0 fun l1 hl1 hng0 =>
    wp_nLd8 (b := ctx.valsPtr) (lit := .var (l0 ^^^ l1 ^^^ notLit32)) hng0 fun _ hng0 =>
    wp_nSgn0 hng0 fun _ hng0 =>
    wp_jnz hng0 (fun _ ht => wp_innerStorePairCont ht hj) fun _ hsc0 => ?_
  dsimp only [innerLargeScanExpr] at hsc0 ⊢
  exact wp_let hsc0 fun _ hsc0 => wp_let hsc0 fun _ hsc0 => wp_ld32 hsc0 fun _ _ hsc0 =>
    wp_let hsc0 fun _ hsc0 => wp_let hsc0 fun _ hsc0 => wp_let hsc0 fun _ hsc0 =>
    wp_ld32 hsc0 fun _ _ hsc0 => wp_let hsc0 fun _ hsc0 =>
    wp_innerScanWrap hsc0 (fun ri repl _ hf1 => wp_let hf1 fun _ hf1 => wp_let hf1 fun _ hf1 =>
      wp_let hf1 fun _ hf1 => wp_let hf1 fun _ hf1 => wp_let hf1 fun _ hf1 =>
      wp_let hf1 fun _ hf1 => wp_cSt hf1 fun hf1 => by
        dsimp only [innerReplDelExpr, innerReplDelNewExpr] at hf1 ⊢
        cases hasReplSelf
        · rw [ite_eq_right (by decide)] at hf1 ⊢
          exact wp_innerReplDelOvf hf1 fun _ _ hJ => hj _ _ hJ
        · rw [ite_eq_left rfl] at hf1 ⊢
          exact wp_group1 (fun _ _ => True) hf1 (fun _ hI => wp_let hI fun _ hI => wp_jnz hI
            (fun _ ht => wp_clitsSwap ht fun _ h3 => wp_st32 h3 fun _ h3 => wp_let h3 fun _ h3 =>
              wp_st32 h3 fun _ h3 => wp_let h3 fun _ h3 => h3 trivial)
            (fun _ hf => wp_innerReplDelOvf hf fun _ _ hJ => hJ trivial))
            (fun _ _ _ _ hb => hj _ _ hb))
      (fun _ hf1 => wp_innerNoRepl hf1 hj (hpf cref hdrW l0 l1 hcr hhdr hng_w hl0 hl1))
private theorem innerLargeStepNewExpr_wp {hasIgnoreCheck : Bool} {ignoreVal : BitVec 64}
    {ignoreArg : Arg Val i64} {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {hSlice : FullHdr} {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals}
    {wstkPtr end_v : BitVec 64} {notLit32 w0 nl_lvl : BitVec 32} {off : Nat} {st : PropInnerState}
    {R : Mem 64 → Prop} {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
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
  have hws_info := watchSlice_large_info inv.split_w.rem_slice hp_lt hp0 hfl
  have hwstk_ld := arrSet_ld32 (tag := .watch_stk) (by decide)
    (by rw [arrAtom_eq_array]; dsimp only [ArrayFieldTag.ptr, ArrVals.get]; rw [← hwstk]; rfl) hm
  have har_ld := arrSet_ld32 (tag := .arena) (by decide)
    (by rw [arrAtom_eq_array]; dsimp only [ArrayFieldTag.ptr, ArrVals.get]
        rw [← inv.ctx_valid.2.2.2.2.2.2.2.1]; rfl) hm
  let jLp' : Cont [i64, i64, i64, i64, i64, i64, i64] := fun proj m' => (∀ l : BitVec 32, l.toNat <
    2 * h.cur_vars.toNat → ∃ v : BitVec 32, loadVal m' i32 (ctx.wvecPtr + ((l ^^^ 1#32).setWidth 64
    <<< 1) * 4#64) = some v) ∧ jLp proj m'
  have hold := innerLargeStepExpr_wp (jLp := jLp') hDeact inv hwstk hp_lt hp0 hfl hnl_lvl hign_arg
    hign_mode hno_ign hm (fun _ _ _ _ _ inv' hc0 hc1 hmeas hm' => ⟨fun l hl => wvec_load_of_arrSet
      inv'.ctx_valid.2.2.2.2.2.2.1 inv'.lens inv'.bounds.dense.max_vars_lt
      inv'.bounds.dense.cur_vars_le (inv'.hdr_sync.2.1.trans inv.hdr_sync.2.1.symm ▸ hl) hm',
      hk_loop _ _ _ _ _ inv' hc0 hc1 hmeas hm'⟩) hk_confl hk_ovf
  obtain ⟨hp1_n, hp2_n, hp3_n, hp1_wcap, hsub2_eq⟩ :=
    inner_large_p_facts inv.bounds.dense.wcap_lt hws_info.1 (Nat.le_trans hend_le hwl_le)
  have hp1_lt_w : st.p.toNat + 1 < vs.watch_stk.length := hwlen.symm ▸ hp1_wcap
  let cref0 := vs.watch_stk[st.p.toNat + 1]'hp1_lt_w
  have hp1 : vs.watch_stk[st.p.toNat + 1]? = some cref0 := List.getElem?_eq_getElem hp1_lt_w
  have hcref_ref := hws_info.2 cref0 hp1
  have hpair_prop := inv.split_pairs.2 (w0, cref0) (List.mem_append_right _ (by
    rw [hsub2_eq, arenaWatchLargePairs]
    simp [hp0, hp1, show (w0 &&& 0x80000000#32) = 0#32 from hfl]))
  refine wp_innerLargeStep_bridge (hwlen.symm ▸ Nat.le_trans hend_le hwl_le) hp2_n hp3_n hwstk_ld
    hold (fun _ _ h => h.2) fun cref hdrWord l0 l1 hld_cr hld_hdr hng_w hld_l0 hld_l1 _ _ hJ => ?_
  have hcref_eq : cref = cref0 := by
    have heq := Option.some.inj (hld_cr.symm.trans (hwstk_ld (st.p + 1#64) (hp1_n.symm ▸ hp1_lt_w)))
    dsimp only [cref0]; rw [heq]; congr 1
  have hwf := inv.nw.arena.refs_wf cref0.toNat hcref_ref
  have hfit : cref0.toNat + 3 + arenaClauseSize vs.arena cref0.toNat ≤ vs.arena.length :=
    harlen.symm ▸ Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hal_le
  obtain ⟨hcr64_n, hcr_lt_ar, hcb_n, hcb_lt_ar, hcb1_n, hcb1_lt_ar, hcsz0, hcsz1⟩ :=
    inner_large_cref_facts (harlen.symm ▸ inv.bounds.dense.arena_cap_lt) hcref_eq hwf.2.1 hfit
  have hng_ar : arenaClauseGarb vs.arena cref0.toNat = false := by
    have heq := Option.some.inj (hld_hdr.symm.trans (har_ld (cref.setWidth 64)
      (hcr64_n.symm ▸ hcr_lt_ar)))
    have h2 : vs.arena[cref0.toNat]?.getD 0#32 = hdrWord := by
      rw [heq, List.getElem?_eq_getElem hcr_lt_ar, Option.getD_some]; congr 1; exact hcr64_n.symm
    simp [arenaClauseGarb, arenaHdr, h2, hng_w]
  have hoth_lt : (l0 ^^^ l1 ^^^ notLit32).toNat < 2 * h.cur_vars.toNat := by
    have hl0_eq : l0 = vs.arena[cref0.toNat + 3]?.getD 0#32 := by
      rw [Option.some.inj (hld_l0.symm.trans (har_ld (cref.setWidth 64 + 3#64)
        (hcb_n.symm ▸ hcb_lt_ar))), List.getElem?_eq_getElem hcb_lt_ar, Option.getD_some]; congr 1
    have hl1_eq : l1 = vs.arena[cref0.toNat + 4]?.getD 0#32 := by
      rw [Option.some.inj (hld_l1.symm.trans (har_ld (cref.setWidth 64 + 3#64 + 1#64)
        (hcb1_n.symm ▸ hcb1_lt_ar))), List.getElem?_eq_getElem hcb1_lt_ar, Option.getD_some]
      congr 1
    have hlt0 := hl0_eq ▸ inv.nw.arena.lits_lt cref0.toNat hcref_ref hng_ar _
      (arena_lit_mem (r := 0) hcsz0 hfit)
    have hlt1 := hl1_eq ▸ inv.nw.arena.lits_lt cref0.toNat hcref_ref hng_ar _
      (arena_lit_mem (r := 1) hcsz1 hfit)
    have hng' : arenaClauseGarb vs.arena cref0.toNat = false := hng_ar
    exact (hpair_prop.2.2 rfl (by simp only [arenaClauseGarb, arenaHdr] at hng'; simp [hng'])).elim
      (fun h3 => by
        have h : l0 = notLit32 := BitVec.eq_of_toNat_eq (by rw [hl0_eq, h3])
        rw [h, BitVec.xor_comm notLit32 l1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        exact hlt1)
      (fun h4 => by
        have h : l1 = notLit32 := BitVec.eq_of_toNat_eq (by rw [hl1_eq, h4])
        rw [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]; exact hlt0)
  exact ⟨hJ.1 _ hoth_lt, hJ.2⟩
private theorem inner_end_eq_off_add {e off sz : Nat} (hsz : e - off = sz) (hpos : 0 < e - off) :
    e = off + sz := by
  rw [← hsz, Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_sub_pos hpos))]
private theorem inner_loop_dispatch_wp {wstkPtr p end_v : BitVec 64} {wstk : List (BitVec 32)}
    {R_w : Mem 64 → Prop} (E_bin E_lg : BitVec 32 → Expr Val Cont [i64])
    (E_end : Expr Val Cont [i64]) (hend_w : end_v.toNat ≤ wstk.length)
    (hm : (array (t := i32) wstkPtr wstk ⋆ R_w) m)
    (hBin : ∀ (hp_lt : p.toNat < end_v.toNat),
      let w0 := wstk[p.toNat]'(Nat.lt_of_lt_of_le hp_lt hend_w)
      w0 &&& pwBinFlag ≠ 0#32 → wp Γ Q X (E_bin w0) m)
    (hLg : ∀ (hp_lt : p.toNat < end_v.toNat),
      let w0 := wstk[p.toNat]'(Nat.lt_of_lt_of_le hp_lt hend_w)
      w0 &&& pwBinFlag = 0#32 → wp Γ Q X (E_lg w0) m)
    (hEnd : ¬ p.toNat < end_v.toNat → wp Γ Q X E_end m) :
    wp Γ Q X (outerCmp64 .ult (.var p) (.var end_v) fun c => .jnz (.var c) (nLd32 (.var wstkPtr)
      (.var p) fun w0 => cLet (.and i32) (.var w0, .imm 2147483648, ()) fun bbit =>
      cLet (.cmp .ne i32 .bool (by decide)) (.var bbit.1, .imm 0, ()) fun isB =>
      .jnz (.var isB.1) (E_bin w0) (E_lg w0)) E_end) m :=
  jnz_ult64 (fun hp_lt => wp_nLd32_eq hm rfl (Nat.lt_of_lt_of_le hp_lt hend_w) <|
    head_wp_and (va := wstk[p.toNat]'(Nat.lt_of_lt_of_le hp_lt hend_w)) (vb := pwBinFlag) rfl rfl <|
    jnz_ne32 (hBin hp_lt) (hLg hp_lt)) hEnd
private def InnerLoopInv (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (hSlice hMem : FullHdr) (vs0 : ArrVals) (wstkPtr end_v : BitVec 64)
    (notLit32 nl_lvl : BitVec 32) (off p0 : Nat) (R : Mem 64 → Prop)
    (st : PropInnerState) (m' : Mem 64) : Prop :=
  ∃ hMem' h vs, PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v.toNat h vs st ∧
    hMem'.confl_lit0 = hMem.confl_lit0 ∧ hMem'.confl_lit1 = hMem.confl_lit1 ∧ p0 ≤ st.p.toNat ∧
    h.watch_stk = wstkPtr ∧ end_v.toNat = off + watchSize vs.watch_vec notLit32.toNat ∧
    nl_lvl = vs.level[notLit32.toNat / 2]?.getD 0#32 ∧
    (Eq (hMem'.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m'
private theorem wp_innerBinStep_new {dynProb stopOnConfl : Bool} {ctx : PropStaticCtx}
    {wstkPtr : BitVec 64} {notLit32 w0 nl_lvl : BitVec 32} {st : PropInnerState}
    {jS jR : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConfl : BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]} (h : wp Γ Q X
    (innerBinStepExpr dynProb stopOnConfl ctx wstkPtr notLit32 w0 nl_lvl st jS kConfl) m)
    (hj : ∀ b m', jS b m' → jR b m') (hpf : ∀ b m', jS b m' → (∃ v : BitVec 32, loadVal m' i32
      (ctx.wvecPtr + (((w0 &&& 2147483647#32) ^^^ 1#32).setWidth 64 <<< 1) * 4#64) = some v) ∧
      jR b m') :
    wp Γ Q X (innerBinStepNewExpr dynProb stopOnConfl ctx wstkPtr notLit32 w0 nl_lvl st jR
      kConfl) m := by
  dsimp only [innerBinStepExpr, innerBinStepNewExpr, nAdd64, nLd8, nSt32, nSgn0, nZext, outerSt,
    wp, cLet, cLd, cSt, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits,
    i64, i32, i8, Ty.hasFloat] at h ⊢
  obtain ⟨ov, hov, hok, hbr⟩ := h
  refine ⟨ov, hov, hok, fun ht => hj _ _ (hbr.1 ht), fun hf => ⟨fun ht2 => ?_, fun hf2 =>
    wp_assignCore ((hbr.2 hf).2 hf2) fun _ _ _ _ hJ =>
      let hp := hpf _ _ hJ; wp_unitAssignPrefetch hp.1 hp.2⟩⟩
  cases stopOnConfl; exact hj _ _ ((hbr.2 hf).1 ht2); exact (hbr.2 hf).1 ht2
end InnerBridge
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
    refine ⟨(congrArg FullHdrCfg.watch_stk inv'.cfg_eq).trans
      ((congrArg FullHdrCfg.watch_stk inv0.cfg_eq).symm.trans hwstk0.symm),
      inner_end_eq_off_add inv'.split_w.sz_eq.symm inv'.split_w.sz_pos, ?_⟩
    obtain ⟨k0, hk0_lt, hk0_eq⟩ := hnl_on_slice; have hpres' := inv'.trail_ext.level_pres k0 hk0_lt
    dsimp only at hpres'; rw [hk0_eq, nat_xor1_div2] at hpres'; rw [hnl_base, hpres']
  refine wp_while_state (ts := [i64, i64, i64, i64, i64, i64, i64]) PropInnerState.proj
    (PropInnerState.measure end_v.toNat)
    (InnerLoopInv mode F0 F_cur ctx hSlice hMem vs0 wstkPtr end_v notLit32 nl_lvl off st0.p.toNat R)
    (fun _ hjLp => (wp_jump _ _).mpr (hjLp st0 m ⟨hMem, h0, vsInit, inv0, rfl, rfl, Nat.le_refl _,
      hwstk0.symm, hend_eq, hnl_lvl, hm0⟩)) (fun jLp st m' hinv hjLp =>
      hinv.elim fun hMem' h1 => h1.elim fun h h2 => h2.elim fun vs hd => by
        have inv := hd.1; have hc0_m := hd.2.1; have hc1_m := hd.2.2.1
        have hp_ge0 := hd.2.2.2.1; have hwstk := hd.2.2.2.2.1
        have hend_s := hd.2.2.2.2.2.1; have hnl_s := hd.2.2.2.2.2.2.1
        have hm := hd.2.2.2.2.2.2.2
        have hwlen : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
        have hend_w : end_v.toNat ≤ vs.watch_stk.length := hwlen.symm ▸
          Nat.le_trans (SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt)
            inv.bounds.dense.wlen_le
        have hstep_cont : ∀ hMem'' h' vs' st' m'', PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem''
            notLit32 off end_v.toNat h' vs' st' → hMem''.confl_lit0 = hMem'.confl_lit0 →
            hMem''.confl_lit1 = hMem'.confl_lit1 → st'.measure end_v.toNat <
            st.measure end_v.toNat → (Eq (hMem''.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m''
            → jLp st'.proj m'' := fun hMem'' h' vs' st' m'' inv' hc0' hc1' hmeas hm'' =>
          have haux := step_inv_aux inv'
          hjLp st' m'' hmeas ⟨hMem'', h', vs', inv', hc0'.trans hc0_m, hc1'.trans hc1_m,
            Nat.le_trans hp_ge0 (Nat.le_of_lt (Nat.lt_of_not_le fun h =>
              Nat.not_lt.mpr (Nat.sub_le_sub_left h end_v.toNat) hmeas)),
            haux.1, haux.2.1, haux.2.2, hm''⟩
        have hm_w : (array (t := i32) wstkPtr vs.watch_stk ⋆
            (Eq (hMem'.At ctx.hp) ⋆ ArrSet h (propSearchArrs.erase .watch_stk) vs ⋆ R)) m' := by
          have h1 := hm; rw [ArrSet.extract (a := .watch_stk) (by decide), arrAtom_eq_array] at h1
          dsimp only [ArrayFieldTag.ptr] at h1; rw [hwstk] at h1; exact prop_sep4_extract h1
        rw [Blocks.get_here]; dsimp only [PropInnerState.proj]
        refine inner_loop_dispatch_wp _ _ _ hend_w hm_w (fun hp_lt hbin => ?_)
          (fun hp_lt hfl => ?_) (fun hnp => hkEnd hMem' h vs st m' inv hc0_m hc1_m
            (BitVec.eq_of_toNat_eq (Nat.le_antisymm inv.split_w.p_le_end (Nat.not_lt.mp hnp))) hm)
        · let hp_w := Nat.lt_of_lt_of_le hp_lt hend_w; let w0 := vs.watch_stk[st.p.toNat]'hp_w
          have hw0 : vs.watch_stk[st.p.toNat]? = some w0 := List.getElem?_eq_getElem hp_w
          have hblk_lt := watchSlice_bin_blk inv.split_w.rem_slice hp_lt hw0 hbin
          let jLp' : Cont [i64, i64, i64, i64, i64, i64, i64] := fun proj m'' =>
            (∃ v : BitVec 32, loadVal m'' i32 (ctx.wvecPtr +
              (((w0 &&& 2147483647#32) ^^^ 1#32).setWidth 64 <<< 1) * 4#64) = some v) ∧
            jLp proj m''
          exact wp_innerBinStep_new (innerBinStepExpr_wp hDeact inv hwstk.symm hend_s hp_lt hw0
            hbin hnl_s hm (fun _ _ _ _ _ inv' hc0 hc1 hmeas hm'' => ⟨wvec_load_of_arrSet
              inv'.ctx_valid.2.2.2.2.2.2.1 inv'.lens inv'.bounds.dense.max_vars_lt
              inv'.bounds.dense.cur_vars_le
              (inv'.hdr_sync.2.1.trans inv.hdr_sync.2.1.symm ▸ hblk_lt) hm'',
              hstep_cont _ _ _ _ _ inv' hc0 hc1 hmeas hm''⟩)
            (fun hstop other hMem'' h' vs' p1 q1 m'' hce hp1 hq1 hend_w => hkConflBin hstop st other
              hMem'' h' vs' p1 q1 m'' hce hp1 hq1 (hp1.symm ▸ bv64_add1_toNat
                (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hp_lt) end_v.isLt) ▸
                Nat.le_trans hp_ge0 (Nat.le_succ _)) hend_w)) (fun _ _ h => h.2) (fun _ _ h => h)
        · let hp_w := Nat.lt_of_lt_of_le hp_lt hend_w; let w0 := vs.watch_stk[st.p.toNat]'hp_w
          have hp0 : vs.watch_stk[st.p.toNat]? = some w0 := List.getElem?_eq_getElem hp_w
          have hp_lt2_lp := (watchSlice_large_info inv.split_w.rem_slice hp_lt hp0 hfl).1
          exact innerLargeStepNewExpr_wp hDeact inv hwstk.symm hp_lt hp0 hfl hnl_s hign_arg
            hign_mode hno_ign hm hstep_cont (fun hMem'' h' vs' m'' hstop hce hend_w =>
              hkConflLarge hstop st hMem'' h' vs' m'' hce (bv64_add2_toNat
                (Nat.lt_of_le_of_lt hp_lt2_lp end_v.isLt) ▸ Nat.le_trans hp_ge0 (Nat.le_add_right _
                2)) hend_w)
            (fun tk2 other repl cref ri vs' m'' hox =>
              hkOvf hMem' h vs' st tk2 w0 other repl cref ri m'' hp_ge0 hp_lt2_lp hox hc0_m hc1_m))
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
    (fun _ f => f trivial)) fun _ _ _ _ hb7 => wp_jnz hb7 (fun _ ht7 =>
    wp_clitsSwap (ar := ctx.arenaPtr) (cref := cref) ht7 fun _ hJ => hJ) (fun _ hf7 => hf7))
    (fun _ hf => hf)
section TailBridge
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {ctx : PropStaticCtx} {wstkP : BitVec 64}
  {wcap mv : Nat} {del : List (BitVec 32)} {m : Mem 64}
private def TailMem (ctx : PropStaticCtx) (wstkP : BitVec 64) (wcap mv : Nat)
    (del : List (BitVec 32)) (m : Mem 64) : Prop :=
  ∃ (hM : FullHdr) (wstk wvec : List (BitVec 32)) (R' : Mem 64 → Prop),
    hM.wcap.toNat = wcap ∧ hM.wlen.toNat ≤ wcap ∧ wstk.length = wcap ∧ wvec.length = 4 * mv ∧
    (Eq (hM.At ctx.hp) ⋆ (array (t := i32) wstkP wstk ⋆ (array (t := i32) ctx.wvecPtr wvec ⋆
      (array (t := i32) ctx.delPtr del ⋆ R')))) m
private theorem tailMem_store_wstk {idx : BitVec 64} {v : BitVec 32}
    (ht : TailMem ctx wstkP wcap mv del m) (hidx : idx.toNat < wcap) :
    TailMem ctx wstkP wcap mv del (storeMem m i32 (wstkP + idx * 4#64) v) :=
  ht.elim fun hM h => h.elim fun wstk h => h.elim fun wvec h => h.elim fun R' h =>
    ⟨hM, wstk.set idx.toNat v, wvec, R', h.1, h.2.1, List.length_set.trans h.2.2.1, h.2.2.2.1,
      sep_focus2 (bv64_mul4_eq idx ▸ (store_array (t := i32) (i := idx.toNat) v (by decide)
        (h.2.2.1.symm ▸ hidx) (sep_focus2 h.2.2.2.2)).2)⟩
private theorem tailMem_store_wvec {idx : BitVec 64} {v : BitVec 32}
    (ht : TailMem ctx wstkP wcap mv del m) (hidx : idx.toNat < 4 * mv) :
    TailMem ctx wstkP wcap mv del (storeMem m i32 (ctx.wvecPtr + idx * 4#64) v) :=
  ht.elim fun hM h => h.elim fun wstk h => h.elim fun wvec h => h.elim fun R' h =>
    ⟨hM, wstk, wvec.set idx.toNat v, R', h.1, h.2.1, h.2.2.1, List.length_set.trans h.2.2.2.1,
      sep_mono_r (fun _ => sep_focus2) (sep_focus2 (bv64_mul4_eq idx ▸ (store_array (t := i32)
        (i := idx.toNat) v (by decide) (h.2.2.2.1.symm ▸ hidx) (sep_focus3 h.2.2.2.2)).2))⟩
private theorem tailMem_store_wusable {v : BitVec 64} (ht : TailMem ctx wstkP wcap mv del m) :
    TailMem ctx wstkP wcap mv del (storeMem m i64 (ctx.hp + 464#64) v) :=
  ht.elim fun hM h => h.elim fun wstk h => h.elim fun wvec h => h.elim fun R' h => by
    have hbl := FullHdr.toBytes_length hM
    have hlen : 464 + 8 ≤ hM.toBytes.length := hbl.symm ▸ (by decide)
    have hfit : hM.toBytes.length ≤ 2 ^ 64 := hbl.symm ▸ (by decide)
    have hsp := bytes_slice ctx.hp hM.toBytes 464 8 hlen hfit; rw [FullHdr.slice_wusable hM] at hsp
    have hm0 : (bytes ctx.hp hM.toBytes ⋆ _) m := h.2.2.2.2; rw [hsp, sep_assoc] at hm0
    have hrp := bytes_slice_replace ctx.hp hM.toBytes (Int.toBytes 8 v.toInt) 464 8 hlen
      (Int.toBytes_length 8 v.toInt) hfit; rw [FullHdr.set_wusable_toBytes hM v] at hrp
    exact ⟨hM.set_wusable v, wstk, wvec, R', h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      by show (bytes ctx.hp (hM.set_wusable v).toBytes ⋆ _) _; rw [hrp, sep_assoc]
         exact (store_cell64 v hm0).2⟩
private theorem tailMem_ld_del {idx : BitVec 64} (ht : TailMem ctx wstkP wcap mv del m)
    (hidx : idx.toNat < del.length) :
    loadVal m i32 (ctx.delPtr + idx * 4#64) = some (del[idx.toNat]'hidx) :=
  ht.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
    bv64_mul4_eq idx ▸ loadVal_array (by decide) hidx
      (sep_focus2 (sep_mono_r (fun _ => sep_focus3) h.2.2.2.2))
private theorem tailMem_ld_wvec {idx : BitVec 64} (ht : TailMem ctx wstkP wcap mv del m)
    (hidx : idx.toNat < 4 * mv) :
    ∃ v : BitVec 32, loadVal m i32 (ctx.wvecPtr + idx * 4#64) = some v :=
  ht.elim fun _ h => h.elim fun _ h => h.elim fun wvec h => h.elim fun _ h =>
    ⟨wvec[idx.toNat]'(h.2.2.2.1.symm ▸ hidx),
      bv64_mul4_eq idx ▸ loadVal_array (by decide) (h.2.2.2.1.symm ▸ hidx) (sep_focus3 h.2.2.2.2)⟩
private theorem tail_flush_iter_facts {wl j di ridx : BitVec 64} {rw_ : BitVec 32} {dc : Nat}
    (hwc : wcap < 2 ^ 30) (hmv : mv < 2 ^ 30) (hdc : dc < 2 ^ 30) (hdi_bd : di.toNat ≤ 3 * dc)
    (hdi3 : di.toNat % 3 = 0) (hwl : wl.toNat ≤ wcap) (hj_lt : j.toNat < di.toNat)
    (hj3 : j.toNat % 3 = 0) (hrw_lt : rw_.toNat < 2 * mv) (hridx_n : ridx.toNat = 2 * rw_.toNat) :
    ridx.toNat < 4 * mv ∧ (ridx + 1#64).toNat = 2 * rw_.toNat + 1 ∧ (ridx + 1#64).toNat < 4 * mv ∧
    (wl + 1#64).toNat = wl.toNat + 1 ∧ (wl + 2#64).toNat = wl.toNat + 2 ∧
    (j + 3#64).toNat = j.toNat + 3 ∧ (j + 3#64).toNat ≤ di.toNat ∧ (j + 3#64).toNat % 3 = 0 := by
  have hr1_lt := mul2_add1_lt_mul4 hrw_lt (Nat.le_refl _)
  have hr1 : (ridx + 1#64).toNat = 2 * rw_.toNat + 1 := by
    rw [bv64_add1_toNat (hridx_n.symm ▸ Nat.lt_trans hr1_lt
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide)) (by decide))), hridx_n]
  have hwl64 : wl.toNat + 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hwl 2)
    (Nat.lt_trans (Nat.add_lt_add_right hwc 2) (by decide))
  have hj_3 : j.toNat + 3 ≤ di.toNat := by
    have h1 := div3_mul3_eq hj3; have h2 := div3_mul3_eq hdi3
    have hle := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left
      (show 3 * (j.toNat / 3) < 3 * (di.toNat / 3) by rw [h1, h2]; exact hj_lt)))
    rwa [Nat.mul_succ, h1, h2] at hle
  have hj3_n : (j + 3#64).toNat = j.toNat + 3 := by
    rw [BitVec.toNat_add, show (3#64).toNat = 3 from rfl, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans hj_3 hdi_bd) (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hdc (by decide))
        (by decide)))]
  exact ⟨hridx_n.symm ▸ Nat.lt_trans (Nat.lt_succ_self _) hr1_lt, hr1, hr1.symm ▸ hr1_lt,
    bv64_add1_toNat (Nat.lt_trans (Nat.lt_succ_self _) hwl64), bv64_add2_toNat hwl64, hj3_n,
    hj3_n.symm ▸ hj_3, by rw [hj3_n, Nat.add_mod, hj3, Nat.mod_self]⟩
private theorem tail_sent_facts {doff dsz wl : BitVec 64} (hwl : wl.toNat ≤ wcap)
    (hdo : doff.toNat < 2 ^ 32) (hds : dsz.toNat < 2 ^ 32)
    (hle : (doff + dsz + 2#64).ule wl = true) :
    (doff + dsz).toNat < wcap ∧ (doff + dsz + 1#64).toNat < wcap := by
  have hsum_lt : doff.toNat + dsz.toNat < 2 ^ 33 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add hdo hds) (by decide)
  have hsum : (doff + dsz).toNat = doff.toNat + dsz.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans hsum_lt (by decide))]
  have hsum1 : (doff + dsz + 1#64).toNat = doff.toNat + dsz.toNat + 1 := by
    rw [bv64_add1_toNat (hsum.symm ▸ Nat.lt_trans (Nat.add_lt_add_right hsum_lt 1) (by decide)),
      hsum]
  rw [BitVec.ule_iff_toNat_le, bv64_add2_toNat (hsum.symm ▸
    Nat.lt_trans (Nat.add_lt_add_right hsum_lt 2) (by decide)), hsum] at hle
  have hlt1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hle hwl)
  exact ⟨hsum.symm ▸ Nat.lt_trans (Nat.lt_succ_self _) hlt1, hsum1.symm ▸ hlt1⟩
private theorem tail_end_facts {wl wcapV : BitVec 64} (hwcapV : wcapV.toNat = wcap)
    (hwl1_n : (wl + 1#64).toNat = wl.toNat + 1) (hwl2_n : (wl + 2#64).toNat = wl.toNat + 2)
    (hle : (wl + 2#64).ule wcapV = true) :
    wl.toNat < wcap ∧ (wl + 1#64).toNat < wcap ∧ (wl + 2#64).toNat ≤ wcap := by
  rw [BitVec.ule_iff_toNat_le, hwcapV] at hle
  have hlt1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hwl2_n ▸ hle)
  exact ⟨Nat.lt_trans (Nat.lt_succ_self _) hlt1, hwl1_n.symm ▸ hlt1, hle⟩
private theorem lookaheadFlushPrefetchExpr_wp {j di : BitVec 64} (hmv : mv < 2 ^ 30)
    (hdi_le : di.toNat ≤ del.length) (hj3 : j.toNat % 3 = 0) (hj3_n : (j + 3#64).toNat = j.toNat +
    3) (hdel_ok : ∀ k, 3 * k < di.toNat → (del[3 * k]?.getD 0#32).toNat < 2 * mv)
    (htm6 : TailMem ctx wstkP wcap mv del m) {k : Expr Val Cont [i64]} (hk : wp Γ Q X k m) :
    wp Γ Q X (lookaheadFlushPrefetchExpr ctx.delPtr ctx.wvecPtr wstkP j di k) m := by
  dsimp only [lookaheadFlushPrefetchExpr, nLd32, wp, cLet, cLd, Op.wp, OpCode.wp, vals, Arg.val,
    lift1, lift2, liftCmp, CmpOp.evalBits, i64, Ty.hasFloat]
  intro Jp hClp; refine ⟨fun hltp => ?_, fun _ => hClp.1 () m hk⟩
  have hj3_lt : j.toNat + 3 < di.toNat := hj3_n ▸ BitVec.ult_iff_toNat_lt.mp hltp
  have hj3_del : (j + 3#64).toNat < del.length := hj3_n.symm ▸ Nat.lt_of_lt_of_le hj3_lt hdi_le
  let nrw := del[(j + 3#64).toNat]'hj3_del
  have hnrw_lt : nrw.toNat < 2 * mv := by
    have hmul : 3 * (j.toNat / 3 + 1) = (j + 3#64).toNat := by
      rw [Nat.mul_add, Nat.mul_one, div3_mul3_eq hj3, hj3_n]
    have h2 := hdel_ok (j.toNat / 3 + 1) (by rw [hmul, hj3_n]; exact hj3_lt)
    rwa [hmul, List.getElem?_eq_getElem hj3_del, Option.getD_some] at h2
  let nidx : BitVec 64 := nrw.setWidth 64 <<< (((1#32).signExtend 64).toNat % 64)
  have hnidx_n := bv64_shl1_u32_toNat nrw; have h1 := mul2_add1_lt_mul4 hnrw_lt (Nat.le_refl _)
  obtain ⟨no32, hno32⟩ := tailMem_ld_wvec htm6 (idx := nidx)
    (hnidx_n.symm ▸ Nat.lt_trans (Nat.lt_succ_self _) h1)
  obtain ⟨ns32, hns32⟩ := tailMem_ld_wvec htm6 (idx := nidx + 1#64) (by
    rw [bv64_add1_toNat (a := nidx) (hnidx_n.symm ▸ Nat.lt_trans h1
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide)) (by decide))), hnidx_n]; exact h1)
  exact ⟨nrw, tailMem_ld_del htm6 (idx := j + 3#64) hj3_del, no32, hno32, ns32, hns32,
    hClp.1 () m hk⟩
private theorem wp_compactSlice_tailMem {nl64 off p q ed : BitVec 64}
    {kS kR : Expr Val Cont [i64]} (hwc : wcap < 2 ^ 30) (hed : ed.toNat ≤ wcap)
    (hqp : q.toNat ≤ p.toNat) (hnl1 : (nl64 + 1#64).toNat < 4 * mv)
    (htm : TailMem ctx wstkP wcap mv del m)
    (h : wp Γ Q X (compactSliceExpr ctx wstkP nl64 off p q ed kS) m)
    (hk : ∀ m', TailMem ctx wstkP wcap mv del m' → wp Γ Q X kS m' → wp Γ Q X kR m') :
    wp Γ Q X (compactSliceExpr ctx wstkP nl64 off p q ed kR) m := by
  dsimp only [compactSliceExpr] at h ⊢
  refine wp_group1 (fun b m' => b.2.1.toNat ≤ b.1.toNat ∧ TailMem ctx wstkP wcap mv del m') h
    (fun _ hI => hI ⟨hqp, htm⟩) (fun _ b m1 ⟨hqp1, htm1⟩ hb1 => ?_)
  dsimp only [wp, cLet, cLd, cSt, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i64, Ty.hasFloat] at hb1 ⊢
  refine ⟨fun hlt => ?_, fun hf => ?_⟩
  · obtain ⟨v, hlv, hok, hJ⟩ := hb1.1 hlt
    have hp_w := Nat.lt_of_lt_of_le (BitVec.ult_iff_toNat_lt.mp hlt) hed
    have hp1_64 : b.1.toNat + 1 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hp_w) (Nat.lt_trans hwc (by decide))
    exact ⟨v, hlv, hok, hJ ⟨by
      change (b.2.1 + 1#64).toNat ≤ (b.1 + 1#64).toNat
      rw [bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_right hqp1 1) hp1_64),
        bv64_add1_toNat hp1_64]; exact Nat.add_le_add_right hqp1 1,
      tailMem_store_wstk htm1 (Nat.lt_of_le_of_lt hqp1 hp_w)⟩⟩
  · have hf1 := hb1.2 hf
    have htm2 := tailMem_store_wvec (v := (b.2.1 - off).setWidth 32) htm1 hnl1
    refine ⟨hf1.1, fun j3 hcl3 => ?_⟩
    have hI3 := hf1.2 (fun _ m' => TailMem ctx wstkP wcap mv del m' → j3.1 () m', ())
      ⟨fun _ m3 hb3 htm3 => hcl3.1 () m3 (hk m3 htm3 hb3), trivial⟩
    refine ⟨fun ht3 => ?_, fun hf3 => hI3.2 hf3 htm2⟩
    obtain ⟨wu0, hwu, hok, hfill⟩ := hI3.1 ht3
    refine ⟨wu0, hwu, hok, ?_⟩; dsimp only [fillSentinelExpr] at hfill ⊢
    refine wp_group1 (fun _ m' => TailMem ctx wstkP wcap mv del m')
      hfill (fun _ hI4 => hI4 (tailMem_store_wusable (v := wu0 + (ed - b.2.1)) htm2))
      fun _ b4 _ htm4 hb4 => ?_
    dsimp only [wp, cLet, cSt, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits,
      i64, Ty.hasFloat] at hb4 ⊢
    exact ⟨fun hlt4 => let ht4 := hb4.1 hlt4; ⟨ht4.1, ht4.2 (tailMem_store_wstk (idx := b4.1) htm4
      (Nat.lt_of_lt_of_le (BitVec.ult_iff_toNat_lt.mp hlt4) hed))⟩, fun hf4 => hb4.2 hf4 htm4⟩
private theorem wp_flushSentinel_tailMem {confl wl wu ridx doff dsz : BitVec 64} {ow cr : BitVec 32}
    {j7S j7R : Cont [i64, i64, i64, i64]} {j8S j8R : Cont []} (hwl : wl.toNat ≤ wcap)
    (hdo : doff.toNat < 2 ^ 32) (hds : dsz.toNat < 2 ^ 32) (hr1_lt : (ridx + 1#64).toNat < 4 * mv)
    (htm : TailMem ctx wstkP wcap mv del m)
    (h : wp Γ Q X (flushSentinelBranchExpr ctx wstkP confl wl wu ridx ow cr doff dsz j7S j8S) m)
    (hj7 : ∀ b m', b.2.2.1.toNat ≤ wcap → TailMem ctx wstkP wcap mv del m' → j7S b m' → j7R b m')
    (hj8 : j8S () m → j8R () m) :
    wp Γ Q X (flushSentinelBranchExpr ctx wstkP confl wl wu ridx ow cr doff dsz j7R j8R) m := by
  dsimp only [flushSentinelBranchExpr, wp, cLet, cLd, cSt, Op.wp, OpCode.wp, vals, Arg.val,
    lift1, lift2, liftCmp, CmpOp.evalBits, i64, i32, Ty.hasFloat] at h ⊢
  refine ⟨fun h1 => ⟨fun hle => ?_, fun hf => hj8 ((h.1 h1).2 hf)⟩, fun hf => hj8 (h.2 hf)⟩
  obtain ⟨s0, hs0, h2⟩ := (h.1 h1).1 hle
  refine ⟨s0, hs0, ⟨fun h3 => ?_, fun hf => hj8 (h2.2 hf)⟩⟩
  obtain ⟨s1, hs1, h4⟩ := h2.1 h3
  refine ⟨s1, hs1, ⟨fun h5 => ?_, fun hf => hj8 (h4.2 hf)⟩⟩
  have h6 := h4.1 h5; obtain ⟨hds_wc, hds1_wc⟩ := tail_sent_facts hwl hdo hds hle
  have htm3 := tailMem_store_wvec (v := (dsz + 2#64).setWidth 32)
    (tailMem_store_wstk (v := cr) (tailMem_store_wstk (v := ow) htm hds_wc) hds1_wc) hr1_lt
  refine ⟨h6.1, h6.2.1, h6.2.2.1, fun j9 hcl => ?_⟩
  have h9 := h6.2.2.2 (fun b m' => m' = _ → j9.1 b m', ())
    ⟨fun b m' hb hm' => hm'.symm ▸ hcl.1 b _ (hj7 _ _ hwl htm3 (hm' ▸ hb)), trivial⟩
  exact ⟨fun ht => h9.1 ht rfl, fun hf => h9.2 hf rfl⟩
private theorem wp_flushEnd_tailMem {confl wl wu wcapV ridx doff dsz : BitVec 64}
    {ow cr : BitVec 32} {j9S j9R : Cont [i64, i64, i64, i64]} {j10S j10R : Cont []}
    (hwcapV : wcapV.toNat = wcap) (hwl1_n : (wl + 1#64).toNat = wl.toNat + 1)
    (hwl2_n : (wl + 2#64).toNat = wl.toNat + 2) (hr1_lt : (ridx + 1#64).toNat < 4 * mv)
    (htm : TailMem ctx wstkP wcap mv del m)
    (h : wp Γ Q X (flushEndBranchExpr ctx wstkP confl wl wu wcapV ridx ow cr doff dsz j9S j10S) m)
    (hj9 : ∀ b m', b.2.2.1.toNat ≤ wcap → TailMem ctx wstkP wcap mv del m' → j9S b m' → j9R b m')
    (hj10 : j10S () m → j10R () m) :
    wp Γ Q X (flushEndBranchExpr ctx wstkP confl wl wu wcapV ridx ow cr doff dsz j9R j10R) m := by
  dsimp only [flushEndBranchExpr, wp, cLet, cSt, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
    liftCmp, CmpOp.evalBits, i64, Ty.hasFloat] at h ⊢
  refine ⟨fun h1 => ⟨fun h2 => ⟨fun hle => ?_, fun hf => hj10 (((h.1 h1).1 h2).2 hf)⟩,
    fun hf => hj10 ((h.1 h1).2 hf)⟩, fun hf => hj10 (h.2 hf)⟩
  have h3 := ((h.1 h1).1 h2).1 hle
  obtain ⟨hwl_lt, hwl1_lt, hwl2_le⟩ := tail_end_facts hwcapV hwl1_n hwl2_n hle
  exact ⟨h3.1, h3.2.1, h3.2.2.1, hj9 _ _ hwl2_le (tailMem_store_wvec (idx := ridx + 1#64)
    (v := (dsz + 2#64).setWidth 32) (tailMem_store_wstk (idx := wl + 1#64) (v := cr)
    (tailMem_store_wstk (idx := wl) (v := ow) htm hwl_lt) hwl1_lt) hr1_lt) h3.2.2.2⟩
private theorem wp_flushDelayedTail_new {di confl : BitVec 64} {dc : Nat}
    {kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]} (hwc : wcap < 2 ^ 30) (hmv : mv < 2 ^ 30)
    (hdc : dc < 2 ^ 30) (hdi_bd : di.toNat ≤ 3 * dc) (hdi3 : di.toNat % 3 = 0)
    (hdi_le : di.toNat ≤ del.length)
    (hdel_ok : ∀ k, 3 * k < di.toNat → (del[3 * k]?.getD 0#32).toNat < 2 * mv)
    (htm : TailMem ctx wstkP wcap mv del m)
    (h : wp Γ Q X (flushDelayedTailExpr ctx wstkP di confl kExit) m) :
    wp Γ Q X (flushDelayedTailNewExpr ctx wstkP di confl kExit) m := by
  dsimp only [flushDelayedTailExpr, flushDelayedTailNewExpr, outerCmp64] at h ⊢
  refine wp_let h fun _ h => wp_jnz h (fun _ ht4 => ?_) (fun _ hf4 => hf4)
  refine wp_ld64_hdr ht4 fun wcapV hlw_wc ht4 => wp_ld64_hdr ht4 fun wlen0 hlw_wl ht4 =>
    wp_ld64_hdr ht4 fun _ _ ht4 => wp_group1_init ht4 fun _ hI5 => ?_
  have ⟨hwcapV, hwlen0⟩ : wcapV.toNat = wcap ∧ wlen0.toNat ≤ wcap :=
    htm.elim fun hM h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
      ⟨(congrArg BitVec.toNat (Option.some.inj (hlw_wc.symm.trans (hdr_load_of_slice (off := 40)
        (by decide) (FullHdr.slice_wcap hM) h.2.2.2.2)))).trans h.1,
       (congrArg BitVec.toNat (Option.some.inj (hlw_wl.symm.trans (hdr_load_of_slice (off := 56)
        (by decide) (FullHdr.slice_wlen hM) h.2.2.2.2)))) ▸ h.2.1⟩
  refine wp_group1 (fun b6 m' => b6.1.toNat ≤ wcap ∧ b6.2.2.1.toNat ≤ di.toNat ∧
      b6.2.2.1.toNat % 3 = 0 ∧ TailMem ctx wstkP wcap mv del m')
    hI5 (fun _ hI6 => hI6 ⟨hwlen0, Nat.zero_le _, rfl, htm⟩)
    (fun _ b6 m6 ⟨hwl6, _, hj6_3, htm6⟩ hb6 => ?_)
  let wl := b6.1; let j := b6.2.2.1
  refine wp_jnz (c := .var (j.ult di)) hb6 (fun hlt6 ht6 => ?_) (fun _ hf6 => hf6)
  have hj_lt : j.toNat < di.toNat := BitVec.ult_iff_toNat_lt.mp hlt6
  have hj_del : j.toNat < del.length := Nat.lt_of_lt_of_le hj_lt hdi_le
  refine wp_ld32 ht6 fun rw_ hld_rw ht6 => wp_let ht6 fun _ ht6 => wp_ld32 ht6 fun ow _ ht6 =>
    wp_let ht6 fun _ ht6 => wp_ld32 ht6 fun cr _ ht6 =>
    let ridx : BitVec 64 := rw_.setWidth 64 <<< (((1#32).signExtend 64).toNat % 64)
    wp_ld32 (b := ctx.wvecPtr) (idx := ridx) ht6 fun do32 _ ht6 =>
    wp_ld32 (b := ctx.wvecPtr) (idx := ridx + 1#64) ht6 fun ds32 _ ht6 => ?_
  have hrw_lt : rw_.toNat < 2 * mv := by
    have heq := Option.some.inj (hld_rw.symm.trans (tailMem_ld_del (idx := j) htm6 hj_del))
    have h3div := div3_mul3_eq hj6_3; have h2 := hdel_ok (j.toNat / 3) (h3div.symm ▸ hj_lt)
    rw [h3div, List.getElem?_eq_getElem hj_del, Option.getD_some, ← heq] at h2; exact h2
  obtain ⟨hridx_lt, _, hr1_lt, hwl1_n, hwl2_n, hj3_n_b, hj3_le, hj3_mod⟩ :=
    tail_flush_iter_facts hwc hmv hdc hdi_bd hdi3 hwl6 hj_lt hj6_3 hrw_lt (bv64_shl1_u32_toNat rw_)
  let I7 : Tup Val [i64, i64, i64, i64] → Mem 64 → Prop := fun b7 m' =>
    b7.2.2.1.toNat ≤ wcap ∧ TailMem ctx wstkP wcap mv del m'
  refine lookaheadFlushPrefetchExpr_wp hmv hdi_le hj6_3 hj3_n_b hdel_ok htm6 fun j7 hcl7 => ?_
  have hI7 := ht6 (fun b7 m' => I7 b7 m' → j7.1 b7 m', ())
    ⟨fun b7 m7 hb7 ⟨hwl7, htm7⟩ => hcl7.1 b7 m7 (hb7 ⟨hwl7, hj3_le, hj3_mod, htm7⟩), trivial⟩
  refine fun j8 hcl8 => wp_flushSentinel_tailMem hwl6
    (Common.bv32_setWidth64_toNat do32 ▸ do32.isLt)
    (Common.bv32_setWidth64_toNat ds32 ▸ ds32.isLt) hr1_lt htm6
    (hI7 (fun _ m' => m' = m6 → j8.1 () m', ()) ⟨fun _ m8 hb8 hm8 => by
      subst m8; refine hcl8.1 () m6 fun j9 hcl9 => ?_
      have hI9 := hb8 (fun b9 m' => I7 b9 m' → j9.1 b9 m', ())
        ⟨fun b9 m9 hb9 h9 => hcl9.1 b9 m9 (hb9 h9), trivial⟩
      refine fun j10 hcl10 => wp_flushEnd_tailMem hwcapV hwl1_n hwl2_n hr1_lt htm6
        (hI9 (fun _ m' => m' = m6 → j10.1 () m', ()) ⟨fun _ m10 hb10 hm10 => by
          subst m10; refine hcl10.1 () m6 fun j11 hcl11 => ?_
          have h11 := hb10 j11 hcl11
          exact ⟨fun h1 => ⟨fun h2 => ⟨fun hle =>
            let h3 := ((h11.1 h1).1 h2).1 hle
            let ⟨hwl_lt, hwl1_lt, hwl2_le⟩ := tail_end_facts hwcapV hwl1_n hwl2_n hle
            ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2 ⟨hwl2_le,
              tailMem_store_wstk (idx := wl + 1#64) (v := cr) (tailMem_store_wstk (idx := wl)
                (v := ow) (tailMem_store_wvec (idx := ridx + 1#64) (v := 2#32)
                  (tailMem_store_wvec (idx := ridx) (v := wl.setWidth 32) htm6 hridx_lt) hr1_lt)
                hwl_lt) hwl1_lt⟩⟩, ((h11.1 h1).1 h2).2⟩, (h11.1 h1).2⟩, h11.2⟩,
          trivial⟩) (fun _ _ hw ht hJ => hJ ⟨hw, ht⟩) (fun hJ => hJ rfl), trivial⟩)
    (fun _ _ hw ht hJ => hJ ⟨hw, ht⟩) (fun hJ => hJ rfl)
private theorem ovf_tail_bridge_new {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hOuter : FullHdr} {vsOuter : ArrVals} {notLit32 : BitVec 32}
    {wstkPtr nl64 te ua uf tk off p q ed di brk : BitVec 64} {hMem h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]} (hFlushSlow : Γ.Has
    "kissat_flush_delayed_slow" flushDelayedSlowSpec) (hm_ctx : ctx.wvecPtr = hOuter.watch_vec)
    (hctx_del : ctx.delPtr = hOuter.delayed) (hnl64 : nl64.toNat = 2 * notLit32.toNat) (hwstk :
    wstkPtr = hOuter.watch_stk) (hj1 : PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32 te ua
    uf tk off p q ed di brk hMem h vs R m) (hk : ∀ wp' cf' hMem' h' vs' m', PropOvfFlushExit mode F0
    F_cur ctx hOuter vsOuter te ua uf tk wp' cf' hMem' h' vs' R m' → wp Γ Q X (kExit wp' cf') m') :
    wp Γ Q X (postOvfTailNewExpr ctx wstkPtr nl64 off p q ed di brk kExit) m := by
  have hwc := Nat.lt_trans hj1.bounds.dense.wcap_lt (by decide : 2 * dimacsBound < 2 ^ 30)
  have hmv := Nat.lt_trans hj1.bounds.dense.max_vars_lt (by decide : 2 * dimacsBound < 2 ^ 30)
  have hdc_lt := Nat.lt_trans hj1.bounds.delayed_cap_lt (by decide : 2 * dimacsBound < 2 ^ 30)
  have hcv_le := hj1.bounds.dense.cur_vars_le; have hnot := hj1.not_lt
  have hed := Nat.le_trans (SplitWatchesInv.end_le_wlen hj1.split_w hnot) hj1.bounds.dense.wlen_le
  have hdel_len : vs.delayed.length = 3 * h.delayed_cap.toNat := hj1.lens .delayed (by decide)
  have hd3 := div3_mul3_eq hj1.del_mul3
  have hdi_bd : di.toNat ≤ 3 * h.delayed_cap.toNat := hd3 ▸ Nat.mul_le_mul_left 3 hj1.del_bound
  have hdel_ok : ∀ k, 3 * k < di.toNat → (vs.delayed[3 * k]?.getD 0#32).toNat < 2 * h.max_vars.toNat
      := fun k hk => Nat.lt_of_lt_of_le
        (hj1.del_ok k (Nat.lt_of_mul_lt_mul_left (hd3.symm ▸ hk))).1 (Nat.mul_le_mul_left 2 hcv_le)
  have htm : TailMem ctx wstkPtr h.wcap.toNat h.max_vars.toNat vs.delayed m := by
    have hwsP : wstkPtr = h.watch_stk := hwstk.trans (congrArg FullHdrCfg.watch_stk hj1.cfg_eq).symm
    have hwvP : ctx.wvecPtr = h.watch_vec :=
      hm_ctx.trans (congrArg FullHdrCfg.watch_vec hj1.cfg_eq).symm
    have hdlP : ctx.delPtr = h.delayed :=
      hctx_del.trans (congrArg FullHdrCfg.delayed hj1.cfg_eq).symm; have hm1 := hj1.mem
    rw [ArrSet.carve [.watch_stk, .watch_vec, .delayed] (by decide) propSearchArrs_nodup (by decide)
      , ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm1
    simp only [arrset_simp, ← hwsP, ← hwvP, ← hdlP] at hm1
    rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hm1
    exact ⟨hMem, vs.watch_stk, vs.watch_vec, _,
      congrArg (fun x => x.wcap.toNat) (hj1.cfg_eq.symm.trans hj1.cfg_mem),
      hj1.mem_sync.1 ▸ hj1.bounds.dense.wlen_le, hj1.lens .watch_stk (by decide),
      hj1.lens .watch_vec (by decide), hm1⟩
  have htail := ovf_tail_bridge (kExit := fun _ _ _ _ => kExit) hFlushSlow hm_ctx hctx_del hnl64
    hwstk hj1 hk
  have hnl1 : (nl64 + 1#64).toNat < 4 * h.max_vars.toNat := by
    have h1 := mul2_add1_lt_mul4 hnot hcv_le
    rw [bv64_add1_toNat (hnl64.symm ▸ Nat.lt_trans h1 (Nat.lt_trans
      (Nat.mul_lt_mul_of_pos_left hmv (by decide)) (by decide))), hnl64]; exact h1
  dsimp only [postOvfTailExpr, postOvfTailNewExpr] at htail ⊢
  exact wp_compactSlice_tailMem hwc hed hj1.split_w.q_le_p hnl1 htm htail fun _ htm3 hb3 =>
    wp_group1_init hb3 fun _ hI4 => wp_flushDelayedTail_new hwc hmv hdc_lt hdi_bd hj1.del_mul3
      (hdel_len.symm ▸ hdi_bd) hdel_ok htm3 hI4
end TailBridge
private theorem ovf_meas_true_lt {ed1 p1 ed2 p2 stp : BitVec 64} {wcap : Nat} (hwc : wcap < 2 ^ 31)
    (hend : ed2.toNat ≤ wcap) (hp_ge : p2.toNat ≤ stp.toNat) (hlt2 : stp.toNat + 2 ≤ ed2.toNat)
    (hsub : ed1.toNat - p1.toNat = ed2.toNat - (stp + 2#64).toNat) : ovfMeasure ed1 p1 true <
    ovfMeasure ed2 p2 true := by
  have hp3 : (stp + 2#64).toNat = stp.toNat + 2 :=
    bv64_add2_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hlt2 hend) (Nat.lt_trans hwc (by decide)))
  dsimp only [ovfMeasure]; rw [hp3] at hsub; rw [hsub]
  have hlt : p2.toNat < stp.toNat + 2 :=
    Nat.lt_of_le_of_lt hp_ge (Nat.lt_add_of_pos_right (by decide))
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left
    (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt hlt2) hlt) (by decide)) 1
private def OvfJ2Inv (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (hOuter : FullHdr) (vsOuter : ArrVals) (notLit32 : BitVec 32)
    (R : Mem 64 → Prop) (s : OvfJ2ConflSt) (m' : Mem 64) : Prop :=
  PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32 s.te s.ua s.uf s.tk s.off s.p s.q s.ed
    s.di s.brk s.ovf R m'
private def OvfJ3Inv (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (hOuter hSlice0 hMemL : FullHdr) (vsOuter vsInit0 : ArrVals)
    (notLit32 : BitVec 32) (off2 p2 ed2 brk2 : BitVec 64) (R : Mem 64 → Prop)
    (s : OvfJ3ConflSt) (m3 : Mem 64) : Prop :=
  if s.ovf then
    ∃ (w0 : BitVec 32) (p_prev : BitVec 64) (hM_o h_o : FullHdr) (vs_o : ArrVals),
      p2.toNat ≤ p_prev.toNat ∧ p_prev.toNat + 2 ≤ ed2.toNat ∧ s.p = p_prev + 2#64 ∧
      s.brk = brk2 ∧ hM_o.confl_lit0 = hMemL.confl_lit0 ∧ hM_o.confl_lit1 = hMemL.confl_lit1 ∧
      PropOvfExit mode F0 F_cur ctx hSlice0 vsInit0 hM_o h_o vs_o notLit32 w0 s.cr s.oth s.rep
        off2.toNat ed2.toNat s.ri ⟨s.te, s.ua, s.uf, s.tk, s.p, s.q, s.di⟩ R m3
  else
    p2.toNat ≤ s.p.toNat ∧ s.p.toNat ≤ ed2.toNat ∧ s.brk ≠ 2#64 ∧
    ∃ hMem' h' vs', PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32 s.te s.ua s.uf s.tk
      off2 s.p s.q ed2 s.di s.brk hMem' h' vs' R m3
private def OvfJ4Inv (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (hOuter : FullHdr) (vsOuter : ArrVals) (notLit32 : BitVec 32)
    (p2 ed2 : BitVec 64) (s3 : OvfJ3ConflSt) (R : Mem 64 → Prop)
    (s4 : OvfJ4St) (m4 : Mem 64) : Prop :=
  ovfMeasure s4.ed s4.p s3.ovf < ovfMeasure ed2 p2 true ∧
  PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32 s3.te s3.ua s3.uf s3.tk s4.off s4.p s4.q
    s4.ed s4.di s4.brk s3.ovf R m4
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
  refine wp_while_state (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool])
    OvfJ2ConflSt.proj (fun s => ovfMeasure s.ed s.p s.ovf)
    (OvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32 R)
    (fun _ hJ => hJ ⟨te, ua, uf, tk, off, off, off, ed, 0#64, 0#64, true⟩ m ⟨hnl_on,
      (fun hf => by cases hf), fun _ => ⟨rfl, hOuter, vsOuter, hMem0, h0, vs0, inv0,
      PropSearchHdrPres.refl hOuter, hpM, inv0.hdr_pres, rfl, rfl, rfl,
      fun _ => by rw [BitVec.sub_self, BitVec.add_zero], by rw [BitVec.sub_self, BitVec.sub_zero],
      hM_c0, hM_c1, rfl, rfl, rfl, hM_st, rfl, rfl, fun _ => rfl,
      ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩, propTrailExt_refl hOuter vsOuter,
      propTrailRsnsPres_refl hOuter vsOuter, propValsLvlPres_refl hOuter vsOuter, id,
      fun _ _ => rfl, hm0⟩⟩)
    (fun _ s2 m2 hinv2 hj2 => by
      rw [Blocks.get_here]; dsimp only [OvfJ2ConflSt.proj]
      refine head_wp_jnz (vc := s2.ovf) rfl (fun hov2 => ?_) (fun hov2 => (hinv2.on_false
        hov2).elim fun hMem1 h => h.elim fun h1 h => h.elim fun vs1 hd => head_wp_jump rfl rfl
        (hJ1 s2.te s2.ua s2.uf s2.tk s2.off s2.p s2.q s2.ed s2.di s2.brk s2.ovf hMem1 h1 vs1 m2
          hd.1))
      have hot := hinv2.on_true hov2; have hbrk2 := hot.1
      refine hot.2.elim fun hSlice0 h => h.elim fun vsInit0 h => h.elim fun hMemL h =>
        h.elim fun hL h => h.elim fun vsL hd => ?_
      have d1 := hd.2; have d2 := d1.2.2.2.2.2; have d3 := d2.2.2.2.2.2
      have d4 := d3.2.2.2.2.2; have d5 := d4.2.2.2.2.2
      have invL := hd.1; have hpS := d1.1; have hH_presL := d1.2.2.1; have hSl_al := d1.2.2.2.1
      have hSl_cv := d1.2.2.2.2.1; have hSl_cl := d2.1; have hSl_uf := d2.2.1
      have hSl_ua := d2.2.2.1; have hM_c0L := d2.2.2.2.1; have hM_c1L := d2.2.2.2.2.1
      have hSl_c0L := d3.1; have hSl_c1L := d3.2.1; have hSl_stL := d3.2.2.1
      have hSl_ctL := d3.2.2.2.2.1; have hSl_crL := d4.1; have hI_dz := d4.2.1
      have hI_perm := d4.2.2.1; have hI_ext := d4.2.2.2.1; have hI_rsn := d4.2.2.2.2.1
      have hI_vlp := d5.1; have hI_nl := d5.2.1; have hI_un := d5.2.2.1; have hmL := d5.2.2.2
      have hnl_lvlL : nl_lvl = vsL.level[notLit32.toNat / 2]?.getD 0#32 :=
        hnl_on.elim fun k hk => by
          have hp1 := hI_ext.level_pres k hk.1
          have hp2 := invL.trail_ext.level_pres k (Nat.lt_of_lt_of_le hk.1 hI_ext.trail_end_ge)
          rw [hk.2, nat_xor1_div2] at hp1
          rw [trail_getD_congr (hI_ext.trail_pres k hk.1) hk.2, nat_xor1_div2] at hp2
          rw [hnl_lvl, ← hp1, ← hp2]
      refine wp_join_state (ts := [i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool, i32, i32, i32,
        i64]) OvfJ3ConflSt.proj (OvfJ3Inv mode F0 F_cur ctx hOuter hSlice0 hMemL vsOuter vsInit0
        notLit32 s2.off s2.p s2.ed s2.brk R) ?_ ?_
      · intro _ s3 m3 hinv3; rw [Blocks.get_here]
        refine wp_join_state (ts := [i64, i64, i64, i64, i64, i64]) OvfJ4St.proj
          (OvfJ4Inv mode F0 F_cur ctx hOuter vsOuter notLit32 s2.p s2.ed s3 R)
          (fun _ s4 m4 h4 => by
            rw [Blocks.get_here]
            exact hj2 ⟨s3.te, s3.ua, s3.uf, s3.tk, s4.off, s4.p, s4.q, s4.ed, s4.di, s4.brk, s3.ovf⟩
              m4 (hov2 ▸ h4.1) h4.2)
          (fun _ hJ4 => by
            dsimp only [OvfJ3ConflSt.proj, Prod.fst, Prod.snd]; unfold OvfJ3Inv at hinv3
            cases hovf3 : s3.ovf
            · rw [hovf3] at hinv3; simp only [Bool.false_eq_true, ↓reduceIte] at hinv3
              unfold ovfFlushHandleNewExpr
              exact head_wp_jnz (vc := false) rfl (fun h => by cases h) fun _ =>
                hinv3.2.2.2.elim fun hMem' h => h.elim fun h' h => h.elim fun vs' hj1' =>
                head_wp_jump rfl rfl (hJ4 ⟨s2.off, s3.p, s3.q, s2.ed, s3.di, s3.brk⟩ m3
                  ⟨hovf3.symm ▸ Nat.lt_succ_of_le (Nat.mul_le_mul_left 2
                      (Nat.sub_le_sub_left hinv3.1 s2.ed.toNat)),
                    ⟨hnl_on, fun _ => ⟨hMem', h', vs', hj1', hinv3.2.2.1⟩,
                     fun ht => absurd (hovf3.symm.trans ht) (by decide)⟩⟩)
            · rw [hovf3] at hinv3; simp only [↓reduceIte] at hinv3
              refine hinv3.elim fun w0 h => h.elim fun p_prev h => h.elim fun hM_o h =>
                h.elim fun h_o h => h.elim fun vs_o ho => ?_
              have hp_ge := ho.1; have hlt2 := ho.2.1; have hp3 := ho.2.2.1
              have hbrk3 := ho.2.2.2.1; have hc0_o := ho.2.2.2.2.1; have hc1_o := ho.2.2.2.2.2.1
              have hox := ho.2.2.2.2.2.2
              let st3 : PropInnerState := ⟨s3.te, s3.ua, s3.uf, s3.tk, s3.p, s3.q, s3.di⟩
              have hpM_o := hpS.trans hox.inv_ovf.mem_pres
              have hpH_o := hpS.trans hox.inv_ovf.hdr_pres
              have hM_st_o := hox.inv_ovf.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_stL
              exact ovfFlushHandleNew_of_old (ovfFlushHandleExpr_wp (st := st3) hFlushWatches
                hPushOvf (hctx_ar.trans (congrArg FullHdrCfg.arena hpH_o.cfg).symm)
                (hm_ctx.trans (congrArg FullHdrCfg.watch_vec hpH_o.cfg).symm)
                (hwstk.trans (congrArg FullHdrCfg.watch_stk hpH_o.cfg).symm)
                hnl64 rfl rfl rfl rfl rfl (fun _ => hox) (fun hf => by cases hf)
                (fun hM2 h2 vs3 m4 off1 p1 q1 ed1 _ hi3 hp02 hp0s hpM_2 heqh2 heqM2 hpm3 hte3 hrs3
                    hvlp3 hun3 hdl3 hsub4 hm4 =>
                  hJ4 ⟨off1, p1, q1, ed1, 0#64, s3.brk⟩ m4 ⟨hovf3.symm ▸ ovf_meas_true_lt
                    (propSearchHdrBounds_wcap_lt32 hox.inv_ovf.bounds) (Nat.le_trans
                      (SplitWatchesInv.end_le_wlen hox.inv_ovf.split_w hox.inv_ovf.not_lt)
                      hox.inv_ovf.bounds.dense.wlen_le) hp_ge hlt2 (hp3 ▸ hsub4), by
                      rw [hovf3, hbrk3, hbrk2]
                      exact ovf_j2_step_ok hnl_on hox.inv_ovf hpS hpM_o hpH_o hSl_al hSl_cv hSl_cl
                        hSl_uf hSl_ua (hc0_o.trans hM_c0L) (hc1_o.trans hM_c1L) hSl_c0L hSl_c1L
                        hSl_stL hM_st_o hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl
                        hox.no_large_absurd hI_un hi3 hp02 hp0s hpM_2 heqh2 heqM2 hpm3 hte3 hrs3
                        hvlp3 hun3 hdl3 hm4⟩)
                (fun hM2 h2 vs3 m4 off1 p1 q1 ed1 _ heqh2 heqM2 hb2 hl3 hsw3 hsp3 hwlp3 hun3 har3
                    hdl3 htrl3 hval3 hlvl3 hrsn3 htp3 hgu3 hq2 hm4 =>
                  hJ1 st3.tend st3.unass st3.unfl st3.ticks off1 p1 (q1 + 2#64) ed1 0#64 2#64 true
                    hM2 h2 vs3 m4 (ovf_j1_from_oom hox.inv_ovf hpS hpM_o hpH_o hSl_al hSl_cv hSl_cl
                      hSl_uf hSl_ua (hc0_o.trans hM_c0L) (hc1_o.trans hM_c1L) hSl_c0L hSl_c1L
                      hSl_stL hM_st_o hSl_ctL hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl
                      hox.no_large_absurd hI_un heqh2 heqM2 hb2 hl3 hsw3 hsp3 hwlp3 hun3 har3 hdl3
                      htrl3 hval3 hlvl3 hrsn3 htp3 hgu3 hq2 hm4))))
      · intro _ hJ3; rw [← hstop]
        let mkConfl := fun (st' : PropInnerState) tk p q hMem' h' vs' m'
            (hce : PropConflictExit mode F0 F_cur ctx hSlice0 vsInit0 notLit32 s2.off.toNat hMem' h'
              vs' st'.tend st'.unass st'.unfl tk p q st'.di R m') (hp_ge : s2.p.toNat ≤ p.toNat)
            (hend_w : s2.ed.toNat = s2.off.toNat + watchSize vs'.watch_vec notLit32.toNat) =>
          hJ3 ⟨st'.tend, st'.unass, st'.unfl, tk, p, q, st'.di, 1#64, false, 0#32, 0#32, 0#32, 0#64⟩
            m' ⟨hp_ge, hend_w ▸ hce.split_w.p_le_end, (by decide : (1#64 : BitVec 64) ≠ 2#64),
              hMem', h', vs', ovf_j1_from_confl rfl hend_w invL hce hstop hpS hSl_cv hSl_al hSl_cl
              hSl_uf hSl_ua hSl_stL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl hI_un⟩
        exact innerLoopNewExpr_wp hDeact invL (hwstk.trans (congrArg FullHdrCfg.watch_stk
            hH_presL.cfg).symm) (inner_end_eq_off_add invL.split_w.sz_eq.symm invL.split_w.sz_pos)
          hnl_lvlL (hnl_on.elim fun k hk => ⟨k, Nat.lt_of_lt_of_le hk.1 hI_ext.trail_end_ge,
            trail_getD_congr (hI_ext.trail_pres k hk.1) hk.2⟩) hign_arg hign_mode hno_ign hmL
          (fun hMem' h' vs' st' m' inv' hc0' hc1' hp_eq hm' =>
            hJ3 ⟨st'.tend, st'.unass, st'.unfl, st'.ticks, st'.p, st'.q, st'.di, s2.brk, false,
              0#32, 0#32, 0#32, 0#64⟩ m' ⟨hp_eq ▸ invL.split_w.p_le_end, hp_eq ▸ Nat.le_refl _,
              hbrk2.symm ▸ (by decide : (0#64 : BitVec 64) ≠ 2#64), hMem', h', vs', hbrk2 ▸
              ovf_j1_from_inner rfl rfl inv' hpS (hpS.trans inv'.mem_pres) (hpS.trans inv'.hdr_pres)
                hSl_al hSl_cv hSl_cl hSl_uf hSl_ua (hc0'.trans hM_c0L) (hc1'.trans hM_c1L) hSl_c0L
                hSl_c1L hSl_stL (inv'.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_stL) hSl_ctL
                hSl_crL hI_dz hI_perm hI_ext hI_rsn hI_vlp hI_nl hI_un hm'⟩)
          (fun _ st' _ hMem' h' vs' p1 q1 m' hce _ _ => mkConfl st' st'.ticks p1 q1 hMem' h' vs' m'
            hce)
          (fun _ st' hMem' h' vs' m' hce => mkConfl st' (st'.ticks + 1#64) (st'.p + 2#64)
            (st'.q + 2#64) hMem' h' vs' m' hce)
          (fun hM_o h' vs' st_p tk2 w0 other repl cref ri m' hp_ge hlt2 hox hc0_o hc1_o => by
            rw [hstop]; exact hJ3 ⟨st_p.tend, st_p.unass, st_p.unfl, tk2, st_p.p + 2#64, st_p.q,
              st_p.di, s2.brk, true, repl, other, cref, ri⟩ m'
              ⟨w0, st_p.p, hM_o, h', vs', hp_ge, hlt2, rfl, rfl, hc0_o, hc1_o, hox⟩))
private theorem arrVals_set_gu_eq (vs : ArrVals) (gu : List (BitVec 32)) :
    vs.set .glue_used gu = { vs with glue_used := gu } := by cases vs; rfl
private theorem arrVals_set_gu_self (vs : ArrVals) : vs.set .glue_used vs.glue_used = vs := by
  cases vs; rfl
private theorem emptyWatchArrs_set_gu (h : FullHdr) (vs : ArrVals) (gu : List (BitVec 32)) :
    emptyWatchArrs h (vs.set .glue_used gu) = (emptyWatchArrs h vs).set .glue_used gu := by
  cases vs; rfl
section OuterHelpers
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {mode : PropSearchMode} {F0 : CNF Nat}
  {F_cur : List (List Nat)} {ctx : PropStaticCtx} {h0 : FullHdr} {ext : List (BitVec 64)}
  {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals} {st : PropOuterState} {R : Mem 64 → Prop}
private theorem outer_init_inner_inv {m : Mem 64} (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0
    hMem h vs st R m) {lit : BitVec 32} {off sz ed tk' : BitVec 64}
    (hprop_lt : st.prop.toNat < st.tend.toNat) (hlit_eq : vs.trail[st.prop.toNat]? = some lit)
    (hoff_eq : off.toNat = watchOff vs.watch_vec (lit ^^^ 1#32).toNat)
    (hsz_eq : sz.toNat = watchSize vs.watch_vec (lit ^^^ 1#32).toNat) (hsz_nz : sz ≠ 0#64)
    (hed_eq : ed = off + sz) :
    PropInnerInv mode F0 F_cur ctx h vs hMem (lit ^^^ 1#32) off.toNat ed.toNat h vs
      ⟨st.tend, st.unass, st.unfl, tk', off, off, 0#64⟩ := by
  have m1 := inv.mem_sync; have m2 := m1.2.2.2.2.2; have m3 := m2.2.2.2.2.2
  have h1 := inv.hdr_sync; have h2 := h1.2.2.2.2.2; have h3 := h2.2.2.2.2.2; have h4 := h3.2.2.2.2.2
  have hprop_h : st.prop.toNat < h.trail_end.toNat := h1.1 ▸ hprop_lt
  have hlit_get : (vs.trail[st.prop.toNat]?.getD 0#32).toNat = lit.toNat := by
    rw [hlit_eq, Option.getD_some]
  have hx := bv32_xor1_props (hlit_get ▸ inv.core.trail_lits_lt st.prop.toNat hprop_h)
  have hsplit := SplitWatchesInv.of_init (coreWitnessInv_toWatchesInv inv.core h2.2.2.1) hx.1
    (hsz_eq ▸ bv64_toNat_pos_of_ne_zero hsz_nz)
  have hed_toNat : ed.toNat = off.toNat + sz.toNat := by
    have hlt2 := Nat.lt_of_le_of_lt (Nat.le_trans (SplitWatchesInv.end_le_wlen hsplit hx.1)
      inv.bounds.dense.wlen_le) (Nat.lt_trans (propSearchHdrBounds_wcap_lt32 inv.bounds)
      (by decide : 2 ^ 31 < 2 ^ 64))
    rw [hed_eq, bv64_add_toNat (hoff_eq.symm ▸ hsz_eq.symm ▸ hlt2)]
  exact ⟨inv.ctx_valid, inv.cfg_eq.symm.trans inv.cfg_mem,
    ⟨m1.1, m1.2.1, m1.2.2.1, m3.2.1.trans h3.2.1.symm, m1.2.2.2.1.trans h3.1.symm, m1.2.2.2.2.1,
     m2.1.trans h2.2.2.2.1.symm, m2.2.1.trans h2.2.1.symm, m2.2.2.1.trans h1.2.2.2.1.symm,
     m2.2.2.2.1.trans h1.2.2.2.2.1.symm, m2.2.2.2.2.1.trans h2.1.symm, m3.1.trans h4.1.symm,
     m3.2.2.1.trans h3.2.2.1.symm⟩,
    FullHdr.CfgEq.refl h, ⟨h1.1, rfl, rfl, rfl, rfl, rfl, rfl, h2.2.2.1, rfl, h2.2.2.2.2.1, rfl,
     rfl, rfl, rfl, rfl, rfl⟩,
    PropSearchHdrPres.refl h, propSearchHdrPres_of_common inv.hdr_pres inv.mem_pres, inv.mem_tp,
    inv.bounds, inv.lens, fun _ _ => rfl, coreWitnessInv_to_emptyWatches inv.core h2.2.2.1,
    inv.nodup, inv.core.srch_ok, arenaPermEq_refl h.arena_len.toNat vs.arena,
    propTrailExt_refl h vs, propTrailRsnsPres_refl h vs, propValsLvlPres_refl h vs,
    fun hnol => innerNoLarge_init hnol hx.1 hoff_eq.symm
      (by rw [hed_toNat, Nat.add_sub_cancel_left, ← hsz_eq]),
    by rw [hed_toNat, hoff_eq, hsz_eq]; exact hsplit,
    by apply splitLargePairsOk_init; have hlo := inv.large_pairs h2.2.2.1 _ hx.1
       rwa [h2.2.2.2.2.1, ← hoff_eq, ← hsz_eq, ← Nat.add_sub_cancel_left off.toNat sz.toNat,
         ← hed_toNat] at hlo,
    fun l hl _ => by have hlo := inv.large_pairs h2.2.2.1 l hl; rwa [h2.2.2.2.2.1] at hlo,
    fun _ hj => by dsimp only at hj; exact absurd hj (Nat.not_lt_zero _),
    ⟨by dsimp only; exact List.nodup_nil,
     fun _ _ hj => by dsimp only at hj; exact absurd hj (Nat.not_lt_zero _)⟩, fun _ => rfl, hx.1,
    (inv.core.vals_neg_iff _ hx.1).mpr (by
      have ht := inv.core.trail_vals_true st.prop.toNat hprop_h; rw [hlit_get] at ht
      rwa [hx.2.2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]),
    by have hl := inv.core.vals_lvl_le _ (inv.core.trail_lits_lt st.prop.toNat hprop_h)
         (inv.core.trail_vals_true st.prop.toNat hprop_h); rwa [hlit_get, ← hx.2.1] at hl,
    ⟨st.prop.toNat, hprop_lt, by rw [hlit_get, hx.2.2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩,
    fun _ => by change _ = _; rw [h1.1, h1.2.1, BitVec.sub_self, BitVec.add_zero],
    by change _ = _; rw [h1.1, h1.2.2.1, BitVec.sub_self, BitVec.sub_zero],
    rfl, Nat.zero_le _, fun _ hj => by dsimp only at hj; exact absurd hj (Nat.not_lt_zero _)⟩
private theorem outer_step_cont_inv {te1 ua1 uf1 tk1 wp' : BitVec 64} {hMem' h' : FullHdr}
    {vs' : ArrVals} {m m' : Mem 64} (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R
    m) (hprop_lt : st.prop.toNat < st.tend.toNat) (hfuel_nz : st.fuel ≠ 0#64) (ho : PropOvfFlushExit
    mode F0 F_cur ctx h vs te1 ua1 uf1 tk1 wp' 0#64 hMem' h' vs' (array64 (ctx.hp - 2304#64) ext ⋆
    R) m') :
    let st' : PropOuterState := ⟨st.prop + 1#64, te1, wp', st.fuel - 1#64, ua1, uf1, tk1⟩
    PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem' ((h'.set_unflushed uf1).set_unassigned ua1) vs'
      st' R m' ∧ st'.measure < st.measure := by
  intro st'; let hNext := (h'.set_unflushed uf1).set_unassigned ua1
  have ih1 := inv.hdr_sync; have ih2 := ih1.2.2.2.2.2; have ih3 := ih2.2.2.2.2.2
  have ih4 := ih3.2.2.2.2.2; have om1 := ho.mem_sync; have om2 := om1.2.2.2.2.2
  have oh1 := ho.hdr_sync; have oh2 := oh1.2.2.2.2.2; have oh3 := oh2.2.2.2.2.2
  have hte_lt32 : st.tend.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (ih1.1 ▸ Nat.le_trans
    inv.bounds.dense.trail_end_le inv.bounds.dense.cur_vars_le)
    (Nat.lt_trans inv.bounds.dense.max_vars_lt (by decide))
  have hp1 := bv64_add1_toNat (a := st.prop) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hprop_lt)
    (Nat.lt_trans hte_lt32 (by decide)))
  have hf_pos := bv64_toNat_pos_of_ne_zero hfuel_nz; have hf1 := bv64_sub1_toNat hfuel_nz
  have hte1_ge : st.tend.toNat ≤ te1.toNat := by
    have := ho.trail_ext.trail_end_ge; rwa [ih1.1, oh1.1] at this
  have hconfl_0 := ho.confl_pres.2 rfl
  have hnext_pres_0 := inv.hdr_pres.trans (ho.hdr_pres.trans
    (propSearchHdrPres_set_unfl_unass h' uf1 ua1))
  exact ⟨⟨PropStaticCtx.valid_congr inv.ctx_valid ho.cfg_eq oh1.2.2.2.2.1 oh2.2.2.2.1,
    inv.cfg_eq.trans ho.cfg_mem, inv.cfg_eq.trans ho.cfg_eq, inv.hdr_pres.trans ho.mem_pres,
    ho.mem_tp, ⟨om1.1, om1.2.1, om1.2.2.1, om1.2.2.2.1.trans ih3.1, om1.2.2.2.2.1,
      om2.1.trans ih2.2.2.2.1, om2.2.1.trans ih2.2.1, om2.2.2.1.trans ih1.2.2.2.1,
      om2.2.2.2.1.trans ih1.2.2.2.2.1, om2.2.2.2.2.1.trans ih2.1, om2.2.2.2.2.2.trans ih4.1,
      oh2.2.2.2.2.1.symm.trans (hconfl_0.1.trans ih3.2.1),
      oh3.1.symm.trans (hconfl_0.2.1.trans ih3.2.2.1),
      oh3.2.1.symm.trans (hconfl_0.2.2.1.trans ih3.2.2.2.1),
      oh3.2.2.1.symm.trans (hconfl_0.2.2.2.trans ih3.2.2.2.2.1)⟩,
    hnext_pres_0, ⟨oh1.1, rfl, rfl, oh1.2.1.trans ih1.2.2.2.1, oh1.2.2.1.trans ih1.2.2.2.2.1,
      oh1.2.2.2.1.trans ih2.1, oh1.2.2.2.2.1.trans ih2.2.1, oh2.1, oh2.2.1.trans ih2.2.2.2.1,
      oh2.2.2.1, oh2.2.2.2.1.trans ih3.1, hconfl_0.1.trans ih3.2.1, hconfl_0.2.1.trans ih3.2.2.1,
      hconfl_0.2.2.1.trans ih3.2.2.2.1, hconfl_0.2.2.2.trans ih3.2.2.2.2.1,
      oh3.2.2.2.trans ih4.1, by rw [hnext_pres_0.exact_eq]; rfl,
      by rw [hnext_pres_0.exact_eq]; rfl, by rw [hnext_pres_0.exact_eq]; rfl⟩,
    ho.wp_eq, hp1.symm ▸ Nat.le_trans inv.prop_ge (Nat.le_succ _),
    hp1.symm ▸ Nat.le_trans (Nat.succ_le_of_lt hprop_lt) hte1_ge, Nat.le_trans inv.tend_ge hte1_ge,
    hf1.symm ▸ Nat.le_trans (Nat.sub_le _ 1) inv.fuel_le,
    fun _ => hf1.symm ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hf_pos (by decide)) inv.fuel_le,
    propSearchHdrBounds_of_eqs ho.bounds rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    fun a ha => (ho.lens a ha).trans (expectedArrLen_congr_hdr (FullHdr.CfgEq.refl _) a).symm,
    fun a ha => (ho.unowned a ha).trans (inv.unowned a ha),
    coreWitnessInv_set_unfl_unass (coreWitnessInv_restore_watches ho.nw oh2.1 ho.watches) uf1 ua1,
    fun _ l hl => by
      have hlo := ho.large_pairs l hl
      rw [ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 2#64)] at hlo
      rw [show hNext.oom = h'.oom from rfl, oh2.2.2.1]; exact hlo,
    ho.nodup, arenaPermEq_trans inv.arena_perm (ih2.1 ▸ ho.perm_eq),
    propTrailExt_trans ih1.2.2.2.1 inv.trail_ext ⟨ho.trail_ext.trail_end_ge,
      ho.trail_ext.trail_pres, ho.trail_ext.values_pres, ho.trail_ext.level_pres,
      ho.trail_ext.trail_pos_pres⟩,
    propTrailRsnsPres_trans inv.trail_ext inv.rsns_pres ho.rsns_pres,
    propValsLvlPres_trans ih1.2.2.2.1 inv.vals_lvl_pres ho.vals_lvl_pres,
    fun hnol => ho.no_large (inv.no_large hnol),
    fun hz => (ho.delayed_zero (ih4.2.1.symm ▸ hz)).trans (inv.delayed_zero hz),
    ArrSet.congr_hdr (h := h') (h' := hNext) rfl (as := propSearchArrs) (vs := vs') ▸ ho.mem⟩,
    by dsimp only [PropOuterState.measure, st']; rw [hf1]; exact Nat.sub_lt hf_pos (by decide)⟩
private theorem outer_store4_wp {hp propV teV uaV ufV : BitVec 64} {hM : FullHdr}
    {R_hdr : Mem 64 → Prop} (K : Expr Val Cont [i64]) {m0 : Mem 64}
    (hm0 : (Eq (hM.At hp) ⋆ R_hdr) m0) (hK : ∀ m1, (Eq (((((hM.set_propagated propV).set_trail_end
      teV).set_unassigned uaV).set_unflushed ufV).At hp) ⋆ R_hdr) m1 → wp Γ Q X K m1) :
    wp Γ Q X (outerSt i64 hp 152 (.var propV) <| outerSt i64 hp 144 (.var teV) <|
      outerSt i64 hp 792 (.var uaV) <| outerSt i64 hp 512 (.var ufV) K) m0 :=
  wp_outerSt_hdr (by decide) (FullHdr.set_propagated_toBytes _ propV) hm0 fun _ hm2 =>
  wp_outerSt_hdr (by decide) (FullHdr.set_trail_end_toBytes _ teV) hm2 fun _ hm3 =>
  wp_outerSt_hdr (by decide) (FullHdr.set_unassigned_toBytes _ uaV) hm3 fun _ hm4 =>
  wp_outerSt_hdr (by decide) (FullHdr.set_unflushed_toBytes _ ufV) hm4 hK
private theorem outer_store5_wp (fuelArg : Arg Val i64) {hp propV teV uaV ufV : BitVec 64}
    {hM : FullHdr} {R_hdr : Mem 64 → Prop} (K : Expr Val Cont [i64]) {m0 : Mem 64}
    (hm0 : (Eq (hM.At hp) ⋆ R_hdr) m0) (hK : ∀ m1, (Eq ((((((hM.set_fuel fuelArg.val).set_propagated
      propV).set_trail_end teV).set_unassigned uaV).set_unflushed ufV).At hp) ⋆ R_hdr) m1 →
      wp Γ Q X K m1) :
    wp Γ Q X (outerSt i64 hp 168 fuelArg <| outerSt i64 hp 152 (.var propV) <| outerSt i64 hp 144
      (.var teV) <| outerSt i64 hp 792 (.var uaV) <| outerSt i64 hp 512 (.var ufV) K) m0 :=
  wp_outerSt_hdr (by decide) (FullHdr.set_fuel_toBytes hM fuelArg.val) hm0 fun _ hm1 =>
    outer_store4_wp K hm1 hK
private theorem outer_onBrk_wp {ignoreVal te1 ua1 uf1 tk1 wp' cf' : BitVec 64} {hMem' h' : FullHdr}
    {vs' : ArrVals} {mOld m' mBreak : Mem 64} {gu' : List (BitVec 32)}
    (hAddTicks : mode.dynProb = true → Γ.Has "kissat_add_ticks" addTicksSpec)
    (hm6 : M6Geom ctx.hp ext) (hdyn : mode.dynProb = false → h0.probing = 0#64)
    (hmode_cb : (!mode.dynProb) = true → (!mode.stopOnConfl) = false)
    (hign_val : mode.useIgnore = true → ctx.ignore_ref = ignoreVal)
    (hno_ign : mode.useIgnore = false → ignoreVal = 4294967295#64)
    (hprop_lt_entry : h0.propagated.toNat < h0.trail_end.toNat)
    (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R mOld)
    (hprop_lt : st.prop.toNat < st.tend.toNat) (hfuel_nz : st.fuel ≠ 0#64)
    (ho : PropOvfFlushExit mode F0 F_cur ctx h vs te1 ua1 uf1 tk1 wp' cf' hMem' h' vs'
      (array64 (ctx.hp - 2304#64) ext ⋆ R) m') (hcf0 : cf' ≠ 0#64) (hlen_gu : gu'.length = 64)
    (h23_gu : gu'[23]? = vs'.glue_used[23]?) (hmBreak : (Eq (hMem'.At ctx.hp) ⋆ ArrSet h'
      propSearchArrs (vs'.set .glue_used gu') ⋆ (array64 (ctx.hp - 2304#64) ext ⋆ R)) mBreak)
    (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals)
      (mFin : Mem 64), SearchPropPost (!mode.dynProb) (!mode.stopOnConfl) ignoreVal F0 F_cur ctx.hp
      h0 hFin ext ext' vs0 vsFin r → (PropSearchM6Mem ctx.hp hFin ext' vsFin ⋆ R) mFin →
      Q (r, ()) mFin) :
    wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => outerSt i64 ctx.hp 168
      (.var (st.fuel - 1#64)) <| outerBin .add (.var st.prop) (.imm 1) fun p1 => outerSt i64 ctx.hp
      152 (.var p1) <| outerSt i64 ctx.hp 144 (.var te1) <| outerSt i64 ctx.hp 792 (.var ua1) <|
      outerSt i64 ctx.hp 512 (.var uf1) <| ticksWrapExpr mode.dynProb ctx.hp tk1
      (.ret (.var cf', ()))) Blocks.nil) (fun j => outerCmp64 .eq (.var cf') (.imm 2) fun hcf2 =>
      .jnz (.var hcf2) (outerSt i64 ctx.hp 760 (.imm 1) (.jump j.1 ())) (.jump j.1 ())))
      mBreak := by
  have ih1 := inv.hdr_sync; have ih2 := ih1.2.2.2.2.2; have ih3 := ih2.2.2.2.2.2
  have ih4 := ih3.2.2.2.2.2; have om1 := ho.mem_sync; have om2 := om1.2.2.2.2.2
  have oh1 := ho.hdr_sync; have oh2 := oh1.2.2.2.2.2; have oh3 := oh2.2.2.2.2.2
  have hp1_le : (st.prop + 1#64).toNat ≤ te1.toNat := by
    have h1 := inv.bounds.dense.trail_end_le; have h3 := ho.trail_ext.trail_end_ge
    rw [ih1.1] at h1; rw [ih1.1, oh1.1] at h3
    rw [bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hprop_lt)
      (Nat.le_trans h1 inv.bounds.dense.cur_vars_le)) (Nat.lt_trans
      (Nat.lt_trans inv.bounds.dense.max_vars_lt (by decide : 2 * dimacsBound < 2 ^ 31))
      (by decide)))]
    exact Nat.le_trans (Nat.succ_le_of_lt hprop_lt) h3
  have hf1_lt : (st.fuel - 1#64).toNat < h0.fuel.toNat := bv64_sub1_toNat hfuel_nz ▸
    Nat.lt_of_lt_of_le (Nat.sub_lt (bv64_toNat_pos_of_ne_zero hfuel_nz) (by decide)) inv.fuel_le
  let oomOut : BitVec 64 := if cf' = 2#64 then 1#64 else 0#64
  let hMemOom := hMem'.set_oom oomOut; let vsFin : ArrVals := { vs' with glue_used := gu' }
  have hvsFin_set : vs'.set .glue_used gu' = vsFin := arrVals_set_gu_eq vs' gu'
  have hmBreak_box := sep4_outer_box (hvsFin_set ▸ hmBreak); clear hmBreak
  have hvlp_out := propValsLvlPres_trans ih1.2.2.2.1 inv.vals_lvl_pres ho.vals_lvl_pres
  refine wp_join0 (fun m'' => (Eq (hMemOom.At ctx.hp) ⋆
    (ArrSet h' propSearchArrs vsFin ⋆ (array64 (ctx.hp - 2304#64) ext ⋆ R))) m'') ?_
    (fun _ hJ => jnz_eq64 (fun h2 => wp_outerSt_hdr (by decide) (FullHdr.set_oom_toBytes hMem' 1#64)
      hmBreak_box fun m1 hm1 => head_wp_jump rfl rfl (hJ m1 (by
        have h2' : cf' = 2#64 := h2
        dsimp only [hMemOom, oomOut]; rw [ite_eq_left h2']; exact hm1)))
      (fun hn2 => head_wp_jump rfl rfl (hJ mBreak (by
        have hn2' : cf' ≠ 2#64 := hn2
        dsimp only [hMemOom, oomOut]; rw [ite_eq_right hn2', show hMem'.set_oom 0#64 = hMem' from by
          rw [← om1.2.2.1]; rfl]; exact hmBreak_box))))
  intro _ m'' hm''; rw [Blocks.get_here]
  refine wp_outerSt_hdr (by decide) (FullHdr.set_fuel_toBytes hMemOom (st.fuel - 1#64)) hm''
    fun _ hm0 => head_wp_add (va := st.prop) (vb := 1#64) rfl rfl <| outer_store4_wp _ hm0
      fun m1 hm1 => ?_
  have hnwFin : CoreWitnessInv F0 F_cur (emptyWatchHdr h') (emptyWatchArrs h' vsFin) := by
    rw [← hvsFin_set, emptyWatchArrs_set_gu]; exact coreWitnessInv_set_glue_used ho.nw gu'
  exact outerExitToPost_wp (doFlush := false) hAddTicks hm6 hdyn hmode_cb
    (by rw [decide_eq_false hcf0, Bool.and_false])
    ((inv.hdr_pres.trans ho.mem_pres).trans ((⟨rfl⟩ : PropSearchHdrPres hMem' hMemOom).trans
      (propSearchHdrPres_set_five hMemOom _ _ _ _ _))) (inv.hdr_pres.trans ho.hdr_pres)
    ⟨rfl, rfl, om1.1, om1.2.1, rfl, oh2.2.2.2.2.1.symm, oh3.1.symm, oh3.2.1.symm, oh3.2.2.1.symm,
     rfl, rfl, rfl, om2.2.2.2.2.2.trans ih4.1, om1.2.2.2.1.trans ih3.1⟩
    ⟨rfl, rfl, oh1.1, oh2.1, oh2.2.1.trans ih2.2.2.2.1, oh1.2.2.2.2.1.trans ih2.2.1,
     oh1.2.1.trans ih1.2.2.2.1, oh1.2.2.1.trans ih1.2.2.2.2.1, oh1.2.2.2.1.trans ih2.1⟩
    ho.bounds (hvsFin_set ▸ propArrLensOk_set ho.lens hlen_gu)
    (fun a ha => by
      have hne : a ≠ .glue_used := fun heq => by subst heq; exact ha (by decide)
      rw [← hvsFin_set, ArrVals.get_set_ne vs' hne gu']
      exact (ho.unowned a ha).trans (inv.unowned a ha))
    (h23_gu.trans (congrArg (·[23]?) hvlp_out.2.2)) hnwFin ho.watches ho.large_pairs ho.nodup
    (arenaPermEq_trans inv.arena_perm (ih2.1 ▸ ho.perm_eq)) hvlp_out.1 hvlp_out.2.1
    (propTrailExt_trans ih1.2.2.2.1 inv.trail_ext ⟨ho.trail_ext.trail_end_ge,
      ho.trail_ext.trail_pres, ho.trail_ext.values_pres, ho.trail_ext.level_pres,
      ho.trail_ext.trail_pos_pres⟩)
    (propTrailRsnsPres_trans inv.trail_ext inv.rsns_pres ho.rsns_pres)
    (fun hnol => ho.no_large (inv.no_large hnol))
    (fun hz => (ho.delayed_zero (ih4.2.1.symm ▸ hz)).trans (inv.delayed_zero hz))
    hp1_le hprop_lt_entry (Nat.le_of_lt hf1_lt)
    (by have hcf := ho.cf_cases; cases hb : mode.stopOnConfl <;> rw [hb] at hcf <;> exact hcf)
    (fun hbd =>
      have hc := ho.confl_pres.1 (Bool.eq_false_iff.mpr fun ht => absurd (ht ▸ hbd) (by decide))
      ⟨hc.1.trans ih3.2.1, hc.2.1.trans ih3.2.2.1, hc.2.2.1.trans ih3.2.2.2.1,
       hc.2.2.2.trans ih3.2.2.2.2.1⟩)
    (fun h0z => absurd h0z hcf0)
    (fun _ h1 => by
      have hoc := ho.on_confl h1; have hcok := hoc.2.1
      refine ⟨hf1_lt, by change oomOut = 0#64; dsimp only [oomOut]; rw [h1]; decide,
        ⟨hcok.type_ok, hcok.bin, hcok.large⟩, fun ht => ?_⟩
      have h2 := hoc.2.2 ht; by_cases hu : mode.useIgnore = true
      · rw [← hign_val hu]; exact h2.2 hu
      · rw [hno_ign (Bool.eq_false_iff.mpr hu)]; intro heq; exact absurd (heq ▸ h2.1) (by decide))
    (fun h2 => Or.inl (by change oomOut ≠ 0#64; dsimp only [oomOut]; rw [h2]; decide)) rfl
    (sep4_outer_to_m6 hm1) hQ
private theorem outer_early_exit_wp {mOld mNew : Mem 64} {ignoreVal retVal fuelOut : BitVec 64}
    {doFlush : Bool} (hAddTicks : mode.dynProb = true → Γ.Has "kissat_add_ticks" addTicksSpec)
    (hm6 : M6Geom ctx.hp ext) (hdyn : mode.dynProb = false → h0.probing = 0#64)
    (hmode_cb : (!mode.dynProb) = true → (!mode.stopOnConfl) = false)
    (hdoFl : doFlush = (!mode.dynProb && decide (retVal = 0#64)))
    (hprop_lt_entry : h0.propagated.toNat < h0.trail_end.toNat)
    (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R mOld)
    (hf_eq : fuelOut = st.fuel) (hret : (retVal = 0#64 ∧ st.prop = st.tend) ∨ (retVal = 2#64 ∧
      fuelOut = 0#64)) (hm'' : (Eq ((((((hMem.set_fuel fuelOut).set_propagated
      st.prop).set_trail_end st.tend).set_unassigned st.unass).set_unflushed st.unfl).At ctx.hp) ⋆
      array64 (ctx.hp - 2304#64) ext ⋆ ArrSet h propSearchArrs vs ⋆ R) mNew)
    (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals)
      (mFin : Mem 64), SearchPropPost (!mode.dynProb) (!mode.stopOnConfl) ignoreVal F0 F_cur ctx.hp
      h0 hFin ext ext' vs0 vsFin r → (PropSearchM6Mem ctx.hp hFin ext' vsFin ⋆ R) mFin →
      Q (r, ()) mFin) :
    wp Γ Q X (ticksWrapExpr mode.dynProb ctx.hp st.ticks (if doFlush then searchRootFlushExpr false
      st.unfl ctx.hp else Expr.ret (Arg.imm retVal, ()))) mNew := by
  have m1 := inv.mem_sync; have m2 := m1.2.2.2.2.2; have m3 := m2.2.2.2.2.2
  have ih1 := inv.hdr_sync; have ih2 := ih1.2.2.2.2.2; have ih3 := ih2.2.2.2.2.2
  exact outerExitToPost_wp hAddTicks hm6 hdyn hmode_cb hdoFl (inv.mem_pres.trans
    (propSearchHdrPres_set_five hMem _ _ _ _ _)) inv.hdr_pres ⟨rfl, rfl, m1.1, m1.2.1, rfl,
    m3.2.1.trans ih3.2.1.symm, m3.2.2.1.trans ih3.2.2.1.symm, m3.2.2.2.1.trans ih3.2.2.2.1.symm,
    m3.2.2.2.2.trans ih3.2.2.2.2.1.symm, m1.2.2.1, rfl, rfl, m3.1, m1.2.2.2.1⟩ ⟨rfl, rfl, ih1.1,
    ih2.2.2.1, ih2.2.2.2.1, ih2.2.1, ih1.2.2.2.1, ih1.2.2.2.2.1, ih2.1⟩ inv.bounds inv.lens
    inv.unowned (congrArg (·[23]?) inv.vals_lvl_pres.2.2) (coreWitnessInv_to_emptyWatches inv.core
    ih2.2.2.1) (coreWitnessInv_toWatchesInv inv.core ih2.2.2.1)
    (fun l hl => by have hlo := inv.large_pairs ih2.2.2.1 l hl; rwa [ih2.2.2.2.2.1] at hlo)
    inv.nodup inv.arena_perm inv.vals_lvl_pres.1 inv.vals_lvl_pres.2.1
    inv.trail_ext inv.rsns_pres inv.no_large inv.delayed_zero inv.prop_le hprop_lt_entry
    (hf_eq ▸ inv.fuel_le)
    (hret.elim (fun h => h.1 ▸ by cases mode.stopOnConfl <;> exact Or.inl rfl)
      (fun h => h.1 ▸ by cases mode.stopOnConfl; exact Or.inr rfl; exact Or.inr (Or.inr rfl)))
    (fun _ => ⟨ih3.2.1, ih3.2.2.1, ih3.2.2.2.1, ih3.2.2.2.2.1⟩)
    (fun hr0 => hret.elim (fun h => ⟨h.2, fun _ => ih3.2.1, fun _ => rfl, fun _ =>
        hf_eq ▸ inv.fuel_lt (h.2 ▸ Nat.lt_of_lt_of_le hprop_lt_entry inv.tend_ge)⟩)
      (fun h => absurd (hr0.symm.trans h.1) (by decide)))
    (fun _ hr1 => hret.elim (fun h => absurd (hr1.symm.trans h.1) (by decide))
      (fun h => absurd (hr1.symm.trans h.1) (by decide)))
    (fun hr2 => hret.elim (fun h => absurd (hr2.symm.trans h.1) (by decide)) (fun h => Or.inr h.2))
    rfl hm'' hQ
end OuterHelpers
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
section OuterDispatch
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem outer_iter_idx_facts {prop : BitVec 64} {nlit : BitVec 32} {cv mv : Nat}
    (hmv : mv < 2 * dimacsBound) (hcv : cv ≤ mv) (hp_lt : prop.toNat < mv)
    (hnl_lt : nlit.toNat < 2 * cv) :
    let nl64 := nlit.setWidth 64 <<< 1
    nl64.toNat = 2 * nlit.toNat ∧ (nl64 + 1#64).toNat = nl64.toNat + 1 ∧ 2 * nlit.toNat < 4 * mv ∧
    2 * nlit.toNat + 1 < 4 * mv ∧ ((nlit >>> (1 : Nat)).setWidth 64).toNat = nlit.toNat / 2 ∧
    nlit.toNat / 2 < mv ∧ (prop + 1#64).toNat = prop.toNat + 1 := by
  have hmv31 : mv < 2 ^ 31 := Nat.lt_trans hmv (by decide)
  have hnl64 := bv64_shl1_u32_1 nlit; have h2n1 := mul2_add1_lt_mul4 hnl_lt hcv
  exact ⟨hnl64, bv64_add1_toNat (hnl64.symm ▸ Nat.lt_trans h2n1
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv31 (by decide)) (by decide))),
    Nat.lt_trans (Nat.lt_succ_self _) h2n1, h2n1,
    (Common.bv32_setWidth64_toNat _).trans (Common.bv32_shr1_toNat nlit),
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hnl_lt (Nat.mul_le_mul_left 2 hcv)),
    bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hp_lt) (Nat.lt_trans hmv31 (by decide)))⟩
private def OuterLoopInv (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (h0 : FullHdr) (ext : List (BitVec 64)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (st : PropOuterState) (m' : Mem 64) : Prop :=
  ∃ hMem h vs, PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R m'
private def OuterJ1Inv (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (nlit : BitVec 32) (R : Mem 64 → Prop) (s : OvfJ1St) (m1 : Mem 64) : Prop :=
  PropOvfJ1Inv mode F0 F_cur ctx h vs nlit s.te s.ua s.uf s.tk s.off s.p s.q s.ed s.di s.brk
    s.hMem s.h s.vs (array64 (ctx.hp - 2304#64) ext ⋆ R) m1
private theorem outer_hdr_loads_wp {h0 : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Tup Val [i32] →
      Expr Val Cont [i64]} (hm : (Eq (h0.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k h0.values h0.watch_vec h0.watch_stk h0.arena h0.level h0.reason h0.trail
      h0.trail_pos h0.flags h0.phases h0.delayed (h0.delayed_cap * 3#64) h0.cur_level
      (h0.cur_level.setWidth 32, ())) m) :
    wp Γ Q X (outerLd i64 hp 64 fun vals => outerLd i64 hp 104 fun wvec => outerLd i64 hp 120 fun
      wstk => outerLd i64 hp 112 fun ar => outerLd i64 hp 80 fun lvl => outerLd i64 hp 88 fun rsns
      => outerLd i64 hp 96 fun trl => outerLd i64 hp 360 fun tpos => outerLd i64 hp 800 fun fl =>
      outerLd i64 hp 224 fun ph => outerLd i64 hp 128 fun del => outerLd i64 hp 448 fun dcap =>
      outerBin .mul (.var dcap) (.imm 3) fun dlim => outerLd i64 hp 160 fun clvl =>
      cLet (.trunc 64 32) (.var clvl, ()) fun clvl32 =>
      k vals wvec wstk ar lvl rsns trl tpos fl ph del dlim clvl clvl32) m :=
  wp_outerLd_hdr (by decide) (FullHdr.slice_values h0) hm <| wp_outerLd_hdr (by decide)
    (FullHdr.slice_watch_vec h0) hm <| wp_outerLd_hdr (by decide) (FullHdr.slice_watch_stk h0) hm <|
  wp_outerLd_hdr (by decide) (FullHdr.slice_arena h0) hm <| wp_outerLd_hdr (by decide)
    (FullHdr.slice_level h0) hm <| wp_outerLd_hdr (by decide) (FullHdr.slice_reason h0) hm <|
  wp_outerLd_hdr (by decide) (FullHdr.slice_trail h0) hm <| wp_outerLd_hdr (by decide)
    (FullHdr.slice_trail_pos h0) hm <| wp_outerLd_hdr (by decide) (FullHdr.slice_flags h0) hm <|
  wp_outerLd_hdr (by decide) (FullHdr.slice_phases h0) hm <| wp_outerLd_hdr (by decide)
    (FullHdr.slice_delayed h0) hm <| wp_outerLd_hdr (by decide) (FullHdr.slice_delayed_cap h0) hm <|
  head_wp_mul (va := h0.delayed_cap) (vb := 3#64) rfl rfl <| wp_outerLd_hdr (by decide)
    (FullHdr.slice_cur_level h0) hm <| head_wp_trunc (va := h0.cur_level) rfl (by decide) hk
private theorem outer_wm_loads_wp {h0 : FullHdr} {ext : List (BitVec 64)} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop}
    {k : Bool → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hWm : Γ.Has "kissat_get_watermark4" getWatermark4Spec) (hm6 : M6Geom hp ext)
    (hm : (PropSearchM6Mem hp h0 ext vs0 ⋆ R) m) (hk : ∀ bigbig, (Eq (h0.At hp) ⋆ ArrSet h0
      propSearchArrs vs0 ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m →
      wp Γ Q X (k bigbig h0.fuel h0.unassigned h0.unflushed) m) :
    wp Γ Q X (@Expr.call Val Cont [i64] "kissat_get_watermark4" [i64] [i64] (.var hp, ())
      (fun wm => outerBin .and (.var wm.1) (.imm 2) fun wm2 => outerCmp64 .ne (.var wm2) (.imm 0)
        fun bigbig => outerLd i64 hp 168 fun fuel0 => outerLd i64 hp 792 fun unass0 =>
        outerLd i64 hp 512 fun unfl0 => k bigbig fuel0 unass0 unfl0) .auto) m :=
  head_wp_call rfl (hWm (hp, ()) m _ X ⟨ext, Eq (h0.At hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆ R, hm6,
    by have hm1 : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
         ArrSet h0 propSearchArrs vs0 ⋆ R) m := hm
       rw [sep_comm (Eq (h0.At hp)), sep_assoc (array64 (hp - 2304#64) ext) (Eq (h0.At hp)),
         sep_assoc (array64 (hp - 2304#64) ext) (Eq (h0.At hp) ⋆ ArrSet h0 propSearchArrs vs0)]
         at hm1; exact hm1, fun wm _ hm_wm' =>
      have hm_out : (Eq (h0.At hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆
          (array64 (hp - 2304#64) ext ⋆ R)) m := by
        rw [← sep_assoc, sep_comm (array64 (hp - 2304#64) ext), sep_assoc] at hm_wm'; exact hm_wm'
      have hm_box := sep4_outer_box hm_out
      head_wp_and (va := wm) (vb := 2#64) rfl rfl <| head_wp_cmp_ne (va := wm &&& 2#64) (vb := 0#64)
        rfl rfl <| wp_outerLd_hdr (by decide) (FullHdr.slice_fuel h0) hm_box <|
      wp_outerLd_hdr (by decide) (FullHdr.slice_unassigned h0) hm_box <|
      wp_outerLd_hdr (by decide) (FullHdr.slice_unflushed h0) hm_box (hk _ hm_out)⟩)
private theorem outer_iter_dispatch_wp {trl wvec lvl prop wstkP fuel ticks : BitVec 64}
    {tr wv lv : List (BitVec 32)} {R1 : Mem 64 → Prop}
    {kZero : Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    {kWork : Val i64 → Val i32 → Val i64 → Val i64 → Val i64 → Val i32 → Val i64 →
      Expr Val Cont [i64]}
    (hm : (array (t := i32) trl tr ⋆ (array (t := i32) wvec wv ⋆ (array (t := i32) lvl lv ⋆ R1))) m)
    (htrl_idx : prop.toNat < tr.length) {nlit : BitVec 32}
    (hnlit : (tr[prop.toNat]'htrl_idx) ^^^ 1#32 = nlit)
    (hnl64 : (nlit.setWidth 64 <<< 1).toNat = 2 * nlit.toNat)
    (hnl64p1 : ((nlit.setWidth 64 <<< 1) + 1#64).toNat = 2 * nlit.toNat + 1)
    (hwv0 : 2 * nlit.toNat < wv.length) (hwv1 : 2 * nlit.toNat + 1 < wv.length)
    (hnv_eq : ((nlit >>> (1 : Nat)).setWidth 64).toNat = nlit.toNat / 2)
    (hlv_idx : nlit.toNat / 2 < lv.length)
    (hZ : wp Γ Q X (kZero (fuel - 1#64) (ticks + 1#64) (prop + 1#64)) m)
    (hW : let off := (wv[2 * nlit.toNat]'hwv0).setWidth 64
          let sz := (wv[2 * nlit.toNat + 1]'hwv1).setWidth 64
          sz ≠ 0#64 → wp Γ Q X (kWork (fuel - 1#64) nlit (nlit.setWidth 64 <<< 1) off
            (ticks + 1#64 + ((sz + 31#64) >>> 5)) (lv[nlit.toNat / 2]'hlv_idx) (off + sz)) m) :
    wp Γ Q X (outerBin .sub (.var fuel) (.imm 1) fun fuel1 => nLd32 (.var trl) (.var prop) fun lit
      => outerBin .xor (.var lit) (.imm 1) fun nlit => nZext (.var nlit) fun nl64u =>
      cLet (.sext 32 64) (.imm 1, ()) fun sh1 => outerBin .shl (.var nl64u) (.var sh1.1) fun nl64 =>
      nLd32 (.var wvec) (.var nl64) fun off32 => nZext (.var off32) fun off =>
      outerBin .add (.var nl64) (.imm 1) fun nl64p1 => nLd32 (.var wvec) (.var nl64p1) fun sz32 =>
      nZext (.var sz32) fun sz => outerCmp64 .eq (.var sz) (.imm 0) fun hsz0 => .jnz (.var hsz0)
        (outerBin .add (.var ticks) (.imm 1) fun tk1 => outerBin .add (.var prop) (.imm 1) fun p1 =>
          kZero fuel1 tk1 p1) <|
        outerBin .mul (.var off) (.imm 4) fun pfOff => outerBin .add (.var wstkP) (.var pfOff)
        fun pfPtr => cLet (.prefetch .t0) (.var pfPtr, ()) fun _ => outerBin .add (.var ticks)
        (.imm 1) fun tk1 => outerBin .add (.var sz) (.imm 31) fun sz31 => outerBin .lshr (.var sz31)
        (.imm 5) fun szs => outerBin .add (.var tk1) (.var szs) fun tk' => outerBin .lshr
        (.var nlit) (.imm 1) fun nlvar => nZext (.var nlvar) fun nlv64 => nLd32 (.var lvl)
        (.var nlv64) fun nl_lvl => nAdd64 (.var off) (.var sz) fun ed =>
        kWork fuel1 nlit nl64 off tk' nl_lvl ed) m := by
  subst hnlit; let lit := tr[prop.toNat]'htrl_idx; let off32 := wv[2 * (lit ^^^ 1#32).toNat]'hwv0
  let sz32 := wv[2 * (lit ^^^ 1#32).toNat + 1]'hwv1
  exact head_wp_sub (va := fuel) (vb := 1#64) rfl rfl <| wp_nLd32_eq hm rfl htrl_idx <|
  head_wp_xor (va := lit) (vb := 1#32) rfl rfl <| head_wp_zext (va := lit ^^^ 1#32) rfl
    (by decide) <| head_wp_sext (va := 1#32) rfl (by decide) <|
  head_wp_shl_imm (va := (lit ^^^ 1#32).setWidth 64) rfl (by decide : ((1#32).signExtend 64).toNat %
    64 = 1) <| wp_nLd32_eq (sep_focus2 hm) hnl64 hwv0 <| head_wp_zext (va := off32) rfl
    (by decide) <| head_wp_add (va := (lit ^^^ 1#32).setWidth 64 <<< 1) (vb := 1#64) rfl rfl <|
  wp_nLd32_eq (sep_focus2 hm) hnl64p1 hwv1 <| head_wp_zext (va := sz32) rfl (by decide) <|
  jnz_eq64 (fun _ => head_wp_add (va := ticks) (vb := 1#64) rfl rfl <|
    head_wp_add (va := prop) (vb := 1#64) rfl rfl hZ)
    (fun hnz => head_wp_mul (va := off32.setWidth 64) (vb := 4#64) rfl rfl <|
      head_wp_add (va := wstkP) (vb := off32.setWidth 64 * 4#64) rfl rfl <| head_wp_prefetch <|
      head_wp_add (va := ticks) (vb := 1#64) rfl rfl <| head_wp_add (va := sz32.setWidth 64)
        (vb := 31#64) rfl rfl <| head_wp_lshr_imm (va := sz32.setWidth 64 + 31#64) rfl
        (by decide : (5#64).toNat % 64 = 5) <| head_wp_add (va := ticks + 1#64)
        (vb := (sz32.setWidth 64 + 31#64) >>> 5) rfl rfl <| head_wp_lshr_imm (va := lit ^^^ 1#32)
        rfl (by decide : (1#32).toNat % 32 = 1) <| head_wp_zext (va := (lit ^^^ 1#32) >>> (1 : Nat))
        rfl (by decide) <| wp_nLd32_eq (sep_focus3 hm) hnv_eq hlv_idx <|
      head_wp_add (va := off32.setWidth 64) (vb := sz32.setWidth 64) rfl rfl (hW hnz))
end OuterDispatch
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
  have hm_h := sep4_l_head hm; refine outer_hdr_loads_wp hm_h ?_
  have hAfter : ∀ recPh, (mode.dynProb = true → recPh = decide (h0.probing = 0#64)) →
      (mode.dynProb = false → recPh = true) → wp Γ Q X (outerAfterRecNewExpr mode ignoreArg mkLoop
      hp h0.propagated h0.trail_end h0.watch_stk h0.values h0.watch_vec h0.arena h0.level h0.reason
      h0.trail h0.trail_pos h0.flags h0.phases h0.delayed (h0.delayed_cap * 3#64) h0.cur_level
      (h0.cur_level.setWidth 32) recPh) m := fun recPh hrec_t hrec_f => by
    unfold outerAfterRecNewExpr
    have hig64 : ignoreArg.val = ignoreVal := by cases hign_arg with | inl h | inr h => rw [h]; rfl
    have hno_ign_use : mode.useIgnore = false → ignoreVal = 4294967295#64 := by
      cases hc : hasIgnoreCheck; exact fun _ => (hno_ign hc).2; exact hign_mode hc
    refine outer_wm_loads_wp hWm hm6 hm fun bigbig hm_out => ?_
    let ctx : PropStaticCtx := ⟨hp, h0.values, h0.flags, h0.level, h0.reason, h0.trail,
      h0.trail_pos, h0.watch_vec, h0.arena, h0.phases, h0.delayed, h0.delayed_cap * 3#64,
      h0.cur_level, BitVec.truncate 32 h0.cur_level, recPh, bigbig, ignoreArg.val⟩
    refine wp_while_state (ts := [i64, i64, i64, i64, i64, i64, i64])
      PropOuterState.proj PropOuterState.measure (OuterLoopInv mode F0 F_cur ctx h0 ext vs0 R)
      (fun _ hJ0 => hJ0 ⟨h0.propagated, h0.trail_end, h0.watch_stk, h0.fuel, h0.unassigned,
        h0.unflushed, 0#64⟩ m ⟨h0, h0, vs0, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, hrec_t, fun hf => ⟨hrec_f hf, hdyn0 hf⟩⟩, FullHdr.CfgEq.refl h0,
        FullHdr.CfgEq.refl h0, PropSearchHdrPres.refl h0, ⟨hb0.dense.trail_end_le,
          hb0.dense.propagated_le⟩, ⟨rfl, rfl, hoom0, rfl, hdm0, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl⟩, PropSearchHdrPres.refl h0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdm0, rfl,
          hoom0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Nat.le_refl _,
        hb0.dense.propagated_le, Nat.le_refl _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _),
        hb0, hl0, fun _ _ => rfl, hcw0, hwat0, hnd0, arenaPermEq_refl h0.arena_len.toNat vs0.arena,
        propTrailExt_refl h0 vs0, propTrailRsnsPres_refl h0 vs0, propValsLvlPres_refl h0 vs0, id,
        fun _ => rfl, hm_out⟩⟩)
      (fun _ st m' hinv hRec =>
        hinv.elim fun hMem h1 => h1.elim fun h h2 => h2.elim fun vs inv => by
        rw [Blocks.get_here]; dsimp only [PropOuterState.proj, Prod.fst, Prod.snd]
        have hm_hdr_box := sep4_outer_box inv.mem
        refine jnz_ult64 (fun hlt_st => jnz_eq64 (fun hfeq =>
          outer_store5_wp (.imm 0) (ticksWrapExpr mode.dynProb ctx.hp st.ticks
            (.ret (.imm 2, ()))) hm_hdr_box fun _ hm1 => outer_early_exit_wp (doFlush := false)
            hAddTicks hm6 hdyn0 hmode_cb (by rw [decide_eq_false (by decide), Bool.and_false])
            (hprop_lt_entry := hlt0) inv hfeq.symm (Or.inr ⟨rfl, rfl⟩) (sep4_outer_to_m6 hm1) hQ)
          (fun hfeq => ?_)) (fun hnp =>
          outer_store5_wp (.var st.fuel) (ticksWrapExpr mode.dynProb ctx.hp st.ticks
            (if !mode.dynProb then searchRootFlushExpr false st.unfl ctx.hp else .ret (.imm 0, ())))
            hm_hdr_box fun _ hm1 => outer_early_exit_wp (doFlush := !mode.dynProb) hAddTicks
            hm6 hdyn0 hmode_cb (by cases mode.dynProb <;> rfl) (hprop_lt_entry := hlt0) inv rfl
            (Or.inl ⟨rfl, BitVec.eq_of_toNat_eq (Nat.le_antisymm inv.prop_le (Nat.le_of_not_lt
              hnp))⟩) (sep4_outer_to_m6 hm1) hQ)
        clear hm_hdr_box
        have hprop_h : st.prop.toNat < h.trail_end.toNat := inv.hdr_sync.1 ▸ hlt_st
        have hprop_mv := Nat.lt_of_lt_of_le hprop_h
          (Nat.le_trans inv.bounds.dense.trail_end_le inv.bounds.dense.cur_vars_le)
        have htrl_idx : st.prop.toNat < vs.trail.length :=
          (inv.lens .trail (by decide)).symm ▸ hprop_mv
        let lit := vs.trail[st.prop.toNat]'htrl_idx
        have hlit_eq : vs.trail[st.prop.toNat]? = some lit := List.getElem?_eq_getElem htrl_idx
        have hlit_get : (vs.trail[st.prop.toNat]?.getD 0#32).toNat = lit.toNat := by
          rw [hlit_eq, Option.getD_some]
        have hx := bv32_xor1_props (hlit_get ▸ inv.core.trail_lits_lt st.prop.toNat hprop_h)
        let nlit := lit ^^^ 1#32
        have hidx := outer_iter_idx_facts inv.bounds.dense.max_vars_lt inv.bounds.dense.cur_vars_le
          hprop_mv hx.1
        have hwv0 : 2 * nlit.toNat < vs.watch_vec.length :=
          (inv.lens .watch_vec (by decide)).symm ▸ hidx.2.2.1
        have hwv1 : 2 * nlit.toNat + 1 < vs.watch_vec.length :=
          (inv.lens .watch_vec (by decide)).symm ▸ hidx.2.2.2.1
        have hlv_idx : nlit.toNat / 2 < vs.level.length :=
          (inv.lens .level (by decide)).symm ▸ hidx.2.2.2.2.2.1
        have hf1 := bv64_sub1_toNat hfeq
        have hm_c3 := inv.mem
        rw [ArrSet.carve [.trail, .watch_vec, .level] (by decide) propSearchArrs_nodup
          (by decide), ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm_c3
        simp only [arrset_simp] at hm_c3
        rw [show h.trail = h0.trail from congrArg FullHdrCfg.trail inv.cfg_eq,
          show h.watch_vec = h0.watch_vec from congrArg FullHdrCfg.watch_vec inv.cfg_eq,
          show h.level = h0.level from congrArg FullHdrCfg.level inv.cfg_eq,
          ← sep_assoc (Eq (hMem.At hp)), sep_comm (Eq (hMem.At hp)), sep_assoc, sep_assoc,
          sep_assoc, sep_assoc] at hm_c3
        refine outer_iter_dispatch_wp hm_c3 htrl_idx rfl hidx.1
          (hidx.1 ▸ hidx.2.1) hwv0 hwv1 hidx.2.2.2.2.1 hlv_idx (head_wp_jump rfl rfl (hRec
            ⟨st.prop + 1#64, st.tend, st.wstk, st.fuel - 1#64, st.unass, st.unfl, st.ticks + 1#64⟩
            m' (by dsimp only [PropOuterState.measure]; rw [hf1]
                   exact Nat.sub_lt (bv64_toNat_pos_of_ne_zero hfeq) (by decide)) ⟨_, _, _,
            { inv with
              prop_ge := hidx.2.2.2.2.2.2.symm ▸ Nat.le_trans inv.prop_ge (Nat.le_succ _)
              prop_le := hidx.2.2.2.2.2.2.symm ▸ Nat.succ_le_of_lt hlt_st
              fuel_le := hf1.symm ▸ Nat.le_trans (Nat.sub_le _ 1) inv.fuel_le
              fuel_lt := fun _ => hf1.symm ▸ Nat.lt_of_lt_of_le
                (Nat.sub_lt (bv64_toNat_pos_of_ne_zero hfeq) (by decide)) inv.fuel_le }⟩))
          fun hsz_nz' => ?_
        have hwv_c := inv.ctx_valid.2.2.2.2.2.2.1; have har_c := inv.ctx_valid.2.2.2.2.2.2.2.1
        have hdel_c := inv.ctx_valid.2.2.2.2.2.2.2.2.2.1
        have om_r := inv.mem_sync.2.2.2.2.2.2.2.2.2.2
        have ih_r := inv.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.2
        unfold postOvfFlushNewExpr
        exact wp_join_state (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool])
          OvfJ1St.proj (OuterJ1Inv mode F0 F_cur ctx h ext vs nlit R) (fun _ s m1 hj1 => by
            rw [Blocks.get_here]; dsimp only [OvfJ1St.proj, Prod.fst, Prod.snd]
            refine ovf_tail_bridge_new hFlushSlow hwv_c hdel_c hidx.1 inv.wstk_eq hj1
              fun wp' cf' hMem' h' vs' m'' ho => jnz_ne64 (fun hcf0 => ?_) (fun hcf0 => by
                subst hcf0; have hst := outer_step_cont_inv inv hlt_st hfeq ho
                exact head_wp_add (va := st.prop) (vb := 1#64) rfl rfl
                  (head_wp_jump rfl rfl (hRec _ m'' hst.2 ⟨_, _, _, hst.1⟩)))
            by_cases hdp_f : mode.dynProb = false
            · rw [show (!mode.dynProb) = true by rw [hdp_f]; rfl, ite_eq_left rfl]
              exact searchBreakExtDecrExpr_wp (hExtGet hdp_f) (hExtSet hdp_f) ((inv.hdr_pres.trans
                ho.hdr_pres).cfg.symm.trans (inv.hdr_pres.trans ho.mem_pres).cfg) (ho.lens
                .glue_used (by decide)) ho.mem fun gu' mBreak hlen_gu h23_gu hmBreak =>
                outer_onBrk_wp hAddTicks hm6 hdyn0 hmode_cb (fun _ => hig64) hno_ign_use hlt0 inv
                  hlt_st hfeq ho hcf0 hlen_gu h23_gu hmBreak hQ
            · rw [show (!mode.dynProb) = false by
                cases hdp : mode.dynProb; exact absurd hdp hdp_f; rfl, ite_eq_right (by decide)]
              exact outer_onBrk_wp (gu' := vs'.glue_used) hAddTicks hm6 hdyn0 hmode_cb
                (fun _ => hig64) hno_ign_use hlt0 inv hlt_st hfeq ho hcf0
                (ho.lens .glue_used (by decide)) rfl (arrVals_set_gu_self vs' ▸ ho.mem) hQ)
          (fun _ hJ1 => hLoop hwv_c har_c inv.wstk_eq hidx.1 (outer_init_inner_inv inv hlt_st
            hlit_eq (by dsimp only [watchOff]; rw [Common.bv32_setWidth64_toNat,
              List.getElem?_eq_getElem hwv0, Option.getD_some]) (by dsimp only [watchSize]; rw
              [Common.bv32_setWidth64_toNat, List.getElem?_eq_getElem hwv1, Option.getD_some])
            hsz_nz' rfl) (propSearchHdrPres_of_common inv.hdr_pres inv.mem_pres)
            (om_r.2.2.2.1.trans ih_r.1.symm) (om_r.2.2.2.2.trans ih_r.2.1.symm)
            (om_r.1.trans ih_r.2.2.1.symm) (by rw [List.getElem?_eq_getElem hlv_idx,
              Option.getD_some]) ⟨st.prop.toNat, hprop_h, by rw [hlit_get, hx.2.2, Nat.xor_assoc,
              Nat.xor_self, Nat.xor_zero]⟩ (fun hc => ⟨fun _ => hig64.symm, hign_mode hc⟩)
            (fun hfc => (hno_ign hfc).1) inv.mem fun te1 ua1 uf1 tk1 off1 p1 q1 ed1 di1 brk1 ovf1
              hMem1 h1 vs1 m1 hj1 => hJ1 ⟨te1, ua1, uf1, tk1, off1, p1, q1, ed1, di1, brk1, ovf1,
              hMem1, h1, vs1⟩ m1 hj1))
  by_cases hd : mode.dynProb = true
  · rw [ite_eq_left hd]
    exact wp_outerLd_hdr (by decide) (FullHdr.slice_probing h0) hm_h <| head_wp_cmp_eq
      (va := h0.probing) (vb := 0#64) rfl rfl (hAfter _ (fun _ => by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]) (fun h => absurd (hd.symm.trans h)
        (by decide)))
  · rw [ite_eq_right hd]; exact hAfter true (fun h => absurd h hd) (fun _ => rfl)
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
  have hndp : (!mode.dynProb) = false := by rw [hcd]; rfl
  unfold propEntryNewExpr; have hm_h := sep4_l_head hm
  refine wp_outerLd_hdr (by decide) (FullHdr.slice_propagated h) hm_h <|
    wp_outerLd_hdr (by decide) (FullHdr.slice_trail_end h) hm_h <|
    jnz_uge64 (fun hge => head_wp_ret rfl
      (hQ 0#64 h ext vs m (searchPropPost_noop hm6 hb hl hcw hwat hnd hge (Or.inl rfl)) hm))
      (fun hlt => wp_outerLd_hdr (by decide) (FullHdr.slice_oom h) hm_h <|
        jnz_ne64 (fun hoom => head_wp_ret rfl
          (hQ 2#64 h ext vs m (searchPropPost_entry_oom hm6 hb hl hcw hwat hnd hlt hoom) hm))
          (fun hoom => outerLoopBodyNewExpr_wp hWm hAddTicks hFlushSlow
            (fun hf => absurd (hcd.symm.trans hf) (by decide))
            (fun hf => absurd (hcd.symm.trans hf) (by decide)) hLoop
            (fun h => absurd (hndp.symm.trans h) (by decide)) hm6 hb hl hcw hwat hnd hdm hlt hdyn
            rfl rfl hoom hign_arg hign_mode hno_ign hm fun r hFin ext' vsFin mFin hpost hmFin => by
              rw [hndp] at hpost; exact hQ r hFin ext' vsFin mFin hpost hmFin))
set_option maxRecDepth 20000 in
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
  dsimp only [Func.wp]; rw [kissat_propagate_ignore_hot_body_eq]
  exact propEntryNewExpr_wp (mode := modeIgnore) (hasIgnoreCheck := true) (ignoreArg := Arg.var
    ignore_ref) (ignoreVal := ignore_ref) hWm (fun _ => hAddTicks) hFlushSlow (fun hwv har hws hnl
    hinv hpM hc0 hc1 hst hnlv hnon him hni hm0 hj1 => postOvfFlushLoopConflNewExpr_wp hFlushWatches
    hPushOvf hDeact hwv har hws hnl rfl hinv hpM hc0 hc1 hst hnlv hnon (Or.inl rfl) him hni hm0 hj1)
    hm6 hb hl hcw hwat hnd hdm (fun h => absurd h (by decide)) rfl (Or.inl rfl) (fun _ hf => absurd
    hf (by decide)) (fun hf => absurd hf (by decide)) hm hQ
end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
