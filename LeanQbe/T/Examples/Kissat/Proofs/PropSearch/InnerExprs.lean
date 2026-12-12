/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers

/-!
# Shared Inner Watch-Scan C0 Expressions (`PropSearch/InnerExprs.lean`)

Pure C0 expression builders for the inner watch-list scan (`innerBinStepExpr`,
`innerScanSubExpr`, `innerScanWrapExpr`, `innerStorePairContExpr`, `maxLvlExactExpr`,
`innerReplDelOvfExpr`, `innerReplDelExpr`, `innerNoReplBodyExpr`, `innerNoReplExpr`,
`innerLargeScanExpr`, `innerLargeNonGarbExpr`, `innerLargeStepExpr`, `innerLoopExpr`),
extracted so `InnerBin`, `InnerLarge*`, `InnerScan`, and `PostOvf*` elaborate in parallel.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.PropSearch

/-- Binary-watch inner step matching `prop_named.txt` lines `835-970` (`ignore`),
`2469-2640` (`search`), and `4036-4110` (`beyond`). -/
@[expose] public noncomputable def innerBinStepExpr (dynProb stopOnConfl : Bool) (ctx
    : PropStaticCtx)
    (wstkPtr : BitVec 64) (notLit32 w0 nl_lvl : BitVec 32) (st : PropInnerState)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConfl : BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.add i64) (Arg.var st.p, Arg.imm 1, ()) fun p1 =>
  cLet (OpCode.and i32) (Arg.var w0, Arg.imm 2147483647, ()) fun other =>
  cLet (OpCode.zext 32 64) (Arg.var other.fst, ()) fun o64 =>
  cLet (OpCode.add i64) (Arg.var ctx.valsPtr, Arg.var o64.fst, ()) fun ovaddr =>
  cLd i8 (Arg.var ovaddr.fst) fun ov =>
  cLet (OpCode.mul i64) (Arg.var st.q, Arg.imm 4, ()) fun qoff =>
  cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff.fst, ()) fun qaddr =>
  cSt i32 (Arg.var w0) (Arg.var qaddr.fst)
  (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 1, ()) fun q1 =>
   cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ()) fun z8 =>
   cLet (OpCode.sext 8 32) (Arg.var ov, ()) fun ov32 =>
   cLet (OpCode.sext 8 32) (Arg.var z8.fst, ()) fun z32 =>
   cLet (OpCode.cmp CmpOp.sgt i32 Ty.bool) (Arg.var ov32.fst, Arg.var z32.fst, ()) fun csgt =>
   Expr.jnz (Arg.var csgt.fst)
     (Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var st.ticks,
       Arg.var p1.fst, Arg.var q1.fst, Arg.var st.di, ()))
     (cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ()) fun z8' =>
      cLet (OpCode.sext 8 32) (Arg.var ov, ()) fun ov32' =>
      cLet (OpCode.sext 8 32) (Arg.var z8'.fst, ()) fun z32' =>
      cLet (OpCode.cmp CmpOp.slt i32 Ty.bool)
        (Arg.var ov32'.fst, Arg.var z32'.fst, ()) fun cslt =>
      Expr.jnz (Arg.var cslt.fst)
        (if stopOnConfl then
           cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 528, ()) fun ctp =>
           cSt i64 (Arg.imm 1) (Arg.var ctp.fst)
           (cLet (OpCode.zext 32 64) (Arg.var notLit32, ()) fun nl64 =>
            cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 536, ()) fun l0p =>
            cSt i64 (Arg.var nl64.fst) (Arg.var l0p.fst)
            (cLet (OpCode.zext 32 64) (Arg.var other.fst, ()) fun o64' =>
             cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 544, ()) fun l1p =>
             cSt i64 (Arg.var o64'.fst) (Arg.var l1p.fst)
             (kConfl other.fst p1.fst q1.fst)))
         else
           Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
             Arg.var st.ticks, Arg.var p1.fst, Arg.var q1.fst, Arg.var st.di, ()))
        (cLet (OpCode.add i64) (Arg.var st.ticks, Arg.imm 1, ()) fun ticks1 =>
         assignCoreExpr dynProb true ctx other.fst notLit32 0#32 nl_lvl
           st.tend st.unass st.unfl fun unass1 tend1 unfl' =>
         Expr.jump jLp (Arg.var tend1, Arg.var unass1, Arg.var unfl', Arg.var ticks1.fst,
           Arg.var p1.fst, Arg.var q1.fst, Arg.var st.di, ()))))


/-- Scans `arena[cbase3 + r]` for `r` in `[rInit, limit)` looking for a non-falsified
replacement literal (`sext values[lit] >=s 0`). -/
@[expose] public noncomputable def innerScanSubExpr (rInit : Arg Val i64) (limit : BitVec 64)
    (defLit : Arg Val i32) (defOk : Arg Val Ty.bool) (ctx : PropStaticCtx) (cbase3 : BitVec 64)
    (kBreak : Arg Val i64 → Arg Val i32 → Arg Val Ty.bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Jlp =>
      Blocks.cons
        (fun b =>
          let r := b.1
          cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (Arg.var r, Arg.var limit, ())
            fun cond =>
            Expr.jnz (Arg.var cond.1)
              (cLet (OpCode.add i64) (Arg.var cbase3, Arg.var r, ()) fun lidx =>
                cLet (OpCode.mul i64) (Arg.var lidx.1, Arg.imm 4, ()) fun loff =>
                  cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var loff.1, ()) fun laddr =>
                    cLd i32 (Arg.var laddr.1) fun lit =>
                      cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun lz =>
                        cLet (OpCode.add i64) (Arg.var ctx.valsPtr, Arg.var lz.1, ()) fun vaddr =>
                          cLd i8 (Arg.var vaddr.1) fun lv =>
                            cLet (OpCode.trunc 32 8) (Arg.imm 0, ()) fun z8 =>
                              cLet (OpCode.sext 8 32) (Arg.var lv, ()) fun slv =>
                                cLet (OpCode.sext 8 32) (Arg.var z8.1, ()) fun sz8 =>
                                  cLet (OpCode.cmp CmpOp.sge i32 Ty.bool (by decide))
                                    (Arg.var slv.1, Arg.var sz8.1, ()) fun nonneg =>
                                    Expr.jnz (Arg.var nonneg.1)
                                      (kBreak (Arg.var r) (Arg.var lit) (Arg.imm true))
                                      (cLet (OpCode.add i64) (Arg.var r, Arg.imm 1, ()) fun r1 =>
                                        Expr.jump Jlp.1 (Arg.var r1.1, ())))
              (kBreak (Arg.var r) defLit defOk))
        Blocks.nil)
    fun Jlp => Expr.jump Jlp.1 (rInit, ())

/-- Two-pass wraparound scan `[pos64, csz64)` then `[2, pos64)` matching `Src.PropSearch`. -/
@[expose] public noncomputable def innerScanWrapExpr (ctx : PropStaticCtx) (cbase3 csz64 pos64
    : BitVec 64)
    (kFound : BitVec 64 → BitVec 32 → Expr Val Cont [i64])
    (kNotFound : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i32, Ty.bool]])
    (fun _ =>
      Blocks.cons
        (fun b1 =>
          let ri1 := b1.1
          let repl1 := b1.2.1
          let found1 := b1.2.2.1
          Expr.group (sig := [[i64, i32, Ty.bool]])
            (fun _ =>
              Blocks.cons
                (fun b2 =>
                  let ri := b2.1
                  let repl := b2.2.1
                  let found := b2.2.2.1
                  Expr.jnz (Arg.var found) (kFound ri repl) kNotFound)
                Blocks.nil)
            fun J2 =>
            Expr.jnz (Arg.var found1)
              (Expr.jump J2.1 (Arg.var ri1, Arg.var repl1, Arg.var found1, ()))
              (Expr.group (sig := [[i64, i32, Ty.bool]])
                (fun _ =>
                  Blocks.cons
                    (fun b3 =>
                      Expr.jump J2.1 (Arg.var b3.1, Arg.var b3.2.1, Arg.var b3.2.2.1, ()))
                    Blocks.nil)
                fun J3 =>
                innerScanSubExpr (Arg.imm 2) pos64 (Arg.var repl1) (Arg.var found1) ctx cbase3
                  fun r l f => Expr.jump J3.1 (r, l, f, ())))
        Blocks.nil)
    fun J1 =>
    innerScanSubExpr (Arg.var pos64) csz64 (Arg.imm 0) (Arg.imm false) ctx cbase3 fun r l f =>
      Expr.jump J1.1 (r, l, f, ())

/-- Stores `(lit, cref)` at `watch_stk[q..q+1]` and continues `jLp` with `(tk', p2, q + 2)`. -/
@[expose] public noncomputable def innerStorePairContExpr (wstkPtr : BitVec 64) (lit cref
    : BitVec 32)
    (st : PropInnerState) (tk' p2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.mul i64) (Arg.var st.q, Arg.imm 4, ()) fun qoff0 =>
    cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff0.1, ()) fun qaddr0 =>
      cSt i32 (Arg.var lit) (Arg.var qaddr0.1)
        (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 1, ()) fun q1 =>
          cLet (OpCode.mul i64) (Arg.var q1.1, Arg.imm 4, ()) fun qoff1 =>
            cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff1.1, ()) fun qaddr1 =>
              cSt i32 (Arg.var cref) (Arg.var qaddr1.1)
                (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 2, ()) fun q2 =>
                  Expr.jump jLp
                    (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var tk',
                      Arg.var p2, Arg.var q2.1, Arg.var st.di, ())))


/-- Exact `Src.PropSearch` max-level calculation when `cbase = cref64 + 3` and
`csz64 = zext csz32` are already in SSA registers before entering `if (nl_lvl < cur_lvl)`. -/
@[expose] public noncomputable def maxLvlExactExpr (arenaPtr lvlPtr : BitVec 64)
    (nl_lvl cur_lvl other : BitVec 32) (cbase csz64 : BitVec 64)
    (kAlvl : BitVec 32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun _ => Blocks.cons (fun b => kAlvl b.1) Blocks.nil) fun Js =>
    cLet (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
      (Arg.var nl_lvl, Arg.var cur_lvl, ()) fun c =>
      Expr.jnz (Arg.var c.1)
        (Expr.group (sig := [[i32, i64]])
          (fun Jlp =>
            Blocks.cons
              (fun b =>
                cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                  (Arg.var b.2.1, Arg.var csz64, ()) fun cond =>
                  Expr.jnz (Arg.var cond.1)
                    (cLet (OpCode.add i64) (Arg.var cbase, Arg.var b.2.1, ()) fun idx =>
                      cLet (OpCode.mul i64) (Arg.var idx.1, Arg.imm 4, ()) fun off =>
                        cLet (OpCode.add i64) (Arg.var arenaPtr, Arg.var off.1, ()) fun addr =>
                          cLd i32 (Arg.var addr.1) fun litk =>
                            Expr.group (sig := [[i32]])
                              (fun _ =>
                                Blocks.cons
                                  (fun bmax =>
                                    cLet (OpCode.add i64) (Arg.var b.2.1, Arg.imm 1, ()) fun bi1 =>
                                      Expr.jump Jlp.1 (Arg.var bmax.1, Arg.var bi1.1, ()))
                                  Blocks.nil)
                              fun Jmax =>
                              cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                                (Arg.var litk, Arg.var other, ()) fun cne =>
                                Expr.jnz (Arg.var cne.1)
                                  (cLet (OpCode.lshr i32) (Arg.var litk, Arg.imm 1, ()) fun v =>
                                    cLet (OpCode.zext 32 64) (Arg.var v.1, ()) fun v64 =>
                                      cLet (OpCode.mul i64) (Arg.var v64.1, Arg.imm 4, ())
                                        fun loff =>
                                        cLet (OpCode.add i64)
                                          (Arg.var lvlPtr, Arg.var loff.1, ()) fun laddr =>
                                          cLd i32 (Arg.var laddr.1) fun klvl =>
                                            Expr.group (sig := [[i32]])
                                              (fun _ =>
                                                Blocks.cons
                                                  (fun bres =>
                                                    Expr.jump Jmax.1 (Arg.var bres.1, ()))
                                                  Blocks.nil)
                                              fun Jugt =>
                                              cLet (OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide))
                                                (Arg.var klvl, Arg.var b.1, ()) fun cgt =>
                                                Expr.jnz (Arg.var cgt.1)
                                                  (Expr.jump Jugt.1 (Arg.var klvl, ()))
                                                  (Expr.jump Jugt.1 (Arg.var b.1, ())))
                                  (Expr.jump Jmax.1 (Arg.var b.1, ())))
                    (Expr.jump Js.1 (Arg.var b.1, ())))
              Blocks.nil)
          fun Jlp => Expr.jump Jlp.1 (Arg.imm 0, Arg.imm 0, ()))
        (Expr.jump Js.1 (Arg.var nl_lvl, ()))


/-- Inner large-clause watch-replacement delayed-push branch with overflow exit: checks
`di < dlim`; if in bounds, swaps `[0]/[1]/[ri]` in `arena` (`other, repl, notLit32`),
pushes `(repl, other, cref)` to `delayed[di..di+2]`, and passes `di + 3` to `kAfterDi`;
otherwise branches to `kOvf`. -/
@[expose] public noncomputable def innerReplDelOvfExpr (arenaPtr delPtr dlim : BitVec 64)
    (other repl notLit32 cref : BitVec 32) (cbase3 ri di : BitVec 64)
    (kAfterDi : BitVec 64 → Expr Val Cont [i64]) (kOvf : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (Arg.var di, Arg.var dlim, ()) fun colt =>
    Expr.jnz (Arg.var colt.1)
      (cLet (OpCode.mul i64) (Arg.var cbase3, Arg.imm 4, ()) fun aoff0 =>
        cLet (OpCode.add i64) (Arg.var arenaPtr, Arg.var aoff0.1, ()) fun ap0 =>
          cSt i32 (Arg.var other) (Arg.var ap0.1)
            (cLet (OpCode.add i64) (Arg.var cbase3, Arg.imm 1, ()) fun cb1 =>
              cLet (OpCode.mul i64) (Arg.var cb1.1, Arg.imm 4, ()) fun aoff1 =>
                cLet (OpCode.add i64) (Arg.var arenaPtr, Arg.var aoff1.1, ()) fun ap1 =>
                  cSt i32 (Arg.var repl) (Arg.var ap1.1)
                    (cLet (OpCode.add i64) (Arg.var cbase3, Arg.var ri, ()) fun cbr =>
                      cLet (OpCode.mul i64) (Arg.var cbr.1, Arg.imm 4, ()) fun aoffr =>
                        cLet (OpCode.add i64) (Arg.var arenaPtr, Arg.var aoffr.1, ()) fun apr =>
                          cSt i32 (Arg.var notLit32) (Arg.var apr.1)
                            (cLet (OpCode.mul i64) (Arg.var di, Arg.imm 4, ()) fun doff0 =>
                              cLet (OpCode.add i64) (Arg.var delPtr, Arg.var doff0.1, ()) fun dp0 =>
                                cSt i32 (Arg.var repl) (Arg.var dp0.1)
                                  (cLet (OpCode.add i64) (Arg.var di, Arg.imm 1, ()) fun di1 =>
                                    cLet (OpCode.mul i64) (Arg.var di1.1, Arg.imm 4, ())
                                      fun doff1 =>
                                      cLet (OpCode.add i64) (Arg.var delPtr, Arg.var doff1.1, ())
                                        fun dp1 =>
                                        cSt i32 (Arg.var other) (Arg.var dp1.1)
                                          (cLet (OpCode.add i64) (Arg.var di, Arg.imm 2, ())
                                            fun di2 =>
                                            cLet (OpCode.mul i64) (Arg.var di2.1, Arg.imm 4, ())
                                              fun doff2 =>
                                              cLet (OpCode.add i64)
                                                (Arg.var delPtr, Arg.var doff2.1, ()) fun dp2 =>
                                                cSt i32 (Arg.var cref) (Arg.var dp2.1)
                                                  (cLet (OpCode.add i64) (Arg.var di, Arg.imm 3, ())
                                                    fun di3 => kAfterDi di3.1)))))))
      kOvf


/-- Full watch-replacement dispatch (`hasReplSelf = true` wraps `innerReplDelOvfExpr` in
the `repl == notLit32` check + `J160` 7-arg join; `hasReplSelf = false` calls
`innerReplDelOvfExpr` directly). -/
@[expose] public noncomputable def innerReplDelExpr (hasReplSelf : Bool) (ctx : PropStaticCtx)
    (wstkPtr : BitVec 64) (other repl notLit32 cref : BitVec 32)
    (cbase3 ri : BitVec 64) (st : PropInnerState) (tk2 p2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kOvf : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  if hasReplSelf then
    Expr.group (sig := [[i64, i64, Ty.bool, i32, i32, i32, i64]])
      (fun _ =>
        Blocks.cons
          (fun b =>
            Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var tk2,
              Arg.var p2, Arg.var b.1, Arg.var b.2.1, ()))
          Blocks.nil)
      fun J160 =>
      cLet (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide)) (Arg.var repl, Arg.var notLit32, ())
        fun ceq =>
        Expr.jnz (Arg.var ceq.1)
          (cLet (OpCode.mul i64) (Arg.var cbase3, Arg.imm 4, ()) fun aoff0 =>
            cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var aoff0.1, ()) fun ap0 =>
              cSt i32 (Arg.var other) (Arg.var ap0.1)
                (cLet (OpCode.add i64) (Arg.var cbase3, Arg.imm 1, ()) fun cb1 =>
                  cLet (OpCode.mul i64) (Arg.var cb1.1, Arg.imm 4, ()) fun aoff1 =>
                    cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var aoff1.1, ()) fun ap1 =>
                      cSt i32 (Arg.var repl) (Arg.var ap1.1)
                        (cLet (OpCode.add i64) (Arg.var cbase3, Arg.var ri, ()) fun cbr =>
                          cLet (OpCode.mul i64) (Arg.var cbr.1, Arg.imm 4, ()) fun aoffr =>
                            cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var aoffr.1, ())
                              fun apr =>
                              cSt i32 (Arg.var notLit32) (Arg.var apr.1)
                                (cLet (OpCode.mul i64) (Arg.var st.q, Arg.imm 4, ()) fun qoff =>
                                  cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff.1, ())
                                    fun qp0 =>
                                    cSt i32 (Arg.var other) (Arg.var qp0.1)
                                      (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 1, ()) fun q1 =>
                                        cLet (OpCode.mul i64) (Arg.var q1.1, Arg.imm 4, ())
                                          fun qoff1 =>
                                          cLet (OpCode.add i64)
                                            (Arg.var wstkPtr, Arg.var qoff1.1, ()) fun qp1 =>
                                            cSt i32 (Arg.var cref) (Arg.var qp1.1)
                                              (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 2, ())
                                                fun q2 =>
                                                Expr.jump J160.1 (Arg.var q2.1, Arg.var st.di,
                                                  Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0,
                                                  Arg.imm 0, ())))))))
          (innerReplDelOvfExpr ctx.arenaPtr ctx.delPtr ctx.dlim other repl notLit32 cref cbase3 ri
            st.di (fun di' => Expr.jump J160.1 (Arg.var st.q, Arg.var di', Arg.imm false,
              Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ())) kOvf)
  else
    innerReplDelOvfExpr ctx.arenaPtr ctx.delPtr ctx.dlim other repl notLit32 cref cbase3 ri st.di
      (fun di' => Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
        Arg.var tk2, Arg.var p2, Arg.var st.q, Arg.var di', ())) kOvf


/-- Inner large-clause no-replacement body: if `ov < 0`, records type-2 conflict (or skips
to `jLp` when `stopOnConfl = false`); otherwise computes max level (`maxLvlExactExpr`)
and assigns `other` with reason `cref` via `assignCoreExpr`. -/
@[expose] public noncomputable def innerNoReplBodyExpr (dynProb stopOnConfl : Bool) (ctx
    : PropStaticCtx)
    (ov : BitVec 8) (other notLit32 cref : BitVec 32) (cbase3 csz64 : BitVec 64)
    (nl_lvl : BitVec 32) (st : PropInnerState) (p2 q2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.trunc 32 8) (Arg.imm 0, ()) fun z8 =>
    cLet (OpCode.sext 8 32) (Arg.var ov, ()) fun ov32 =>
      cLet (OpCode.sext 8 32) (Arg.var z8.1, ()) fun z32 =>
        cLet (OpCode.cmp CmpOp.slt i32 Ty.bool (by decide))
          (Arg.var ov32.1, Arg.var z32.1, ()) fun cslt =>
          Expr.jnz (Arg.var cslt.1)
            (if stopOnConfl then
              cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 528, ()) fun ctp =>
                cSt i64 (Arg.imm 2) (Arg.var ctp.1)
                  (cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64 =>
                    cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 176, ()) fun crp =>
                      cSt i64 (Arg.var cr64.1) (Arg.var crp.1)
                        (kConflLarge st.ticks p2 q2))
            else
              Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var st.ticks,
                Arg.var p2, Arg.var q2, Arg.var st.di, ()))
            (cLet (OpCode.add i64) (Arg.var st.ticks, Arg.imm 1, ()) fun tk2 =>
              maxLvlExactExpr ctx.arenaPtr ctx.lvlPtr nl_lvl ctx.cur_lvl32 other cbase3 csz64
                fun alvl =>
                assignCoreExpr dynProb false ctx other notLit32 cref alvl st.tend st.unass
                  st.unfl fun unass1 tend1 unfl' =>
                  Expr.jump jLp (Arg.var tend1, Arg.var unass1, Arg.var unfl', Arg.var tk2.1,
                    Arg.var p2, Arg.var q2, Arg.var st.di, ()))


/-- Keeps `(w0, cref)` on `watch_stk[q..q+1]`, optionally checks `cref == ignoreArg`,
and otherwise dispatches to `innerNoReplBodyExpr`. -/
@[expose] public noncomputable def innerNoReplExpr (dynProb hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (ov : BitVec 8) (w0 other notLit32 cref : BitVec 32)
    (cbase3 csz64 : BitVec 64) (nl_lvl : BitVec 32)
    (st : PropInnerState) (p2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.mul i64) (Arg.var st.q, Arg.imm 4, ()) fun qoff =>
    cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff.1, ()) fun qaddr =>
      cSt i32 (Arg.var w0) (Arg.var qaddr.1)
        (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 1, ()) fun q1 =>
          cLet (OpCode.mul i64) (Arg.var q1.1, Arg.imm 4, ()) fun qoff1 =>
            cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff1.1, ()) fun qaddr1 =>
              cSt i32 (Arg.var cref) (Arg.var qaddr1.1)
                (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 2, ()) fun q2 =>
                  if hasIgnoreCheck then
                    cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64 =>
                      cLet (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                        (Arg.var cr64.1, ignoreArg, ()) fun cign =>
                        Expr.jnz (Arg.var cign.1)
                          (Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
                            Arg.var st.ticks, Arg.var p2, Arg.var q2.1, Arg.var st.di, ()))
                          (innerNoReplBodyExpr dynProb stopOnConfl ctx ov other notLit32
                            cref cbase3 csz64 nl_lvl st p2 q2.1 jLp kConflLarge)
                  else
                    innerNoReplBodyExpr dynProb stopOnConfl ctx ov other notLit32
                      cref cbase3 csz64 nl_lvl st p2 q2.1 jLp kConflLarge))



/-- Loads `csz`/`pos` for a large clause whose second watch is not satisfied, scans for a
replacement literal, and dispatches to `innerReplDelExpr` or `innerNoReplExpr`. -/
@[expose] public noncomputable def innerLargeScanExpr
    (dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (ov : BitVec 8) (w0 other notLit32 cref nl_lvl : BitVec 32)
    (cbase3 p2 tk1 : BitVec 64) (st : PropInnerState)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64b =>
    cLet (OpCode.add i64) (Arg.var cr64b.1, Arg.imm 2, ()) fun szidx =>
      cLet (OpCode.mul i64) (Arg.var szidx.1, Arg.imm 4, ()) fun szoff =>
        cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var szoff.1, ()) fun szaddr =>
          cLd i32 (Arg.var szaddr.1) fun csz32 =>
            cLet (OpCode.zext 32 64) (Arg.var csz32, ()) fun csz64 =>
              cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64c =>
                cLet (OpCode.add i64) (Arg.var cr64c.1, Arg.imm 1, ()) fun sidx =>
                  cLet (OpCode.mul i64) (Arg.var sidx.1, Arg.imm 4, ()) fun soff =>
                    cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var soff.1, ()) fun saddr =>
                      cLd i32 (Arg.var saddr.1) fun pos32 =>
                        cLet (OpCode.zext 32 64) (Arg.var pos32, ()) fun pos64 =>
                          innerScanWrapExpr ctx cbase3 csz64.1 pos64.1
                            (fun ri repl =>
                              cLet (OpCode.add i64) (Arg.var tk1, Arg.imm 1, ()) fun tk2 =>
                                cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64d =>
                                  cLet (OpCode.add i64) (Arg.var cr64d.1, Arg.imm 1, ())
                                    fun sidx2 =>
                                    cLet (OpCode.mul i64) (Arg.var sidx2.1, Arg.imm 4, ())
                                      fun soff2 =>
                                      cLet (OpCode.add i64)
                                        (Arg.var ctx.arenaPtr, Arg.var soff2.1, ()) fun saddr2 =>
                                        cLet (OpCode.trunc 64 32) (Arg.var ri, ()) fun ri32 =>
                                          cSt i32 (Arg.var ri32.1) (Arg.var saddr2.1)
                                            (innerReplDelExpr hasReplSelf ctx wstkPtr other repl
                                              notLit32 cref cbase3 ri st tk2.1 p2 jLp
                                              (kOvf tk2.1 p2 other repl cref ri)))
                            (innerNoReplExpr dynProb hasIgnoreCheck stopOnConfl ignoreArg ctx
                              wstkPtr ov w0 other notLit32 cref cbase3 csz64.1 nl_lvl
                              { st with ticks := tk1 } p2 jLp kConflLarge)

/-- Post-`cgarb` dispatch on `l0, l1, other, ov` for non-garbage large watched clauses. -/
@[expose] public noncomputable def innerLargeNonGarbExpr
    (dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (notLit32 w0 cref nl_lvl : BitVec 32) (p2 tk1 : BitVec 64) (st : PropInnerState)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64a =>
    cLet (OpCode.add i64) (Arg.var cr64a.1, Arg.imm 3, ()) fun cbase3 =>
      cLet (OpCode.mul i64) (Arg.var cbase3.1, Arg.imm 4, ()) fun off0 =>
        cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var off0.1, ()) fun addr0 =>
          cLd i32 (Arg.var addr0.1) fun l0 =>
            cLet (OpCode.add i64) (Arg.var cbase3.1, Arg.imm 1, ()) fun cbase4 =>
              cLet (OpCode.mul i64) (Arg.var cbase4.1, Arg.imm 4, ()) fun off1 =>
                cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var off1.1, ()) fun addr1 =>
                  cLd i32 (Arg.var addr1.1) fun l1 =>
                    cLet (OpCode.xor i32) (Arg.var l0, Arg.var l1, ()) fun lxor =>
                      cLet (OpCode.xor i32) (Arg.var lxor.1, Arg.var notLit32, ()) fun other =>
                        cLet (OpCode.zext 32 64) (Arg.var other.1, ()) fun oth64 =>
                          cLet (OpCode.add i64) (Arg.var ctx.valsPtr, Arg.var oth64.1, ())
                            fun ovaddr =>
                            cLd i8 (Arg.var ovaddr.1) fun ov =>
                              cLet (OpCode.trunc 32 8) (Arg.imm 0, ()) fun oz8 =>
                                cLet (OpCode.sext 8 32) (Arg.var ov, ()) fun sov =>
                                  cLet (OpCode.sext 8 32) (Arg.var oz8.1, ()) fun soz =>
                                    cLet (OpCode.cmp CmpOp.sgt i32 Ty.bool (by decide))
                                      (Arg.var sov.1, Arg.var soz.1, ()) fun osgt =>
                                      Expr.jnz (Arg.var osgt.1)
                                        (innerStorePairContExpr wstkPtr other.1 cref st tk1 p2 jLp)
                                        (innerLargeScanExpr dynProb hasReplSelf hasIgnoreCheck
                                          stopOnConfl ignoreArg ctx wstkPtr ov w0 other.1 notLit32
                                          cref nl_lvl cbase3.1 p2 tk1 st jLp kConflLarge kOvf)

/-- Large-watch step inside `J4` matching `Src.PropSearch` across all `3` loop variants. -/
@[expose] public noncomputable def innerLargeStepExpr
    (dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (notLit32 w0 nl_lvl : BitVec 32) (st : PropInnerState)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kOvf : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.add i64) (Arg.var st.p, Arg.imm 1, ()) fun p1 =>
  cLet (OpCode.mul i64) (Arg.var p1.1, Arg.imm 4, ()) fun p1off =>
  cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var p1off.1, ()) fun p1addr =>
  cLd i32 (Arg.var p1addr.1) fun cref =>
  cLet (OpCode.add i64) (Arg.var st.p, Arg.imm 2, ()) fun p2 =>
  cLet (OpCode.zext 32 64) (Arg.var w0, ()) fun w0_64 =>
  cLet (OpCode.add i64) (Arg.var ctx.valsPtr, Arg.var w0_64.1, ()) fun wvaddr =>
  cLd i8 (Arg.var wvaddr.1) fun wv =>
  cLet (OpCode.trunc 32 8) (Arg.imm 0, ()) fun z8 =>
  cLet (OpCode.sext 8 32) (Arg.var wv, ()) fun swv =>
  cLet (OpCode.sext 8 32) (Arg.var z8.1, ()) fun sz8 =>
  cLet (OpCode.cmp CmpOp.sgt i32 Ty.bool (by decide)) (Arg.var swv.1, Arg.var sz8.1, ()) fun wsgt =>
  Expr.jnz (Arg.var wsgt.1)
    (innerStorePairContExpr wstkPtr w0 cref st st.ticks p2.1 jLp)
    (cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun pfcr64 =>
     cLet (OpCode.mul i64) (Arg.var pfcr64.1, Arg.imm 4, ()) fun pfcroff =>
     cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var pfcroff.1, ()) fun pfcraddr =>
     cLet (OpCode.prefetch .t1) (Arg.var pfcraddr.1, ()) fun _ =>
     cLet (OpCode.add i64) (Arg.var st.ticks, Arg.imm 1, ()) fun tk1 =>
     cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64 =>
     cLet (OpCode.mul i64) (Arg.var cr64.1, Arg.imm 4, ()) fun croff =>
     cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var croff.1, ()) fun craddr =>
     cLd i32 (Arg.var craddr.1) fun hdrWord =>
     cLet (OpCode.and i32) (Arg.var hdrWord, Arg.imm 524288, ()) fun gb =>
     cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide)) (Arg.var gb.1, Arg.imm 0, ()) fun cgarb =>
     Expr.jnz (Arg.var cgarb.1)
       (Expr.jump jLp
         (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
           Arg.var tk1.1, Arg.var p2.1, Arg.var st.q, Arg.var st.di, ()))
       (innerLargeNonGarbExpr dynProb hasReplSelf hasIgnoreCheck stopOnConfl ignoreArg ctx
         wstkPtr notLit32 w0 cref nl_lvl p2.1 tk1.1 st jLp kConflLarge kOvf))

/-- Full `J4` inner watch-list scan loop over `[st0.p, end_v)`. -/
@[expose] public noncomputable def innerLoopExpr (dynProb hasReplSelf hasIgnoreCheck stopOnConfl
    : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr end_v : BitVec 64)
    (notLit32 nl_lvl : BitVec 32) (st0 : PropInnerState)
    (kEnd : PropInnerState → Expr Val Cont [i64])
    (kConflBin : PropInnerState → BitVec 32 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kConflLarge : PropInnerState → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (kOvf : PropInnerState → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]])
    (fun jLp =>
      Blocks.cons
        (fun b =>
          let st : PropInnerState :=
            ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1⟩
          cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (Arg.var st.p, Arg.var end_v, ())
            fun cond =>
            Expr.jnz (Arg.var cond.1)
              (cLet (OpCode.mul i64) (Arg.var st.p, Arg.imm 4, ()) fun poff =>
                cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var poff.1, ()) fun paddr =>
                  cLd i32 (Arg.var paddr.1) fun w0 =>
                    cLet (OpCode.and i32) (Arg.var w0, Arg.imm 2147483648, ()) fun bbit =>
                      cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                        (Arg.var bbit.1, Arg.imm 0, ()) fun isBin =>
                        Expr.jnz (Arg.var isBin.1)
                          (innerBinStepExpr dynProb stopOnConfl ctx wstkPtr notLit32 w0 nl_lvl st
                            jLp.1 (kConflBin st))
                          (innerLargeStepExpr dynProb hasReplSelf hasIgnoreCheck stopOnConfl
                            ignoreArg ctx wstkPtr notLit32 w0 nl_lvl st jLp.1
                            (kConflLarge st) (kOvf st)))
              (kEnd st))
        Blocks.nil)
    fun jLp =>
    Expr.jump jLp.1 (Arg.var st0.tend, Arg.var st0.unass, Arg.var st0.unfl, Arg.var st0.ticks,
      Arg.var st0.p, Arg.var st0.q, Arg.var st0.di, ())


end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
