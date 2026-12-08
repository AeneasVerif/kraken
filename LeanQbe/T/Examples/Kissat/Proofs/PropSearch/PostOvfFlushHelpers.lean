/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerState
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerExprs
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfExprs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Overflow Flush Expressions, Invariants & Helpers (`Proofs.PropSearch.PostOvfFlushHelpers`)

Structured QBE expressions (`J1..J7`), `PropOvfFlushExit`, `PropOvfLoopInv`,
arena-swap / OOM-restore preservation lemmas, and FrameCalc carve/pack helpers used by
`Proofs.PropSearch.PostOvfFlush`.

Zero `Proof.*` imports (`R3`), zero `Src.*` imports, zero hub imports (`R9`), zero
`public section` (`R2`), `framecalc.check = true` (`R7`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Structured Expressions (`J1..J7`) -/

/-- `J7` post-rebase overflow tail: when `pushed`, swaps arena watched literals `(other, repl,
notLit32)` and continues at `J4`; otherwise restores `(other, cref)` on `notLit32`'s watch
stack and breaks out to `J1` with `confl = 2`. -/
@[expose] public def ovfRebaseTailExpr (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (notLit32 : BitVec 32) (te unass unfl tk2 : BitVec 64) (ovf' : Bool)
    (repl other cref : BitVec 32) (ri di' : BitVec 64) (brkOut : Arg Val i64)
    (pushed : Bool) (off1 p1 q1 ed1 : BitVec 64)
    (j4 : Cont [i64, i64, i64, i64, i64, i64])
    (j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) :
    Expr Val Cont [i64] :=
  Expr.jnz (Arg.var pushed)
    (cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64 =>
      cLet (OpCode.add i64) (Arg.var cr64.1, Arg.imm 3, ()) fun c3 =>
        cLet (OpCode.mul i64) (Arg.var c3.1, Arg.imm 4, ()) fun c3o =>
          cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var c3o.1, ()) fun c3a =>
            cSt i32 (Arg.var other) (Arg.var c3a.1)
              (cLet (OpCode.add i64) (Arg.var c3.1, Arg.imm 1, ()) fun c4 =>
                cLet (OpCode.mul i64) (Arg.var c4.1, Arg.imm 4, ()) fun c4o =>
                  cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var c4o.1, ()) fun c4a =>
                    cSt i32 (Arg.var repl) (Arg.var c4a.1)
                      (cLet (OpCode.add i64) (Arg.var c3.1, Arg.var ri, ()) fun cr =>
                        cLet (OpCode.mul i64) (Arg.var cr.1, Arg.imm 4, ()) fun cro =>
                          cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var cro.1, ())
                            fun cra =>
                            cSt i32 (Arg.var notLit32) (Arg.var cra.1)
                              (Expr.jump j4 (Arg.var off1, Arg.var p1, Arg.var q1,
                                Arg.var ed1, Arg.var di', brkOut, ())))))
    (cLet (OpCode.mul i64) (Arg.var q1, Arg.imm 4, ()) fun qo =>
      cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qo.1, ()) fun qa =>
        cSt i32 (Arg.var other) (Arg.var qa.1)
          (cLet (OpCode.add i64) (Arg.var q1, Arg.imm 1, ()) fun q1p =>
            cLet (OpCode.mul i64) (Arg.var q1p.1, Arg.imm 4, ()) fun qo1 =>
              cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qo1.1, ()) fun qa1 =>
                cSt i32 (Arg.var cref) (Arg.var qa1.1)
                  (cLet (OpCode.add i64) (Arg.var q1, Arg.imm 2, ()) fun q2p =>
                    Expr.jump j1 (Arg.var te, Arg.var unass, Arg.var unfl, Arg.var tk2,
                      Arg.var off1, Arg.var p1, Arg.var q2p.1, Arg.var ed1,
                      Arg.var di', Arg.imm 2, Arg.var ovf', ()))))

/-- Reloads `watch_vec[nl64]`, rebases `(off, p2, q, ed)` if relocated, and executes
`ovfRebaseTailExpr` inside `group(J7)`. -/
@[expose] public def ovfRebaseStepExpr (ctx : PropStaticCtx) (wstkPtr nl64 : BitVec 64)
    (notLit32 : BitVec 32) (te unass unfl tk2 off p2 q ed : BitVec 64) (ovf' : Bool)
    (repl other cref : BitVec 32) (ri di' : BitVec 64) (brkOut : Arg Val i64)
    (pushed : Bool)
    (j4 : Cont [i64, i64, i64, i64, i64, i64])
    (j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.mul i64) (Arg.var nl64, Arg.imm 4, ()) fun nlo =>
    cLet (OpCode.add i64) (Arg.var ctx.wvecPtr, Arg.var nlo.1, ()) fun nla =>
      cLd i32 (Arg.var nla.1) fun noff32 =>
        cLet (OpCode.zext 32 64) (Arg.var noff32, ()) fun noff =>
          Expr.group (sig := [[i64, i64, i64, i64]])
            (fun _ =>
              Blocks.cons
                (fun b7 =>
                  ovfRebaseTailExpr ctx wstkPtr notLit32 te unass unfl tk2 ovf' repl other
                    cref ri di' brkOut pushed b7.1 b7.2.1 b7.2.2.1 b7.2.2.2.1 j4 j1)
                Blocks.nil)
            fun j7 =>
            cLet (OpCode.cmp CmpOp.ne i64 Ty.bool (by decide))
              (Arg.var noff.1, Arg.var off, ()) fun reloc =>
              Expr.jnz (Arg.var reloc.1)
                (cLet (OpCode.sub i64) (Arg.var q, Arg.var off, ()) fun dq =>
                  cLet (OpCode.add i64) (Arg.var noff.1, Arg.var dq.1, ()) fun q1 =>
                    cLet (OpCode.sub i64) (Arg.var p2, Arg.var off, ()) fun dp =>
                      cLet (OpCode.add i64) (Arg.var noff.1, Arg.var dp.1, ()) fun p1 =>
                        cLet (OpCode.sub i64) (Arg.var ed, Arg.var off, ()) fun de =>
                          cLet (OpCode.add i64) (Arg.var noff.1, Arg.var de.1, ()) fun ed1 =>
                            Expr.jump j7.1 (Arg.var noff.1, Arg.var p1.1, Arg.var q1.1,
                              Arg.var ed1.1, ()))
                (Expr.jump j7.1 (Arg.var off, Arg.var p2, Arg.var q, Arg.var ed, ()))

/-- `J3` block body: handles overflow (`J5` delayed flush -> `J6` push overflow -> `J7` rebase)
when `ovf' = true`, or forwards cleanly to `j4` when `ovf' = false`. -/
@[expose] public def ovfFlushHandleExpr (ctx : PropStaticCtx) (wstkPtr nl64 : BitVec 64)
    (notLit32 : BitVec 32) (te unass unfl tk2 off p2 q ed di : BitVec 64)
    (brkOut : Arg Val i64) (ovf' : Bool) (repl other cref : BitVec 32) (ri : BitVec 64)
    (j4 : Cont [i64, i64, i64, i64, i64, i64])
    (j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) :
    Expr Val Cont [i64] :=
  Expr.jnz (Arg.var ovf')
    (Expr.group (sig := [[i64, Ty.bool]])
      (fun _ =>
        Blocks.cons
          (fun b5 =>
            let di' := b5.1
            let fok := b5.2.1
            Expr.group (sig := [[Ty.bool]])
              (fun _ =>
                Blocks.cons
                  (fun b6 =>
                    ovfRebaseStepExpr ctx wstkPtr nl64 notLit32 te unass unfl tk2 off p2 q
                      ed ovf' repl other cref ri di' brkOut b6.1 j4 j1)
                  Blocks.nil)
              fun j6 =>
              Expr.jnz (Arg.var fok)
                (@Expr.call _ _ [i64] "kissat_propagate_watch_overflow"
                  [i64, i32, i32, i32] [.bool]
                  (Arg.var ctx.hp, Arg.var repl, Arg.var other, Arg.var cref, ())
                  fun psh => Expr.jump j6.1 (Arg.var psh.1, ()))
                (Expr.jump j6.1 (Arg.imm false, ())))
          Blocks.nil)
      fun j5 =>
      cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide)) (Arg.var di, Arg.imm 0, ())
        fun hasDi =>
        Expr.jnz (Arg.var hasDi.1)
          (@Expr.call _ _ [i64] "kissat_flush_delayed_watches" [i64, i64] [.bool]
            (Arg.var ctx.hp, Arg.var di, ()) fun fok =>
            Expr.jump j5.1 (Arg.imm 0, Arg.var fok.1, ()))
          (Expr.jump j5.1 (Arg.var di, Arg.imm true, ())))
    (Expr.jump j4 (Arg.var off, Arg.var p2, Arg.var q, Arg.var ed, Arg.var di, brkOut, ()))

/-- `J2` overflow-flush loop for `stopOnConfl = true` (`modeIgnore`, `modeSearch`). -/
@[expose] public def postOvfFlushLoopConflExpr (dynProb hasReplSelf hasIgnoreCheck : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr nl64 : BitVec 64)
    (notLit32 nl_lvl : BitVec 32) (te unass unfl ticks off ed : BitVec 64)
    (j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]])
    (fun j2 =>
      Blocks.cons
        (fun b2 =>
          let te2 := b2.1
          let ua2 := b2.2.1
          let uf2 := b2.2.2.1
          let tk2 := b2.2.2.2.1
          let off2 := b2.2.2.2.2.1
          let p2 := b2.2.2.2.2.2.1
          let q2 := b2.2.2.2.2.2.2.1
          let ed2 := b2.2.2.2.2.2.2.2.1
          let di2 := b2.2.2.2.2.2.2.2.2.1
          let brk2 := b2.2.2.2.2.2.2.2.2.2.1
          let ovf2 := b2.2.2.2.2.2.2.2.2.2.2.1
          Expr.jnz (Arg.var ovf2)
            (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool,
                i32, i32, i32, i64]])
              (fun _ =>
                Blocks.cons
                  (fun b3 =>
                    let te3 := b3.1
                    let ua3 := b3.2.1
                    let uf3 := b3.2.2.1
                    let tk3 := b3.2.2.2.1
                    let p3 := b3.2.2.2.2.1
                    let q3 := b3.2.2.2.2.2.1
                    let di3 := b3.2.2.2.2.2.2.1
                    let brk3 := b3.2.2.2.2.2.2.2.1
                    let ovf3 := b3.2.2.2.2.2.2.2.2.1
                    let rep3 := b3.2.2.2.2.2.2.2.2.2.1
                    let oth3 := b3.2.2.2.2.2.2.2.2.2.2.1
                    let cr3 := b3.2.2.2.2.2.2.2.2.2.2.2.1
                    let ri3 := b3.2.2.2.2.2.2.2.2.2.2.2.2.1
                    Expr.group (sig := [[i64, i64, i64, i64, i64, i64]])
                      (fun _ =>
                        Blocks.cons
                          (fun b4 =>
                            Expr.jump j2.1 (Arg.var te3, Arg.var ua3, Arg.var uf3, Arg.var tk3,
                              Arg.var b4.1, Arg.var b4.2.1, Arg.var b4.2.2.1, Arg.var b4.2.2.2.1,
                              Arg.var b4.2.2.2.2.1, Arg.var b4.2.2.2.2.2.1, Arg.var ovf3, ()))
                          Blocks.nil)
                      fun j4 =>
                      ovfFlushHandleExpr ctx wstkPtr nl64 notLit32 te3 ua3 uf3 tk3 off2 p3 q3
                        ed2 di3 (Arg.var brk3) ovf3 rep3 oth3 cr3 ri3 j4.1 j1)
                  Blocks.nil)
              fun j3 =>
              innerLoopExpr dynProb hasReplSelf hasIgnoreCheck true ignoreArg ctx wstkPtr ed2
                notLit32 nl_lvl ⟨te2, ua2, uf2, tk2, p2, q2, di2⟩
                (fun st => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
                  Arg.var st.ticks, Arg.var st.p, Arg.var st.q, Arg.var st.di, Arg.var brk2,
                  Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
                (fun st _ p1 q1 => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass,
                  Arg.var st.unfl, Arg.var st.ticks, Arg.var p1, Arg.var q1, Arg.var st.di,
                  Arg.imm 1, Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
                (fun st tkL pL qL => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass,
                  Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var qL, Arg.var st.di,
                  Arg.imm 1, Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
                (fun st tkL pL oth rep cr ri => Expr.jump j3.1 (Arg.var st.tend,
                  Arg.var st.unass, Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var st.q,
                  Arg.var st.di, Arg.var brk2, Arg.imm true, Arg.var rep, Arg.var oth,
                  Arg.var cr, Arg.var ri, ())))
            (Expr.jump j1 (Arg.var te2, Arg.var ua2, Arg.var uf2, Arg.var tk2, Arg.var off2,
              Arg.var p2, Arg.var q2, Arg.var ed2, Arg.var di2, Arg.var brk2, Arg.var ovf2, ())))
        Blocks.nil)
    fun j2 =>
    Expr.jump j2.1 (Arg.var te, Arg.var unass, Arg.var unfl, Arg.var ticks, Arg.var off,
      Arg.var off, Arg.var off, Arg.var ed, Arg.imm 0, Arg.imm 0, Arg.imm true, ())

/-- `J2` overflow-flush loop for `stopOnConfl = false` (`modeBeyond`). -/
@[expose] public def postOvfFlushLoopBeyondExpr (dynProb hasReplSelf hasIgnoreCheck : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr nl64 : BitVec 64)
    (notLit32 nl_lvl : BitVec 32) (te unass unfl ticks off ed : BitVec 64)
    (j1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]])
    (fun j2 =>
      Blocks.cons
        (fun b2 =>
          let te2 := b2.1
          let ua2 := b2.2.1
          let uf2 := b2.2.2.1
          let tk2 := b2.2.2.2.1
          let off2 := b2.2.2.2.2.1
          let p2 := b2.2.2.2.2.2.1
          let q2 := b2.2.2.2.2.2.2.1
          let ed2 := b2.2.2.2.2.2.2.2.1
          let di2 := b2.2.2.2.2.2.2.2.2.1
          let ovf2 := b2.2.2.2.2.2.2.2.2.2.1
          Expr.jnz (Arg.var ovf2)
            (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, Ty.bool,
                i32, i32, i32, i64]])
              (fun _ =>
                Blocks.cons
                  (fun b3 =>
                    let te3 := b3.1
                    let ua3 := b3.2.1
                    let uf3 := b3.2.2.1
                    let tk3 := b3.2.2.2.1
                    let p3 := b3.2.2.2.2.1
                    let q3 := b3.2.2.2.2.2.1
                    let di3 := b3.2.2.2.2.2.2.1
                    let ovf3 := b3.2.2.2.2.2.2.2.1
                    let rep3 := b3.2.2.2.2.2.2.2.2.1
                    let oth3 := b3.2.2.2.2.2.2.2.2.2.1
                    let cr3 := b3.2.2.2.2.2.2.2.2.2.2.1
                    let ri3 := b3.2.2.2.2.2.2.2.2.2.2.2.1
                    Expr.group (sig := [[i64, i64, i64, i64, i64, i64]])
                      (fun _ =>
                        Blocks.cons
                          (fun b4 =>
                            Expr.jump j2.1 (Arg.var te3, Arg.var ua3, Arg.var uf3, Arg.var tk3,
                              Arg.var b4.1, Arg.var b4.2.1, Arg.var b4.2.2.1, Arg.var b4.2.2.2.1,
                              Arg.var b4.2.2.2.2.1, Arg.var ovf3, ()))
                          Blocks.nil)
                      fun j4 =>
                      ovfFlushHandleExpr ctx wstkPtr nl64 notLit32 te3 ua3 uf3 tk3 off2 p3 q3
                        ed2 di3 (Arg.imm 0) ovf3 rep3 oth3 cr3 ri3 j4.1 j1)
                  Blocks.nil)
              fun j3 =>
              innerLoopExpr dynProb hasReplSelf hasIgnoreCheck false ignoreArg ctx wstkPtr ed2
                notLit32 nl_lvl ⟨te2, ua2, uf2, tk2, p2, q2, di2⟩
                (fun st => Expr.jump j3.1 (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
                  Arg.var st.ticks, Arg.var st.p, Arg.var st.q, Arg.var st.di,
                  Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
                (fun _ _ _ _ => Expr.ret (Arg.imm 0, ()))
                (fun _ _ _ _ => Expr.ret (Arg.imm 0, ()))
                (fun st tkL pL oth rep cr ri => Expr.jump j3.1 (Arg.var st.tend,
                  Arg.var st.unass, Arg.var st.unfl, Arg.var tkL, Arg.var pL, Arg.var st.q,
                  Arg.var st.di, Arg.imm true, Arg.var rep, Arg.var oth, Arg.var cr,
                  Arg.var ri, ())))
            (Expr.jump j1 (Arg.var te2, Arg.var ua2, Arg.var uf2, Arg.var tk2, Arg.var off2,
              Arg.var p2, Arg.var q2, Arg.var ed2, Arg.var di2, Arg.imm 0, Arg.var ovf2, ())))
        Blocks.nil)
    fun j2 =>
    Expr.jump j2.1 (Arg.var te, Arg.var unass, Arg.var unfl, Arg.var ticks, Arg.var off,
      Arg.var off, Arg.var off, Arg.var ed, Arg.imm 0, Arg.imm true, ())

/-- Complete `J1` inner-loop + overflow-flush + compaction + delayed-flush sub-expression for
all `4` `PropSearch` propagation modes. -/
@[expose] public def postOvfFlushExpr (dynProb hasReplSelf hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr nl64 : BitVec 64)
    (notLit32 nl_lvl : BitVec 32) (te unass unfl ticks off ed : BitVec 64)
    (kExit : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool]])
    (fun _ =>
      Blocks.cons
        (fun b1 =>
          let te1 := b1.1
          let ua1 := b1.2.1
          let uf1 := b1.2.2.1
          let tk1 := b1.2.2.2.1
          let off1 := b1.2.2.2.2.1
          let p1 := b1.2.2.2.2.2.1
          let q1 := b1.2.2.2.2.2.2.1
          let ed1 := b1.2.2.2.2.2.2.2.1
          let di1 := b1.2.2.2.2.2.2.2.2.1
          let brk1 := b1.2.2.2.2.2.2.2.2.2.1
          postOvfTailExpr ctx wstkPtr nl64 off1 p1 q1 ed1 di1 brk1
            (fun wp' cf' => kExit te1 ua1 uf1 tk1 wp' cf'))
        Blocks.nil)
    fun j1 =>
    if stopOnConfl then
      postOvfFlushLoopConflExpr dynProb hasReplSelf hasIgnoreCheck ignoreArg ctx wstkPtr nl64
        notLit32 nl_lvl te unass unfl ticks off ed j1.1
    else
      postOvfFlushLoopBeyondExpr dynProb hasReplSelf hasIgnoreCheck ignoreArg ctx wstkPtr nl64
        notLit32 nl_lvl te unass unfl ticks off ed j1.1

/-! ## 2. Pure Invariants & Step Preservation Helpers -/

/-- Combined postcondition at `kExit` on exiting `postOvfFlushExpr` (`J1`). -/
public structure PropOvfFlushExit (mode : PropSearchMode) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (ctx : PropStaticCtx) (hOuter : FullHdr) (vsOuter : ArrVals)
    (te' unass' unfl' ticks' wp' cf' : BitVec 64) (hMem' h' : FullHdr) (vs' : ArrVals)
    (R : Mem 64 → Prop) (m' : Mem 64) : Prop where
  cfg_mem : hOuter.CfgEq hMem'
  mem_pres : PropSearchHdrPres hOuter hMem'
  mem_tp : hMem'.trail_end.toNat ≤ hMem'.cur_vars.toNat ∧
    hMem'.propagated.toNat ≤ hMem'.trail_end.toNat
  mem_sync :
    hMem'.wlen = h'.wlen ∧ hMem'.wusable = h'.wusable ∧ hMem'.oom = 0#64 ∧
    hMem'.probing = hOuter.probing ∧ hMem'.dense_mode = 0#64 ∧
    hMem'.inconsistent = hOuter.inconsistent ∧ hMem'.cur_level = hOuter.cur_level ∧
    hMem'.cur_vars = hOuter.cur_vars ∧ hMem'.max_vars = hOuter.max_vars ∧
    hMem'.arena_len = hOuter.arena_len ∧ hMem'.search_ticks = hOuter.search_ticks
  cfg_eq : hOuter.CfgEq h'
  hdr_pres : PropSearchHdrPres hOuter h'
  hdr_sync :
    h'.trail_end = te' ∧ h'.cur_vars = hOuter.cur_vars ∧ h'.max_vars = hOuter.max_vars ∧
    h'.arena_len = hOuter.arena_len ∧ h'.cur_level = hOuter.cur_level ∧
    h'.dense_mode = 0#64 ∧ h'.inconsistent = hOuter.inconsistent ∧ h'.oom = 0#64 ∧
    h'.probing = hOuter.probing ∧ h'.confl_type = hMem'.confl_type ∧
    h'.confl_ref = hMem'.confl_ref ∧ h'.confl_lit0 = hMem'.confl_lit0 ∧
    h'.confl_lit1 = hMem'.confl_lit1 ∧ h'.search_ticks = hOuter.search_ticks
  wp_eq : wp' = h'.watch_stk
  cf_cases :
    if mode.stopOnConfl then cf' = 0#64 ∨ cf' = 1#64 ∨ cf' = 2#64
    else cf' = 0#64 ∨ cf' = 2#64
  confl_pres :
    (mode.stopOnConfl = false →
      h'.confl_type = hOuter.confl_type ∧ h'.confl_ref = hOuter.confl_ref ∧
      h'.confl_lit0 = hOuter.confl_lit0 ∧ h'.confl_lit1 = hOuter.confl_lit1) ∧
    (cf' = 0#64 →
      h'.confl_type = hOuter.confl_type ∧ h'.confl_ref = hOuter.confl_ref ∧
      h'.confl_lit0 = hOuter.confl_lit0 ∧ h'.confl_lit1 = hOuter.confl_lit1)
  bounds : PropSearchHdrBounds h'
  lens : ArrLensOk h' propSearchArrs vs'
  unowned : ∀ a, a ∉ propSearchArrs → vs'.get a = vsOuter.get a
  nw : CoreWitnessInv F0 F_cur (emptyWatchHdr h') (emptyWatchArrs h' vs')
  watches : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
    vs'.arena vs'.watch_vec vs'.watch_stk
  large_pairs : ∀ l < 2 * h'.cur_vars.toNat,
    arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena
      (if cf' = 2#64 then 1#64 else 0#64) h'.cur_vars.toNat l
      (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l))
  nodup : ArenaVarsNodup h'.arena_len.toNat vs'.arena
  perm_eq : ArenaPermEq hOuter.arena_len.toNat vsOuter.arena vs'.arena
  trail_ext : PropTrailExt hOuter h' vsOuter vs'
  rsns_pres : PropTrailRsnsPres hOuter vsOuter vs'
  vals_lvl_pres : PropValsLvlPres hOuter vsOuter vs'
  no_large : PropNoLarge hOuter vsOuter → PropNoLarge h' vs'
  delayed_zero : hOuter.delayed_cap = 0#64 → vs'.delayed = vsOuter.delayed
  unfl_eq : h'.cur_level = 0#64 → unfl' = hOuter.unflushed + (te' - hOuter.trail_end)
  unass_eq : unass' = hOuter.unassigned - (te' - hOuter.trail_end)
  on_confl : cf' = 1#64 →
    mode.stopOnConfl = true ∧ PropConflictOkW F_cur h' vs' ∧
    (h'.confl_type = 2#64 →
      h'.confl_ref.toNat < 0x80000000 ∧ (mode.useIgnore = true → h'.confl_ref ≠ ctx.ignore_ref))
  mem : (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m'

public theorem propSearchHdrPres_of_set_unfl_unass (h : FullHdr) (uf ua : BitVec 64) :
    PropSearchHdrPres ((h.set_unflushed uf).set_unassigned ua) h := by
  refine ⟨?_⟩; cases h; rfl

public theorem propSearchHdrPres_of_unfl_unass_mem {h0 hMem0 : FullHdr}
    (hp : PropSearchHdrPres h0 hMem0) (uf ua wl wu : BitVec 64) :
    PropSearchHdrPres
      (((flushHdr h0 wl wu).set_unflushed uf).set_unassigned ua)
      ((hMem0.set_wlen wl).set_wusable wu) := by
  have heq := hp.exact_eq
  refine ⟨?_⟩
  rw [heq]; cases h0; rfl

public theorem pushWatchHdr_eq_set (h : FullHdr) (wl wu : BitVec 64) :
    pushWatchHdr h wl wu = (h.set_wlen wl).set_wusable wu := rfl

/-- Pre-`ar_swap` disjointness check: after `flush_delayed_watches` (or skip), `cref` cannot be
on `repl`'s watch list because `ar[cref+3]` and `ar[cref+4]` still hold `notLit32` and
`other`, neither of which equals `repl`. -/
public theorem ovf_flush_not_in_repl {cv al : Nat} {ar wvec wstk : List (BitVec 32)}
    {cref notLit32 other repl : BitVec 32} {ri : BitVec 64}
    (hnd : ArenaVarsNodup al ar)
    (href : cref.toNat ∈ arenaClauseRefs ar al) (hng : arenaClauseGarb ar cref.toNat = false)
    (hsz3 : 3 ≤ arenaClauseSize ar cref.toNat)
    (hri : 2 ≤ ri.toNat ∧ ri.toNat < arenaClauseSize ar cref.toNat)
    (hfit : cref.toNat + 3 + arenaClauseSize ar cref.toNat ≤ ar.length)
    (hl01 : (ar[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        ar[cref.toNat + 4]?.getD 0#32 = other) ∨
      (ar[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        ar[cref.toNat + 3]?.getD 0#32 = other))
    (hrep : ar[cref.toNat + 3 + ri.toNat]? = some repl)
    (hrep_ne : repl.toNat ≠ notLit32.toNat)
    (hwlp : arenaWatchLargePairsOk (arenaClauseRefs ar al) ar 0#64 cv repl.toNat
      (arenaWatchLargePairs wstk (watchOff wvec repl.toNat) (watchSize wvec repl.toNat))) :
    cref.toNat ∉
      (arenaWatchLargePairs wstk (watchOff wvec repl.toNat)
        (watchSize wvec repl.toNat)).map (·.2.toNat) := by
  have hrep_ne_oth : repl.toNat ≠ other.toNat := by
    have hp := List.pairwise_iff_getElem.mp (hnd cref.toNat href hng)
    have hlits_len : (arenaClauseLits ar cref.toNat).length = arenaClauseSize ar cref.toNat := by
      simp [arenaClauseLits]; omega
    have hget : ∀ k (hk : k < (arenaClauseLits ar cref.toNat).length),
        (arenaClauseLits ar cref.toNat)[k] = (ar[cref.toNat + 3 + k]?.getD 0#32).toNat :=
      fun k hk => by
        simp [arenaClauseLits,
          List.getElem?_eq_getElem (by omega : cref.toNat + 3 + k < ar.length)]
    have hri_lt_l : ri.toNat < (arenaClauseLits ar cref.toNat).length := by omega
    have hrep_at : (arenaClauseLits ar cref.toNat)[ri.toNat] = repl.toNat := by
      rw [hget _ hri_lt_l, hrep, Option.getD_some]
    rcases hl01 with ⟨_, h4⟩ | ⟨_, h3⟩
    · have h1_lt : 1 < (arenaClauseLits ar cref.toNat).length := by omega
      have hne := hp 1 ri.toNat (by simpa) (by simpa) (by omega)
      simp only [List.getElem_map] at hne
      have h1_at : (arenaClauseLits ar cref.toNat)[1] = other.toNat := by
        rw [hget 1 h1_lt, Nat.add_assoc, h4]
      rw [h1_at, hrep_at] at hne; exact fun heq => hne (by omega)
    · have h0_lt : 0 < (arenaClauseLits ar cref.toNat).length := by omega
      have hne := hp 0 ri.toNat (by simpa) (by simpa) (by omega)
      simp only [List.getElem_map] at hne
      have h0_at : (arenaClauseLits ar cref.toNat)[0] = other.toNat := by
        rw [hget 0 h0_lt, Nat.add_zero, h3]
      rw [h0_at, hrep_at] at hne; exact fun heq => hne (by omega)
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨w, cr⟩, hmem_pr, hcr_eq⟩
  dsimp only at hcr_eq
  have hslot := (hwlp.2 (w, cr) hmem_pr).2.2 rfl
  have hng_cr : ((ar[cr.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    have : arenaClauseGarb ar cr.toNat = false := by rwa [hcr_eq]
    simpa [arenaClauseGarb, arenaHdr] using this
  rcases hslot hng_cr with hs3 | hs4
  · rw [hcr_eq] at hs3
    rcases hl01 with ⟨h3, _⟩ | ⟨_, h3⟩
    · rw [h3] at hs3; exact hrep_ne hs3.symm
    · rw [h3] at hs3; exact hrep_ne_oth hs3.symm
  · rw [hcr_eq] at hs4
    rcases hl01 with ⟨_, h4⟩ | ⟨h4, _⟩
    · rw [h4] at hs4; exact hrep_ne_oth hs4.symm
    · rw [h4] at hs4; exact hrep_ne hs4.symm

private theorem ovf_swap_core_witness {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice0 hMem0 h0 h2 : FullHdr}
    {vsInit vs0 vs2 : ArrVals} {notLit32 : BitVec 32} {off end_v : Nat} {st : PropInnerState}
    {ar3 : List (BitVec 32)}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice0 vsInit hMem0 notLit32 off end_v h0 vs0 st)
    (heqh2 : h2 = flushHdr h0 h2.wlen h2.wusable)
    (hun2 : ∀ a, a ∉ watchPushArrs → vs2.get a = vs0.get a)
    (har_inv3 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat ar3)
    (hsrch3 : arenaLargeSrchOk (arenaClauseRefs ar3 h0.arena_len.toNat) ar3)
    (hrefs_eq3 : arenaClauseRefs ar3 h0.arena_len.toNat =
      arenaClauseRefs vs2.arena h0.arena_len.toNat)
    (hgarb3 : ∀ r ∈ arenaClauseRefs vs2.arena h0.arena_len.toNat,
      arenaClauseGarb ar3 r = arenaClauseGarb vs2.arena r ∧
      (arenaClauseLits ar3 r).Perm (arenaClauseLits vs2.arena r)) :
    CoreWitnessInv F0 F_cur (emptyWatchHdr h2) (emptyWatchArrs h2 (vs2.set .arena ar3)) := by
  have hcv2 : h2.cur_vars = h0.cur_vars := by rw [heqh2]; rfl
  have hmv2 : h2.max_vars = h0.max_vars := by rw [heqh2]; rfl
  have hal2 : h2.arena_len = h0.arena_len := by rw [heqh2]; rfl
  have hcl2 : h2.cur_level = h0.cur_level := by rw [heqh2]; rfl
  have hte2 : h2.trail_end = h0.trail_end := by rw [heqh2]; rfl
  have hdm2 : h2.dense_mode = h0.dense_mode := by rw [heqh2]; rfl
  have hinc2 : h2.inconsistent = h0.inconsistent := by rw [heqh2]; rfl
  have hwcap2 : h2.wcap = h0.wcap := by rw [heqh2]; rfl
  have hnw0_h2 : CoreWitnessInv F0 F_cur (emptyWatchHdr h2) (emptyWatchArrs h2 vs0) := by
    have hdm_e : (emptyWatchHdr h2).dense_mode = (emptyWatchHdr h0).dense_mode := hdm2
    have hcw := coreWitnessInv_hdr_congr inv.nw (h' := emptyWatchHdr h2)
      hcv2 hal2 rfl hdm_e hte2 hcl2 (fun hi => by
      change h2.inconsistent ≠ 0#64 at hi; rw [hinc2] at hi; exact hi)
    have harr : emptyWatchArrs h2 vs0 = emptyWatchArrs h0 vs0 := by
      dsimp only [emptyWatchArrs]; rw [hmv2, hwcap2]
    rw [harr]; exact hcw
  have hnw2 : CoreWitnessInv F0 F_cur (emptyWatchHdr h2) (emptyWatchArrs h2 vs2) := by
    have hm_ev : (emptyWatchArrs h2 vs2).values = (emptyWatchArrs h2 vs0).values :=
      hun2 .values (by decide)
    have hm_lv : (emptyWatchArrs h2 vs2).level = (emptyWatchArrs h2 vs0).level :=
      hun2 .level (by decide)
    have hm_rs : (emptyWatchArrs h2 vs2).reason = (emptyWatchArrs h2 vs0).reason :=
      hun2 .reason (by decide)
    have hm_tr : (emptyWatchArrs h2 vs2).trail = (emptyWatchArrs h2 vs0).trail :=
      hun2 .trail (by decide)
    have hm_tp : (emptyWatchArrs h2 vs2).trail_pos = (emptyWatchArrs h2 vs0).trail_pos :=
      hun2 .trail_pos (by decide)
    have hm_ar : (emptyWatchArrs h2 vs2).arena = (emptyWatchArrs h2 vs0).arena :=
      hun2 .arena (by decide)
    have hm_ft : (emptyWatchArrs h2 vs2).frame_trail = (emptyWatchArrs h2 vs0).frame_trail :=
      hun2 .frame_trail (by decide)
    have hm_wv : (emptyWatchArrs h2 vs2).watch_vec = (emptyWatchArrs h2 vs0).watch_vec := rfl
    have hm_ws : (emptyWatchArrs h2 vs2).watch_stk = (emptyWatchArrs h2 vs0).watch_stk := rfl
    exact
      { ext_sound := hnw0_h2.ext_sound
        inconsistent_sound := hnw0_h2.inconsistent_sound
        arena := hm_ar ▸ hnw0_h2.arena
        watches := hm_ar ▸ hm_wv ▸ hm_ws ▸ hnw0_h2.watches
        cur_level_le := hnw0_h2.cur_level_le
        trail_lits_lt := hm_tr ▸ hnw0_h2.trail_lits_lt
        trail_vars_nodup := hm_tr ▸ hnw0_h2.trail_vars_nodup
        vals_domain := hm_ev ▸ hnw0_h2.vals_domain
        vals_neg_iff := hm_ev ▸ hnw0_h2.vals_neg_iff
        trail_vals_true := hm_ev ▸ hm_tr ▸ hnw0_h2.trail_vals_true
        vals_pos_on_trail := hm_ev ▸ hm_lv ▸ hm_tr ▸ hnw0_h2.vals_pos_on_trail
        vals_lvl_le := hm_ev ▸ hm_lv ▸ hnw0_h2.vals_lvl_le
        dec_earliest := hm_lv ▸ hm_tr ▸ hm_rs ▸ hnw0_h2.dec_earliest
        levels_inhabited := hm_lv ▸ hm_tr ▸ hnw0_h2.levels_inhabited
        vals_level0_sound := hm_ev ▸ hm_lv ▸ hnw0_h2.vals_level0_sound
        trail_pos_inv := hm_tr ▸ hm_tp ▸ hnw0_h2.trail_pos_inv
        vals_level0_rsn_none := hm_ev ▸ hm_lv ▸ hm_rs ▸ hnw0_h2.vals_level0_rsn_none
        frame_trail_lt := hm_ft ▸ hnw0_h2.frame_trail_lt
        frame_trail_mono := hm_ft ▸ hnw0_h2.frame_trail_mono
        frame_trail_before_lt := hm_ft ▸ hm_lv ▸ hm_tr ▸ hnw0_h2.frame_trail_before_lt
        reason_inv := hm_ev ▸ hm_lv ▸ hm_rs ▸ hm_tr ▸ hm_ar ▸ hnw0_h2.reason_inv
        reason_lit_mem := hm_rs ▸ hm_tr ▸ hm_ar ▸ hnw0_h2.reason_lit_mem
        srch_ok := hm_ar ▸ hnw0_h2.srch_ok }
  have hnw3 : CoreWitnessInv F0 F_cur (emptyWatchHdr h2)
      ((emptyWatchArrs h2 vs2).set .arena ar3) := by
    have har_inv3' : ArenaClausesInv F_cur (emptyWatchHdr h2).cur_vars.toNat
        (emptyWatchHdr h2).arena_len.toNat ar3 := by
      rw [show (emptyWatchHdr h2).cur_vars = h2.cur_vars from rfl,
        show (emptyWatchHdr h2).arena_len = h2.arena_len from rfl, hcv2, hal2]
      exact har_inv3
    refine coreWitnessInv_arena_congr hnw2 har_inv3' ?_
      (by rw [show (emptyWatchHdr h2).arena_len = h2.arena_len from rfl, hal2]; exact hsrch3)
      fun i hi hrsn_ne _ => ?_
    · have hdm : (h2.set_wlen 0#64).dense_mode = 0#64 :=
        hdm2.trans inv.hdr_sync.2.2.2.2.2.2.2.1
      have hnw_w := hnw2.watches
      dsimp only [ModeWatchesInv, emptyWatchHdr] at hnw_w ⊢
      rw [hdm] at hnw_w ⊢
      simp only [↓reduceIte] at hnw_w ⊢
      have href_sub : ∀ r ∈ arenaClauseRefs (emptyWatchArrs h2 vs2).arena
          (h2.set_wlen 0#64).arena_len.toNat,
          r ∈ arenaClauseRefs ar3 (h2.set_wlen 0#64).arena_len.toNat := by
        intro r hr
        have hew2_ar : (emptyWatchArrs h2 vs2).arena = vs2.arena := rfl
        rw [hew2_ar, show (h2.set_wlen 0#64).arena_len = h2.arena_len from rfl, hal2] at hr
        rw [show (h2.set_wlen 0#64).arena_len = h2.arena_len from rfl, hal2]
        exact hrefs_eq3 ▸ hr
      exact ⟨hnw_w.layout, fun l hl => watchSliceOk_congr_refs href_sub (hnw_w.slices l hl)⟩
    · have hr0 := hnw2.reason_inv i hi hrsn_ne
      split at hr0
      · contradiction
      · have hew2_ar : (emptyWatchArrs h2 vs2).arena = vs2.arena := rfl
        have h0r : ((emptyWatchArrs h2 vs2).reason[(vs2.trail[i]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32).toNat ∈ arenaClauseRefs vs2.arena h0.arena_len.toNat := by
          rw [show (emptyWatchHdr h2).arena_len = h2.arena_len from rfl, hew2_ar, hal2] at hr0
          exact hr0.1
        obtain ⟨hg, hp⟩ := hgarb3 _ h0r
        have hal_eq : (emptyWatchHdr h2).arena_len = h0.arena_len := hal2
        dsimp only [emptyWatchArrs, ArrVals.set, ArrVals.get] at hr0 ⊢
        rw [hal_eq]
        exact ⟨hrefs_eq3 ▸ h0r, hg.trans hr0.2.1, hp⟩
  have hev : emptyWatchArrs h2 (vs2.set .arena ar3) = (emptyWatchArrs h2 vs2).set .arena ar3 := by
    cases vs2; rfl
  rwa [hev]

private theorem ovf_swap_large_pairs {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice0 hMem0 h0 h2 : FullHdr}
    {vsInit vs0 vs2 : ArrVals} {notLit32 cref other repl : BitVec 32} {off end_v : Nat}
    {off1 p1 q1 ed1 : BitVec 64} {st : PropInnerState} {ar3 : List (BitVec 32)}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice0 vsInit hMem0 notLit32 off end_v h0 vs0 st)
    (href : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hal_len0 : h0.arena_len.toNat ≤ vs0.arena.length)
    (hl01 : (vs0.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs0.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs0.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs0.arena[cref.toNat + 3]?.getD 0#32 = other))
    (hoth_lt : other.toNat < 2 * h0.cur_vars.toNat)
    (hcr_not_pref : cref.toNat ∉
      (arenaWatchLargePairs vs0.watch_stk off (st.q.toNat - off)).map (·.2.toNat))
    (hcr_not_rem : cref.toNat ∉
      (arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat)).map (·.2.toNat))
    (ps_pre : List (BitVec 32 × BitVec 32))
    (hps_eq : arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec repl.toNat)
        (watchSize vs2.watch_vec repl.toNat) = ps_pre ++ [(other, cref)])
    (hcr_pre : cref.toNat ∉ ps_pre.map (·.2.toNat))
    (hps_ok : arenaWatchLargePairsOk (arenaClauseRefs vs0.arena h0.arena_len.toNat) vs0.arena 0#64
        h0.cur_vars.toNat repl.toNat ps_pre)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (har_eq2 : vs2.arena = vs0.arena)
    (hoff1 : off1.toNat = watchOff vs2.watch_vec notLit32.toNat)
    (hq1 : q1.toNat = off1.toNat + (st.q.toNat - off))
    (hp1 : p1.toNat = off1.toNat + (st.p.toNat - off))
    (hed1 : ed1.toNat = off1.toNat + (end_v - off))
    (hskip2 : watchSize vs2.watch_vec notLit32.toNat = watchSize vs0.watch_vec notLit32.toNat ∧
      ∀ k < watchSize vs0.watch_vec notLit32.toNat,
        vs2.watch_stk[watchOff vs2.watch_vec notLit32.toNat + k]? =
          vs0.watch_stk[watchOff vs0.watch_vec notLit32.toNat + k]?)
    (hoth_wlp2 : ∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat → l ≠ repl.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs2.arena h2.arena_len.toNat) vs2.arena 0#64
        h2.cur_vars.toNat l
        (arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
          (watchSize vs2.watch_vec l)))
    (hrefs_eq3 : arenaClauseRefs ar3 h0.arena_len.toNat =
      arenaClauseRefs vs2.arena h0.arena_len.toNat)
    (hself3 : ar3[cref.toNat + 3]?.getD 0#32 = other)
    (hself4 : ar3[cref.toNat + 4]?.getD 0#32 = repl)
    (hother_refs3 : ∀ r ∈ arenaClauseRefs vs2.arena h0.arena_len.toNat, r ≠ cref.toNat →
      ar3[r]? = vs2.arena[r]? ∧ ar3[r + 3]? = vs2.arena[r + 3]? ∧ ar3[r + 4]? = vs2.arena[r + 4]?)
    (hgarb3 : ∀ r ∈ arenaClauseRefs vs2.arena h0.arena_len.toNat,
      arenaClauseGarb ar3 r = arenaClauseGarb vs2.arena r ∧
      (arenaClauseLits ar3 r).Perm (arenaClauseLits vs2.arena r)) :
    SplitLargePairsOk h2.cur_vars.toNat h2.arena_len.toNat 0#64 ar3
      vs2.watch_stk notLit32.toNat off1.toNat q1.toNat p1.toNat ed1.toNat ∧
    (∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs ar3 h2.arena_len.toNat) ar3 0#64
        h2.cur_vars.toNat l
        (arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
          (watchSize vs2.watch_vec l))) := by
  have href_sub : ∀ r ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat,
      r ∈ arenaClauseRefs ar3 h2.arena_len.toNat := fun r hr => by
    rw [hal2] at hr; rw [hal2, hrefs_eq3]; exact hr
  have hq_ge0 := inv.split_w.q_ge
  have hq_le0 := inv.split_w.q_le_p
  have hp_le0 := inv.split_w.p_le_end
  have hsz0 := inv.split_w.sz_eq
  have hoff0 := inv.split_w.off_eq
  have hpre_eq : arenaWatchLargePairs vs2.watch_stk off1.toNat (q1.toNat - off1.toNat) =
      arenaWatchLargePairs vs0.watch_stk off (st.q.toNat - off) := by
    rw [show q1.toNat - off1.toNat = st.q.toNat - off by omega]
    exact Dense.arenaWatchLargePairs_congr_slice fun k hk => by
      rw [hoff1, ← hoff0]; exact hskip2.2 k (by rw [hsz0]; omega)
  have hrem_eq : arenaWatchLargePairs vs2.watch_stk p1.toNat (ed1.toNat - p1.toNat) =
      arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat) := by
    rw [show ed1.toNat - p1.toNat = end_v - st.p.toNat by omega]
    exact Dense.arenaWatchLargePairs_congr_slice fun k hk => by
      have hp_k := hskip2.2 (st.p.toNat - off + k) (by rw [hsz0]; omega)
      rw [hoff0, show off + (st.p.toNat - off + k) = st.p.toNat + k by omega] at hp_k
      rw [← hoff1, show off1.toNat + (st.p.toNat - off + k) = p1.toNat + k by omega] at hp_k
      exact hp_k
  have hsp2 : SplitLargePairsOk h2.cur_vars.toNat h2.arena_len.toNat 0#64 vs2.arena
      vs2.watch_stk notLit32.toNat off1.toNat q1.toNat p1.toNat ed1.toNat := by
    have hsp0 := inv.split_pairs
    dsimp only [SplitLargePairsOk] at hsp0 ⊢
    rw [hpre_eq, hrem_eq, hcv2, hal2, har_eq2]; exact hsp0
  have hsp3 : SplitLargePairsOk h2.cur_vars.toNat h2.arena_len.toNat 0#64 ar3
      vs2.watch_stk notLit32.toNat off1.toNat q1.toNat p1.toNat ed1.toNat := by
    refine splitLargePairsOk_update_ar hsp2 href_sub fun pr hpr => ?_
    have hcr_ne : pr.2.toNat ≠ cref.toNat := fun heq => by
      rcases List.mem_append.mp hpr with hm | hm
      · rw [hpre_eq] at hm; exact hcr_not_pref (List.mem_map.mpr ⟨pr, hm, heq⟩)
      · rw [hrem_eq] at hm; exact hcr_not_rem (List.mem_map.mpr ⟨pr, hm, heq⟩)
    have hpr_ref : pr.2.toNat ∈ arenaClauseRefs vs2.arena h0.arena_len.toNat := by
      have := (hsp2.2 pr hpr).2.1; rwa [hal2] at this
    have hslots := hother_refs3 pr.2.toNat hpr_ref hcr_ne
    exact ⟨hslots.1, by rw [hslots.2.1], by rw [hslots.2.2]⟩
  have hl01_2 : vs2.arena[cref.toNat + 3]? = some notLit32 ∧
      vs2.arena[cref.toNat + 4]? = some other ∨
      vs2.arena[cref.toNat + 4]? = some notLit32 ∧ vs2.arena[cref.toNat + 3]? = some other := by
    have hwf := inv.nw.arena.refs_wf cref.toNat href
    have hwf_sz := hwf.2.1
    have hwf_n : cref.toNat + 3 + arenaClauseSize (emptyWatchArrs h0 vs0).arena cref.toNat ≤
        arenaNextOff (emptyWatchArrs h0 vs0).arena h0.arena_len.toNat cref.toNat := hwf.2.2.1
    have hwf_al : arenaNextOff (emptyWatchArrs h0 vs0).arena h0.arena_len.toNat cref.toNat ≤
        h0.arena_len.toNat := hwf.2.2.2.1
    have h3_lt : cref.toNat + 3 < vs0.arena.length := by omega
    have h4_lt : cref.toNat + 4 < vs0.arena.length := by omega
    rw [har_eq2, List.getElem?_eq_getElem h3_lt, List.getElem?_eq_getElem h4_lt]
    simpa [List.getElem?_eq_getElem h3_lt, List.getElem?_eq_getElem h4_lt] using hl01
  refine ⟨hsp3, fun l hl hne => ?_⟩
  have hrefs3_eq : arenaClauseRefs ar3 h2.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by rw [hal2, hrefs_eq3, har_eq2]
  by_cases hlr : l = repl.toNat
  · subst hlr; rw [hps_eq]
    have hps_ar3 : arenaWatchLargePairsOk (arenaClauseRefs ar3 h2.arena_len.toNat) ar3 0#64
        h2.cur_vars.toNat repl.toNat ps_pre := by
      refine arenaWatchLargePairsOk_update_ar (hcv2 ▸ hps_ok)
        (fun r hr => hrefs3_eq ▸ hr) fun pr hpr => ?_
      have hne_cr : pr.2.toNat ≠ cref.toNat := fun he => hcr_pre (List.mem_map.mpr ⟨pr, hpr, he⟩)
      have hpr_ref : pr.2.toNat ∈ arenaClauseRefs vs2.arena h0.arena_len.toNat := by
        have := (hps_ok.2 pr hpr).2.1; rwa [← har_eq2] at this
      have hs := hother_refs3 pr.2.toNat hpr_ref hne_cr
      exact ⟨by rw [hs.1, har_eq2], by rw [hs.2.1, har_eq2], by rw [hs.2.2, har_eq2]⟩
    refine arenaWatchLargePairsOk_append_pair hps_ar3 (hcv2 ▸ hoth_lt)
      (hrefs3_eq ▸ href) hcr_pre fun _ => Or.inr (congrArg BitVec.toNat hself4)
  · have ho := hoth_wlp2 l hl hne hlr
    refine arenaWatchLargePairsOk_congr_ar hrefs3_eq.symm rfl ?_ ?_
      (by rw [hal2, har_eq2] at ho; exact ho)
    · intro pr hpr
      have hpr_ref : pr.2.toNat ∈ arenaClauseRefs vs2.arena h0.arena_len.toNat := by
        have := (ho.2 pr hpr).2.1; rwa [hal2] at this
      have hg := (hgarb3 pr.2.toNat hpr_ref).1
      change ((ar3[pr.2.toNat]?.getD 0#32 &&& phGarb) != 0#32) =
        ((vs2.arena[pr.2.toNat]?.getD 0#32 &&& phGarb) != 0#32) at hg
      rwa [har_eq2] at hg
    · intro pr hpr hng0
      by_cases hcr : pr.2.toNat = cref.toNat
      · have hsl0 := (ho.2 pr hpr).2.2 rfl (by rwa [har_eq2])
        rw [hcr] at hsl0
        rcases hl01_2 with ⟨h3, h4⟩ | ⟨h4, h3⟩
        · rw [h3, h4, Option.getD_some, Option.getD_some] at hsl0
          rcases hsl0 with hs | hs
          · exact absurd hs.symm hne
          · have hs3 : (ar3[cref.toNat + 3]?.getD 0#32).toNat = l := by rw [hself3]; exact hs
            exact Or.inr (Or.inl (by rwa [hcr]))
        · rw [h3, h4, Option.getD_some, Option.getD_some] at hsl0
          rcases hsl0 with hs | hs
          · have hs3 : (ar3[cref.toNat + 3]?.getD 0#32).toNat = l := by rw [hself3]; exact hs
            exact Or.inr (Or.inl (by rwa [hcr]))
          · exact absurd hs.symm hne
      · have hpr_ref : pr.2.toNat ∈ arenaClauseRefs vs2.arena h0.arena_len.toNat := by
          have := (ho.2 pr hpr).2.1; rwa [hal2] at this
        have hs := hother_refs3 pr.2.toNat hpr_ref hcr
        exact Or.inl ⟨by rw [hs.2.1, har_eq2], by rw [hs.2.2, har_eq2]⟩

/-- Re-establish `PropInnerInv` after `kissat_flush_delayed_watches` + `pushWatch (ok = true)` +
arena watched-literal swap
(`ar[cref+3] := other; ar[cref+4] := repl; ar[cref+3+ri] := notLit32`). -/
public theorem ovf_swap_preserves_inv {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice0 hMem0 h0 h2 hMem2 : FullHdr}
    {vsInit vs0 vs2 : ArrVals} {notLit32 cref other repl : BitVec 32} {off end_v : Nat}
    {ri off1 p1 q1 ed1 : BitVec 64} {st : PropInnerState}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice0 vsInit hMem0 notLit32 off end_v h0 vs0 st)
    (href : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (_hng : arenaClauseGarb vs0.arena cref.toNat = false)
    (hri : 2 ≤ ri.toNat ∧ ri.toNat < arenaClauseSize vs0.arena cref.toNat)
    (hrep : vs0.arena[cref.toNat + 3 + ri.toNat]? = some repl)
    (hl01 : (vs0.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs0.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs0.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs0.arena[cref.toNat + 3]?.getD 0#32 = other))
    (hrep_lt : repl.toNat < 2 * h0.cur_vars.toNat) (_hrep_ne : repl.toNat ≠ notLit32.toNat)
    (hoth_lt : other.toNat < 2 * h0.cur_vars.toNat) (_hoth_f : (other &&& pwBinFlag) = 0#32)
    (hcr_not_pref : cref.toNat ∉
      (arenaWatchLargePairs vs0.watch_stk off (st.q.toNat - off)).map (·.2.toNat))
    (hcr_not_rem : cref.toNat ∉
      (arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat)).map (·.2.toNat))
    (ps_pre : List (BitVec 32 × BitVec 32))
    (hps_eq : arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec repl.toNat)
        (watchSize vs2.watch_vec repl.toNat) = ps_pre ++ [(other, cref)])
    (hcr_pre : cref.toNat ∉ ps_pre.map (·.2.toNat))
    (hps_ok : arenaWatchLargePairsOk (arenaClauseRefs vs0.arena h0.arena_len.toNat) vs0.arena 0#64
        h0.cur_vars.toNat repl.toNat ps_pre)
    (heqh2 : h2 = flushHdr h0 h2.wlen h2.wusable)
    (heqM2 : hMem2 = (hMem0.set_wlen h2.wlen).set_wusable h2.wusable)
    (hb2 : PropSearchHdrBounds h2)
    (hl2 : ArrLensOk h2 propSearchArrs vs2)
    (hun2 : ∀ a, a ∉ watchPushArrs → vs2.get a = vs0.get a)
    (hoff1 : off1.toNat = watchOff vs2.watch_vec notLit32.toNat)
    (hq1 : q1.toNat = off1.toNat + (st.q.toNat - off))
    (hp1 : p1.toNat = off1.toNat + (st.p.toNat - off))
    (hed1 : ed1.toNat = off1.toNat + (end_v - off))
    (hsw2 : SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      vs2.arena vs2.watch_vec vs2.watch_stk notLit32.toNat off1.toNat q1.toNat p1.toNat ed1.toNat)
    (hskip2 : watchSize vs2.watch_vec notLit32.toNat = watchSize vs0.watch_vec notLit32.toNat ∧
      ∀ k < watchSize vs0.watch_vec notLit32.toNat,
        vs2.watch_stk[watchOff vs2.watch_vec notLit32.toNat + k]? =
          vs0.watch_stk[watchOff vs0.watch_vec notLit32.toNat + k]?)
    (hoth_wlp2 : ∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat → l ≠ repl.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs2.arena h2.arena_len.toNat) vs2.arena 0#64
        h2.cur_vars.toNat l
        (arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
          (watchSize vs2.watch_vec l))) :
    let ar3 := ((vs2.arena.set (cref.toNat + 3) other).set (cref.toNat + 4) repl).set
      (cref.toNat + 3 + ri.toNat) notLit32
    let vs3 := vs2.set .arena ar3
    let hSlice3 := (h2.set_unflushed st.unfl).set_unassigned st.unass
    let st3 : PropInnerState := { st with p := p1, q := q1, di := 0#64 }
    PropInnerInv mode F0 F_cur ctx hSlice3 vs3 hMem2 notLit32 off1.toNat ed1.toNat h2 vs3 st3 ∧
    PropSearchHdrPres h0 h2 ∧
    PropSearchHdrPres h0 hSlice3 ∧
    PropSearchHdrPres hMem0 hMem2 ∧
    h2.arena_len = h0.arena_len ∧ ArenaPermEq h0.arena_len.toNat vs0.arena vs3.arena ∧
    PropTrailExt h0 h2 vs0 vs3 ∧ PropTrailRsnsPres h0 vs0 vs3 ∧
    (∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a) ∧
    vs3.delayed = vs0.delayed ∧ PropValsLvlPres h0 vs0 vs3 := by
  intro ar3 vs3 hSlice3 st3
  have har_eq2 : vs2.arena = vs0.arena := hun2 .arena (by decide)
  have hvals_eq2 : vs2.values = vs0.values := hun2 .values (by decide)
  have htrl_eq2 : vs2.trail = vs0.trail := hun2 .trail (by decide)
  have hlvl_eq2 : vs2.level = vs0.level := hun2 .level (by decide)
  have hrsn_eq2 : vs2.reason = vs0.reason := hun2 .reason (by decide)
  have htp_eq2 : vs2.trail_pos = vs0.trail_pos := hun2 .trail_pos (by decide)
  have hfl_eq2 : vs2.flags = vs0.flags := hun2 .flags (by decide)
  have hph_eq2 : vs2.phases = vs0.phases := hun2 .phases (by decide)
  have hdl_eq2 : vs2.delayed = vs0.delayed := hun2 .delayed (by decide)
  have hcv2 : h2.cur_vars = h0.cur_vars := by rw [heqh2]; rfl
  have hmv2 : h2.max_vars = h0.max_vars := by rw [heqh2]; rfl
  have hal2 : h2.arena_len = h0.arena_len := by rw [heqh2]; rfl
  have hcl2 : h2.cur_level = h0.cur_level := by rw [heqh2]; rfl
  have hte2 : h2.trail_end = h0.trail_end := by rw [heqh2]; rfl
  have hpr2 : h2.probing = h0.probing := by rw [heqh2]; rfl
  have hdm2 : h2.dense_mode = h0.dense_mode := by rw [heqh2]; rfl
  have hinc2 : h2.inconsistent = h0.inconsistent := by rw [heqh2]; rfl
  have hoom2 : h2.oom = h0.oom := by rw [heqh2]; rfl
  have hct2 : h2.confl_type = h0.confl_type := by rw [heqh2]; rfl
  have hcr2 : h2.confl_ref = h0.confl_ref := by rw [heqh2]; rfl
  have hc02 : h2.confl_lit0 = h0.confl_lit0 := by rw [heqh2]; rfl
  have hc12 : h2.confl_lit1 = h0.confl_lit1 := by rw [heqh2]; rfl
  have hst2 : h2.search_ticks = h0.search_ticks := by rw [heqh2]; rfl
  have hcfg02 : h0.CfgEq h2 := by rw [heqh2]; rfl
  have hcfg_M2 : hMem0.CfgEq hMem2 := by rw [heqM2]; rfl
  have har_len0 : vs0.arena.length = h0.arena_cap.toNat := inv.lens .arena (by decide)
  have hal_len0 : h0.arena_len.toNat ≤ vs0.arena.length := by
    rw [har_len0]; exact inv.bounds.dense.arena_len_le
  have hswap := arena_swap_watched_preserves (repl := repl) inv.nw.arena inv.srch_ok inv.nd href
    hri (by dsimp only [emptyWatchArrs, ArrVals.set, ArrVals.get]; rw [hrep]; rfl) hl01 hal_len0
  have hew_cv : (emptyWatchHdr h0).cur_vars = h0.cur_vars := rfl
  have hew_al : (emptyWatchHdr h0).arena_len = h0.arena_len := rfl
  have hew_ar : (emptyWatchArrs h0 vs0).arena = vs2.arena := har_eq2.symm
  rw [hew_cv, hew_al, hew_ar] at hswap
  obtain ⟨har_inv3, hperm3, hsrch3, hnd3, hrefs_eq3, hself3, hself4, hother_refs3, hgarb3⟩ :=
    hswap
  have har_len3 : ar3.length = h2.arena_cap.toNat := by
    dsimp only [ar3]; simp only [List.length_set]
    exact hl2 .arena (by decide)
  have hl3 : ArrLensOk h2 propSearchArrs vs3 :=
    propArrLensOk_set hl2 (a := .arena) (xs := ar3) (by rw [expectedArrLen]; exact har_len3)
  have hun3 : ∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a := fun a ha => by
    have h1 : a ∉ watchPushArrs := fun hw =>
      ha (delayedFlushArrs_subset_propSearch (watchPushArrs_subset_delayedFlush hw))
    have h2 : a ≠ .arena := fun he => ha (by subst he; decide)
    exact (ArrVals.get_set_ne vs2 h2 ar3).trans (hun2 a h1)
  have hnw_core3 : CoreWitnessInv F0 F_cur (emptyWatchHdr h2) (emptyWatchArrs h2 vs3) :=
    ovf_swap_core_witness inv heqh2 hun2 har_inv3 hsrch3 hrefs_eq3 hgarb3
  have href_sub : ∀ r ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat,
      r ∈ arenaClauseRefs ar3 h2.arena_len.toNat := fun r hr => by
    rw [hal2] at hr; rw [hal2, hrefs_eq3]; exact hr
  have hsw3 : SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      ar3 vs2.watch_vec vs2.watch_stk notLit32.toNat off1.toNat q1.toNat p1.toNat ed1.toNat :=
    splitWatchesInv_congr_refs href_sub hsw2
  obtain ⟨hsp3, hwlp3⟩ := ovf_swap_large_pairs inv href hal_len0 hl01 hoth_lt hcr_not_pref
    hcr_not_rem ps_pre hps_eq hcr_pre hps_ok hcv2 hal2 har_eq2 hoff1 hq1 hp1 hed1 hskip2
    hoth_wlp2 hrefs_eq3 hself3 hself4 hother_refs3 hgarb3
  have hctx3 : ctx.Valid mode h2 :=
    PropStaticCtx.valid_congr inv.ctx_valid hcfg02 hcl2 hpr2
  have hmem_sync3 :
      hMem2.wlen = hSlice3.wlen ∧ hMem2.wusable = hSlice3.wusable ∧ hMem2.oom = 0#64 ∧
      hMem2.confl_type = hSlice3.confl_type ∧ hMem2.probing = hSlice3.probing ∧
      hMem2.dense_mode = 0#64 ∧ hMem2.inconsistent = hSlice3.inconsistent ∧
      hMem2.cur_level = hSlice3.cur_level ∧
      hMem2.cur_vars = hSlice3.cur_vars ∧ hMem2.max_vars = hSlice3.max_vars ∧
      hMem2.arena_len = hSlice3.arena_len ∧ hMem2.search_ticks = hSlice3.search_ticks ∧
      hMem2.confl_ref = hSlice3.confl_ref := by
    have ms := inv.mem_sync
    have hs := inv.hdr_sync
    rw [heqM2]
    refine ⟨rfl, rfl, ms.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ms.2.2.2.1.trans (hs.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hct2.symm)
    · exact ms.2.2.2.2.1.trans (hs.2.2.2.2.2.2.2.2.2.2.1.symm.trans hpr2.symm)
    · exact ms.2.2.2.2.2.1
    · exact ms.2.2.2.2.2.2.1.trans (hs.2.2.2.2.2.2.2.2.1.symm.trans hinc2.symm)
    · exact ms.2.2.2.2.2.2.2.1.trans (hs.2.2.2.2.2.2.1.symm.trans hcl2.symm)
    · exact ms.2.2.2.2.2.2.2.2.1.trans (hs.2.1.symm.trans hcv2.symm)
    · exact ms.2.2.2.2.2.2.2.2.2.1.trans (hs.2.2.1.symm.trans hmv2.symm)
    · exact ms.2.2.2.2.2.2.2.2.2.2.1.trans (hs.2.2.2.1.symm.trans hal2.symm)
    · exact ms.2.2.2.2.2.2.2.2.2.2.2.1.trans (hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm.trans hst2.symm)
    · exact ms.2.2.2.2.2.2.2.2.2.2.2.2.trans (hs.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hcr2.symm)
  have hhdr_sync3 :
      h2.trail_end = st3.tend ∧ h2.cur_vars = hSlice3.cur_vars ∧ h2.max_vars = hSlice3.max_vars ∧
      h2.arena_len = hSlice3.arena_len ∧ h2.wlen = hSlice3.wlen ∧
      h2.wusable = hSlice3.wusable ∧ h2.cur_level = hSlice3.cur_level ∧
      h2.dense_mode = 0#64 ∧ h2.inconsistent = hSlice3.inconsistent ∧ h2.oom = 0#64 ∧
      h2.probing = hSlice3.probing ∧ h2.confl_type = hSlice3.confl_type ∧
      h2.confl_ref = hSlice3.confl_ref ∧ h2.confl_lit0 = hSlice3.confl_lit0 ∧
      h2.confl_lit1 = hSlice3.confl_lit1 ∧ h2.search_ticks = hSlice3.search_ticks := by
    have hs := inv.hdr_sync
    exact ⟨hte2.trans hs.1, rfl, rfl, rfl, rfl, rfl, rfl, hdm2.trans hs.2.2.2.2.2.2.2.1,
      rfl, hoom2.trans hs.2.2.2.2.2.2.2.2.2.1,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h0_h2 : PropSearchHdrPres h0 h2 := by
    rw [heqh2]; exact propSearchHdrPres_set_wlen_wusable _ _ _
  have h0_M2 : PropSearchHdrPres hMem0 hMem2 := by
    rw [heqM2]; exact propSearchHdrPres_set_wlen_wusable _ _ _
  have hmem_pres3 : PropSearchHdrPres hSlice3 hMem2 := by
    have h1 := propSearchHdrPres_of_set_unfl_unass h2 st.unfl st.unass
    have h2m := propSearchHdrPres_of_common h0_h2 (PropSearchHdrPres.refl h0)
    have h3m := propSearchHdrPres_of_common inv.hdr_pres inv.mem_pres
    exact ((h1.trans h2m).trans h3m).trans h0_M2
  have hdi0 : st3.di.toNat / 3 = 0 := by simp [st3]
  refine ⟨
    { ctx_valid := hctx3
      cfg_mem := hcfg02.symm.trans (inv.cfg_eq.symm.trans (inv.cfg_mem.trans hcfg_M2))
      mem_sync := hmem_sync3
      cfg_eq := rfl
      hdr_sync := hhdr_sync3
      hdr_pres := propSearchHdrPres_of_set_unfl_unass h2 st.unfl st.unass
      mem_pres := hmem_pres3
      mem_tp := ⟨by rw [heqM2]; exact inv.mem_tp.1, by rw [heqM2]; exact inv.mem_tp.2⟩
      bounds := hb2
      lens := hl3
      unowned := fun _ _ => rfl
      nw := hnw_core3
      nd := by rw [hal2]; exact hnd3
      srch_ok := by rw [hal2]; exact hsrch3
      perm_eq := ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩
      trail_ext :=
        { trail_end_ge := Nat.le_refl _
          trail_pres := fun _ _ => rfl
          values_pres := fun _ _ _ => rfl
          level_pres := fun _ _ => rfl
          trail_pos_pres := fun _ _ => rfl }
      rsns_pres := propTrailRsnsPres_refl hSlice3 vs3
      vals_lvl_pres := propValsLvlPres_refl hSlice3 vs3
      no_large := fun hnol => False.elim (by
        have hnl := hnol repl.toNat
          (by rw [show hSlice3.cur_vars = h0.cur_vars from hcv2]; exact hrep_lt)
        dsimp only [vs3, ArrVals.set, ArrVals.get] at hnl
        rw [hps_eq] at hnl
        exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hnl)
      split_w := hsw3
      split_pairs := hsp3
      other_wlp := hwlp3
      del_ok := by rw [hdi0]; exact delayedWatchesOk_zero _ _ _ _ _
      del_pairs := by rw [hdi0]; exact delayedWatchesPairsOk_zero _ _ _ _ _ _ _
      del_zero := fun _ => rfl
      not_lt := by rw [hcv2]; exact inv.not_lt
      not_false := by dsimp only [vs3, ArrVals.set]; rw [hvals_eq2]; exact inv.not_false
      not_lvl_ok := by dsimp only [vs3, ArrVals.set]; rw [hlvl_eq2, hcl2]; exact inv.not_lvl_ok
      not_on_trail := by
        dsimp only [st3, vs3, ArrVals.set]; rw [htrl_eq2]; exact inv.not_on_trail
      unfl_eq := fun _ => by
        have heq : ((h2.set_unflushed st.unfl).set_unassigned st.unass).trail_end = st.tend := by
          rw [← inv.hdr_sync.1, ← hte2]; cases h2; rfl
        dsimp only [st3, hSlice3]; rw [heq, BitVec.sub_self, BitVec.add_zero]; rfl
      unass_eq := by
        have heq : ((h2.set_unflushed st.unfl).set_unassigned st.unass).trail_end = st.tend := by
          rw [← inv.hdr_sync.1, ← hte2]; cases h2; rfl
        dsimp only [st3, hSlice3]; rw [heq, BitVec.sub_self, BitVec.sub_zero]; rfl
      del_mul3 := by simp [st3]
      del_bound := by simp [st3]
      del_not_rem := fun _ hj => absurd hj (by simp [st3]) },
    h0_h2,
    h0_h2.trans (propSearchHdrPres_set_unfl_unass _ _ _),
    h0_M2,
    hal2,
    by
      dsimp only [vs3, ArrVals.set, ArrVals.get]
      refine ⟨by rw [hperm3.1, har_eq2], fun r hr => ?_⟩
      have hm := hperm3.2 r (by rwa [har_eq2])
      exact ⟨hm.1.trans (congrArg (fun a => arenaClauseSize a r) har_eq2),
        hm.2.1.trans (congrArg (fun a => arenaClauseGarb a r) har_eq2),
        hm.2.2.trans (List.Perm.of_eq (congrArg (fun a => arenaClauseLits a r) har_eq2))⟩,
    ⟨by rw [hte2]; exact Nat.le_refl _,
      fun i _ => by dsimp only [vs3, ArrVals.set, ArrVals.get]; rw [htrl_eq2],
      fun l _ _ => by dsimp only [vs3, ArrVals.set, ArrVals.get]; rw [hvals_eq2],
      fun i _ => by dsimp only [vs3, ArrVals.set, ArrVals.get]; rw [hlvl_eq2],
      fun i _ => by dsimp only [vs3, ArrVals.set, ArrVals.get]; rw [htp_eq2]⟩,
    fun i _ => by dsimp only [vs3, ArrVals.set, ArrVals.get]; rw [hrsn_eq2],
    hun3,
    hdl_eq2,
    ⟨fun l _ _ => by dsimp only [vs3, ArrVals.set, ArrVals.get]; rw [hvals_eq2],
     fun v _ _ => by dsimp only [vs3, ArrVals.set, ArrVals.get]; rw [hlvl_eq2],
     by dsimp only [vs3, ArrVals.set, ArrVals.get]; exact hun2 .glue_used (by decide)⟩⟩

/-- Re-establish compaction/watch invariants after OOM watch push-back (`wstk[q1] := other;
wstk[q1+1] := cref`) on `notLit32`'s watch slice. -/
public theorem ovf_oom_restore_invs {F_cur : List (List Nat)} {h0 h2 : FullHdr}
    {vs0 vs2 : ArrVals} {notLit32 cref other : BitVec 32} {off end_v : Nat}
    {off1 p1 q1 ed1 : BitVec 64} {st : PropInnerState}
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hun2 : ∀ a, a ∉ watchPushArrs → vs2.get a = vs0.get a)
    (hl2 : ArrLensOk h2 propSearchArrs vs2)
    (hnot : notLit32.toNat < 2 * h0.cur_vars.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hcref_31 : cref.toNat < 0x80000000)
    (_hng : arenaClauseGarb vs0.arena cref.toNat = false)
    (hl01 : (vs0.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs0.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs0.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs0.arena[cref.toNat + 3]?.getD 0#32 = other))
    (hoth_lt : other.toNat < 2 * h0.cur_vars.toNat) (hoth_f : (other &&& pwBinFlag) = 0#32)
    (hcr_not_pref : cref.toNat ∉
      (arenaWatchLargePairs vs0.watch_stk off (st.q.toNat - off)).map (·.2.toNat))
    (hcr_not_rem : cref.toNat ∉
      (arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat)).map (·.2.toNat))
    (hsw0 : SplitWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk notLit32.toNat off st.q.toNat st.p.toNat end_v)
    (hsp0 : SplitLargePairsOk h0.cur_vars.toNat h0.arena_len.toNat 0#64 vs0.arena vs0.watch_stk
      notLit32.toNat off st.q.toNat st.p.toNat end_v)
    (hoff1 : off1.toNat = watchOff vs2.watch_vec notLit32.toNat)
    (hq1 : q1.toNat = off1.toNat + (st.q.toNat - off))
    (hp1 : p1.toNat = off1.toNat + (st.p.toNat - off))
    (hed1 : ed1.toNat = off1.toNat + (end_v - off))
    (hq2_le : q1.toNat + 2 ≤ p1.toNat) (hq1_lt : q1.toNat + 1 < vs2.watch_stk.length)
    (hsw2 : SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      vs2.arena vs2.watch_vec vs2.watch_stk notLit32.toNat off1.toNat q1.toNat p1.toNat ed1.toNat)
    (hskip2 : watchSize vs2.watch_vec notLit32.toNat = watchSize vs0.watch_vec notLit32.toNat ∧
      ∀ k < watchSize vs0.watch_vec notLit32.toNat,
        vs2.watch_stk[watchOff vs2.watch_vec notLit32.toNat + k]? =
          vs0.watch_stk[watchOff vs0.watch_vec notLit32.toNat + k]?)
    (hoth_wlp2 : ∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs2.arena h2.arena_len.toNat) vs2.arena 0#64
        h2.cur_vars.toNat l
        (arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
          (watchSize vs2.watch_vec l))) :
    let ws3 := (vs2.watch_stk.set q1.toNat other).set (q1.toNat + 1) cref
    let vs3 := vs2.set .watch_stk ws3
    ArrLensOk h2 propSearchArrs vs3 ∧
    SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      vs3.arena vs3.watch_vec vs3.watch_stk notLit32.toNat off1.toNat (q1.toNat + 2) p1.toNat
      ed1.toNat ∧
    SplitLargePairsOk h2.cur_vars.toNat h2.arena_len.toNat 0#64 vs3.arena vs3.watch_stk
      notLit32.toNat off1.toNat (q1.toNat + 2) p1.toNat ed1.toNat ∧
    (∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs3.arena h2.arena_len.toNat) vs3.arena 0#64
        h2.cur_vars.toNat l
        (arenaWatchLargePairs vs3.watch_stk (watchOff vs3.watch_vec l)
          (watchSize vs3.watch_vec l))) := by
  intro ws3 vs3
  have har_eq2 : vs2.arena = vs0.arena := hun2 .arena (by decide)
  have hw_len2 : vs2.watch_stk.length = h2.wcap.toNat := hl2 .watch_stk (by decide)
  have hlen3 : ws3.length = expectedArrLen h2 .watch_stk := by
    rw [expectedArrLen]; dsimp only [ws3]; rw [List.length_set, List.length_set]; exact hw_len2
  have hl3 : ArrLensOk h2 propSearchArrs vs3 :=
    propArrLensOk_set hl2 (a := .watch_stk) (xs := ws3) hlen3
  have hsw3 : SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      vs2.arena vs2.watch_vec ws3 notLit32.toNat off1.toNat (q1.toNat + 2) p1.toNat ed1.toNat :=
    SplitWatchesInv.write_large hsw2 (hcv2 ▸ hnot) hq2_le hq1_lt hoth_f hcref_31
      (by rw [hal2, har_eq2]; exact href)
  have hq_ge1 : off1.toNat ≤ q1.toNat := hsw2.q_ge
  have hp_le1 : p1.toNat ≤ ed1.toNat := hsw2.p_le_end
  have hpre_eq : arenaWatchLargePairs ws3 off1.toNat (q1.toNat + 2 - off1.toNat) =
      arenaWatchLargePairs vs0.watch_stk off (st.q.toNat - off) ++ [(other, cref)] := by
    have hpre1 : arenaWatchLargePairs ws3 off1.toNat (q1.toNat - off1.toNat) =
        arenaWatchLargePairs vs2.watch_stk off1.toNat (q1.toNat - off1.toNat) :=
      Dense.arenaWatchLargePairs_congr_slice fun j hj => by
        dsimp only [ws3]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have hpre0 : arenaWatchLargePairs vs2.watch_stk off1.toNat (q1.toNat - off1.toNat) =
        arenaWatchLargePairs vs0.watch_stk off (st.q.toNat - off) := by
      have := hsw0.q_ge
      rw [show q1.toNat - off1.toNat = st.q.toNat - off by omega]
      exact Dense.arenaWatchLargePairs_congr_slice fun k hk => by
        rw [hoff1, ← hsw0.off_eq]
        exact hskip2.2 k (by rw [hsw0.sz_eq]; have := hsw0.q_le_p; have := hsw0.p_le_end; omega)
    have hsl' : WatchSliceOk F_cur h2.cur_vars.toNat h2.arena_len.toNat vs2.arena ws3
        notLit32.toNat off1.toNat (q1.toNat - off1.toNat) :=
      Dense.watchSliceOk_relocate (fun j hj => by
        dsimp only [ws3]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
        hsw2.kept_slice
    rw [show q1.toNat + 2 - off1.toNat = (q1.toNat - off1.toNat) + 2 by omega,
      Dense.arenaWatchLargePairs_append_pair hsl'
        (by rw [show off1.toNat + (q1.toNat - off1.toNat) = q1.toNat by omega]
            dsimp only [ws3]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)])
        (by rw [show off1.toNat + (q1.toNat - off1.toNat) + 1 = q1.toNat + 1 by omega]
            dsimp only [ws3]; exact List.getElem?_set_self (by simp; omega))
        hoth_f,
      hpre1, hpre0]
  have hrem_eq : arenaWatchLargePairs ws3 p1.toNat (ed1.toNat - p1.toNat) =
      arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat) := by
    have h1 : arenaWatchLargePairs ws3 p1.toNat (ed1.toNat - p1.toNat) =
        arenaWatchLargePairs vs2.watch_stk p1.toNat (ed1.toNat - p1.toNat) :=
      Dense.arenaWatchLargePairs_congr_slice fun j hj => by
        dsimp only [ws3]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    rw [h1]
    have := hsw0.q_ge; have := hsw0.q_le_p; have := hsw0.p_le_end
    rw [show ed1.toNat - p1.toNat = end_v - st.p.toNat by omega]
    exact Dense.arenaWatchLargePairs_congr_slice fun k hk => by
      have hk2 := hskip2.2 (st.p.toNat - off + k) (by rw [hsw0.sz_eq]; omega)
      rw [hsw0.off_eq, show off + (st.p.toNat - off + k) = st.p.toNat + k by omega] at hk2
      rw [← hoff1, show off1.toNat + (st.p.toNat - off + k) = p1.toNat + k by omega] at hk2
      exact hk2
  have hsp3 : SplitLargePairsOk h2.cur_vars.toNat h2.arena_len.toNat 0#64 vs2.arena ws3
      notLit32.toNat off1.toNat (q1.toNat + 2) p1.toNat ed1.toNat := by
    dsimp only [SplitLargePairsOk] at hsp0 ⊢
    rw [hpre_eq, hrem_eq, List.append_assoc, hcv2, hal2, har_eq2]
    have hsp_mid : arenaWatchLargePairsOk (arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs0.arena 0#64 h0.cur_vars.toNat notLit32.toNat
        (arenaWatchLargePairs vs0.watch_stk off (st.q.toNat - off) ++
         arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat)) := hsp0
    have hnd_cr : cref.toNat ∉
        ((arenaWatchLargePairs vs0.watch_stk off (st.q.toNat - off) ++
          arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat)).map
            (·.2.toNat)) := by
      simp only [List.map_append, List.mem_append, not_or]
      exact ⟨hcr_not_pref, hcr_not_rem⟩
    have hslot_cr : ((vs0.arena[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
        (vs0.arena[cref.toNat + 3]?.getD 0#32).toNat = notLit32.toNat ∨
        (vs0.arena[cref.toNat + 4]?.getD 0#32).toNat = notLit32.toNat := fun _ => by
      rcases hl01 with ⟨h3, _⟩ | ⟨h4, _⟩
      · left; exact congrArg BitVec.toNat h3
      · right; exact congrArg BitVec.toNat h4
    have hres := arenaWatchLargePairsOk_append_pair hsp_mid hoth_lt href hnd_cr hslot_cr
    have hp0 : (arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat) ++
        [(other, cref)]).Perm
        ((other, cref) :: arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat)) :=
      List.perm_append_singleton (other, cref) _
    have hperm : ((arenaWatchLargePairs vs0.watch_stk off (st.q.toNat - off) ++
        arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat)) ++
          [(other, cref)]).Perm
        (arenaWatchLargePairs vs0.watch_stk off (st.q.toNat - off) ++
          ((other, cref) ::
            arenaWatchLargePairs vs0.watch_stk st.p.toNat (end_v - st.p.toNat))) := by
      rw [List.append_assoc]
      exact hp0.append_left _
    refine ⟨(hperm.map (·.2.toNat)).nodup_iff.mp hres.1, fun pr hpr =>
      hres.2 pr (hperm.mem_iff.mpr hpr)⟩
  have hwlp3 : ∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs2.arena h2.arena_len.toNat) vs2.arena 0#64
        h2.cur_vars.toNat l
        (arenaWatchLargePairs ws3 (watchOff vs2.watch_vec l) (watchSize vs2.watch_vec l)) := by
    intro l hl hne
    have hdisj : ∀ k < watchSize vs2.watch_vec l,
        watchOff vs2.watch_vec l + k ≠ q1.toNat ∧
        watchOff vs2.watch_vec l + k ≠ q1.toNat + 1 := fun k hk => by
      rcases hsw2.layout.disjoint l notLit32.toNat hl (hcv2 ▸ hnot) hne (by omega)
          (by rw [hsw2.sz_eq]; exact hsw2.sz_pos) with h1 | h2
      · rw [hsw2.off_eq] at h1; exact ⟨by omega, by omega⟩
      · rw [hsw2.off_eq, hsw2.sz_eq] at h2; exact ⟨by omega, by omega⟩
    have hcong := Dense.arenaWatchLargePairs_congr_slice (w1 := ws3) (w2 := vs2.watch_stk)
      (rem := watchSize vs2.watch_vec l) (p1 := watchOff vs2.watch_vec l)
      (p2 := watchOff vs2.watch_vec l) fun k hk => by
      have hd := hdisj k hk
      dsimp only [ws3]
      rw [List.getElem?_set_ne (Ne.symm hd.2), List.getElem?_set_ne (Ne.symm hd.1)]
    rw [hcong]
    exact hoth_wlp2 l hl hne
  exact ⟨hl3, hsw3, hsp3, hwlp3⟩

/-! ## 3. FrameCalc Carve/Pack & Overflow Handle WP Proofs -/

public theorem arrSet_carve_ar {hMem h : FullHdr} {ctx : PropStaticCtx} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (har : ctx.arenaPtr = h.arena)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (array (t := i32) ctx.arenaPtr vs.arena ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.arena])) vs ⋆ R)) m := by
  rw [ArrSet.carve [.arena] (by decide) propSearchArrs_nodup (by decide),
    ArrSet.cons, ArrSet.nil, arrAtom_eq_array] at hm
  dsimp only [ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
  rw [← har] at hm
  framecalc

public theorem pack_ar3_only {hMem h : FullHdr} {ctx : PropStaticCtx} (vs vs' : ArrVals)
    {R : Mem 64 → Prop} {m' : Mem 64} {pk3 pk2 pk1 : List (BitVec 32)}
    (har : ctx.arenaPtr = h.arena)
    (hpres : ∀ a, a ∉ [.arena] → vs'.get a = vs.get a)
    {i0 i1 i2 : Nat} {v0 v1 v2 : BitVec 32}
    (hp3 : pk3 = pk2.set i2 v2) (hp2 : pk2 = pk1.set i1 v1) (hp1 : pk1 = vs.arena.set i0 v0)
    (har_eq : vs'.arena = ((vs.arena.set i0 v0).set i1 v1).set i2 v2)
    (hm : (array (t := i32) ctx.arenaPtr pk3 ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.arena])) vs ⋆ R)) m') :
    (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m' := by
  subst hp3 hp2 hp1; rw [← har_eq] at hm
  rw [ArrSet.carve [.arena] (by decide) propSearchArrs_nodup (by decide)]
  have hrem := ArrSet.congr_vals (h := h) (as := propSearchArrs.filter (· ∉ [.arena]))
    fun a ha => hpres a (of_decide_eq_true (List.mem_filter.mp ha).2)
  rw [hrem, ArrSet.cons, ArrSet.nil, arrAtom_eq_array]
  dsimp only [ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
  rw [← har]
  framecalc

public theorem arrSet_carve_wvec_r {hMem h : FullHdr} {ctx : PropStaticCtx} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwv : ctx.wvecPtr = h.watch_vec)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (array (t := i32) ctx.wvecPtr vs.watch_vec ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.watch_vec])) vs ⋆ R)) m := by
  rw [ArrSet.carve [.watch_vec] (by decide) propSearchArrs_nodup (by decide),
    ArrSet.cons, ArrSet.nil, arrAtom_eq_array] at hm
  dsimp only [ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
  rw [← hwv] at hm
  framecalc

public theorem arrSet_pack_wvec_r {hMem h : FullHdr} {ctx : PropStaticCtx} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwv : ctx.wvecPtr = h.watch_vec)
    (hm : (array (t := i32) ctx.wvecPtr vs.watch_vec ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.watch_vec])) vs ⋆ R)) m) :
    (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m := by
  rw [ArrSet.carve [.watch_vec] (by decide) propSearchArrs_nodup (by decide),
    ArrSet.cons, ArrSet.nil, arrAtom_eq_array]
  dsimp only [ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
  rw [← hwv]
  framecalc


private theorem bv64_add_neg_self (x : BitVec 64) : x + -x = 0#64 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv64_neg_add_self (x : BitVec 64) : -x + x = 0#64 := by
  rw [BitVec.add_comm, bv64_add_neg_self]

public theorem bv64_unfl_compose (a b c d : BitVec 64) :
    (a + (b - c)) + (d - b) = a + (d - c) := by
  rw [BitVec.add_assoc]
  congr 1
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.add_comm b (-c), BitVec.add_assoc (-c) b (d + -b), BitVec.add_comm d (-b),
    ← BitVec.add_assoc b (-b) d, bv64_add_neg_self, BitVec.zero_add,
    BitVec.add_comm (-c) d]

private theorem bv64_neg_sub_rev (x y : BitVec 64) : -(x - y) = y + -x := by
  rw [BitVec.neg_sub, BitVec.add_comm]

public theorem bv64_unass_compose (a b c d : BitVec 64) :
    (a - (b - c)) - (d - b) = a - (d - c) := by
  have hadd : (a - (b - c)) - (d - b) = a + (-(b - c) + -(d - b)) := by
    rw [BitVec.sub_eq_add_neg a (b - c), BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hrhs : a - (d - c) = a + -(d - c) := BitVec.sub_eq_add_neg a (d - c)
  rw [hadd, hrhs]
  congr 1
  rw [bv64_neg_sub_rev b c, bv64_neg_sub_rev d b, bv64_neg_sub_rev d c,
    BitVec.add_comm c (-b), BitVec.add_assoc (-b) c (b + -d), ← BitVec.add_assoc c b (-d),
    BitVec.add_comm c b, ← BitVec.add_assoc (-b) (b + c) (-d), ← BitVec.add_assoc (-b) b c,
    bv64_neg_add_self, BitVec.zero_add]

public structure PropOvfJ1Inv (mode : PropSearchMode) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (ctx : PropStaticCtx) (hOuter : FullHdr) (vsOuter : ArrVals)
    (notLit32 : BitVec 32) (te ua uf tk off p q ed di brk : BitVec 64)
    (hMem h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop where
  ctx_valid : ctx.Valid mode h
  cfg_mem : hOuter.CfgEq hMem
  mem_pres : PropSearchHdrPres hOuter hMem
  mem_tp : hMem.trail_end.toNat ≤ hMem.cur_vars.toNat ∧
    hMem.propagated.toNat ≤ hMem.trail_end.toNat
  mem_sync :
    hMem.wlen = h.wlen ∧ hMem.wusable = h.wusable ∧ hMem.oom = 0#64 ∧
    hMem.probing = hOuter.probing ∧ hMem.dense_mode = 0#64 ∧
    hMem.inconsistent = hOuter.inconsistent ∧ hMem.cur_level = hOuter.cur_level ∧
    hMem.cur_vars = hOuter.cur_vars ∧ hMem.max_vars = hOuter.max_vars ∧
    hMem.arena_len = hOuter.arena_len ∧ hMem.search_ticks = hOuter.search_ticks ∧
    hMem.confl_type = h.confl_type ∧ hMem.confl_ref = h.confl_ref ∧
    hMem.confl_lit0 = h.confl_lit0 ∧ hMem.confl_lit1 = h.confl_lit1
  cfg_eq : hOuter.CfgEq h
  hdr_pres : PropSearchHdrPres hOuter h
  hdr_sync :
    h.trail_end = te ∧ h.cur_vars = hOuter.cur_vars ∧ h.max_vars = hOuter.max_vars ∧
    h.arena_len = hOuter.arena_len ∧ h.cur_level = hOuter.cur_level ∧
    h.dense_mode = 0#64 ∧ h.inconsistent = hOuter.inconsistent ∧ h.oom = 0#64 ∧
    h.probing = hOuter.probing ∧ h.search_ticks = hOuter.search_ticks
  brk_cases :
    if mode.stopOnConfl then brk = 0#64 ∨ brk = 1#64 ∨ brk = 2#64
    else brk = 0#64 ∨ brk = 2#64
  confl_pres :
    (mode.stopOnConfl = false →
      h.confl_type = hOuter.confl_type ∧ h.confl_ref = hOuter.confl_ref ∧
      h.confl_lit0 = hOuter.confl_lit0 ∧ h.confl_lit1 = hOuter.confl_lit1) ∧
    (brk = 0#64 →
      h.confl_type = hOuter.confl_type ∧ h.confl_ref = hOuter.confl_ref ∧
      h.confl_lit0 = hOuter.confl_lit0 ∧ h.confl_lit1 = hOuter.confl_lit1)
  on_confl : brk = 1#64 →
    mode.stopOnConfl = true ∧ PropConflictOkW F_cur h vs ∧
    (h.confl_type = 2#64 →
      h.confl_ref.toNat < 0x80000000 ∧ (mode.useIgnore = true → h.confl_ref ≠ ctx.ignore_ref))
  bounds : PropSearchHdrBounds h
  lens : ArrLensOk h propSearchArrs vs
  unowned : ∀ a, a ∉ propSearchArrs → vs.get a = vsOuter.get a
  nw : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs)
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  perm_eq : ArenaPermEq hOuter.arena_len.toNat vsOuter.arena vs.arena
  trail_ext : PropTrailExt hOuter h vsOuter vs
  rsns_pres : PropTrailRsnsPres hOuter vsOuter vs
  vals_lvl_pres : PropValsLvlPres hOuter vsOuter vs
  no_large : PropNoLarge hOuter vsOuter →
    InnerNoLarge h vs notLit32.toNat off.toNat q.toNat p.toNat ed.toNat di
  delayed_zero : hOuter.delayed_cap = 0#64 → vs.delayed = vsOuter.delayed
  unfl_eq : h.cur_level = 0#64 → uf = hOuter.unflushed + (te - hOuter.trail_end)
  unass_eq : ua = hOuter.unassigned - (te - hOuter.trail_end)
  not_lt : notLit32.toNat < 2 * h.cur_vars.toNat
  split_w : SplitWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    vs.arena vs.watch_vec vs.watch_stk notLit32.toNat off.toNat q.toNat p.toNat ed.toNat
  split_pairs : SplitLargePairsOk h.cur_vars.toNat h.arena_len.toNat 0#64 vs.arena
    vs.watch_stk notLit32.toNat off.toNat q.toNat p.toNat ed.toNat
  other_wlp : ∀ l < 2 * h.cur_vars.toNat, l ≠ notLit32.toNat →
    arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
      h.cur_vars.toNat l
      (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
  del_ok : DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.delayed
    (di.toNat / 3) notLit32.toNat
  del_pairs : DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_vec
    vs.watch_stk vs.delayed 0 (di.toNat / 3) notLit32.toNat
  del_mul3 : di.toNat % 3 = 0
  del_bound : di.toNat / 3 ≤ h.delayed_cap.toNat
  mem : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m

public structure PropOvfJ2Inv (mode : PropSearchMode) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (ctx : PropStaticCtx) (hOuter : FullHdr) (vsOuter : ArrVals)
    (notLit32 : BitVec 32) (te ua uf tk off p q ed di brk : BitVec 64) (ovf : Bool)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop where
  outer_trail_not : ∃ k < hOuter.trail_end.toNat,
    (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1
  on_false : ovf = false →
    ∃ hMem h vs, PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
      te ua uf tk off p q ed di brk hMem h vs R m ∧ brk ≠ 2#64
  on_true : ovf = true → brk = 0#64 ∧
    ∃ hSlice vsInit hMem h vs,
      PropInnerInv mode F0 F_cur ctx hSlice vsInit hMem notLit32 off.toNat ed.toNat
        h vs ⟨te, ua, uf, tk, p, q, di⟩ ∧
      PropSearchHdrPres hOuter hSlice ∧ PropSearchHdrPres hOuter hMem ∧
      PropSearchHdrPres hOuter h ∧
      hSlice.arena_len = hOuter.arena_len ∧ hSlice.cur_vars = hOuter.cur_vars ∧
      hSlice.cur_level = hOuter.cur_level ∧
      (hSlice.cur_level = 0#64 →
        hSlice.unflushed = hOuter.unflushed + (hSlice.trail_end - hOuter.trail_end)) ∧
      hSlice.unassigned = hOuter.unassigned - (hSlice.trail_end - hOuter.trail_end) ∧
      hMem.confl_lit0 = hOuter.confl_lit0 ∧ hMem.confl_lit1 = hOuter.confl_lit1 ∧
      hSlice.confl_lit0 = hOuter.confl_lit0 ∧ hSlice.confl_lit1 = hOuter.confl_lit1 ∧
      hSlice.search_ticks = hOuter.search_ticks ∧ hMem.search_ticks = hOuter.search_ticks ∧
      hSlice.confl_type = hOuter.confl_type ∧ hSlice.confl_ref = hOuter.confl_ref ∧
      (hOuter.delayed_cap = 0#64 → vsInit.delayed = vsOuter.delayed) ∧
      ArenaPermEq hOuter.arena_len.toNat vsOuter.arena vsInit.arena ∧
      PropTrailExt hOuter hSlice vsOuter vsInit ∧
      PropTrailRsnsPres hOuter vsOuter vsInit ∧
      PropValsLvlPres hOuter vsOuter vsInit ∧
      (PropNoLarge hOuter vsOuter → PropNoLarge hSlice vsInit) ∧
      (∀ a, a ∉ propSearchArrs → vsInit.get a = vsOuter.get a) ∧
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m

@[expose] public def ovfMeasure (ed p : BitVec 64) (ovf : Bool) : Nat :=
  2 * (ed.toNat - p.toNat) + (if ovf then 1 else 0)

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
