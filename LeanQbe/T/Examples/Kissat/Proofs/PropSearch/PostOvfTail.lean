/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfCompact
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Post-Scan Delayed-Watch Flush & Combined `J1` Tail (`Proofs.PropSearch.PostOvfTail`)

Structured QBE expressions and FrameCalc WP proofs for the post-compaction delayed-watch flush
block (`flushDelayedTailExpr`) and full `J1` exit tail (`postOvfTailExpr`, `PostOvfTailExit`,
`postOvfTailExpr_wp`).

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
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Structured Expressions (`J1` / `J5` / `J6`) -/

/-- Branch 1 (`J8` sentinel-slot overwrite) helper extracted from `flushDelayedTailExpr`. -/
@[expose] public def flushSentinelBranchExpr (ctx : PropStaticCtx)
    (wstkPtr confl wl wu ridx : BitVec 64) (ow cr : BitVec 32) (doff dsz : BitVec 64)
    (kJ7 : Cont [i64, i64, i64, i64]) (kJ8 : Cont []) : Expr Val Cont [i64] :=
  cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide)) (Arg.var dsz, Arg.imm 0, ()) fun b1a =>
    Expr.jnz (Arg.var b1a.1)
      (cLet (OpCode.add i64) (Arg.var doff, Arg.var dsz, ()) fun dsum =>
        cLet (OpCode.add i64) (Arg.var dsum.1, Arg.imm 2, ()) fun dsum2 =>
          cLet (OpCode.cmp CmpOp.ule i64 Ty.bool (by decide))
            (Arg.var dsum2.1, Arg.var wl, ()) fun b1b =>
            Expr.jnz (Arg.var b1b.1)
              (cLet (OpCode.add i64) (Arg.var doff, Arg.var dsz, ()) fun ds1 =>
                cLet (OpCode.mul i64) (Arg.var ds1.1, Arg.imm 4, ()) fun dso1 =>
                  cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var dso1.1, ()) fun dsa1 =>
                    cLd i32 (Arg.var dsa1.1) fun s0 =>
                      cLet (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
                        (Arg.var s0, Arg.imm 4294967295, ()) fun b1c =>
                        Expr.jnz (Arg.var b1c.1)
                          (cLet (OpCode.add i64) (Arg.var doff, Arg.var dsz, ()) fun ds2a =>
                            cLet (OpCode.add i64) (Arg.var ds2a.1, Arg.imm 1, ()) fun ds2b =>
                              cLet (OpCode.mul i64) (Arg.var ds2b.1, Arg.imm 4, ()) fun dso2 =>
                                cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var dso2.1, ())
                                  fun dsa2 =>
                                  cLd i32 (Arg.var dsa2.1) fun s1 =>
                                    cLet (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
                                      (Arg.var s1, Arg.imm 4294967295, ()) fun b1d =>
                                      Expr.jnz (Arg.var b1d.1)
                                        (cLet (OpCode.add i64) (Arg.var doff, Arg.var dsz, ())
                                          fun dw0 =>
                                          cLet (OpCode.mul i64) (Arg.var dw0.1, Arg.imm 4, ())
                                            fun dwo0 =>
                                            cLet (OpCode.add i64)
                                              (Arg.var wstkPtr, Arg.var dwo0.1, ()) fun dwa0 =>
                                              cSt i32 (Arg.var ow) (Arg.var dwa0.1)
                                                (cLet (OpCode.add i64)
                                                  (Arg.var doff, Arg.var dsz, ()) fun dw1a =>
                                                  cLet (OpCode.add i64)
                                                    (Arg.var dw1a.1, Arg.imm 1, ()) fun dw1b =>
                                                    cLet (OpCode.mul i64)
                                                      (Arg.var dw1b.1, Arg.imm 4, ()) fun dwo1 =>
                                                      cLet (OpCode.add i64)
                                                        (Arg.var wstkPtr, Arg.var dwo1.1, ())
                                                        fun dwa1 =>
                                                        cSt i32 (Arg.var cr) (Arg.var dwa1.1)
                                                          (cLet (OpCode.add i64)
                                                            (Arg.var ridx, Arg.imm 1, ())
                                                            fun w1i =>
                                                            cLet (OpCode.mul i64)
                                                              (Arg.var w1i.1, Arg.imm 4, ())
                                                              fun w1o =>
                                                              cLet (OpCode.add i64)
                                                                (Arg.var ctx.wvecPtr,
                                                                  Arg.var w1o.1, ()) fun w1a =>
                                                                cLet (OpCode.add i64)
                                                                  (Arg.var dsz, Arg.imm 2, ())
                                                                  fun dsz2 =>
                                                                  cLet (OpCode.trunc 64 32)
                                                                    (Arg.var dsz2.1, ())
                                                                    fun dsz2_32 =>
                                                                    cSt i32 (Arg.var dsz2_32.1)
                                                                      (Arg.var w1a.1)
  (Expr.group (sig := [[i64]])
    (fun _ =>
      Blocks.cons
        (fun b9w => Expr.jump kJ7 (Arg.var wstkPtr, Arg.var confl, Arg.var wl, Arg.var b9w.1, ()))
        Blocks.nil)
    fun j9w =>
    cLet (OpCode.cmp CmpOp.uge i64 Ty.bool (by decide)) (Arg.var wu, Arg.imm 2, ()) fun has2 =>
      Expr.jnz (Arg.var has2.1)
        (cLet (OpCode.sub i64) (Arg.var wu, Arg.imm 2, ()) fun wu' =>
          Expr.jump j9w.1 (Arg.var wu'.1, ()))
        (Expr.jump j9w.1 (Arg.var wu, ()))))))
                                        (Expr.jump kJ8 ()))
                                  (Expr.jump kJ8 ()))
              (Expr.jump kJ8 ()))
      (Expr.jump kJ8 ())

/-- Branch 2 (`J10` end-of-slice append) helper extracted from `flushDelayedTailExpr`. -/
@[expose] public def flushEndBranchExpr (ctx : PropStaticCtx)
    (wstkPtr confl wl wu wcap ridx : BitVec 64) (ow cr : BitVec 32) (doff dsz : BitVec 64)
    (kJ9 : Cont [i64, i64, i64, i64]) (kJ10 : Cont []) : Expr Val Cont [i64] :=
  cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide)) (Arg.var dsz, Arg.imm 0, ()) fun b2a =>
    Expr.jnz (Arg.var b2a.1)
      (cLet (OpCode.add i64) (Arg.var doff, Arg.var dsz, ()) fun dsum2 =>
        cLet (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
          (Arg.var dsum2.1, Arg.var wl, ()) fun b2b =>
          Expr.jnz (Arg.var b2b.1)
            (cLet (OpCode.add i64) (Arg.var wl, Arg.imm 2, ()) fun wl2 =>
              cLet (OpCode.cmp CmpOp.ule i64 Ty.bool (by decide))
                (Arg.var wl2.1, Arg.var wcap, ()) fun b2c =>
                Expr.jnz (Arg.var b2c.1)
                  (cLet (OpCode.mul i64) (Arg.var wl, Arg.imm 4, ()) fun kw0o =>
                    cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var kw0o.1, ()) fun kw0a =>
                      cSt i32 (Arg.var ow) (Arg.var kw0a.1)
                        (cLet (OpCode.add i64) (Arg.var wl, Arg.imm 1, ()) fun kw1i =>
                          cLet (OpCode.mul i64) (Arg.var kw1i.1, Arg.imm 4, ()) fun kw1o =>
                            cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var kw1o.1, ()) fun kw1a =>
                              cSt i32 (Arg.var cr) (Arg.var kw1a.1)
                                (cLet (OpCode.add i64) (Arg.var ridx, Arg.imm 1, ()) fun ws2i =>
                                  cLet (OpCode.mul i64) (Arg.var ws2i.1, Arg.imm 4, ()) fun ws2o =>
                                    cLet (OpCode.add i64) (Arg.var ctx.wvecPtr, Arg.var ws2o.1, ())
                                      fun ws2a =>
                                      cLet (OpCode.add i64) (Arg.var dsz, Arg.imm 2, ()) fun dsz2 =>
                                        cLet (OpCode.trunc 64 32) (Arg.var dsz2.1, ())
                                          fun dsz2_32 =>
                                          cSt i32 (Arg.var dsz2_32.1) (Arg.var ws2a.1)
                                            (cLet (OpCode.add i64) (Arg.var wl, Arg.imm 2, ())
                                              fun wln =>
                                              Expr.jump kJ9 (Arg.var wstkPtr, Arg.var confl,
                                                Arg.var wln.1, Arg.var wu, ())))))
                  (Expr.jump kJ10 ()))
            (Expr.jump kJ10 ()))
      (Expr.jump kJ10 ())

/-- Fast-path + slow-fallback delayed-watch flush loop (`J5`/`J6` when `0 < di`). -/
@[expose] public def flushDelayedTailExpr (ctx : PropStaticCtx) (wstkPtr di confl : BitVec 64)
    (kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide)) (Arg.var di, Arg.imm 0, ()) fun hasDi =>
    Expr.jnz (Arg.var hasDi.1)
      (cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 40, ()) fun wca =>
        cLd i64 (Arg.var wca.1) fun wcap =>
          cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 56, ()) fun wla =>
            cLd i64 (Arg.var wla.1) fun wlen0 =>
              cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 464, ()) fun wua =>
                cLd i64 (Arg.var wua.1) fun wu0 =>
                  Expr.group (sig := [[i64, i64, i64, i64, i64]])
                    (fun _ =>
                      Blocks.cons
                        (fun b5 =>
                          let wp' := b5.1
                          let cf' := b5.2.1
                          let wl' := b5.2.2.1
                          let wu' := b5.2.2.2.1
                          let j' := b5.2.2.2.2.1
                          Expr.group (sig := [[]])
                            (fun _ => Blocks.cons (fun _ => kExit wp' cf') Blocks.nil)
                            fun j6w =>
                            cLet (OpCode.cmp CmpOp.uge i64 Ty.bool (by decide))
                              (Arg.var j', Arg.var di, ()) fun doneFast =>
                              Expr.jnz (Arg.var doneFast.1)
                                (cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 56, ()) fun wla2 =>
                                  cSt i64 (Arg.var wl') (Arg.var wla2.1)
                                    (cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 464, ())
                                      fun wua2 =>
                                      cSt i64 (Arg.var wu') (Arg.var wua2.1)
                                        (Expr.jump j6w.1 ())))
                                (Expr.jump j6w.1 ()))
                        Blocks.nil)
                    fun j5 =>
                    Expr.group (sig := [[i64, i64, i64]])
                      (fun j6 =>
                        Blocks.cons
                          (fun b6 =>
                            let wl := b6.1
                            let wu := b6.2.1
                            let j := b6.2.2.1
                            cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                              (Arg.var j, Arg.var di, ()) fun cond =>
                              Expr.jnz (Arg.var cond.1)
                                (cLet (OpCode.mul i64) (Arg.var j, Arg.imm 4, ()) fun d0o =>
                                  cLet (OpCode.add i64) (Arg.var ctx.delPtr, Arg.var d0o.1, ())
                                    fun d0a =>
                                    cLd i32 (Arg.var d0a.1) fun rw =>
                                      cLet (OpCode.add i64) (Arg.var j, Arg.imm 1, ()) fun j1 =>
                                        cLet (OpCode.mul i64) (Arg.var j1.1, Arg.imm 4, ())
                                          fun d1o =>
                                          cLet (OpCode.add i64)
                                            (Arg.var ctx.delPtr, Arg.var d1o.1, ()) fun d1a =>
                                            cLd i32 (Arg.var d1a.1) fun ow =>
                                              cLet (OpCode.add i64) (Arg.var j, Arg.imm 2, ())
                                                fun j2 =>
                                                cLet (OpCode.mul i64)
                                                  (Arg.var j2.1, Arg.imm 4, ()) fun d2o =>
                                                  cLet (OpCode.add i64)
                                                    (Arg.var ctx.delPtr, Arg.var d2o.1, ())
                                                    fun d2a =>
                                                    cLd i32 (Arg.var d2a.1) fun cr =>
                                                      cLet (OpCode.zext 32 64) (Arg.var rw, ())
                                                        fun rw64 =>
                                                        cLet (OpCode.sext 32 64) (Arg.imm 1, ())
                                                          fun sh1 =>
                                                          cLet (OpCode.shl i64)
                                                            (Arg.var rw64.1, Arg.var sh1.1, ())
                                                            fun ridx =>
                                                            cLet (OpCode.mul i64)
                                                              (Arg.var ridx.1, Arg.imm 4, ())
                                                              fun roff =>
                                                              cLet (OpCode.add i64)
                                                                (Arg.var ctx.wvecPtr,
                                                                  Arg.var roff.1, ()) fun raddr =>
                                                                cLd i32 (Arg.var raddr.1)
                                                                  fun do32 =>
                                                                  cLet (OpCode.zext 32 64)
                                                                    (Arg.var do32, ()) fun doff =>
                                                                    cLet (OpCode.add i64)
                                                                      (Arg.var ridx.1,
                                                                        Arg.imm 1, ()) fun rsidx =>
                                                                      cLet (OpCode.mul i64)
                                                                        (Arg.var rsidx.1,
                                                                          Arg.imm 4, ())
                                                                        fun rsoff =>
                                                                        cLet (OpCode.add i64)
                                                                          (Arg.var ctx.wvecPtr,
                                                                            Arg.var rsoff.1, ())
                                                                          fun rsaddr =>
                                                                          cLd i32 (Arg.var rsaddr.1)
                                                                            fun ds32 =>
                                                                            cLet (OpCode.zext 32 64)
                                                                              (Arg.var ds32, ())
                                                                              fun dsz =>
  Expr.group (sig := [[i64, i64, i64, i64]])
    (fun _ =>
      Blocks.cons
        (fun b7 =>
          cLet (OpCode.add i64) (Arg.var j, Arg.imm 3, ()) fun j3 =>
            Expr.jump j6.1 (Arg.var b7.2.2.1, Arg.var b7.2.2.2.1, Arg.var j3.1, ()))
        Blocks.nil)
    fun j7 =>
    Expr.group (sig := [[]])
      (fun _ =>
        Blocks.cons
          (fun _ =>
            Expr.group (sig := [[i64, i64, i64, i64]])
              (fun _ =>
                Blocks.cons
                  (fun b9 => Expr.jump j7.1 (Arg.var b9.1, Arg.var b9.2.1, Arg.var b9.2.2.1,
                    Arg.var b9.2.2.2.1, ()))
                  Blocks.nil)
              fun j9 =>
              Expr.group (sig := [[]])
                (fun _ =>
                  Blocks.cons
                    (fun _ =>
                      Expr.group (sig := [[]])
                        (fun _ =>
                          Blocks.cons
                            (fun _ =>
                              cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 56, ()) fun wlaS =>
                                cSt i64 (Arg.var wl) (Arg.var wlaS.1)
                                  (cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 464, ())
                                    fun wuaS =>
                                    cSt i64 (Arg.var wu) (Arg.var wuaS.1)
                                      (Expr.group (sig := [[i64]])
                                        (fun _ =>
                                          Blocks.cons
                                            (fun b12 =>
                                              cLet (OpCode.add i64)
                                                (Arg.var ctx.hp, Arg.imm 56, ()) fun wlaR =>
                                                cLd i64 (Arg.var wlaR.1) fun wlR =>
                                                  cLet (OpCode.add i64)
                                                    (Arg.var ctx.hp, Arg.imm 464, ()) fun wuaR =>
                                                    cLd i64 (Arg.var wuaR.1) fun wuR =>
                                                      cLet (OpCode.add i64)
                                                        (Arg.var ctx.hp, Arg.imm 120, ())
                                                        fun wsaR =>
                                                        cLd i64 (Arg.var wsaR.1) fun wpR =>
                                                          Expr.jump j5.1
                                                            (Arg.var wpR, Arg.var b12.1,
                                                              Arg.var wlR, Arg.var wuR,
                                                              Arg.var j, ()))
                                            Blocks.nil)
                                        fun j12 =>
                                        @Expr.call _ _ [i64] "kissat_flush_delayed_slow"
                                          [i64, i64, i64] [.bool]
                                          (Arg.var ctx.hp, Arg.var j, Arg.var di, ()) fun ok =>
                                          Expr.jnz (Arg.var ok.1)
                                            (Expr.jump j12.1 (Arg.var confl, ()))
                                            (Expr.jump j12.1 (Arg.imm 2, ())))))
                            Blocks.nil)
                        fun j11 =>
                        cLet (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                          (Arg.var dsz.1, Arg.imm 0, ()) fun e1 =>
                          Expr.jnz (Arg.var e1.1)
                            (cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
                              (Arg.var wl, Arg.imm 0, ()) fun e2 =>
                              Expr.jnz (Arg.var e2.1)
                                (cLet (OpCode.add i64) (Arg.var wl, Arg.imm 2, ()) fun wl2 =>
                                  cLet (OpCode.cmp CmpOp.ule i64 Ty.bool (by decide))
                                    (Arg.var wl2.1, Arg.var wcap, ()) fun e3 =>
                                    Expr.jnz (Arg.var e3.1)
                                      (cLet (OpCode.mul i64) (Arg.var ridx.1, Arg.imm 4, ())
                                        fun wo3 =>
                                        cLet (OpCode.add i64)
                                          (Arg.var ctx.wvecPtr, Arg.var wo3.1, ())
                                          fun wa3 =>
                                          cLet (OpCode.trunc 64 32) (Arg.var wl, ()) fun wl32 =>
                                            cSt i32 (Arg.var wl32.1) (Arg.var wa3.1)
                                              (cLet (OpCode.add i64)
                                                (Arg.var ridx.1, Arg.imm 1, ()) fun ws3i =>
                                                cLet (OpCode.mul i64)
                                                  (Arg.var ws3i.1, Arg.imm 4, ()) fun ws3o =>
                                                  cLet (OpCode.add i64)
                                                    (Arg.var ctx.wvecPtr, Arg.var ws3o.1, ())
                                                    fun ws3a =>
                                                    cSt i32 (Arg.imm 2) (Arg.var ws3a.1)
                                                      (cLet (OpCode.mul i64)
                                                        (Arg.var wl, Arg.imm 4, ()) fun kw0o =>
                                                        cLet (OpCode.add i64)
                                                          (Arg.var wstkPtr, Arg.var kw0o.1, ())
                                                          fun kw0a =>
                                                          cSt i32 (Arg.var ow) (Arg.var kw0a.1)
                                                            (cLet (OpCode.add i64)
                                                              (Arg.var wl, Arg.imm 1, ())
                                                              fun kw1i =>
                                                              cLet (OpCode.mul i64)
                                                                (Arg.var kw1i.1, Arg.imm 4, ())
                                                                fun kw1o =>
                                                                cLet (OpCode.add i64)
                                                                  (Arg.var wstkPtr,
                                                                    Arg.var kw1o.1, ()) fun kw1a =>
                                                                  cSt i32 (Arg.var cr)
                                                                    (Arg.var kw1a.1)
                                                                    (cLet (OpCode.add i64)
                                                                      (Arg.var wl, Arg.imm 2, ())
                                                                      fun wln =>
                                                                      Expr.jump j9.1
                                                                        (Arg.var wstkPtr,
                                                                          Arg.var confl,
                                                                          Arg.var wln.1,
                                                                          Arg.var wu, ()))))))
                                      (Expr.jump j11.1 ()))
                                (Expr.jump j11.1 ()))
                            (Expr.jump j11.1 ()))
                    Blocks.nil)
                fun j10 =>
                flushEndBranchExpr ctx wstkPtr confl wl wu wcap ridx.1 ow cr doff.1 dsz.1
                  j9.1 j10.1)
      Blocks.nil)
    fun j8 =>
    flushSentinelBranchExpr ctx wstkPtr confl wl wu ridx.1 ow cr doff.1 dsz.1 j7.1 j8.1)
                                (Expr.jump j5.1 (Arg.var wstkPtr, Arg.var confl, Arg.var wl,
                                  Arg.var wu, Arg.var j, ())))
                        Blocks.nil)
                    fun j6 => Expr.jump j6.1 (Arg.var wlen0, Arg.var wu0, Arg.imm 0, ()))
      (kExit wstkPtr confl)

/-- Complete `J1` post-inner-loop tail: `compactSliceExpr` followed by `flushDelayedTailExpr`. -/
@[expose] public def postOvfTailExpr (ctx : PropStaticCtx) (wstkPtr nl64 off p q ed di confl :
    BitVec 64) (kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  compactSliceExpr ctx wstkPtr nl64 off p q ed
    (Expr.group (sig := [[i64, i64]])
      (fun _ => Blocks.cons (fun b4 => kExit b4.1 b4.2.1) Blocks.nil)
      (fun j4 =>
        flushDelayedTailExpr ctx wstkPtr di confl fun wp' cf' =>
          Expr.jump j4.1 (Arg.var wp', Arg.var cf', ())))

/-! ## 2. Flush Separation & Composition Helpers -/

private theorem flushMem_to_propSearch {hp : BitVec 64} {h0 hMem h : FullHdr}
    {vs : ArrVals} {wvec' wstk' wsort' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (_hc_mem : h0.CfgEq hMem) (hc_h : h0.CfgEq h)
    (hm : FlushMemCfg hp hMem h0 wvec' wstk' wsort' vs.delayed
      (ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs ⋆ R) m) :
    let vs' := flushVals vs wvec' wstk' wsort'
    (Eq (hMem.At hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m := by
  intro vs'
  rw [FlushMemCfg_fc_eq] at hm
  have hdel_eq : ArrSet h0 delayedFlushArrs vs' = ArrSet h delayedFlushArrs vs' :=
    ArrSet.congr_hdr hc_h (as := delayedFlushArrs)
  have hdel_arr : ArrSet h0 delayedFlushArrs vs' =
      (array (t := i32) h0.watch_vec wvec' ⋆ (array (t := i32) h0.watch_stk wstk' ⋆
        (array (t := i32) h0.wsort wsort' ⋆ array (t := i32) h0.delayed vs.delayed))) := by
    rw [show delayedFlushArrs = [.watch_vec, .watch_stk, .wsort, .delayed] by rfl,
      ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
    rfl
  have hrem_vals : ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs' =
      ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs :=
    ArrSet.congr_vals fun a ha => by
      have hm_f : a ∉ delayedFlushArrs := by
        simpa using of_decide_eq_true (List.mem_filter.mp ha).2
      dsimp only [vs', flushVals]
      cases a <;> first
        | exact absurd (by decide : ArrayFieldTag.watch_vec ∈ delayedFlushArrs) hm_f
        | exact absurd (by decide : ArrayFieldTag.watch_stk ∈ delayedFlushArrs) hm_f
        | exact absurd (by decide : ArrayFieldTag.wsort ∈ delayedFlushArrs) hm_f
        | rfl
  have hrem_hdr : ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs' =
      ArrSet h (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs' :=
    ArrSet.congr_hdr hc_h (as := propSearchArrs.filter (· ∉ delayedFlushArrs))
  rw [propSearchArrs_carve_delayedFlush h vs', ← hdel_eq, hdel_arr, ← hrem_hdr, hrem_vals]
  framecalc

private theorem propSearch_to_flushMemCfg {hp : BitVec 64} {hMem h0 : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hMem.At hp) ⋆ ArrSet h0 propSearchArrs vs ⋆ R) m) :
    FlushMemCfg hp hMem h0 vs.watch_vec vs.watch_stk vs.wsort vs.delayed
      (ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs ⋆ R) m := by
  have hdel_eq : ArrSet h0 delayedFlushArrs vs =
      (array (t := i32) h0.watch_vec vs.watch_vec ⋆
        (array (t := i32) h0.watch_stk vs.watch_stk ⋆
          (array (t := i32) h0.wsort vs.wsort ⋆
            array (t := i32) h0.delayed vs.delayed))) := by
    rw [show delayedFlushArrs = [.watch_vec, .watch_stk, .wsort, .delayed] by rfl,
      ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
    rfl
  rw [propSearchArrs_carve_delayedFlush h0 vs, hdel_eq] at hm
  rw [FlushMemCfg_fc_eq]
  framecalc

private theorem flushMemCfg_of_fc {hp : BitVec 64} {h h0 : FullHdr}
    {wvec wstk wsort del : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h0.watch_vec wvec ⋆
      (array (t := i32) h0.watch_stk wstk ⋆ (array (t := i32) h0.wsort wsort ⋆
        (array (t := i32) h0.delayed del ⋆ R))))) m) :
    FlushMemCfg hp h h0 wvec wstk wsort del R m := by
  rw [FlushMemCfg_fc_eq]
  exact hm

private theorem flushMemCfg_eq {hp : BitVec 64} {h h0 : FullHdr}
    {wvec wvec' wstk wstk' wsort del : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwv : wvec = wvec') (hws : wstk = wstk')
    (hm : FlushMemCfg hp h h0 wvec wstk wsort del R m) :
    FlushMemCfg hp h h0 wvec' wstk' wsort del R m := by
  subst hwv; subst hws; exact hm

private theorem flushTail_slow_call {hp di : BitVec 64} {F_cur : List (List Nat)}
    {hMem h0 hL : FullHdr} {vs0 : ArrVals} {idx dlen skip_lit : Nat}
    {R : Mem 64 → Prop} {Q' : Post [.bool]} {X : XPost}
    {wvec wstk : List (BitVec 32)} {m : Mem 64}
    (hc_mem : h0.CfgEq hMem)
    (hmem_cv : hMem.cur_vars = h0.cur_vars) (hmem_mv : hMem.max_vars = h0.max_vars)
    (hmem_al : hMem.arena_len = h0.arena_len) (hmem_dc : hMem.delayed_cap = h0.delayed_cap)
    (hmem_te : hMem.trail_end.toNat ≤ hMem.cur_vars.toNat)
    (hmem_prop : hMem.propagated.toNat ≤ hMem.trail_end.toNat)
    (hb0 : PropSearchHdrBounds h0)
    (_hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat) (hdi : di.toNat = 3 * dlen)
    (hidx_lt : idx < dlen)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hm : FlushMemCfg hp ((hMem.set_wlen hL.wlen).set_wusable hL.wusable) h0
      wvec wstk vs0.wsort vs0.delayed R m)
    (hk : ∀ (ok : Bool) (wlen' wu' : BitVec 64)
      (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      let h' := flushHdr h0 wlen' wu'
      let vs' := flushVals vs0 wvec' wstk' wsort'
      let hMem' := (hMem.set_wlen wlen').set_wusable wu'
      FlushWatchesPost F_cur h0 h' vs0 vs' 0 dlen skip_lit →
      FlushMemCfg hp hMem' h0 wvec' wstk' wsort' vs0.delayed R m' → Q' (ok, ()) m') :
    flushDelayedSlowSpec (hp, BitVec.ofNat 64 (3 * idx), di, ()) m Q' X := by
  let hMs := (hMem.set_wlen hL.wlen).set_wusable hL.wusable
  let vsL := flushVals vs0 wvec wstk vs0.wsort
  have hc_Ms : h0.CfgEq hMs := hc_mem
  have hc_L : h0.CfgEq hL := by rw [heqL]; exact flushHdr_cfgEq h0 hL.wlen hL.wusable
  have hm_f : FlushMem hp hMs wvec wstk vs0.wsort vs0.delayed R m :=
    flushMem_of_cfg hc_Ms hm
  have hMs_eq : hMs = flushHdr hMs hMs.wlen hMs.wusable := (flushHdr_self hMs).symm
  have hm_d := flushMem_to_delayed (rfl : hMs.CfgEq hMs) hMs_eq hm_f
  rw [← hMs_eq] at hm_d
  have hMs_cv : hMs.cur_vars = h0.cur_vars := hmem_cv
  have hMs_mv : hMs.max_vars = h0.max_vars := hmem_mv
  have hMs_al : hMs.arena_len = h0.arena_len := hmem_al
  have hMs_dc : hMs.delayed_cap = h0.delayed_cap := hmem_dc
  have hMs_wl : hMs.wlen = hL.wlen := rfl
  have hMs_ac : hMs.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hc_Ms
  have hMs_wc : hMs.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc_Ms
  have hb_Ms : PropSearchHdrBounds hMs :=
    { dense :=
        { max_vars_lt := by rw [hMs_mv]; exact hb0.dense.max_vars_lt
          arena_cap_lt := by rw [hMs_ac]; exact hb0.dense.arena_cap_lt
          wcap_lt := by rw [hMs_wc]; exact hb0.dense.wcap_lt
          cur_vars_le := by rw [hMs_cv, hMs_mv]; exact hb0.dense.cur_vars_le
          arena_len_le := by rw [hMs_al, hMs_ac]; exact hb0.dense.arena_len_le
          wlen_le := by
            have hwc : hL.wcap = hMs.wcap :=
              congrArg FullHdrCfg.wcap (hc_L.symm.trans hc_Ms).symm
            rw [hMs_wl, ← hwc]; exact hfl.bounds.dense.wlen_le
          trail_end_le := hmem_te
          propagated_le := hmem_prop }
      delayed_cap_lt := by rw [hMs_dc]; exact hb0.delayed_cap_lt }
  have hl_Ms : ArrLensOk hMs delayedFlushArrs vsL :=
    arrLensOk_congr_all (hc_L.symm.trans hc_Ms) hfl.lens
  have hlay_Ms :
      WatchStackLayout hMs.cur_vars.toNat hMs.wlen.toNat vsL.watch_vec vsL.watch_stk := by
    have hcv_L : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
    rw [hMs_cv, hMs_wl, ← hcv_L]; exact hfl.layout
  have hdok_Ms : DelayedWatchesOk hMs.cur_vars.toNat hMs.arena_len.toNat vsL.arena vsL.delayed
      dlen skip_lit := by
    rw [hMs_cv, hMs_al]; exact hdok
  refine ⟨F_cur, hMs, vsL, idx, dlen, skip_lit, R, hb_Ms, hl_Ms, hlay_Ms,
    bv64_ofNat_toNat_lt (by omega), hdi, hidx_lt, by rw [hMs_dc]; exact hdlen_cap,
    hdok_Ms, hm_d, fun ok wlen' wu' wvec' wstk' wsort' m' hp1 hm1 => ?_⟩
  let h' := flushHdr h0 wlen' wu'
  let hMem' := (hMem.set_wlen wlen').set_wusable wu'
  have hM'_eq : (hMs.set_wlen wlen').set_wusable wu' = hMem' := rfl
  have hvs_eq : ((vsL.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' =
      flushVals vs0 wvec' wstk' wsort' :=
    flushVals_comp vs0 wvec wstk vs0.wsort wvec' wstk' wsort'
  rw [hM'_eq, hvs_eq] at hp1 hm1
  have hc_h' : h0.CfgEq h' := flushHdr_cfgEq h0 wlen' wu'
  have hc_M' : h0.CfgEq hMem' := hc_mem
  have hm_cfg' : FlushMemCfg hp hMem' h0 wvec' wstk' wsort' vs0.delayed R m' :=
    flushMem_to_cfg hc_M' (flushMem_of_delayed hm1)
  have hwl'_le : wlen'.toNat ≤ h0.wcap.toNat := by
    have hwc : hMem'.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc_M'
    rw [← hwc]; exact hp1.bounds.dense.wlen_le
  have hcv_L : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
  have hal_L : hL.arena_len = h0.arena_len := by rw [heqL]; rfl
  have hp_L :
      FlushWatchesPost F_cur hL h' vsL (flushVals vs0 wvec' wstk' wsort') idx dlen skip_lit :=
    flushWatchesPost_congr_hdr (hM1 := hMem')
      (hMs_cv.trans hcv_L.symm) (hMs_al.trans hal_L.symm) rfl
      hmem_cv hmem_al rfl (propSearchHdrBounds_flushHdr hb0 hwl'_le)
      (arrLensOk_congr_all (hc_M'.symm.trans hc_h') hp1.lens) hp1
  exact hk ok wlen' wu' wvec' wstk' wsort' m' (flushTail_compose_post heqL hfl hp_L) hm_cfg'

/-! ## 3. Delayed-Watch Flush WP (`flushDelayedTailExpr_wp`) -/

private abbrev FlushStepSt : Type := FullHdr × List (BitVec 32) × List (BitVec 32)

private def FlushStepInv (F_cur : List (List Nat)) (ctx_hp : BitVec 64) (hMem h0 : FullHdr)
    (vs0 : ArrVals) (idx dlen skip_lit : Nat) (Rrem : Mem 64 → Prop)
    (st : FlushStepSt) (m' : Mem 64) : Prop :=
  st.1 = flushHdr h0 st.1.wlen st.1.wusable ∧
  FlushLoopInv F_cur h0 st.1 vs0 (flushVals vs0 st.2.1 st.2.2 vs0.wsort) 0 (idx + 1) dlen
    skip_lit ∧
  FlushMemCfg ctx_hp hMem h0 st.2.1 st.2.2 vs0.wsort vs0.delayed Rrem m'

private theorem flushSentinelBranch_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hMem h0 hL : FullHdr} {vs0 : ArrVals}
    {wvec wstk : List (BitVec 32)} {wstkPtr confl : BitVec 64} {idx dlen skip_lit : Nat}
    {Rrem : Mem 64 → Prop} {kJ7 : Cont [i64, i64, i64, i64]} {kJ8 : Cont []}
    (hctx_wv : ctx.wvecPtr = h0.watch_vec) (hctx_del : ctx.delPtr = h0.delayed)
    (hwstk : wstkPtr = h0.watch_stk) (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hb0 : PropSearchHdrBounds h0) (hl0_del : ArrLensOk h0 delayedFlushArrs vs0)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hidx_lt : idx < dlen) (hmv_lt32 : 2 * h0.max_vars.toNat < 2 ^ 32)
    (hwv_len : wvec.length = 4 * h0.max_vars.toNat) (hws_len : wstk.length = h0.wcap.toNat)
    (hwso_len : vs0.wsort.length = 2 * h0.max_vars.toNat)
    (hdel_lt61 : vs0.delayed.length < 2 ^ 61) (hwv_lt61 : wvec.length < 2 ^ 61)
    (hws_lt61 : wstk.length < 2 ^ 61)
    (h3i_bd0 : (BitVec.ofNat 64 (3 * idx)).toNat < vs0.delayed.length)
    (h3i_bd1 : (BitVec.ofNat 64 (3 * idx) + 1#64).toNat < vs0.delayed.length)
    (h3i_bd2 : (BitVec.ofNat 64 (3 * idx) + 2#64).toNat < vs0.delayed.length)
    (hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (h3i0 : 3 * idx < vs0.delayed.length) (h3i1 : 3 * idx + 1 < vs0.delayed.length)
    (h3i2 : 3 * idx + 2 < vs0.delayed.length)
    (hwv_b0 : 2 * vs0.delayed[3 * idx].toNat < wvec.length)
    (hwv_b1 : 2 * vs0.delayed[3 * idx].toNat + 1 < wvec.length)
    (hrw64 : (BitVec.setWidth 64 vs0.delayed[3 * idx] <<< 1#64).toNat =
      2 * vs0.delayed[3 * idx].toNat)
    (hrw64_1 : (BitVec.setWidth 64 vs0.delayed[3 * idx] <<< 1#64 + 1#64).toNat =
      2 * vs0.delayed[3 * idx].toNat + 1)
    (hlay_b : wvec[2 * vs0.delayed[3 * idx].toNat].toNat +
      wvec[2 * vs0.delayed[3 * idx].toNat + 1].toNat ≤ hL.wlen.toNat)
    (hwv_L : hL.wlen.toNat ≤ h0.wcap.toNat)
    (hm_l : (Eq (hMem.At ctx.hp) ⋆ (array (t := i32) ctx.wvecPtr wvec ⋆
      (array (t := i32) wstkPtr wstk ⋆ (array (t := i32) h0.wsort vs0.wsort ⋆
        (array (t := i32) ctx.delPtr vs0.delayed ⋆ Rrem))))) ml)
    (hJ7 : ∀ st m', FlushStepInv F_cur ctx.hp hMem h0 vs0 idx dlen skip_lit Rrem st m' →
      wp Γ Q X (Expr.jump kJ7 (Arg.var st.1.watch_stk, Arg.var confl, Arg.var st.1.wlen,
        Arg.var st.1.wusable, ())) m')
    (hJ8 : wp Γ Q X (Expr.jump kJ8 ()) ml) :
    wp Γ Q X (flushSentinelBranchExpr ctx wstkPtr confl hL.wlen hL.wusable
      (BitVec.setWidth 64 vs0.delayed[3 * idx] <<< 1#64) vs0.delayed[3 * idx + 1]
      vs0.delayed[3 * idx + 2] (BitVec.setWidth 64 wvec[2 * vs0.delayed[3 * idx].toNat])
      (BitVec.setWidth 64 wvec[2 * vs0.delayed[3 * idx].toNat + 1]) kJ7 kJ8) ml := by
  unfold flushSentinelBranchExpr
  have _ := hmv_lt32; have _ := hdel_lt61; have _ := hwv_lt61; have _ := hws_lt61
  have _ := h3i_bd0; have _ := h3i_bd1; have _ := h3i_bd2; have _ := hcv_le
  have _ := h3i0; have _ := h3i1; have _ := h3i2
  have _ := hrw64; have _ := hrw64_1; have _ := hlay_b; have _ := hwv_L
  sym =>
    fsteps_nogrp
    · ftactic =>
        let hfl_wu := fun wu' => flush_sentinel_loopInv wu' heqL hb0 hl0_del hdok hfl hidx_lt
          (delayed_get_eq rfl (by omega)) (delayed_get_eq rfl (by omega))
          (delayed_get_eq rfl (by omega)) hwv_len hws_len hwso_len
          (delayed_get_eq rfl hwv_b0) (delayed_get_eq rfl hwv_b1) (by assumption) (by assumption)
          (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some (by assumption))
          (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some (by assumption))
        refine wp_join_state1 (t := i64) (α := FlushStepSt) (fun (h', _, _) => h'.wusable)
          (fun st m' => FlushStepInv F_cur ctx.hp hMem h0 vs0 idx dlen skip_lit Rrem st m' ∧
            st.1.wlen = hL.wlen ∧ st.1.watch_stk = wstkPtr)
          (fun J9w st m' ⟨hst, hwl, hws⟩ => by
            rw [Blocks.get_here, ← hwl, ← hws]; exact hJ7 st m' hst) ?_
        intro J9w hJ9w
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hws_eq2 : _ =
                  (wstk.set _ vs0.delayed[3 * idx + 1]).set _ vs0.delayed[3 * idx + 2] :=
                list_set2_eq (by assumption) (by assumption)
              exact hJ9w (flushHdr h0 hL.wlen (hL.wusable - 2#64), _, _) _
                ⟨⟨flushHdr_eq_self _ _ _, hfl_wu _,
                  flushMemCfg_of_fc (by
                    rw [← hctx_wv, ← hwstk, ← hctx_del, ← hws_eq2]; framecalc)⟩, rfl, hwstk.symm⟩
          · ftactic =>
              have hws_eq2 : _ =
                  (wstk.set _ vs0.delayed[3 * idx + 1]).set _ vs0.delayed[3 * idx + 2] :=
                list_set2_eq (by assumption) (by assumption)
              exact hJ9w (hL, _, _) _
                ⟨⟨heqL, heqL.symm ▸ hfl_wu hL.wusable,
                  flushMemCfg_of_fc (by
                    rw [← hctx_wv, ← hwstk, ← hctx_del, ← hws_eq2]; framecalc)⟩, rfl,
                  by rw [heqL]; exact hwstk.symm⟩
    · ftactic => exact hJ8
    · ftactic => exact hJ8
    · ftactic => exact hJ8
    · ftactic => exact hJ8

private theorem flushEndBranch_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hMem h0 hL : FullHdr} {vs0 : ArrVals}
    {wvec wstk : List (BitVec 32)} {wstkPtr confl : BitVec 64} {idx dlen skip_lit : Nat}
    {Rrem : Mem 64 → Prop} {kJ9 : Cont [i64, i64, i64, i64]} {kJ10 : Cont []}
    (hctx_wv : ctx.wvecPtr = h0.watch_vec) (hctx_del : ctx.delPtr = h0.delayed)
    (hwstk : wstkPtr = h0.watch_stk) (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hwc_mem0 : hMem.wcap = h0.wcap)
    (hb0 : PropSearchHdrBounds h0) (hl0_del : ArrLensOk h0 delayedFlushArrs vs0)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hidx_lt : idx < dlen) (hmv_lt32 : 2 * h0.max_vars.toNat < 2 ^ 32)
    (hwc_lt32 : h0.wcap.toNat < 2 ^ 31)
    (hwv_len : wvec.length = 4 * h0.max_vars.toNat) (hws_len : wstk.length = h0.wcap.toNat)
    (hwso_len : vs0.wsort.length = 2 * h0.max_vars.toNat)
    (hdel_lt61 : vs0.delayed.length < 2 ^ 61) (hwv_lt61 : wvec.length < 2 ^ 61)
    (hws_lt61 : wstk.length < 2 ^ 61)
    (h3i_bd0 : (BitVec.ofNat 64 (3 * idx)).toNat < vs0.delayed.length)
    (h3i_bd1 : (BitVec.ofNat 64 (3 * idx) + 1#64).toNat < vs0.delayed.length)
    (h3i_bd2 : (BitVec.ofNat 64 (3 * idx) + 2#64).toNat < vs0.delayed.length)
    (hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (h3i0 : 3 * idx < vs0.delayed.length) (h3i1 : 3 * idx + 1 < vs0.delayed.length)
    (h3i2 : 3 * idx + 2 < vs0.delayed.length)
    (hwv_b0 : 2 * vs0.delayed[3 * idx].toNat < wvec.length)
    (hwv_b1 : 2 * vs0.delayed[3 * idx].toNat + 1 < wvec.length)
    (hrw64 : (BitVec.setWidth 64 vs0.delayed[3 * idx] <<< 1#64).toNat =
      2 * vs0.delayed[3 * idx].toNat)
    (hrw64_1 : (BitVec.setWidth 64 vs0.delayed[3 * idx] <<< 1#64 + 1#64).toNat =
      2 * vs0.delayed[3 * idx].toNat + 1)
    (hwv_L : hL.wlen.toNat ≤ h0.wcap.toNat)
    (hm_l : (Eq (hMem.At ctx.hp) ⋆ (array (t := i32) ctx.wvecPtr wvec ⋆
      (array (t := i32) wstkPtr wstk ⋆ (array (t := i32) h0.wsort vs0.wsort ⋆
        (array (t := i32) ctx.delPtr vs0.delayed ⋆ Rrem))))) ml)
    (hJ9 : ∀ st m', FlushStepInv F_cur ctx.hp hMem h0 vs0 idx dlen skip_lit Rrem st m' ∧
      st.1.wusable = hL.wusable →
      wp Γ Q X (Expr.jump kJ9 (Arg.var st.1.watch_stk, Arg.var confl, Arg.var st.1.wlen,
        Arg.var st.1.wusable, ())) m')
    (hJ10 : wp Γ Q X (Expr.jump kJ10 ()) ml) :
    wp Γ Q X (flushEndBranchExpr ctx wstkPtr confl hL.wlen hL.wusable hMem.wcap
      (BitVec.setWidth 64 vs0.delayed[3 * idx] <<< 1#64) vs0.delayed[3 * idx + 1]
      vs0.delayed[3 * idx + 2] (BitVec.setWidth 64 wvec[2 * vs0.delayed[3 * idx].toNat])
      (BitVec.setWidth 64 wvec[2 * vs0.delayed[3 * idx].toNat + 1]) kJ9 kJ10) ml := by
  unfold flushEndBranchExpr
  have _ := hmv_lt32; have _ := hdel_lt61; have _ := hwv_lt61; have _ := hws_lt61
  have _ := h3i_bd0; have _ := h3i_bd1; have _ := h3i_bd2; have _ := hcv_le
  have _ := h3i0; have _ := h3i1; have _ := h3i2; have _ := hrw64; have _ := hrw64_1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hfl' := flush_end_loopInv hL.wusable heqL hb0 hl0_del hdok hfl hidx_lt
          (delayed_get_eq rfl (by omega)) (delayed_get_eq rfl (by omega))
          (delayed_get_eq rfl (by omega)) hwv_len hws_len hwso_len
          (delayed_get_eq rfl hwv_b0) (delayed_get_eq rfl hwv_b1)
          (by assumption) (bv32_sum_eq_u64_toNat (by assumption))
          (u64_add2_mod_le hwv_L hwc_lt32 (by rw [← hwc_mem0]; assumption))
        have hwstk_eq' : wstkPtr = (flushHdr h0 (hL.wlen + 2#64) hL.wusable).watch_stk := hwstk
        rw [hwstk_eq']
        have hws_eq2 : _ =
            (wstk.set hL.wlen.toNat vs0.delayed[3 * idx + 1]).set
              (hL.wlen.toNat + 1) vs0.delayed[3 * idx + 2] :=
          list_set2_eq (by assumption) (by assumption)
        exact hJ9 (flushHdr h0 (hL.wlen + 2#64) hL.wusable, _, _) _
          ⟨⟨flushHdr_eq_self _ _ _, hfl',
            flushMemCfg_of_fc (by
              rw [← hctx_wv, ← hwstk, ← hctx_del, ← hws_eq2]; framecalc)⟩, rfl⟩
    · ftactic => exact hJ10
    · ftactic => exact hJ10
    · ftactic => exact hJ10

private theorem flushDelayedTailExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {hMem h0 : FullHdr} {vs0 : ArrVals}
    {wstkPtr di confl : BitVec 64} {dlen skip_lit : Nat} {R : Mem 64 → Prop}
    {kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hctx_wv : ctx.wvecPtr = h0.watch_vec) (hctx_del : ctx.delPtr = h0.delayed)
    (hwstk : wstkPtr = h0.watch_stk) (hc0 : h0.CfgEq hMem)
    (hmem_wlen : hMem.wlen = h0.wlen) (hmem_wu : hMem.wusable = h0.wusable)
    (hmem_cv : hMem.cur_vars = h0.cur_vars) (hmem_mv : hMem.max_vars = h0.max_vars)
    (hmem_al : hMem.arena_len = h0.arena_len) (hmem_dc : hMem.delayed_cap = h0.delayed_cap)
    (hmem_te : hMem.trail_end.toNat ≤ hMem.cur_vars.toNat)
    (hmem_prop : hMem.propagated.toNat ≤ hMem.trail_end.toNat)
    (hb0 : PropSearchHdrBounds h0) (hl0 : ArrLensOk h0 propSearchArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hdi : di.toNat = 3 * dlen) (hdlen_cap : dlen ≤ h0.delayed_cap.toNat)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆ R) m)
    (hk : ∀ (wp' cf' : BitVec 64) (h' : FullHdr) (wvec' wstk' wsort' : List (BitVec 32))
      (m' : Mem 64),
      wp' = h'.watch_stk →
      h' = flushHdr h0 h'.wlen h'.wusable →
      (cf' = confl ∨ cf' = 2#64) →
      (0 < dlen →
        FlushWatchesPost F_cur h0 h' vs0 (flushVals vs0 wvec' wstk' wsort') 0 dlen skip_lit) →
      (dlen = 0 → h' = h0 ∧ flushVals vs0 wvec' wstk' wsort' = vs0 ∧ cf' = confl) →
      (Eq (((hMem.set_wlen h'.wlen).set_wusable h'.wusable).At ctx.hp) ⋆
        ArrSet h' propSearchArrs (flushVals vs0 wvec' wstk' wsort') ⋆ R) m' →
      wp Γ Q X (kExit wp' cf') m') :
    wp Γ Q X (flushDelayedTailExpr ctx wstkPtr di confl kExit) m := by
  unfold flushDelayedTailExpr
  have hl0_del : ArrLensOk h0 delayedFlushArrs vs0 := fun a ha =>
    hl0 a (by revert a ha; decide)
  have hdc_lt32 := propSearchHdrBounds_delayed_cap_lt32 hb0
  have hmv_lt32 := propSearchHdrBounds_max_vars_lt32 hb0
  have hwc_lt32 := propSearchHdrBounds_wcap_lt32 hb0
  have hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat := hl0 .delayed (by decide)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hdi_pos : 0 < di.toNat := by omega
        have hdlen_pos : 0 < dlen := by omega
        let Rrem := ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs0 ⋆ R
        have hm_f0 := propSearch_to_flushMemCfg hm
        have hfl0 : FlushLoopInv F_cur h0 h0 vs0
            (flushVals vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) 0 0 dlen skip_lit := by
          rw [flushVals_self]; exact FlushLoopInv.refl F_cur hb0 hl0_del hlay0 0 dlen skip_lit
        let ExitSt := FullHdr × FullHdr × List (BitVec 32) × List (BitVec 32) ×
          List (BitVec 32) × BitVec 64 × BitVec 64
        let ExitInv : ExitSt → Mem 64 → Prop :=
          fun (hMem', h', wvec', wstk', wsort', cf', j') m' =>
            h' = flushHdr h0 h'.wlen h'.wusable ∧
            (cf' = confl ∨ cf' = 2#64) ∧
            FlushWatchesPost F_cur h0 h' vs0 (flushVals vs0 wvec' wstk' wsort') 0 dlen skip_lit ∧
            (j'.toNat < di.toNat → hMem' = (hMem.set_wlen h'.wlen).set_wusable h'.wusable) ∧
            (di.toNat ≤ j'.toNat → hMem' = hMem) ∧
            FlushMemCfg ctx.hp hMem' h0 wvec' wstk' wsort' vs0.delayed Rrem m'
        refine wp_join_state (ts := [i64, i64, i64, i64, i64]) (α := ExitSt)
          (fun (_, h', _, _, _, cf', j') => (h'.watch_stk, cf', h'.wlen, h'.wusable, j', ()))
          ExitInv ?_ ?_
        · intro J5 ⟨hMem', h', wvec', wstk', wsort', cf', j'⟩ m'
            ⟨heqh', hcf', hpost', hlt_m, hge_m, hm'⟩
          rw [Blocks.get_here]
          let hMemPost := (hMem.set_wlen h'.wlen).set_wusable h'.wusable
          have hc_post : h0.CfgEq hMemPost := hc0
          have hc_h' : h0.CfgEq h' := by rw [heqh']; exact flushHdr_cfgEq h0 h'.wlen h'.wusable
          refine wp_join0 (fun m'' =>
              FlushMemCfg ctx.hp hMemPost h0 wvec' wstk' wsort' vs0.delayed Rrem m'') ?_ ?_
          · intro J6w m'' hm''
            rw [Blocks.get_here]
            have hm_fin := flushMem_to_propSearch hc_post hc_h' hm''
            exact hk h'.watch_stk cf' h' wvec' wstk' wsort' m'' rfl heqh' hcf'
              (fun _ => hpost') (fun hz => absurd hdlen_pos (by omega)) hm_fin
          · intro J6w hJ6w
            rw [FlushMemCfg_fc_eq] at hm'
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hge : di.toNat ≤ j'.toNat := by assumption
                  rw [hge_m hge] at hm'
                  sym =>
                    fsteps_nogrp
                    · ftactic => framecalc
              · ftactic =>
                  have hlt : j'.toNat < di.toNat := by omega
                  rw [hlt_m hlt] at hm'
                  framecalc
        · intro J5 hJ5
          let St := Nat × FullHdr × List (BitVec 32) × List (BitVec 32)
          refine wp_while_state (ts := [i64, i64, i64]) (α := St)
            (fun st => (st.2.1.wlen, st.2.1.wusable, BitVec.ofNat 64 (3 * st.1), ()))
            (fun st => dlen - st.1)
            (fun (idx, hL, wvec, wstk) ml =>
              idx ≤ dlen ∧
              hL = flushHdr h0 hL.wlen hL.wusable ∧
              FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit ∧
              FlushMemCfg ctx.hp hMem h0 wvec wstk vs0.wsort vs0.delayed Rrem ml) ?_ ?_
          · intro J6 hJ6
            rw [hmem_wlen, hmem_wu]
            exact hJ6 (0, h0, vs0.watch_vec, vs0.watch_stk) m
              ⟨Nat.zero_le _, (flushHdr_self h0).symm, hfl0, hm_f0⟩
          · intro J6 ⟨idx, hL, wvec, wstk⟩ ml ⟨hidx_le, heqL, hfl, hm_l⟩ hRec
            rw [Blocks.get_here]
            dsimp only
            have hcc : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hfl.cfg
            have hmv : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfl.cfg
            have hwv_len : wvec.length = 4 * h0.max_vars.toNat := by
              have h1' := hfl.lens .watch_vec (by decide)
              dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1'
              rwa [hmv] at h1'
            have hws_len : wstk.length = h0.wcap.toNat := by
              have h1' := hfl.lens .watch_stk (by decide)
              dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1'
              rwa [hcc] at h1'
            have hwso_len : vs0.wsort.length = 2 * h0.max_vars.toNat := by
              have h1' := hfl.lens .wsort (by decide)
              dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1'
              rwa [hmv] at h1'
            have hdel_eq : h0.delayed = hMem.delayed :=
              (congrArg FullHdrCfg.delayed hc0).symm
            have hwvec_eq : h0.watch_vec = hMem.watch_vec :=
              (congrArg FullHdrCfg.watch_vec hc0).symm
            have hwstk_eq : h0.watch_stk = hMem.watch_stk :=
              (congrArg FullHdrCfg.watch_stk hc0).symm
            have h3i : (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx :=
              bv64_ofNat_toNat_lt (by omega)
            have hdel_lt61 : vs0.delayed.length < 2 ^ 61 := by omega
            have hwv_lt61 : wvec.length < 2 ^ 61 := by omega
            have hws_lt61 : wstk.length < 2 ^ 61 := by omega
            rw [FlushMemCfg_fc_eq, ← hctx_wv, ← hwstk, ← hctx_del] at hm_l
            clear hm_f0 hfl0
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have h3i_lt : 3 * idx < di.toNat := by assumption
                  have hidx_lt : idx < dlen := by omega
                  have h3i_1 : (BitVec.ofNat 64 (3 * idx) + 1#64).toNat = 3 * idx + 1 := by
                    rw [bv64_add1_toNat (by rw [h3i]; omega), h3i]
                  have h3i_2 : (BitVec.ofNat 64 (3 * idx) + 2#64).toNat = 3 * idx + 2 := by
                    rw [BitVec.toNat_add, h3i]
                    change (3 * idx + 2) % 2 ^ 64 = _
                    omega
                  have h3i_bd0 : (BitVec.ofNat 64 (3 * idx)).toNat < vs0.delayed.length := by omega
                  have h3i_bd1 :
                      (BitVec.ofNat 64 (3 * idx) + 1#64).toNat < vs0.delayed.length := by omega
                  have h3i_bd2 :
                      (BitVec.ofNat 64 (3 * idx) + 2#64).toNat < vs0.delayed.length := by omega
                  obtain ⟨hrw_lt, _, _, _, _⟩ := hdok idx hidx_lt
                  have hrw_eq :
                      (vs0.delayed[3 * idx]?.getD 0#32).toNat = vs0.delayed[3 * idx].toNat := by
                    rw [List.getElem?_eq_getElem (by omega)]; rfl
                  have hrw_lt' : vs0.delayed[3 * idx].toNat < 2 * h0.cur_vars.toNat :=
                    hrw_eq ▸ hrw_lt
                  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat :=
                    hb0.dense.cur_vars_le
                  have hrw64 := bv64_shl1_u32 vs0.delayed[3 * idx]
                  have hrw64_1 := bv64_shl1_u32_add1 vs0.delayed[3 * idx]
                  have hwv_b0 : 2 * vs0.delayed[3 * idx].toNat < wvec.length := by omega
                  have hwv_b1 : 2 * vs0.delayed[3 * idx].toNat + 1 < wvec.length := by omega
                  have hcv_L : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
                  have hwv_L : hL.wlen.toNat ≤ h0.wcap.toNat := by
                    rw [← hcc]; exact hfl.bounds.dense.wlen_le
                  have hlay_b :
                      wvec[2 * vs0.delayed[3 * idx].toNat].toNat +
                      wvec[2 * vs0.delayed[3 * idx].toNat + 1].toNat ≤ hL.wlen.toNat := by
                    have hb := hfl.layout.bounds vs0.delayed[3 * idx].toNat
                      (by rw [hcv_L]; exact hrw_lt')
                    simpa only [flushVals_watch_vec, watchOff, watchSize,
                      List.getElem?_eq_getElem hwv_b0, List.getElem?_eq_getElem hwv_b1,
                      Option.getD_some] using hb
                  have hwc_mem0 : hMem.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc0
                  have hws_mem0 : hMem.watch_stk = h0.watch_stk := (cfgEq_watch_stk hc0).symm
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        let StepSt := FlushStepSt
                        let StepInv := FlushStepInv F_cur ctx.hp hMem h0 vs0 idx dlen skip_lit Rrem
                        refine wp_join_state (ts := [i64, i64, i64, i64]) (α := StepSt)
                          (fun (h', _, _) => (h'.watch_stk, confl, h'.wlen, h'.wusable, ()))
                          StepInv ?_ ?_
                        · intro J7 ⟨h', wvec', wstk'⟩ m' ⟨heq', hfl', hm'⟩
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hj_next : BitVec.ofNat 64 (3 * idx) + 3 =
                                    BitVec.ofNat 64 (3 * (idx + 1)) := by
                                  apply BitVec.eq_of_toNat_eq
                                  have hbv : (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx :=
                                    bv64_ofNat_toNat_lt (by omega)
                                  change (BitVec.ofNat 64 (3 * idx) + 3#64).toNat = _
                                  rw [bv64_add3_toNat (by omega), hbv,
                                    bv64_ofNat_toNat_lt (by omega)]
                                  omega
                                rw [hj_next]
                                exact hRec (idx + 1, h', wvec', wstk') m' (by omega)
                                  ⟨by omega, heq', hfl', hm'⟩
                        · intro J7 hJ7
                          refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
                          · intro J8 m'' hm''
                            subst m''
                            rw [Blocks.get_here]
                            refine wp_join_state (ts := [i64, i64, i64, i64]) (α := StepSt)
                              (fun (h', _, _) => (h'.watch_stk, confl, h'.wlen, h'.wusable, ()))
                              (fun st m' => StepInv st m' ∧ st.1.wusable = hL.wusable)
                              (fun _ st m' ⟨hst, _⟩ => by
                                rw [Blocks.get_here]; exact hJ7 st m' hst) ?_
                            intro J9 hJ9
                            refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
                            · intro J10 m'' hm''
                              subst m''
                              rw [Blocks.get_here]
                              refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
                              · intro J11 m'' hm''
                                subst m''
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      let J12St := FullHdr × FullHdr × List (BitVec 32) ×
                                        List (BitVec 32) × List (BitVec 32) × BitVec 64
                                      let J12Inv : J12St → Mem 64 → Prop :=
                                        fun (hMem', h', wvec', wstk', wsort', cf') mc =>
                                          h' = flushHdr h0 h'.wlen h'.wusable ∧
                                          (cf' = confl ∨ cf' = 2#64) ∧
                                          FlushWatchesPost F_cur h0 h' vs0
                                            (flushVals vs0 wvec' wstk' wsort') 0 dlen skip_lit ∧
                                          hMem' = (hMem.set_wlen h'.wlen).set_wusable h'.wusable ∧
                                          FlushMemCfg ctx.hp hMem' h0 wvec' wstk' wsort'
                                            vs0.delayed Rrem mc
                                      refine wp_join_state1 (t := i64) (α := J12St)
                                        (fun (_, _, _, _, _, cf') => cf') J12Inv ?_ ?_
                                      · intro J12 ⟨hMem', h', wvec', wstk', wsort', cf'⟩ mc
                                          ⟨heqh', hcf', hp', hmMem', hm'⟩
                                        rw [Blocks.get_here]
                                        rw [hmMem', FlushMemCfg_fc_eq] at hm'
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hws_h' : h'.watch_stk = h0.watch_stk := by
                                                rw [heqh']
                                                exact fullHdr_watch_stk_flushHdr h0 h'.wlen
                                                  h'.wusable
                                              rw [hws_mem0, ← hws_h']
                                              exact hJ5 (_, h', wvec', wstk', wsort', cf',
                                                BitVec.ofNat 64 (3 * idx)) mc
                                                ⟨heqh', hcf', hp', fun _ => rfl,
                                                  fun hge => absurd hge (by omega),
                                                  flushMemCfg_of_fc hm'⟩
                                      · intro J12 hJ12
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              c0_hcall hFlushSlow
                                              refine flushTail_slow_call hc0 hmem_cv hmem_mv
                                                hmem_al hmem_dc hmem_te hmem_prop hb0 hdc_lt32
                                                hdlen_cap hdi hidx_lt hdok heqL hfl
                                                (flushMemCfg_of_fc (by
                                                  rw [← hctx_wv, ← hwstk, ← hctx_del]
                                                  framecalc))
                                                fun ok wlen' wu' wvec' wstk' wsort' m' hp'
                                                  hm' => ?_
                                              cases ok
                                              · sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hJ12
                                                        ((hMem.set_wlen wlen').set_wusable wu',
                                                          flushHdr h0 wlen' wu', wvec', wstk',
                                                          wsort', 2#64) m'
                                                        ⟨flushHdr_eq_self _ _ _, Or.inr rfl, hp',
                                                          by rw [fullHdr_wlen_flushHdr,
                                                            fullHdr_wusable_flushHdr], hm'⟩
                                              · sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hJ12
                                                        ((hMem.set_wlen wlen').set_wusable wu',
                                                          flushHdr h0 wlen' wu', wvec', wstk',
                                                          wsort', confl) m'
                                                        ⟨flushHdr_eq_self _ _ _, Or.inl rfl, hp',
                                                          by rw [fullHdr_wlen_flushHdr,
                                                            fullHdr_wusable_flushHdr], hm'⟩
                              · intro J11 hJ11
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hfl' := flush_empty_loopInv hL.wusable heqL
                                        hb0 hl0_del hdok hfl hidx_lt
                                        (delayed_get_eq rfl (by omega))
                                        (delayed_get_eq rfl (by omega))
                                        (delayed_get_eq rfl (by omega))
                                        hwv_len hws_len hwso_len
                                        (delayed_get_eq rfl hwv_b1)
                                        (bv32_toNat_eq_zero_of_setWidth64 (by assumption))
                                        (by simpa using (by assumption :
                                          BitVec.toNat (0 : BitVec 64) < hL.wlen.toNat))
                                        (u64_add2_mod_le hwv_L hwc_lt32 (by
                                          rw [← hwc_mem0]; assumption))
                                      have hwstk_eq' : wstkPtr =
                                          (flushHdr h0 (hL.wlen + 2#64) hL.wusable).watch_stk :=
                                        hwstk
                                      rw [hwstk_eq']
                                      have hwv_eq2 : _ =
                                          (wvec.set (2 * vs0.delayed[3 * idx].toNat)
                                            (BitVec.setWidth 32 hL.wlen)).set
                                            (2 * vs0.delayed[3 * idx].toNat + 1) 2#32 :=
                                        list_set2_eq (by assumption) (by assumption)
                                      have hws_eq2 : _ =
                                          (wstk.set hL.wlen.toNat vs0.delayed[3 * idx + 1]).set
                                            (hL.wlen.toNat + 1) vs0.delayed[3 * idx + 2] :=
                                        list_set2_eq (by assumption) (by assumption)
                                      exact hJ9 (flushHdr h0 (hL.wlen + 2#64) hL.wusable, _, _) _
                                        ⟨⟨flushHdr_eq_self _ _ _, hfl',
                                          flushMemCfg_of_fc (by
                                            rw [← hctx_wv, ← hwstk, ← hctx_del]
                                            rw [← hwv_eq2, ← hws_eq2]
                                            framecalc)⟩, rfl⟩
                                  · ftactic => rfl
                                  · ftactic => rfl
                                  · ftactic => rfl
                            · intro J10 hJ10
                              exact flushEndBranch_wp hctx_wv hctx_del hwstk heqL hwc_mem0 hb0
                                hl0_del hdok hfl hidx_lt hmv_lt32 hwc_lt32 hwv_len hws_len hwso_len
                                hdel_lt61 hwv_lt61 hws_lt61 h3i_bd0 h3i_bd1 h3i_bd2 hcv_le
                                (by omega) (by omega) (by omega) hwv_b0 hwv_b1 hrw64 hrw64_1 hwv_L
                                hm_l hJ9 (hJ10 ml rfl)
                          · intro J8 hJ8
                            exact flushSentinelBranch_wp hctx_wv hctx_del hwstk heqL hb0 hl0_del
                              hdok hfl hidx_lt hmv_lt32 hwv_len hws_len hwso_len hdel_lt61
                              hwv_lt61 hws_lt61 h3i_bd0 h3i_bd1 h3i_bd2 hcv_le
                              (by omega) (by omega) (by omega) hwv_b0 hwv_b1 hrw64 hrw64_1
                              hlay_b hwv_L hm_l hJ7 (hJ8 ml rfl)
              · ftactic =>
                  have h3i_ge : di.toNat ≤ 3 * idx := by assumption
                  have hidx_eq : idx = dlen := by omega
                  have hbv_di : BitVec.ofNat 64 (3 * idx) = di := by
                    apply BitVec.eq_of_toNat_eq
                    rw [h3i, hdi, hidx_eq]
                  have hws_L : wstkPtr = hL.watch_stk := by rw [heqL]; exact hwstk
                  rw [hbv_di, hws_L]
                  exact hJ5 (hMem, hL, wvec, wstk, vs0.wsort, confl, di) ml
                    ⟨heqL, Or.inl rfl, hfl.toPost, fun hlt => absurd hlt (by omega),
                      fun _ => rfl, flushMemCfg_of_fc (by
                        rw [← hctx_wv, ← hwstk, ← hctx_del]; exact hm_l)⟩
    · ftactic =>
        have hdlen_z : dlen = 0 := by
          try rw [show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at *
          omega
        have hmem_self : (hMem.set_wlen h0.wlen).set_wusable h0.wusable = hMem := by
          rw [← hmem_wlen, ← hmem_wu]; exact (flushHdr_self hMem).symm
        have hm' : (Eq (((hMem.set_wlen h0.wlen).set_wusable h0.wusable).At ctx.hp) ⋆
            ArrSet h0 propSearchArrs (flushVals vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) ⋆
            R) m := by
          rw [hmem_self, flushVals_self]; exact hm
        exact hk wstkPtr confl h0 vs0.watch_vec vs0.watch_stk vs0.wsort m
          hwstk (flushHdr_self h0).symm (Or.inl rfl) (fun hp => absurd hp (by omega))
          (fun _ => ⟨rfl, flushVals_self vs0, rfl⟩) hm'

/-! ## 4. Complete `J1` Post-Inner-Loop Tail (`PostOvfTailExit`, `postOvfTailExpr_wp`) -/

/-- Postcondition packaged by `postOvfTailExpr_wp` on exiting `J1`. -/
public structure PostOvfTailExit (F_cur : List (List Nat)) (ctx_hp : BitVec 64)
    (hMem h : FullHdr) (vs : ArrVals) (confl wp' cf' : BitVec 64)
    (hMem' h' : FullHdr) (vs' : ArrVals) (noLargeIn : Prop)
    (R : Mem 64 → Prop) (m' : Mem 64) : Prop where
  hMem'_eq : ∃ wl wu, hMem' = (hMem.set_wlen wl).set_wusable wu ∧ h' = flushHdr h wl wu
  wp_eq : wp' = h'.watch_stk
  cf_cases : cf' = confl ∨ cf' = 2#64
  bounds : PropSearchHdrBounds h'
  lens : ArrLensOk h' propSearchArrs vs'
  unowned : ∀ a, a ∉ propSearchArrs → vs'.get a = vs.get a
  unowned_del : ∀ a, a ∉ delayedFlushArrs → vs'.get a = vs.get a
  arena_eq : vs'.arena = vs.arena
  delayed_eq : vs'.delayed = vs.delayed
  watches : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
    vs'.arena vs'.watch_vec vs'.watch_stk
  large_pairs : ∀ l < 2 * h'.cur_vars.toNat,
    arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena
      (if cf' = 2#64 then 1#64 else 0#64) h'.cur_vars.toNat l
      (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l))
  no_large : noLargeIn → PropNoLarge h' vs'
  mem : (Eq (hMem'.At ctx_hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m'

private theorem postOvfTailExit_of_flush {F_cur : List (List Nat)} {ctx_hp : BitVec 64}
    {hMem h h1 h' : FullHdr} {vs vs1 : ArrVals} {confl wp' cf' wu1 : BitVec 64}
    {ws1 wv1 wvec' wstk' wsort' : List (BitVec 32)} {notLit32 : BitVec 32} {dlen : Nat}
    {noLargeIn : Prop} {R : Mem 64 → Prop} {m' : Mem 64}
    (hnot : notLit32.toNat < 2 * h.cur_vars.toNat)
    (hh1 : h1 = h.set_wusable wu1)
    (hvs1_unown : ∀ a, a ∉ delayedFlushArrs → vs1.get a = vs.get a)
    (hvs1_ar : vs1.arena = vs.arena) (hvs1_del : vs1.delayed = vs.delayed)
    (hvs1_wv : vs1.watch_vec = wv1) (hvs1_ws : vs1.watch_stk = ws1)
    (hb1 : PropSearchHdrBounds h1) (hl1 : ArrLensOk h1 propSearchArrs vs1)
    (hw1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat vs.arena wv1 ws1)
    (hlp_not1 : arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
      h.cur_vars.toNat notLit32.toNat
      (arenaWatchLargePairs ws1 (watchOff wv1 notLit32.toNat) (watchSize wv1 notLit32.toNat)))
    (hoth_pairs1 : ∀ l < 2 * h.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairs ws1 (watchOff wv1 l) (watchSize wv1 l) =
        arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
        h.cur_vars.toNat l
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
    (hdp1 : DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat vs.arena wv1 ws1
      vs.delayed 0 dlen notLit32.toNat)
    (hwp' : wp' = h'.watch_stk) (heqh' : h' = flushHdr h1 h'.wlen h'.wusable)
    (hcf' : cf' = confl ∨ cf' = 2#64)
    (hpos : 0 < dlen →
      FlushWatchesPost F_cur h1 h' vs1 (flushVals vs1 wvec' wstk' wsort') 0 dlen notLit32.toNat)
    (hzero : dlen = 0 →
      h' = h1 ∧ flushVals vs1 wvec' wstk' wsort' = vs1 ∧ cf' = confl)
    (hnl_out : noLargeIn → PropNoLarge h' (flushVals vs1 wvec' wstk' wsort'))
    (hm' : (Eq ((((hMem.set_wusable wu1).set_wlen h'.wlen).set_wusable h'.wusable).At ctx_hp) ⋆
      ArrSet h' propSearchArrs (flushVals vs1 wvec' wstk' wsort') ⋆ R) m') :
    PostOvfTailExit F_cur ctx_hp hMem h vs confl wp' cf'
      ((hMem.set_wlen h'.wlen).set_wusable h'.wusable) h'
      (flushVals vs1 wvec' wstk' wsort') noLargeIn R m' := by
  let vs' := flushVals vs1 wvec' wstk' wsort'
  have hcv1 : h1.cur_vars = h.cur_vars := by rw [hh1]; exact fullHdr_cur_vars_set_wusable h wu1
  have hal1 : h1.arena_len = h.arena_len := by rw [hh1]; exact fullHdr_arena_len_set_wusable h wu1
  have hwl1 : h1.wlen = h.wlen := by rw [hh1]; exact fullHdr_wlen_set_wusable h wu1
  have hvs'_ar : vs'.arena = vs.arena := (flushVals_arena vs1 wvec' wstk' wsort').trans hvs1_ar
  have hvs'_del : vs'.delayed = vs.delayed := hvs1_del
  have hother1 : ∀ l < 2 * h1.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs1.arena h1.arena_len.toNat) vs1.arena 0#64
        h1.cur_vars.toNat l
        (arenaWatchLargePairs vs1.watch_stk
          (watchOff vs1.watch_vec l) (watchSize vs1.watch_vec l)) := by
    intro l hl_lt hne
    rw [hcv1] at hl_lt
    rw [hcv1, hal1, hvs1_ar, hvs1_ws, hvs1_wv, hoth_pairs1 l hl_lt hne]
    exact hother l hl_lt hne
  have hunown_1 : ∀ a, a ∉ delayedFlushArrs → vs'.get a = vs1.get a :=
    flushVals_unowned vs1 wvec' wstk' wsort'
  have hunown_del : ∀ a, a ∉ delayedFlushArrs → vs'.get a = vs.get a := fun a ha => by
    rw [hunown_1 a ha]; exact hvs1_unown a ha
  have hunown : ∀ a, a ∉ propSearchArrs → vs'.get a = vs.get a := fun a ha =>
    hunown_del a (fun hd => ha (delayedFlushArrs_subset_propSearch hd))
  have hmem_fin : ((hMem.set_wusable wu1).set_wlen h'.wlen).set_wusable h'.wusable =
      (hMem.set_wlen h'.wlen).set_wusable h'.wusable :=
    fullHdr_set_wusable_wlen_wusable hMem wu1 h'.wlen h'.wusable
  have hh_fin : h' = flushHdr h h'.wlen h'.wusable := by
    rw [heqh', hh1]; exact flushHdr_comp h h.wlen wu1 h'.wlen h'.wusable
  have hb' : PropSearchHdrBounds h' := by
    rcases Nat.eq_zero_or_pos dlen with rfl | hd_pos
    · obtain ⟨rfl, _, _⟩ := hzero rfl; exact hb1
    · exact (hpos hd_pos).bounds
  have hl' : ArrLensOk h' propSearchArrs vs' := by
    rcases Nat.eq_zero_or_pos dlen with rfl | hd_pos
    · obtain ⟨rfl, hvs_e, _⟩ := hzero rfl
      have hvs_e' : vs' = vs1 := hvs_e
      rw [hvs_e']; exact hl1
    · exact flushTail_arrLens heqh' hl1 (hpos hd_pos).lens hunown_1
  have hw' : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk := by
    rcases Nat.eq_zero_or_pos dlen with rfl | hd_pos
    · obtain ⟨rfl, hvs_e, _⟩ := hzero rfl
      have hvs_e' : vs' = vs1 := hvs_e
      rw [hvs_e', hcv1, hal1, hvs1_ar, hwl1, hvs1_wv, hvs1_ws]; exact hw1
    · exact (hpos hd_pos).watches_pres (by
        rw [hcv1, hal1, hvs1_ar, hwl1, hvs1_wv, hvs1_ws]; exact hw1)
  have hpairs0 : ∀ l < 2 * h'.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena 0#64
        h'.cur_vars.toNat l
        (arenaWatchLargePairs vs'.watch_stk
          (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l)) := by
    intro l hl_lt
    rcases Nat.eq_zero_or_pos dlen with rfl | hd_pos
    · obtain ⟨rfl, hvs_e, _⟩ := hzero rfl
      have hvs_e' : vs' = vs1 := hvs_e
      rw [hvs_e']
      by_cases hln : l = notLit32.toNat
      · subst hln
        rw [hcv1, hal1, hvs1_ar, hvs1_ws, hvs1_wv]
        exact hlp_not1
      · exact hother1 l hl_lt hln
    · have hp_d := hpos hd_pos
      by_cases hln : l = notLit32.toNat
      · subst hln
        obtain ⟨hsz_s, hstk_s⟩ := hp_d.skip_pres (by rwa [hcv1])
        have hcv' : h'.cur_vars = h1.cur_vars := by
          rw [heqh']; exact fullHdr_cur_vars_flushHdr h1 h'.wlen h'.wusable
        have hal' : h'.arena_len = h1.arena_len := by
          rw [heqh']; exact fullHdr_arena_len_flushHdr h1 h'.wlen h'.wusable
        have hcong : arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec notLit32.toNat)
            (watchSize vs'.watch_vec notLit32.toNat) =
            arenaWatchLargePairs vs1.watch_stk (watchOff vs1.watch_vec notLit32.toNat)
              (watchSize vs1.watch_vec notLit32.toNat) := by
          rw [hsz_s]
          exact Dense.arenaWatchLargePairs_congr_slice hstk_s
        rw [hcv', hcv1, hal', hal1, hvs'_ar, hcong, hvs1_ws, hvs1_wv]
        exact hlp_not1
      · exact hp_d.pairs_pres
          (by rw [hcv1, hal1, hvs1_ar, hvs1_ws, hvs1_wv, hvs1_del]; exact hdp1)
          (fun l' hl' hne' => by
            rw [hcv1, hal1, hvs1_ar, hvs1_ws, hvs1_wv]
            exact hw1.slices l' (by rwa [← hcv1])) hother1 l hl_lt hln
  have hpairs_fin : ∀ l < 2 * h'.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena
        (if cf' = 2#64 then 1#64 else 0#64) h'.cur_vars.toNat l
        (arenaWatchLargePairs vs'.watch_stk
          (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l)) := by
    intro l hl_lt
    split
    · exact arenaWatchLargePairsOk_weaken_oom (by decide) (hpairs0 l hl_lt)
    · exact hpairs0 l hl_lt
  rw [hmem_fin] at hm'
  exact
    { hMem'_eq := ⟨h'.wlen, h'.wusable, rfl, hh_fin⟩
      wp_eq := hwp'
      cf_cases := hcf'
      bounds := hb'
      lens := hl'
      unowned := hunown
      unowned_del := hunown_del
      arena_eq := hvs'_ar
      delayed_eq := hvs'_del
      watches := hw'
      large_pairs := hpairs_fin
      no_large := hnl_out
      mem := hm' }

/-- Full FrameCalc WP soundness theorem for `postOvfTailExpr`. -/
public theorem postOvfTailExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {hSlice hMem h : FullHdr} {vs : ArrVals}
    {wstkPtr nl64 off p q ed di confl : BitVec 64} {notLit32 : BitVec 32}
    {dlen : Nat} {noLargeIn : Prop} {R : Mem 64 → Prop}
    {kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hm_ctx : ctx.wvecPtr = h.watch_vec) (hctx_del : ctx.delPtr = h.delayed)
    (hnl64 : nl64.toNat = 2 * notLit32.toNat) (hwstk : wstkPtr = h.watch_stk)
    (hcfg_mem : hSlice.CfgEq hMem) (hcfg_eq : hSlice.CfgEq h)
    (hmem_wl : hMem.wlen = h.wlen) (hmem_wu : hMem.wusable = h.wusable)
    (hmem_cv : hMem.cur_vars = h.cur_vars) (hmem_mv : hMem.max_vars = h.max_vars)
    (hmem_al : hMem.arena_len = h.arena_len) (hmem_dc : hMem.delayed_cap = h.delayed_cap)
    (hmem_te : hMem.trail_end.toNat ≤ hMem.cur_vars.toNat)
    (hmem_prop : hMem.propagated.toNat ≤ hMem.trail_end.toNat)
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hnot : notLit32.toNat < 2 * h.cur_vars.toNat)
    (hsw : SplitWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk notLit32.toNat off.toNat q.toNat p.toNat ed.toNat)
    (hsp : SplitLargePairsOk h.cur_vars.toNat h.arena_len.toNat 0#64
      vs.arena vs.watch_stk notLit32.toNat off.toNat q.toNat p.toNat ed.toNat)
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
        h.cur_vars.toNat l
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
    (hdi : di.toNat = 3 * dlen) (hdlen_cap : dlen ≤ h.delayed_cap.toNat)
    (hdok : DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.delayed dlen
      notLit32.toNat)
    (hdp : DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_vec
      vs.watch_stk vs.delayed 0 dlen notLit32.toNat)
    (hnl_in : noLargeIn → InnerNoLarge h vs notLit32.toNat off.toNat q.toNat p.toNat ed.toNat di)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m)
    (hk : ∀ wp' cf' hMem' h' vs' m',
      PostOvfTailExit F_cur ctx.hp hMem h vs confl wp' cf' hMem' h' vs' noLargeIn R m' →
      wp Γ Q X (kExit wp' cf') m') :
    wp Γ Q X (postOvfTailExpr ctx wstkPtr nl64 off p q ed di confl kExit) m := by
  unfold postOvfTailExpr
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hl .watch_vec (by decide)
  have hcur_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hwvec_bd : 2 * notLit32.toNat + 1 < vs.watch_vec.length := by omega
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hl .watch_stk (by decide)
  have hsz32 : q.toNat + (ed.toNat - p.toNat) - off.toNat < 2 ^ 32 := by
    have := SplitWatchesInv.end_le_wlen hsw hnot
    have := hb.dense.wlen_le
    have := hb.dense.wcap_lt
    unfold dimacsBound at this
    have := hsw.q_ge
    have := hsw.q_le_p
    have := hsw.p_le_end
    omega
  refine compactSliceExpr_wp hm_ctx hnl64 hwstk hmem_wu hb hl hwvec_bd hnot hsw hm ?_
  intro wu1 ws1 m1 hlen1 hpre1 hmid1 hdead1 hout1 hm1
  let wv1 := vs.watch_vec.set (2 * notLit32.toNat + 1)
    (BitVec.ofNat 32 (q.toNat + (ed.toNat - p.toNat) - off.toNat))
  let vs1 := (vs.set .watch_stk ws1).set .watch_vec wv1
  let hMem1 := hMem.set_wusable wu1
  let h1 := h.set_wusable wu1
  obtain ⟨hlay1, hw1, hlp_not1, hoth_pairs1, hdp1⟩ := compactSlice_post_invs hsw hsp hdok hdp
    hnot hwvec_bd hsz32 hlen1 hpre1 hmid1 hdead1 hout1
  have hb1 : PropSearchHdrBounds h1 := propSearchHdrBounds_set_wusable hb wu1
  have hl1 : ArrLensOk h1 propSearchArrs vs1 :=
    arrLensOk_prop_set_stk_vec hl (by rw [hlen1, hws_len]) (by rw [List.length_set]; exact hwv_len)
  have hc_h1 : h.CfgEq h1 := fullHdr_cfgEq_set_wusable h wu1
  have hc_M1 : hMem.CfgEq hMem1 := fullHdr_cfgEq_set_wusable hMem wu1
  have hc_01 : h1.CfgEq hMem1 := hc_h1.symm.trans ((hcfg_eq.symm.trans hcfg_mem).trans hc_M1)
  have h1_wlen : hMem1.wlen = h1.wlen := by
    dsimp only [hMem1, h1]
    rw [fullHdr_wlen_set_wusable, fullHdr_wlen_set_wusable]; exact hmem_wl
  have h1_wu : hMem1.wusable = h1.wusable := by
    dsimp only [hMem1, h1]
    rw [fullHdr_wusable_set_wusable, fullHdr_wusable_set_wusable]
  have h1_cv : hMem1.cur_vars = h1.cur_vars := by
    dsimp only [hMem1, h1]
    rw [fullHdr_cur_vars_set_wusable, fullHdr_cur_vars_set_wusable]; exact hmem_cv
  have h1_mv : hMem1.max_vars = h1.max_vars :=
    (congrArg FullHdrCfg.max_vars hc_M1).symm.trans
      (hmem_mv.trans (congrArg FullHdrCfg.max_vars hc_h1))
  have h1_al : hMem1.arena_len = h1.arena_len := by
    dsimp only [hMem1, h1]
    rw [fullHdr_arena_len_set_wusable, fullHdr_arena_len_set_wusable]; exact hmem_al
  have h1_dc : hMem1.delayed_cap = h1.delayed_cap :=
    (congrArg FullHdrCfg.delayed_cap hc_M1).symm.trans
      (hmem_dc.trans (congrArg FullHdrCfg.delayed_cap hc_h1))
  have h1_te : hMem1.trail_end.toNat ≤ hMem1.cur_vars.toNat := by
    dsimp only [hMem1]
    rw [fullHdr_trail_end_set_wusable, fullHdr_cur_vars_set_wusable]; exact hmem_te
  have h1_prop : hMem1.propagated.toNat ≤ hMem1.trail_end.toNat := by
    dsimp only [hMem1]
    rw [fullHdr_propagated_set_wusable, fullHdr_trail_end_set_wusable]; exact hmem_prop
  have hcv1 : h1.cur_vars = h.cur_vars := fullHdr_cur_vars_set_wusable h wu1
  have hal1 : h1.arena_len = h.arena_len := fullHdr_arena_len_set_wusable h wu1
  have hother1 : ∀ l < 2 * h1.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs1.arena h1.arena_len.toNat) vs1.arena 0#64
        h1.cur_vars.toNat l
        (arenaWatchLargePairs vs1.watch_stk
          (watchOff vs1.watch_vec l) (watchSize vs1.watch_vec l)) := by
    intro l hl_lt hne
    rw [hcv1] at hl_lt
    rw [hcv1, hal1]
    change arenaWatchLargePairsOk _ _ _ _ _
      (arenaWatchLargePairs ws1 (watchOff wv1 l) (watchSize wv1 l))
    rw [hoth_pairs1 l hl_lt hne]
    exact hother l hl_lt hne
  have hdel_1 : ctx.delPtr = h1.delayed :=
    hctx_del.trans (congrArg FullHdrCfg.delayed hc_h1)
  have hwv_1 : ctx.wvecPtr = h1.watch_vec :=
    hm_ctx.trans (congrArg FullHdrCfg.watch_vec hc_h1)
  have hwstk1 : wstkPtr = h1.watch_stk :=
    hwstk.trans (congrArg FullHdrCfg.watch_stk hc_h1)
  let TailSt := BitVec 64 × BitVec 64 × FullHdr × FullHdr × ArrVals
  let TailInv : TailSt → Mem 64 → Prop := fun (wp', cf', hMem', h', vs') m' =>
    PostOvfTailExit F_cur ctx.hp hMem h vs confl wp' cf' hMem' h' vs' noLargeIn R m'
  have hself_pairs1 := compactSlice_self_large_pairs hsw hnot hwvec_bd hsz32 hpre1 hmid1
  refine wp_join_state (ts := [i64, i64]) (α := TailSt)
    (fun (wp', cf', _, _, _) => (wp', cf', ())) TailInv ?_ ?_
  · intro J4 ⟨wp', cf', hMem', h', vs'⟩ m' hexit
    rw [Blocks.get_here]
    exact hk wp' cf' hMem' h' vs' m' hexit
  · intro J4 hJ4
    refine flushDelayedTailExpr_wp (F_cur := F_cur) (hMem := hMem1) (h0 := h1) (vs0 := vs1)
      hFlushSlow hwv_1 hdel_1 hwstk1 hc_01 h1_wlen h1_wu h1_cv h1_mv h1_al h1_dc h1_te h1_prop
      hb1 hl1 (by rw [hcv1]; dsimp only [h1]; rw [fullHdr_wlen_set_wusable]; exact hlay1)
      hdi hdlen_cap (by rw [hcv1, hal1]; exact hdok) hm1 ?_
    intro wp' cf' h' wvec' wstk' wsort' m' hwp' heqh' hcf' hpos hzero hm'
    have hnl_out : noLargeIn → PropNoLarge h' (flushVals vs1 wvec' wstk' wsort') := by
      intro hnl_hyp
      obtain ⟨hq_nl, hp_nl, hoth_nl, hdi_nl⟩ := hnl_in hnl_hyp
      have hdlen0 : dlen = 0 := by simp only [hdi_nl, BitVec.toNat_zero] at hdi; omega
      obtain ⟨rfl, hvs_e, _⟩ := hzero hdlen0
      rw [hvs_e]
      intro l hl
      rw [hcv1] at hl
      by_cases hln : l = notLit32.toNat
      · subst hln
        dsimp only [vs1, ArrVals.set, ArrVals.get]
        rw [hself_pairs1, hq_nl, hp_nl, List.append_nil]
      · dsimp only [vs1, ArrVals.set, ArrVals.get]
        rw [hoth_pairs1 l hl hln]
        exact hoth_nl l hl hln
    exact hJ4 ⟨wp', cf', (hMem.set_wlen h'.wlen).set_wusable h'.wusable, h',
      flushVals vs1 wvec' wstk' wsort'⟩ m'
      (postOvfTailExit_of_flush hnot rfl
        (fun a ha => by
          dsimp only [vs1]
          cases a <;> first | exact False.elim (ha (by decide)) | rfl)
        (arrVals_set_stk_vec_arena vs ws1 wv1) rfl rfl rfl hb1 hl1 hw1 hlp_not1 hoth_pairs1
        hother hdp1 hwp' heqh' hcf' hpos hzero hnl_out hm')

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
