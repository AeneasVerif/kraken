/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers

/-!
# Shared Post-Overflow Compaction & Flush C0 Expressions (`PropSearch/PostOvfExprs.lean`)

Pure C0 expression builders for `compactSliceExpr`, `flushDelayedTailExpr`, and
`postOvfTailExpr`, extracted so `PostOvfCompact`, `PostOvfTail`, and `PostOvfFlushHelpers`
elaborate in parallel.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.PropSearch

/-- `J4` loop filling `watch_stk[q1 ..< ed]` with `0xFFFFFFFF` sentinels before jumping to `j3`. -/
@[expose] public noncomputable def fillSentinelExpr (wstkPtr q1 ed : BitVec 64)
    (j3 : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun j4 =>
      Blocks.cons
        (fun b4 =>
          let k := b4.1
          cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (Arg.var k, Arg.var ed, ())
            fun c =>
            Expr.jnz (Arg.var c.1)
              (cLet (OpCode.mul i64) (Arg.var k, Arg.imm 4, ()) fun koff =>
                cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var koff.1, ()) fun kaddr =>
                  cSt i32 (Arg.imm 4294967295) (Arg.var kaddr.1)
                    (cLet (OpCode.add i64) (Arg.var k, Arg.imm 1, ()) fun k1 =>
                      Expr.jump j4.1 (Arg.var k1.1, ())))
              (Expr.jump j3 ()))
        Blocks.nil)
    fun j4 => Expr.jump j4.1 (Arg.var q1, ())

/-- `J2` compaction + `watch_vec` length update + sentinel fill tail entering `kAfter`. -/
@[expose] public noncomputable def compactSliceExpr (ctx : PropStaticCtx) (wstkPtr nl64 off p q ed
    : BitVec 64)
    (kAfter : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun j2 =>
      Blocks.cons
        (fun b2 =>
          let p' := b2.1
          let q' := b2.2.1
          cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (Arg.var p', Arg.var ed, ())
            fun c =>
            Expr.jnz (Arg.var c.1)
              (cLet (OpCode.mul i64) (Arg.var q', Arg.imm 4, ()) fun qoff =>
                cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff.1, ()) fun qaddr =>
                  cLet (OpCode.mul i64) (Arg.var p', Arg.imm 4, ()) fun poff =>
                    cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var poff.1, ()) fun paddr =>
                      cLd i32 (Arg.var paddr.1) fun w =>
                        cSt i32 (Arg.var w) (Arg.var qaddr.1)
                          (cLet (OpCode.add i64) (Arg.var q', Arg.imm 1, ()) fun q1 =>
                            cLet (OpCode.add i64) (Arg.var p', Arg.imm 1, ()) fun p1 =>
                              Expr.jump j2.1 (Arg.var p1.1, Arg.var q1.1, ())))
              (cLet (OpCode.add i64) (Arg.var nl64, Arg.imm 1, ()) fun szidx =>
                cLet (OpCode.mul i64) (Arg.var szidx.1, Arg.imm 4, ()) fun szoff =>
                  cLet (OpCode.add i64) (Arg.var ctx.wvecPtr, Arg.var szoff.1, ()) fun szaddr =>
                    cLet (OpCode.sub i64) (Arg.var q', Arg.var off, ()) fun nsz64 =>
                      cLet (OpCode.trunc 64 32) (Arg.var nsz64.1, ()) fun nsz32 =>
                        cSt i32 (Arg.var nsz32.1) (Arg.var szaddr.1)
                          (Expr.group (sig := [[]])
                            (fun _ => Blocks.cons (fun _ => kAfter) Blocks.nil)
                            fun j3 =>
                            cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                              (Arg.var q', Arg.var ed, ()) fun hasDead =>
                              Expr.jnz (Arg.var hasDead.1)
                                (cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 464, ()) fun wua1 =>
                                  cLd i64 (Arg.var wua1.1) fun wu0 =>
                                    cLet (OpCode.sub i64) (Arg.var ed, Arg.var q', ()) fun freed =>
                                      cLet (OpCode.add i64) (Arg.var wu0, Arg.var freed.1, ())
                                        fun wu1 =>
                                        cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 464, ())
                                          fun wua2 =>
                                          cSt i64 (Arg.var wu1.1) (Arg.var wua2.1)
                                            (fillSentinelExpr wstkPtr q' ed j3.1))
                                (Expr.jump j3.1 ()))))
        Blocks.nil)
    fun j2 => Expr.jump j2.1 (Arg.var p, Arg.var q, ())



/-- Branch 1 (`J8` sentinel-slot overwrite) helper extracted from `flushDelayedTailExpr`. -/
@[expose] public noncomputable def flushSentinelBranchExpr (ctx : PropStaticCtx)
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
@[expose] public noncomputable def flushEndBranchExpr (ctx : PropStaticCtx)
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
@[expose] public noncomputable def flushDelayedTailExpr (ctx : PropStaticCtx) (wstkPtr di confl
    : BitVec 64)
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
                                          (Arg.var ctx.hp, Arg.var j, Arg.var di, ()) (fun ok =>
                                          Expr.jnz (Arg.var ok.1)
                                            (Expr.jump j12.1 (Arg.var confl, ()))
                                            (Expr.jump j12.1 (Arg.imm 2, ()))) .auto)))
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
@[expose] public noncomputable def postOvfTailExpr (ctx : PropStaticCtx)
    (wstkPtr nl64 off p q ed di confl :
    BitVec 64) (kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  compactSliceExpr ctx wstkPtr nl64 off p q ed
    (Expr.group (sig := [[i64, i64]])
      (fun _ => Blocks.cons (fun b4 => kExit b4.1 b4.2.1) Blocks.nil)
      (fun j4 =>
        flushDelayedTailExpr ctx wstkPtr di confl fun wp' cf' =>
          Expr.jump j4.1 (Arg.var wp', Arg.var cf', ())))


end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
