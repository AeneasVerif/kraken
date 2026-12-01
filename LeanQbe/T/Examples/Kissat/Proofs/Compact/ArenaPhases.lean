/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_arena
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.ArenaInv
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc Phase Helpers for `kissat_compact_arena` (`Proofs.Compact.ArenaPhases`)

Exports `@[expose] public` AST sub-expressions (`arenaKeepBinExpr`, `arenaKeepExpr`,
`arenaInnerExpr`), loop-header helpers (`arenaLoopHdr`, `arenaArrVals`), and their framed WP
proofs parameterized over `F : BitVec 64 → FullHdr → Mem 64 → Prop` (`0` `FullMem`, `0` `Proof.*`,
`0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

/-! ## 1. Loop-Header, `ArrVals`, Frame & Arithmetic Helpers -/

/-- Header state tracked inside the outer compaction loop (`wlen`, `wusable`, `num_binary`,
`oom`). -/
@[expose] public def arenaLoopHdr (h : FullHdr) (wl wu nb oom : BitVec 64) : FullHdr :=
  { h with wlen := wl, wusable := wu, num_binary := nb, oom := oom }

public theorem arenaLoopHdr_eq_init (h : FullHdr) :
    arenaLoopHdr h h.wlen h.wusable h.num_binary h.oom = h := rfl

public theorem arenaLoopHdr_set_wlen_wusable (h : FullHdr) (wl wu nb oom wl' wu' : BitVec 64) :
    ((arenaLoopHdr h wl wu nb oom).set_wlen wl').set_wusable wu' =
    arenaLoopHdr h wl' wu' nb oom := rfl

public theorem arenaLoopHdr_set_num_binary (h : FullHdr) (wl wu nb oom nb' : BitVec 64) :
    (arenaLoopHdr h wl wu nb oom).set_num_binary nb' = arenaLoopHdr h wl wu nb' oom := rfl

public theorem arenaLoopHdr_set_oom (h : FullHdr) (wl wu nb oom oom' : BitVec 64) :
    (arenaLoopHdr h wl wu nb oom).set_oom oom' = arenaLoopHdr h wl wu nb oom' := rfl

/-- `ArrVals` bundle populated on the `7` fields in `compactArenaArrs`. -/
@[expose] public def arenaArrVals (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (ws1 wvec wstk ll ws : List (BitVec 32)) : ArrVals :=
  { ArrVals.empty with
    arena := ar, values := vals, work_stk1 := ws1, watch_vec := wvec,
    watch_stk := wstk, last_learned := ll, wsort := ws }

public theorem arenaArrSet_eq {h : FullHdr} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {ws1 wvec wstk ll ws : List (BitVec 32)} :
    ArrSet h compactArenaArrs (arenaArrVals ar vals ws1 wvec wstk ll ws) =
    (array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort ws) := by
  simp only [compactArenaArrs, arenaArrVals, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public theorem arenaArrSet_loopHdr {h : FullHdr} {wl wu nb oom : BitVec 64}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {ws1 wvec wstk ll ws : List (BitVec 32)} :
    ArrSet (arenaLoopHdr h wl wu nb oom) compactArenaArrs
      (arenaArrVals ar vals ws1 wvec wstk ll ws) =
    (array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort ws) := by
  rw [arenaArrSet_eq]; rfl

public theorem arenaArrLensOk {h : FullHdr} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {ws1 wvec wstk ll ws : List (BitVec 32)}
    (har : ar.length = h.arena_cap.toNat) (hvals : vals.length = 2 * h.max_vars.toNat)
    (hws1 : ws1.length = 2 * h.max_vars.toNat) (hwvec : wvec.length = 4 * h.max_vars.toNat)
    (hwstk : wstk.length = h.wcap.toNat) (hll : ll.length = 16)
    (hws : ws.length = 2 * h.max_vars.toNat) :
    ArrLensOk h compactArenaArrs (arenaArrVals ar vals ws1 wvec wstk ll ws) := fun a ha => by
  cases a with
  | arena => exact har
  | values => exact hvals
  | work_stk1 => exact hws1
  | watch_vec => exact hwvec
  | watch_stk => exact hwstk
  | last_learned => exact hll
  | wsort => exact hws
  | _ => exact absurd ha (by decide)

public theorem arena_frame_upd {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactFrameOk F) {hp : BitVec 64} {h h1 h2 : FullHdr} (hrel : CompactFrameRel h1 h2)
    {ar ws1 wvec wstk ll ws : List (BitVec 32)} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h2.toBytes.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.last_learned ll ⋆
      (array (t := i32) h.wsort ws ⋆ (F hp h1 ⋆ R))))))))) m) :
    (Eq (h2.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.last_learned ll ⋆
      (array (t := i32) h.wsort ws ⋆ (F hp h2 ⋆ R))))))))) m :=
  sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
      sep_mono (fun y hy => hF hp h1 h2 y hrel hy))))))))) hm

public theorem arena_bv64_mul4_eq {x : BitVec 64} (h : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat / 4 = x.toNat :=
  bv64_mul4_div4 (by omega)

/-! ## 2. Extracted Sub-Expressions of `Src.Compact.kissat_compact_arena_body` -/

@[expose] public def arenaKeepBinExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (h src dst fred irred redd nsrc arP : Val i64)
    (J1 : Cont [i64, i64, i64, i64, i64, i64])
    (Jl : Cont [i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 3, ())⟩ fun p_30 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_30.fst, Arg.imm 4, ())⟩ fun p_31 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_31.fst, ())⟩ fun p_32 =>
  Expr.load i32 (Arg.var p_32.fst) fun ld_6 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 4, ())⟩ fun p_33 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_33.fst, Arg.imm 4, ())⟩ fun p_34 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_34.fst, ())⟩ fun p_35 =>
  Expr.load i32 (Arg.var p_35.fst) fun ld =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483647, ())⟩ fun p_36 =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var p_36.fst, Arg.imm 2147483648, ())⟩ fun p_37 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.imm 2147483647, ())⟩ fun p_38 =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var p_38.fst, Arg.imm 2147483648, ())⟩ fun p_39 =>
  Expr.group (sig := [[]]) (fun _Js_3 =>
  Blocks.cons (fun _p_40 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 760, ())⟩ fun p =>
  Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
  (Expr.jump J1 (Arg.var src, Arg.var dst, Arg.var fred, Arg.var irred, Arg.var redd,
    Arg.imm 3, ()))) Blocks.nil) fun Js =>
  Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
    (Arg.var h, Arg.var ld_6, Arg.var p_37.fst, Arg.imm 0, Arg.imm 1, ()) fun p_40 =>
  Expr.jnz (Arg.var p_40.fst)
  (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
    (Arg.var h, Arg.var ld, Arg.var p_39.fst, Arg.imm 0, Arg.imm 1, ()) fun p_41 =>
   Expr.jnz (Arg.var p_41.fst)
   (Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 504, ())⟩ fun p_42 =>
    Expr.load i64 (Arg.var p_42.fst) fun ld =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var ld, Arg.imm 1, ())⟩ fun p_43 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 504, ())⟩ fun p =>
    Expr.store (Arg.var p_43.fst) (Arg.var p.fst)
    (Expr.jump Jl (Arg.var nsrc, Arg.var dst, Arg.var fred, Arg.var irred, Arg.var redd, ())))
   (Expr.jump Js.fst ()))
  (Expr.jump Js.fst ())

@[expose] public def arenaKeepExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (h src dst fred irred redd nsrc arP : Val i64) (hdr : Val i32)
    (sat : Val .bool) (new_sz : Val i32)
    (J1 : Cont [i64, i64, i64, i64, i64, i64])
    (Jl : Cont [i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.jnz (Arg.var sat)
  (Expr.jump Jl (Arg.var nsrc, Arg.var dst, Arg.var fred, Arg.var irred, Arg.var redd, ()))
  (Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var new_sz, Arg.imm 0, ())⟩ fun p_27 =>
   Expr.jnz (Arg.var p_27.fst)
   (Expr.jump J1 (Arg.var src, Arg.var dst, Arg.var fred, Arg.var irred, Arg.var redd,
      Arg.imm 2, ()))
   (Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var new_sz, Arg.imm 1, ())⟩ fun p_28 =>
    Expr.jnz (Arg.var p_28.fst)
    (Expr.jump Jl (Arg.var nsrc, Arg.var dst, Arg.var fred, Arg.var irred, Arg.var redd, ()))
    (Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var new_sz, Arg.imm 2, ())⟩ fun p_29 =>
     Expr.jnz (Arg.var p_29.fst)
     (arenaKeepBinExpr Val Cont h src dst fred irred redd nsrc arP J1 Jl)
     (Expr.let_ ⟨OpCode.mul i64, (Arg.var dst, Arg.imm 4, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p.fst, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.or i32, (Arg.imm 8388608, Arg.imm 2097152, ())⟩ fun p_30 =>
      Expr.let_ ⟨OpCode.not i32, (Arg.var p_30.fst, ())⟩ fun p_31 =>
      Expr.let_ ⟨OpCode.and i32, (Arg.var hdr, Arg.var p_31.fst, ())⟩ fun p_32 =>
      Expr.store (Arg.var p_32.fst) (Arg.var p.fst)
      (Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 1, ())⟩ fun p =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p.fst, ())⟩ fun p =>
       Expr.store (t := i32) (Arg.imm 2) (Arg.var p.fst)
       (Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 2, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p.fst, ())⟩ fun p =>
        Expr.store (Arg.var new_sz) (Arg.var p.fst)
        (Expr.group (sig := [[i64, i64, i64]]) (fun _Js =>
         Blocks.cons (fun p =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 3, ())⟩ fun p_33 =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var new_sz, ())⟩ fun p_34 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_33.fst, Arg.var p_34.fst, ())⟩ fun p_35 =>
         Expr.jump Jl (Arg.var nsrc, Arg.var p_35.fst, Arg.var p.fst, Arg.var p.snd.fst,
           Arg.var p.snd.snd.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.and i32, (Arg.var hdr, Arg.imm 4194304, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p.fst, Arg.imm 0, ())⟩
           fun p =>
         Expr.jnz (Arg.var p.fst)
         (Expr.group (sig := [[i64]]) (fun _Js_3 =>
          Blocks.cons (fun p =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var redd, Arg.imm 1, ())⟩ fun p_33 =>
          Expr.jump Js.fst (Arg.var p.fst, Arg.var irred, Arg.var p_33.fst, ()))
            Blocks.nil) fun Js =>
          Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            (Arg.var fred, Arg.imm 4294967295, ())⟩ fun p =>
          Expr.jnz (Arg.var p.fst)
          (Expr.jump Js.fst (Arg.var dst, ()))
          (Expr.jump Js.fst (Arg.var fred, ())))
         (Expr.let_ ⟨OpCode.add i64, (Arg.var irred, Arg.imm 1, ())⟩ fun p =>
          Expr.jump Js.fst (Arg.var fred, Arg.var p.fst, Arg.var redd, ())))))))))

@[expose] public def arenaInnerExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (src dst nlits arP valsP mapP : Val i64) (old_sz : Val i32)
    (Ji : Cont [.bool, i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32]]) (fun Js_2 =>
  Blocks.cons (fun p =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl, (Arg.var p.snd.fst, Arg.var old_sz, ())⟩
    fun p_26 =>
  Expr.jnz (Arg.var p_26.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var src, Arg.imm 3, ())⟩ fun p_27 =>
   Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.snd.fst, ())⟩ fun p_28 =>
   Expr.let_ ⟨OpCode.add i64, (Arg.var p_27.fst, Arg.var p_28.fst, ())⟩ fun p_29 =>
   Expr.let_ ⟨OpCode.mul i64, (Arg.var p_29.fst, Arg.imm 4, ())⟩ fun p_30 =>
   Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_30.fst, ())⟩ fun p_31 =>
   Expr.load i32 (Arg.var p_31.fst) fun ld_6 =>
   Expr.group (sig := [[.bool, i32]]) (fun _Js =>
   Blocks.cons (fun p_32 =>
   Expr.let_ ⟨OpCode.add i32, (Arg.var p.snd.fst, Arg.imm 1, ())⟩ fun p =>
   Expr.jump Js_2.fst (Arg.var p_32.snd.fst, Arg.var p.fst, ())) Blocks.nil) fun Js_3 =>
   Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_6, ())⟩ fun p_32 =>
   Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_32.fst, Arg.var nlits, ())⟩
     fun p_33 =>
   Expr.jnz (Arg.var p_33.fst)
   (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_6, ())⟩ fun p_34 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p_34.fst, ())⟩ fun p_35 =>
    Expr.load i8 (Arg.var p_35.fst) fun ld_7 =>
    Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_36 =>
    Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_7, ())⟩ fun p_37 =>
    Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_36.fst, ())⟩ fun p_38 =>
    Expr.let_ ⟨OpCode.cmp CmpOp.sgt i32 Ty.bool rfl, (Arg.var p_37.fst, Arg.var p_38.fst, ())⟩
      fun p_39 =>
    Expr.jnz (Arg.var p_39.fst)
    (Expr.jump Ji (Arg.imm true, Arg.var p.fst, Arg.var p.snd.fst, ()))
    (Expr.group (sig := [[.bool, i32]]) (fun _Js =>
     Blocks.cons (fun p =>
     Expr.jump Js_3.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun Js_4 =>
     Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_40 =>
     Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_7, ())⟩ fun p_41 =>
     Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_40.fst, ())⟩ fun p_42 =>
     Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
       (Arg.var p_41.fst, Arg.var p_42.fst, ())⟩ fun p_43 =>
     Expr.jnz (Arg.var p_43.fst)
     (Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_6, Arg.imm 1, ())⟩ fun p_44 =>
      Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_44.fst, ())⟩ fun p_45 =>
      Expr.let_ ⟨OpCode.mul i64, (Arg.var p_45.fst, Arg.imm 4, ())⟩ fun p_46 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var mapP, Arg.var p_46.fst, ())⟩ fun p_47 =>
      Expr.load i32 (Arg.var p_47.fst) fun ld_8 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
        (Arg.var ld_8, Arg.imm 4294967295, ())⟩ fun p_48 =>
      Expr.jnz (Arg.var p_48.fst)
      (Expr.jump Ji (Arg.imm true, Arg.var p.fst, Arg.var p.snd.fst, ()))
      (Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 3, ())⟩ fun p_49 =>
       Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_50 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var p_49.fst, Arg.var p_50.fst, ())⟩ fun p_51 =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p_51.fst, Arg.imm 4, ())⟩ fun p_52 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_52.fst, ())⟩ fun p_53 =>
       Expr.let_ ⟨OpCode.shl i32, (Arg.var ld_8, Arg.imm 1, ())⟩ fun p_54 =>
       Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.imm 1, ())⟩ fun p_55 =>
       Expr.let_ ⟨OpCode.or i32, (Arg.var p_54.fst, Arg.var p_55.fst, ())⟩ fun p_56 =>
       Expr.store (Arg.var p_56.fst) (Arg.var p_53.fst)
       (Expr.let_ ⟨OpCode.add i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
        Expr.jump Js_4.fst (Arg.imm false, Arg.var p.fst, ()))))
     (Expr.jump Js_4.fst (Arg.imm false, Arg.var p.fst, ()))))
   (Expr.jump Js_3.fst (Arg.imm false, Arg.var p.fst, ())))
  (Expr.jump Ji (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())

/-! ## 3. Binary Watch Promotion (`arenaKeepBinExpr`) -/

/-- Framed WP proof for promoting a shrunk 2-literal clause to binary watches (`new_sz = 2`). -/
public theorem kissat_compact_arena_keep_bin {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv : BitVec 64} {inv : List (BitVec 32)} {vals : List (BitVec 8)}
    {ws1 ll ar_orig : List (BitVec 32)} {R : Mem 64 → Prop}
    {arI wvecL wstkL wsL : List (BitVec 32)} {wlL wuL nbL oomL : BitVec 64}
    {src dst fred irred redd nsrc : BitVec 64} {old_sz new_sz : BitVec 32} {nsrc_nat : Nat}
    {mI : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (harI_len : arI.length = h.arena_cap.toNat) (har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hncv_le : ncv ≤ old_cv.toNat) (hd_le : dst.toNat ≤ src.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hnsrc_bounds : src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧ nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat))
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc64 : nsrc = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_mem :
      nsrc_nat = h.arena_len.toNat ∨ nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (har_tailI : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arI[j]? = ar_orig[j]?)
    (hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat)
    (hbinI : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hns2 : new_sz.toNat = 2) (hns_le : new_sz.toNat ≤ old_sz.toNat)
    (hkl_lt : ∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hkl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))))
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arI vals ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hJ1 : ∀ (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (mE : Mem 64),
      (xs.2.1.toNat ≤ h.arena_len.toNat ∧
        (xs.2.2.2.2.2.1 = 0#64 ∨ xs.2.2.2.2.2.1 = 2#64 ∨ xs.2.2.2.2.2.1 = 3#64) ∧
        (xs.2.2.2.2.2.1 = 2#64 → F0.Unsat) ∧
        ∃ (arE wvecE wstkE wsE : List (BitVec 32)) (wlE wuE nbE oomE : BitVec 64),
          wlE.toNat ≤ h.wcap.toNat ∧ arE.length = h.arena_cap.toNat ∧
          wvecE.length = 4 * h.max_vars.toNat ∧ wstkE.length = h.wcap.toNat ∧
          wsE.length = 2 * h.max_vars.toNat ∧ (xs.2.2.2.2.2.1 = 3#64 → oomE = 1#64) ∧
          CompactArenaPrefix ncv inv F_cur arE xs.2.1.toNat ∧
          CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlE.toNat wvecE wstkE ∧
          (Eq ((arenaLoopHdr h wlE wuE nbE oomE).At hp) ⋆
            ArrSet (arenaLoopHdr h wlE wuE nbE oomE) compactArenaArrs
              (arenaArrVals arE vals ws1 wvecE wstkE ll wsE) ⋆
            F hp (arenaLoopHdr h wlE wuE nbE oomE) ⋆ R) mE) → J1 xs mE)
    (hLoopL : ∀ (xs : Tup Val [i64, i64, i64, i64, i64]) (m' : Mem 64),
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - src.toNat →
      (xs.2.1.toNat ≤ xs.1.toNat ∧ xs.1.toNat ≤ h.arena_len.toNat ∧
        (xs.1.toNat = h.arena_len.toNat ∨
          xs.1.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat) ∧
        ∃ (arL' wvecL' wstkL' wsL' : List (BitVec 32)) (wlL' wuL' nbL' oomL' : BitVec 64),
          wlL'.toNat ≤ h.wcap.toNat ∧ arL'.length = h.arena_cap.toNat ∧
          wvecL'.length = 4 * h.max_vars.toNat ∧ wstkL'.length = h.wcap.toNat ∧
          wsL'.length = 2 * h.max_vars.toNat ∧
          (∀ j, xs.1.toNat ≤ j → j < h.arena_len.toNat → arL'[j]? = ar_orig[j]?) ∧
          CompactArenaPrefix ncv inv F_cur arL' xs.2.1.toNat ∧
          CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL'.toNat wvecL' wstkL' ∧
          (Eq ((arenaLoopHdr h wlL' wuL' nbL' oomL').At hp) ⋆
            ArrSet (arenaLoopHdr h wlL' wuL' nbL' oomL') compactArenaArrs
              (arenaArrVals arL' vals ws1 wvecL' wstkL' ll wsL') ⋆
            F hp (arenaLoopHdr h wlL' wuL' nbL' oomL') ⋆ R) m') → Jl xs m') :
    wp Γ Q X (arenaKeepBinExpr Val Cont hp src dst fred irred redd nsrc h.arena J1 Jl) mI := by
  obtain ⟨hnsrc1, hnsrc2, hnsrc3⟩ := hnsrc_bounds
  unfold arenaKeepBinExpr
  have hmx := hmax_lt; have hac := hcap_lt; have hwc := hwc_lt
  unfold dimacsBound at hmx hac hwc
  have hd3_lt : dst.toNat + 3 < arI.length := by omega
  have hd4_lt : dst.toNat + 4 < arI.length := by omega
  let l0 := arI[dst.toNat + 3]'hd3_lt
  let l1 := arI[dst.toNat + 4]'hd4_lt
  have hl0_lt : l0.toNat < 2 * ncv := by
    have := hkl_lt 0 (by omega)
    rwa [List.getElem?_eq_getElem hd3_lt, Option.getD_some] at this
  have hl1_lt : l1.toNat < 2 * ncv := by
    have := hkl_lt 1 (by omega)
    rwa [List.getElem?_eq_getElem hd4_lt, Option.getD_some] at this
  have hkept2 : ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat =
      [l0.toNat, l1.toNat] := by
    rw [hns2]
    have ha := drop_take_succ hd3_lt (off := dst.toNat + 3) (n := 0)
    have hb := drop_take_succ hd4_lt (off := dst.toNat + 3) (n := 1)
    simp only [Nat.add_zero, List.take_zero, List.nil_append] at ha
    rw [hb, ha]; rfl
  rw [hkept2] at hkl_ent
  have hkl_ent10 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [compactUnmapLit inv l1.toNat, compactUnmapLit inv l0.toNat]) := by
    refine entails_of_mem_or_false hkl_ent fun x hx => ?_
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨a, rfl | rfl, rfl⟩ := hx
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  have hbw0 := bv32_bin_word_props (show l1.toNat < 0x7FFFFFFF by omega)
  have hbw1 := bv32_bin_word_props (show l0.toNat < 0x7FFFFFFF by omega)
  have hd3_nat : (dst + 3#64).toNat = dst.toNat + 3 := bv64_add3_toNat (by omega)
  have hd4_nat : (dst + 4#64).toNat = dst.toNat + 4 := bv64_add4_toNat (by omega)
  have hd3_m4 : ((dst + 3#64) * 4#64).toNat / 4 = dst.toNat + 3 :=
    (arena_bv64_mul4_eq (by rw [hd3_nat]; omega)).trans hd3_nat
  have hd4_m4 : ((dst + 4#64) * 4#64).toNat / 4 = dst.toNat + 4 :=
    (arena_bv64_mul4_eq (by rw [hd4_nat]; omega)).trans hd4_nat
  have h_ar_eq : ∀ {i j} (hi : i < arI.length) (hj : j < arI.length),
      i = j → arI[i]'hi = arI[j]'hj := by rintro _ _ _ _ rfl; rfl
  rw [arenaArrSet_loopHdr] at hmI
  let hL := arenaLoopHdr h wlL wuL nbL oomL
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun _ mO =>
        ∃ (wlO wuO : BitVec 64) (wvecO wstkO wsO : List (BitVec 32)),
          wlO.toNat ≤ h.wcap.toNat ∧ wvecO.length = 4 * h.max_vars.toNat ∧
          wstkO.length = h.wcap.toNat ∧ wsO.length = 2 * h.max_vars.toNat ∧
          CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlO.toNat wvecO wstkO ∧
          (Eq ((arenaLoopHdr h wlO wuO nbL oomL).At hp) ⋆
            ArrSet (arenaLoopHdr h wlO wuO nbL oomL) compactArenaArrs
              (arenaArrVals arI vals ws1 wvecO wstkO ll wsO) ⋆
            F hp (arenaLoopHdr h wlO wuO nbL oomL) ⋆ R) mO) ?_ ?_
      · rintro _ ⟨⟩ mO ⟨wlO, wuO, wvecO, wstkO, wsO, hwlO, hwvO, hwsO, hwsO', hbinO, hmO⟩
        rw [Blocks.get_here]
        rw [arenaArrSet_loopHdr] at hmO
        let hO := arenaLoopHdr h wlO wuO nbL oomL
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i mO' hmO'
            have hmO'' : (Eq ((arenaLoopHdr h wlO wuO nbL 1#64).At hp) ⋆
                ArrSet (arenaLoopHdr h wlO wuO nbL 1#64) compactArenaArrs
                  (arenaArrVals arI vals ws1 wvecO wstkO ll wsO) ⋆
                F hp (arenaLoopHdr h wlO wuO nbL 1#64) ⋆ R) mO' := by
              rw [arenaLoopHdr_set_oom h wlO wuO nbL oomL 1#64] at hmO'
              have hmO1 := arena_frame_upd hF (h := h) (h1 := hO)
                (h2 := arenaLoopHdr h wlO wuO nbL 1#64)
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩ hmO'
              simpa only [arenaArrSet_loopHdr, sep_assoc] using hmO1
            have h3ne2 : (3#64 : BitVec 64) ≠ 2#64 := by decide
            exact ⟨by omega, Or.inr (Or.inr rfl),
              fun h2 => absurd h2 h3ne2,
              arI, wvecO, wstkO, wsO, wlO, wuO, nbL, 1#64,
              hwlO, harI_len, hwvO, hwsO, hwsO', fun _ => rfl, hpreI, hbinO, hmO''⟩
      · intro Jo hJo
        have hmI_arr : (Eq (hL.At hp) ⋆
            ArrSet hL compactArenaArrs (arenaArrVals arI vals ws1 wvecL wstkL ll wsL) ⋆
            F hp hL ⋆ R) mI := by
          rw [arenaArrSet_loopHdr]; exact hmI
        have h_ar_d3 : arI[((dst + 3#64) * 4#64).toNat / 4]'(by rw [hd3_m4]; exact hd3_lt) = l0 :=
          h_ar_eq _ hd3_lt hd3_m4
        have h_ar_d4 : arI[((dst + 4#64) * 4#64).toNat / 4]'(by rw [hd4_m4]; exact hd4_lt) = l1 :=
          h_ar_eq _ hd4_lt hd4_m4
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ (hpush _ _ _ X ?_)
            refine ⟨hL, arenaArrVals arI vals ws1 wvecL wstkL ll wsL, R,
              hmax_lt, hcap_lt, hwc_lt, hcur.symm ▸ hcv_le, hal_le, hwl_le,
              arenaArrLensOk harI_len hvals_len hws1_len hwv_len hws_len hll_len hwsL_len,
              by rw [show hL.cur_vars = old_cv from hcur, show hL.wlen = wlL from rfl]
                 exact hbinI.layout,
              fun _ => by rw [h_ar_d4]; exact hbw0.2.1, fun hc2 => absurd hc2 (by decide),
              hmI_arr, fun ok0 wl0 wu0 wvec0 wstk0 ws0 m0 hp0 hm0 => ?_⟩
            dsimp only at hp0 hm0
            change (Eq ((arenaLoopHdr h wl0 wu0 nbL oomL).At hp) ⋆
              ArrSet (arenaLoopHdr h wl0 wu0 nbL oomL) compactArenaArrs
                (arenaArrVals arI vals ws1 wvec0 wstk0 ll ws0) ⋆
              F hp (arenaLoopHdr h wl0 wu0 nbL oomL) ⋆ R) m0 at hm0
            rw [arenaArrSet_loopHdr] at hm0
            rw [h_ar_d3, h_ar_d4] at hp0
            have hbin0 := compactArena_push_watch_bins_ok (h := hL) (inv := inv) (F_cur := F_cur)
              (hncv := hcur.symm ▸ hncv_le) hl0_lt hl1_lt (by omega) hkl_ent (hcur ▸ hbinI) hp0
            have hbin0' : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wl0.toNat wvec0 wstk0 :=
              hcur.symm ▸ hbin0
            have hwl0 := hp0.1
            have hwv0 := hp0.2.1
            have hws0 := hp0.2.2.1
            have hws0' := hp0.2.2.2.1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  let h0 := arenaLoopHdr h wl0 wu0 nbL oomL
                  have hm0_arr : (Eq (h0.At hp) ⋆
                      ArrSet h0 compactArenaArrs (arenaArrVals arI vals ws1 wvec0 wstk0 ll ws0) ⋆
                      F hp h0 ⋆ R) m0 := by
                    rw [arenaArrSet_loopHdr]; exact hm0
                  refine wp_call_of_spec _ _ (hpush _ m0 _ X ?_)
                  refine ⟨h0, arenaArrVals arI vals ws1 wvec0 wstk0 ll ws0, R,
                    hmax_lt, hcap_lt, hwc_lt, hcur.symm ▸ hcv_le, hal_le, hwl0,
                    arenaArrLensOk harI_len hvals_len hws1_len hwv0 hws0 hll_len hws0',
                    by rw [show h0.cur_vars = old_cv from hcur, show h0.wlen = wl0 from rfl]
                       exact hbin0'.layout,
                    fun _ => by rw [h_ar_d3]; exact hbw1.2.1, fun hc2 => absurd hc2 (by decide),
                    hm0_arr, fun ok1 wl1 wu1 wvec1 wstk1 ws1_new m1 hp1 hm1 => ?_⟩
                  dsimp only at hp1 hm1
                  change (Eq ((arenaLoopHdr h wl1 wu1 nbL oomL).At hp) ⋆
                    ArrSet (arenaLoopHdr h wl1 wu1 nbL oomL) compactArenaArrs
                      (arenaArrVals arI vals ws1 wvec1 wstk1 ll ws1_new) ⋆
                    F hp (arenaLoopHdr h wl1 wu1 nbL oomL) ⋆ R) m1 at hm1
                  rw [arenaArrSet_loopHdr] at hm1
                  rw [h_ar_d4, h_ar_d3] at hp1
                  have hbin1 := compactArena_push_watch_bins_ok (h := h0) (inv := inv)
                    (F_cur := F_cur) (hncv := hcur.symm ▸ hncv_le) hl1_lt hl0_lt (by omega)
                    hkl_ent10 (hcur ▸ hbin0') hp1
                  have hbin1' : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wl1.toNat
                      wvec1 wstk1 := hcur.symm ▸ hbin1
                  have hwl1 := hp1.1
                  have hwv1 := hp1.2.1
                  have hws1_new_len := hp1.2.2.1
                  have hws1' := hp1.2.2.2.1
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hnsrc64, hnsrc_to]; omega
                    · ftactic =>
                        rename_i m' hm'
                        let h1 := arenaLoopHdr h wl1 wu1 nbL oomL
                        have hm1' : (Eq ((arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL).At hp) ⋆
                            ArrSet (arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL) compactArenaArrs
                              (arenaArrVals arI vals ws1 wvec1 wstk1 ll ws1_new) ⋆
                            F hp (arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL) ⋆ R) m' := by
                          rw [arenaLoopHdr_set_num_binary h wl1 wu1 nbL oomL (nbL + 1#64)] at hm'
                          have hm1_u := arena_frame_upd hF (h := h) (h1 := h1)
                            (h2 := arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL)
                            ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩ hm'
                          simpa only [arenaArrSet_loopHdr, sep_assoc] using hm1_u
                        exact ⟨by rw [hnsrc64, hnsrc_to]; omega,
                          by rw [hnsrc64, hnsrc_to]; omega,
                          by rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
                          arI, wvec1, wstk1, ws1_new, wl1, wu1, nbL + 1#64, oomL,
                          hwl1, harI_len, hwv1, hws1_new_len, hws1',
                          by rw [hnsrc64, hnsrc_to]; exact har_tailI,
                          hpreI, hbin1', hm1'⟩
                    · ftactic =>
                        refine ⟨wl1, wu1, wvec1, wstk1, ws1_new,
                          hwl1, hwv1, hws1_new_len, hws1', hbin1', ?_⟩
                        rw [arenaArrSet_loopHdr]; exact hm1
              · ftactic =>
                  refine ⟨wl0, wu0, wvec0, wstk0, ws0,
                    hwl0, hwv0, hws0, hws0', hbin0', ?_⟩
                  rw [arenaArrSet_loopHdr]; exact hm0

/-! ## 4. Kept-Clause Dispatch & Rewrite (`arenaKeepExpr`) -/

private theorem arena_keep_drop_eq {arI : List (BitVec 32)} {dst nsz : Nat}
    {h0 h2 hsz : BitVec 32} (har_len : dst + 3 + nsz ≤ arI.length) :
    let arW := ((arI.set dst h0).set (dst + 1) h2).set (dst + 2) hsz
    (arW.drop (dst + 3)).take nsz = (arI.drop (dst + 3)).take nsz := by
  intro arW
  have hlen : ((arW.drop (dst + 3)).take nsz).length =
      ((arI.drop (dst + 3)).take nsz).length := by
    simp [arW]
  refine List.ext_getElem hlen fun j h1 h2 => ?_
  simp only [List.length_take, List.length_drop, arW, List.length_set] at h1 h2
  rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (by simp [arW]; omega),
    ← List.getElem?_eq_getElem (by omega : dst + 3 + j < arI.length)]
  dsimp only [arW]
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega)]

/-- Framed WP proof for post-inner-loop clause retention/relocation (`arenaKeepExpr`). -/
public theorem kissat_compact_arena_keep {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv : BitVec 64} {inv : List (BitVec 32)} {vals : List (BitVec 8)}
    {ws1 ll ar_orig : List (BitVec 32)} {R : Mem 64 → Prop}
    {arL arI wvecL wstkL wsL : List (BitVec 32)} {wlL wuL nbL oomL : BitVec 64}
    {src dst fred irred redd nsrc : BitVec 64} {hdr old_sz new_sz : BitVec 32} {sat : Bool}
    {nsrc_nat : Nat} {mI : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hncv_le : ncv ≤ old_cv.toNat) (hd_le : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h.arena_len.toNat) (hsz3 : 3 ≤ old_sz.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hnsrc_bounds : src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧ nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat))
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc64 : nsrc = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_mem :
      nsrc_nat = h.arena_len.toNat ∨ nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (hng : (hdr &&& 0x00080000#32) = 0#32)
    (har_tail : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hbinL : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hns_le : new_sz.toNat ≤ old_sz.toNat) (harI_len : arI.length = h.arena_cap.toNat)
    (hpresI : ∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < h.arena_len.toNat → arI[k]? = arL[k]?)
    (hsatI : sat = false →
      let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
      (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
      (kept.map (· / 2)).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (kept.map (compactUnmapLit inv))))
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arI vals ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hJ1 : ∀ (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (mE : Mem 64),
      (xs.2.1.toNat ≤ h.arena_len.toNat ∧
        (xs.2.2.2.2.2.1 = 0#64 ∨ xs.2.2.2.2.2.1 = 2#64 ∨ xs.2.2.2.2.2.1 = 3#64) ∧
        (xs.2.2.2.2.2.1 = 2#64 → F0.Unsat) ∧
        ∃ (arE wvecE wstkE wsE : List (BitVec 32)) (wlE wuE nbE oomE : BitVec 64),
          wlE.toNat ≤ h.wcap.toNat ∧ arE.length = h.arena_cap.toNat ∧
          wvecE.length = 4 * h.max_vars.toNat ∧ wstkE.length = h.wcap.toNat ∧
          wsE.length = 2 * h.max_vars.toNat ∧ (xs.2.2.2.2.2.1 = 3#64 → oomE = 1#64) ∧
          CompactArenaPrefix ncv inv F_cur arE xs.2.1.toNat ∧
          CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlE.toNat wvecE wstkE ∧
          (Eq ((arenaLoopHdr h wlE wuE nbE oomE).At hp) ⋆
            ArrSet (arenaLoopHdr h wlE wuE nbE oomE) compactArenaArrs
              (arenaArrVals arE vals ws1 wvecE wstkE ll wsE) ⋆
            F hp (arenaLoopHdr h wlE wuE nbE oomE) ⋆ R) mE) → J1 xs mE)
    (hLoopL : ∀ (xs : Tup Val [i64, i64, i64, i64, i64]) (m' : Mem 64),
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - src.toNat →
      (xs.2.1.toNat ≤ xs.1.toNat ∧ xs.1.toNat ≤ h.arena_len.toNat ∧
        (xs.1.toNat = h.arena_len.toNat ∨
          xs.1.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat) ∧
        ∃ (arL' wvecL' wstkL' wsL' : List (BitVec 32)) (wlL' wuL' nbL' oomL' : BitVec 64),
          wlL'.toNat ≤ h.wcap.toNat ∧ arL'.length = h.arena_cap.toNat ∧
          wvecL'.length = 4 * h.max_vars.toNat ∧ wstkL'.length = h.wcap.toNat ∧
          wsL'.length = 2 * h.max_vars.toNat ∧
          (∀ j, xs.1.toNat ≤ j → j < h.arena_len.toNat → arL'[j]? = ar_orig[j]?) ∧
          CompactArenaPrefix ncv inv F_cur arL' xs.2.1.toNat ∧
          CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL'.toNat wvecL' wstkL' ∧
          (Eq ((arenaLoopHdr h wlL' wuL' nbL' oomL').At hp) ⋆
            ArrSet (arenaLoopHdr h wlL' wuL' nbL' oomL') compactArenaArrs
              (arenaArrVals arL' vals ws1 wvecL' wstkL' ll wsL') ⋆
            F hp (arenaLoopHdr h wlL' wuL' nbL' oomL') ⋆ R) m') → Jl xs m') :
    wp Γ Q X (arenaKeepExpr Val Cont hp src dst fred irred redd nsrc h.arena hdr sat new_sz J1 Jl)
      mI := by
  obtain ⟨hnsrc1, hnsrc2, hnsrc3⟩ := hnsrc_bounds
  have hmx := hmax_lt; have hac := hcap_lt; have hwc := hwc_lt
  unfold dimacsBound at hmx hac hwc
  have hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat :=
    compactArenaPrefix_congr hpreL (by omega) fun i hi => hpresI i (Or.inl hi) (by omega)
  have har_tailI : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arI[j]? = ar_orig[j]? :=
    fun j hj1 hj2 => (hpresI j (Or.inr (by omega)) hj2).trans (har_tail j (by omega) hj2)
  unfold arenaKeepExpr
  sym =>
    fstep
    · ftactic =>
        exact hLoopL (nsrc, dst, fred, irred, redd, ()) mI
          (by dsimp only; rw [hnsrc64, hnsrc_to]; omega)
          ⟨by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
           by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
           by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
           arI, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len, hwv_len, hws_len,
           hwsL_len, by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailI, hpreI, hbinL, hmI⟩
    · ftactic =>
        have hsat_f : sat = false := hc
        clear hc
        obtain ⟨hkl_lt, hkl_nd, hkl_ent⟩ := hsatI hsat_f
        sym =>
          fstep; fstep
          · ftactic =>
              have hns0 : new_sz.toNat = 0 := by
                have heq : new_sz = 0#32 := hc
                simp [heq]
              have hnil : ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat = [] := by
                simp [hns0]
              rw [hnil, List.map_nil] at hkl_ent
              have hunsat : F0.Unsat := hext_u.2 (unsat_of_entails_nil hkl_ent)
              have h2ne3 : (2#64 : BitVec 64) ≠ 3#64 := by decide
              exact hJ1 (src, dst, fred, irred, redd, 2#64, ()) mI
                ⟨by dsimp only; omega, Or.inr (Or.inl rfl), fun _ => hunsat,
                 arI, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len, hwv_len, hws_len,
                 hwsL_len, fun h2 => absurd h2 h2ne3, hpreI, hbinL, hmI⟩
          · ftactic =>
              sym =>
                fstep; fstep
                · ftactic =>
                    exact hLoopL (nsrc, dst, fred, irred, redd, ()) mI
                      (by dsimp only; rw [hnsrc64, hnsrc_to]; omega)
                      ⟨by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
                       by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
                       by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
                       arI, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len, hwv_len,
                       hws_len, hwsL_len,
                       by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailI,
                       hpreI, hbinL, hmI⟩
                · ftactic =>
                    sym =>
                      fstep; fstep
                      · ftactic =>
                          have hns2 : new_sz.toNat = 2 := by
                            have heq : new_sz = 2#32 := hc
                            simp [heq]
                          exact kissat_compact_arena_keep_bin hF hpush hmax_lt hcap_lt hwc_lt
                            hcur hcv_le hal_le hwl_le harI_len har0_len hvals_len hws1_len
                            hwv_len hws_len hll_len hwsL_len hncv_le hd_le hfit_src
                            ⟨hnsrc1, hnsrc2, hnsrc3⟩ hnsrc_to hnsrc64 hnsrc_mem har_tailI hpreI
                            hbinL hns2 hns_le hkl_lt hkl_ent hmI hJ1 hLoopL
                      · ftactic =>
              have hne0 : new_sz ≠ 0#32 := by assumption
              have hne1 : new_sz ≠ 1#32 := by assumption
              have hne2 : new_sz ≠ 2#32 := by assumption
              have hns3 : 3 ≤ new_sz.toNat := by
                have h0 : new_sz.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
                have h1 : new_sz.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
                have h2 : new_sz.toNat ≠ 2 := fun h => hne2 (BitVec.eq_of_toNat_eq h)
                omega
              have hd_lt_cap : dst.toNat + 3 + new_sz.toNat ≤ h.arena_len.toNat := by omega
              have hd1_nat : (dst + 1#64).toNat = dst.toNat + 1 := bv64_add1_toNat (by omega)
              have hd2_nat : (dst + 2#64).toNat = dst.toNat + 2 := bv64_add2_toNat (by omega)
              have hd3_eq : (dst + 3#64 + new_sz.setWidth 64).toNat =
                  dst.toNat + 3 + new_sz.toNat := bv64_add3_zext_toNat (by omega)
              have hd0_m4 : (dst * 4#64).toNat / 4 = dst.toNat := arena_bv64_mul4_eq (by omega)
              have hd1_m4 : ((dst + 1#64) * 4#64).toNat / 4 = dst.toNat + 1 :=
                (arena_bv64_mul4_eq (by rw [hd1_nat]; omega)).trans hd1_nat
              have hd2_m4 : ((dst + 2#64) * 4#64).toNat / 4 = dst.toNat + 2 :=
                (arena_bv64_mul4_eq (by rw [hd2_nat]; omega)).trans hd2_nat
              let arW :=
                ((arI.set dst.toNat (hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))).set
                  (dst.toNat + 1) 2#32).set (dst.toNat + 2) new_sz
              have hclear := bv32_clear_shrk_rsn hdr hng
              have hdrop_eq := arena_keep_drop_eq (arI := arI) (dst := dst.toNat)
                (nsz := new_sz.toNat) (h0 := hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))
                (h2 := 2#32) (hsz := new_sz) (by omega)
              have hpreW :
                  CompactArenaPrefix ncv inv F_cur arW (dst.toNat + 3 + new_sz.toNat) := by
                apply compactArenaPrefix_append hpreI hns3 (by simp [arW, harI_len]; omega)
                · intro j hj; dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega)]
                · dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_self (by omega), Option.getD_some]; exact hclear.1
                · dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_self (by omega), Option.getD_some]; exact hclear.2
                · dsimp only [arW]
                  rw [List.getElem?_set_self (by simp [harI_len]; omega), Option.getD_some]
                · intro j hj; dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega)]
                  exact hkl_lt j hj
                · rw [hdrop_eq]; exact hkl_nd
                · rw [hdrop_eq]; exact hkl_ent
              have har_tailW :
                  ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arW[j]? = ar_orig[j]? :=
                fun j hj1 hj2 => by
                  dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega)]
                  exact har_tailI j hj1 hj2
              have harW_len : arW.length = h.arena_cap.toNat := by simp [arW, harI_len]
              rw [arenaArrSet_loopHdr] at hmI
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m1 pk1 heq1 _ _ m2 pk2 heq2 _ _ mW arW_raw heq3 _ hmW0
                  have harW_eq : arW_raw = arW := by
                    rw [heq3, heq2, heq1]; dsimp only [arW]; rw [hd0_m4, hd1_m4, hd2_m4]; rfl
                  rw [harW_eq] at hmW0
                  refine wp_join_group (ts := [i64, i64, i64])
                    (fun xs mW' =>
                      (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
                        array (t := i32) h.arena arW ⋆ array (t := i8) h.values vals ⋆
                        array (t := i32) h.work_stk1 ws1 ⋆
                        array (t := i32) h.watch_vec wvecL ⋆
                        array (t := i32) h.watch_stk wstkL ⋆
                        array (t := i32) h.last_learned ll ⋆
                        array (t := i32) h.wsort wsL ⋆
                        F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mW') ?_ ?_
                  · rintro _ ⟨f, i, r, ⟨⟩⟩ mW' hmW
                    have hmW' : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
                        ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
                          (arenaArrVals arW vals ws1 wvecL wstkL ll wsL) ⋆
                        F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mW' := by
                      simpa only [arenaArrSet_loopHdr, sep_assoc] using hmW
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hnsrc64, hnsrc_to]; omega
                      · ftactic =>
                          exact ⟨by erw [hd3_eq]; rw [hnsrc64, hnsrc_to]; omega,
                            by rw [hnsrc64, hnsrc_to]; omega,
                            by rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
                            arW, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harW_len,
                            hwv_len, hws_len, hwsL_len,
                            by rw [hnsrc64, hnsrc_to]; exact har_tailW,
                            by erw [hd3_eq]; exact hpreW, hbinL, hmW'⟩
                  · intro Js hJs
                    sym =>
                      fsteps
                      · ftactic => simpa only [sep_assoc] using hmW0
                      · ftactic => simpa only [sep_assoc] using hmW0
                      · ftactic => simpa only [sep_assoc] using hmW0

/-! ## 5. Inner Literal Remapping & Filtering Loop (`arenaInnerExpr`) -/

private theorem arena_inner_post_step {arI arI' : List (BitVec 32)} {dst i new_sz ncv : Nat}
    {old_cv : Nat} {inv : List (BitVec 32)} {F_cur : List (List Nat)}
    {olits : List Nat} {lnew lit : BitVec 32}
    (harI_len : dst + 3 + new_sz < arI.length)
    (harI' : arI' = arI.set (dst + 3 + new_sz) lnew)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (hjl : ∀ j < new_sz, (arI[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hndK : ((((arI.drop (dst + 3)).take new_sz).map BitVec.toNat).map (· / 2)).Nodup)
    (hcovK : ∀ x ∈ ((arI.drop (dst + 3)).take new_sz).map BitVec.toNat,
      x / 2 < ncv ∧ (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i).map (· / 2))
    (hsubK : ∀ l ∈ olits.take i,
      l ∈ (((arI.drop (dst + 3)).take new_sz).map BitVec.toNat).map (compactUnmapLit inv) ∨
      (l < 2 * old_cv ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])))
    (hlnew_lt : lnew.toNat < 2 * ncv)
    (hinv_new : (inv[lnew.toNat / 2]?.getD 0#32).toNat = lit.toNat / 2)
    (hum_new : compactUnmapLit inv lnew.toNat = lit.toNat)
    (hinv_inj : ∀ {n1 n2}, n1 < ncv → n2 < ncv →
      (inv[n1]?.getD 0#32).toNat = (inv[n2]?.getD 0#32).toNat → n1 = n2) :
    let kept' := ((arI'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat
    (∀ j < new_sz + 1, (arI'[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
    (kept'.map (· / 2)).Nodup ∧
    (∀ x ∈ kept', x / 2 < ncv ∧ (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take (i + 1)).map (· / 2)) ∧
    ∀ l ∈ olits.take (i + 1), l ∈ kept'.map (compactUnmapLit inv) ∨
      (l < 2 * old_cv ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) := by
  intro kept'
  have hkept' :
      kept' = ((arI.drop (dst + 3)).take new_sz).map BitVec.toNat ++ [lnew.toNat] := by
    dsimp only [kept']
    have hlen_pre : (arI'.drop (dst + 3)).take new_sz = (arI.drop (dst + 3)).take new_sz := by
      refine List.ext_getElem (by simp [harI']) fun j hj _ => ?_
      simp only [List.length_take, List.length_drop, harI', List.length_set] at hj
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (by simp [harI']; omega),
        ← List.getElem?_eq_getElem (by omega : dst + 3 + j < arI.length), harI',
        List.getElem?_set_ne (by omega)]
    have hdt := drop_take_succ (xs := arI') (off := dst + 3) (n := new_sz) (by simp [harI']; omega)
    rw [hdt, hlen_pre, List.map_append, List.map_singleton]
    congr 2
    have harI'_len : dst + 3 + new_sz < arI'.length := by simp [harI']; exact harI_len
    have hset : arI'[dst + 3 + new_sz]'harI'_len = lnew := by
      simp only [harI']; exact List.getElem_set_self _
    exact congrArg BitVec.toNat hset
  refine ⟨fun j hj => ?_, ?_, fun x hx => ?_, fun l hl => ?_⟩
  · by_cases hjn : j = new_sz
    · subst hjn; rw [harI', List.getElem?_set_self (by omega), Option.getD_some]; exact hlnew_lt
    · rw [harI', List.getElem?_set_ne (by omega)]; exact hjl j (by omega)
  · rw [hkept']
    refine nodup_unmap_kept (fun x hx => (hcovK x hx).1) hndK (by omega) hinv_new
      (fun hn1 hn2 heq => hinv_inj hn1 hn2 heq) ?_
    intro hmem_in
    rw [List.mem_map] at hmem_in; obtain ⟨x, hx, hxe⟩ := hmem_in
    have hxo := (hcovK x hx).2
    rw [hxe, List.mem_map] at hxo; obtain ⟨y, hy, hye⟩ := hxo
    have hnd_take : ((olits.take (i + 1)).map (· / 2)).Nodup :=
      List.Pairwise.sublist (List.Sublist.map _ (List.take_sublist _ _)) hol_nd
    rw [htake_succ, List.map_append, List.map_singleton, List.nodup_append] at hnd_take
    exact hnd_take.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_singleton.mpr rfl) hye
  · rw [hkept', List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨h1, h2⟩ := hcovK x hx
      refine ⟨h1, ?_⟩
      rw [htake_succ, List.map_append]; exact List.mem_append_left _ h2
    · refine ⟨by omega, ?_⟩
      rw [hinv_new, htake_succ, List.map_append, List.map_singleton]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · rcases hsubK l hl with hin | hunit
      · rw [hkept', List.map_append]; exact Or.inl (List.mem_append_left _ hin)
      · exact Or.inr hunit
    · left; rw [hkept', List.map_append, List.map_singleton]
      exact List.mem_append_right _ (List.mem_singleton.mpr hum_new.symm)

private structure InnerSt (old_sz_n : Nat) where
  new_sz : BitVec 32
  i : BitVec 32
  hi_le : i.toNat ≤ old_sz_n
  hns_le : new_sz.toNat ≤ i.toNat

/-- Framed WP proof for literal remapping & satisfied/falsified filtering (`arenaInnerExpr`). -/
public theorem kissat_compact_arena_inner {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {Ji : Cont [.bool, i32, i32]} {F_cur : List (List Nat)} {ncv : Nat}
    {hp : BitVec 64} {h : FullHdr} {old_cv nlits src dst : BitVec 64}
    {inv ws1 wvecL wstkL ll wsL arL ar_orig : List (BitVec 32)}
    {vals : List (BitVec 8)} {wlL wuL nbL oomL : BitVec 64} {R : Mem 64 → Prop}
    {old_sz : BitVec 32} {olits : List Nat} {mL : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (harL_len : arL.length = h.arena_cap.toNat) (har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hfent : ∀ l < 2 * old_cv.toNat, vals[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hd_le : dst.toNat ≤ src.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hol_len : olits.length = old_sz.toNat)
    (hol_mem : ∀ j < old_sz.toNat,
      olits[j]? = (ar_orig[src.toNat + 3 + j]?).map BitVec.toNat)
    (hol_lt : ∀ l ∈ olits, l < 2 * old_cv.toNat)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (hent_ol : (cnfOfClauses F_cur).EntailsClause (cnfClause olits))
    (har_tail_inner : ∀ j, src.toNat + 3 ≤ j → j < src.toNat + 3 + old_sz.toNat →
      arL[j]? = ar_orig[j]?)
    (hmL : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      array (t := i32) h.arena arL ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mL)
    (hJi : ∀ (xs : Tup Val [.bool, i32, i32]) (mI : Mem 64),
      (xs.2.1.toNat ≤ old_sz.toNat ∧
        ∃ arI : List (BitVec 32), arI.length = h.arena_cap.toNat ∧
          (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + xs.2.1.toNat ≤ k) →
            k < h.arena_len.toNat → arI[k]? = arL[k]?) ∧
          (xs.1 = false →
            let kept := ((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat
            (∀ j < xs.2.1.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
            (kept.map (· / 2)).Nodup ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause (kept.map (compactUnmapLit inv)))) ∧
          (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
            array (t := i32) h.arena arI ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
            array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
            array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI) →
      Ji xs mI) :
    wp Γ Q X
      (arenaInnerExpr Val Cont src dst nlits h.arena h.values h.work_stk1 old_sz Ji) mL := by
  have hmx := hmax_lt; have hac := hcap_lt
  unfold dimacsBound at hmx hac
  unfold arenaInnerExpr
  let hL := arenaLoopHdr h wlL wuL nbL oomL
  let Inv : InnerSt old_sz.toNat → Mem 64 → Prop := fun st mI =>
    ∃ arI : List (BitVec 32), arI.length = h.arena_cap.toNat ∧
      (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + st.new_sz.toNat ≤ k) →
        k < h.arena_len.toNat → arI[k]? = arL[k]?) ∧
      (let kept := ((arI.drop (dst.toNat + 3)).take st.new_sz.toNat).map BitVec.toNat
       (∀ j < st.new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
       (kept.map (· / 2)).Nodup ∧
       (∀ x ∈ kept, x / 2 < ncv ∧
         (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take st.i.toNat).map (· / 2)) ∧
       ∀ l ∈ olits.take st.i.toNat, l ∈ kept.map (compactUnmapLit inv) ∨
         (l < 2 * old_cv.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) ∧
      (Eq (hL.At hp) ⋆ array (t := i32) h.arena arI ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
        array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
        array (t := i32) h.wsort wsL ⋆ F hp hL ⋆ R) mI
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (fun st : InnerSt old_sz.toNat => (st.new_sz, st.i, ()))
        (fun st => old_sz.toNat - st.i.toNat) Inv (fun Ji' hLoopI => ?_) ?_
      · sym =>
          fsteps
          ftactic =>
            refine hLoopI ⟨0#32, 0#32, Nat.zero_le _, Nat.zero_le _⟩ mL
              ⟨arL, harL_len, fun _ _ _ => rfl, ?_, hmL⟩
            have hz0 : (0#32 : BitVec 32).toNat = 0 := rfl
            refine ⟨fun j hj => by rw [hz0] at hj; exact absurd hj (Nat.not_lt_zero j),
              ?_, ?_, ?_⟩
            · dsimp only; rw [hz0, List.take_zero]; exact List.nodup_nil
            · dsimp only; rw [hz0, List.take_zero, List.map_nil]
              exact fun _ hx => by cases hx
            · rw [hz0, List.take_zero]; exact fun _ hl => by cases hl
      · rintro Ji' stI mI ⟨arI, harI_len, hpresI, hsatI, hmI⟩ hLoopI
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : stI.i.toNat < old_sz.toNat := hc
              have hst_ns := stI.hns_le
              have hst_hi := stI.hi_le
              have hsi_eq : (src + 3#64 + stI.i.setWidth 64).toNat =
                  src.toNat + 3 + stI.i.toNat := bv64_add3_zext_toNat (by omega)
              have hsi_m4 : ((src + 3#64 + stI.i.setWidth 64) * 4#64).toNat / 4 =
                  src.toNat + 3 + stI.i.toNat :=
                (arena_bv64_mul4_eq (by rw [hsi_eq]; omega)).trans hsi_eq
              have hsi_lt : src.toNat + 3 + stI.i.toNat < arI.length := by omega
              have hsi_ar : arI[src.toNat + 3 + stI.i.toNat]? =
                  ar_orig[src.toNat + 3 + stI.i.toNat]? :=
                (hpresI _ (Or.inr (by omega)) (by omega)).trans
                  (har_tail_inner _ (by omega) (by omega))
              let lit := arI[src.toNat + 3 + stI.i.toNat]'hsi_lt
              have hlit_mem : lit.toNat ∈ olits := by
                have hm' := hol_mem stI.i.toNat hi_lt
                rw [← hsi_ar, List.getElem?_eq_getElem hsi_lt, Option.map_some,
                  List.getElem?_eq_getElem (by rw [hol_len]; exact hi_lt)] at hm'
                exact (Option.some.inj hm') ▸ List.getElem_mem (by rw [hol_len]; exact hi_lt)
              have hlit_eq_ol : olits[stI.i.toNat]? = some lit.toNat := by
                have hm' := hol_mem stI.i.toNat hi_lt
                rwa [← hsi_ar, List.getElem?_eq_getElem hsi_lt, Option.map_some] at hm'
              have hlit_lt_cv : lit.toNat < 2 * old_cv.toNat := hol_lt lit.toNat hlit_mem
              have htake_succ : olits.take (stI.i.toNat + 1) =
                  olits.take stI.i.toNat ++ [lit.toNat] := by
                rw [List.take_add_one, hlit_eq_ol, Option.toList_some]
              have h_ar_eq : ∀ {a b} (ha : a < arI.length) (hb : b < arI.length),
                  a = b → arI[a]'ha = arI[b]'hb := by rintro _ _ _ _ rfl; rfl
              have h_lit_eq : arI[((src + 3#64 + stI.i.setWidth 64) * 4#64).toNat / 4]'(by
                  rw [hsi_m4]; exact hsi_lt) = lit := h_ar_eq _ hsi_lt hsi_m4
              have hi1_val : (stI.i + 1#32).toNat = stI.i.toNat + 1 := bv32_add1_toNat (by omega)
              sym =>
                fsteps_nogrp
                ftactic =>
                  let PostJ := fun (xs : Tup Val [.bool, i32]) (mJ : Mem 64) =>
                    ∃ hns : xs.2.1.toNat ≤ stI.i.toNat + 1,
                      Inv ⟨xs.2.1, stI.i + 1#32, by rw [hi1_val]; omega,
                        by rw [hi1_val]; exact hns⟩ mJ
                  refine wp_join_group (ts := [.bool, i32]) PostJ ?_ ?_
                  · rintro _ ⟨_, new_sz', ⟨⟩⟩ mJ ⟨hns', hinv'⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hLoopI ⟨new_sz', stI.i + 1#32, by rw [hi1_val]; omega,
                          by rw [hi1_val]; exact hns'⟩ mJ (by dsimp only; rw [hi1_val]; omega) hinv'
                  · intro Js_3 hJs3
                    have hlit_lt64 : lit.toNat < 2 * old_cv.toNat := hlit_lt_cv
                    have hlit_vals : lit.toNat < vals.length := by omega
                    have hlit_z64 : (lit.setWidth 64).toNat = lit.toNat :=
                      bv32_setWidth64_toNat lit
                    have hlit_ws1 : (lit >>> (1 : Nat)).toNat < ws1.length := by
                      rw [bv32_shr1_toNat]; omega
                    have h_vals_eq :
                        ∀ {a b} (ha : a < vals.length) (hb : b < vals.length),
                          a = b → vals[a]'ha = vals[b]'hb := by
                      rintro _ _ _ _ rfl; rfl
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact ⟨Nat.le_trans hst_ns hst_hi, arI, harI_len, hpresI,
                            fun hf => Bool.noConfusion hf, hmI⟩
                      · ftactic =>
                          have hng0_raw := hc
                          refine wp_join_group (ts := [.bool, i32]) PostJ ?_ ?_
                          · rintro _ ⟨b4, nsz4, ⟨⟩⟩ mJ4 hmJ4
                            exact hJs3 (b4, nsz4, ()) mJ4 hmJ4
                          · intro Js_4 hJs4
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact ⟨Nat.le_trans hst_ns hst_hi, arI, harI_len, hpresI,
                                    fun hf => Bool.noConfusion hf, hmI⟩
                              · ftactic =>
                                  have hneq_raw := hc
                                  have hl4 : 4 * ((lit >>> (1 : Nat)).setWidth 64).toNat <
                                      2 ^ 64 := by
                                    rw [bv32_setWidth64_toNat, bv32_shr1_toNat]; omega
                                  have hmap_ne : ws1[lit.toNat / 2]? ≠ some 0xFFFFFFFF#32 :=
                                    fun heq => by
                                      rw [List.getElem?_eq_getElem
                                        (by omega : lit.toNat / 2 < ws1.length)] at heq
                                      have h_ws1_eq :
                                          ∀ {a b} (ha : a < ws1.length)
                                            (hb : b < ws1.length),
                                            a = b → ws1[a]'ha = ws1[b]'hb := by
                                        rintro _ _ _ _ rfl; rfl
                                      have hidx_e :
                                          (src.toNat + 3 + stI.i.toNat) % 2 ^ 64 *
                                            (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                          src.toNat + 3 + stI.i.toNat := by
                                        change (src.toNat + 3 + stI.i.toNat) % 2 ^ 64 *
                                          4 % 2 ^ 64 / 4 = _
                                        rw [Nat.mod_eq_of_lt (by omega),
                                          Nat.mod_eq_of_lt (by omega)]
                                        omega
                                      have hi_eq :
                                          ((arI[(src.toNat + 3 + stI.i.toNat) % 2 ^ 64 *
                                            (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                            rw [hidx_e]; exact hsi_lt)) >>> (1 : Nat)).toNat =
                                          lit.toNat / 2 := by
                                        erw [h_ar_eq _ hsi_lt hidx_e, bv32_shr1_toNat]
                                      have hneq :
                                          ws1[lit.toNat / 2]'(by omega) ≠ 0xFFFFFFFF#32 := by
                                        erw [← h_ws1_eq _ _ hi_eq]; exact hneq_raw
                                      exact hneq (Option.some.inj heq)
                                  rcases hbij.map_ok (lit.toNat / 2) (by omega) with
                                      hff | ⟨nv, hnv, _hz0, _hz1, hm_l, hi_l⟩
                                  · exact absurd hff hmap_ne
                                  · have hnv30 : nv < 2 ^ 30 := by omega
                                    have hpack := bv32_lit_pack hnv30 lit
                                    let lnew : BitVec 32 :=
                                      (BitVec.ofNat 32 nv <<< 1#32) ||| (lit &&& 1#32)
                                    have hns1_eq : (stI.new_sz + 1#32).toNat =
                                        stI.new_sz.toNat + 1 :=
                                      bv32_add1_toNat (by omega)
                                    have hd_eq :
                                        (dst + 3#64 + stI.new_sz.setWidth 64).toNat =
                                        dst.toNat + 3 + stI.new_sz.toNat :=
                                      bv64_add3_zext_toNat (by omega)
                                    have hd_m4 :
                                        ((dst + 3#64 + stI.new_sz.setWidth 64) *
                                          4#64).toNat / 4 =
                                        dst.toNat + 3 + stI.new_sz.toNat :=
                                      (arena_bv64_mul4_eq (by rw [hd_eq]; omega)).trans hd_eq
                                    have hd_lt :
                                        dst.toNat + 3 + stI.new_sz.toNat < arI.length := by
                                      omega
                                    let arI' :=
                                      arI.set (dst.toNat + 3 + stI.new_sz.toNat) lnew
                                    have hnv_idx :
                                        (((arI[((src + 3#64 +
                                          stI.i.setWidth 64) * 4#64).toNat / 4]'(by
                                          rw [hsi_m4]; exact hsi_lt)) >>>
                                          (1 : Nat)).setWidth 64 * 4#64).toNat / 4 =
                                        lit.toNat / 2 := by
                                      erw [h_lit_eq, arena_bv64_mul4_eq hl4,
                                        bv32_setWidth64_toNat, bv32_shr1_toNat]
                                    have hws1_nv :
                                        ws1[(arI[((src + 3#64 + stI.i.setWidth 64) *
                                          4#64).toNat / 4]'(by rw [hsi_m4]; exact hsi_lt) >>>
                                          (1 : Nat)).toNat]'(by
                                          erw [h_lit_eq, bv32_shr1_toNat]; omega) =
                                        BitVec.ofNat 32 nv := by
                                      apply Option.some.inj
                                      erw [← List.getElem?_eq_getElem, h_lit_eq, bv32_shr1_toNat,
                                        hm_l]
                                    sym =>
                                      fsteps
                                      ftactic =>
                                        rename_i arI_raw heq_ar _ hm'
                                        have har_eq' : arI_raw = arI' := by
                                          rw [heq_ar]; dsimp only [arI', lnew]
                                          rw [hd_m4, hws1_nv, h_lit_eq]; rfl
                                        obtain ⟨hjl, hndK, hcovK, hsubK⟩ := hsatI
                                        have hinv_new :
                                            (inv[lnew.toNat / 2]?.getD 0#32).toNat =
                                            lit.toNat / 2 := by
                                          rw [show lnew.toNat = 2 * nv + lit.toNat % 2
                                              from hpack,
                                            show (2 * nv + lit.toNat % 2) / 2 = nv by omega,
                                            hi_l, Option.getD_some,
                                            bv32_ofNat_toNat (by omega)]
                                        have hum_new :
                                            compactUnmapLit inv lnew.toNat = lit.toNat := by
                                          have h1 := compactUnmapLit_pair (inv := inv)
                                            (nv := nv) (ov := lit.toNat / 2)
                                            (p := lit.toNat % 2)
                                            (by rw [hi_l, Option.getD_some,
                                                  bv32_ofNat_toNat (by omega)])
                                            (Nat.mod_lt _ (by decide))
                                          rw [show lnew.toNat = 2 * nv + lit.toNat % 2
                                              from hpack, h1]
                                          omega
                                        have hlnew_lt : lnew.toNat < 2 * ncv := by
                                          rw [show lnew.toNat = 2 * nv + lit.toNat % 2
                                              from hpack]
                                          omega
                                        have hpost := arena_inner_post_step hd_lt rfl
                                          hol_nd htake_succ hjl hndK hcovK hsubK
                                          hlnew_lt hinv_new hum_new
                                          (fun h1 h2 heq =>
                                            compactBijOk_inv_inj hbij h1 h2 heq)
                                        have hns1' : (stI.new_sz + 1).toNat =
                                            stI.new_sz.toNat + 1 := hns1_eq
                                        refine ⟨by dsimp only; rw [hns1']
                                                   exact Nat.succ_le_succ stI.hns_le,
                                          arI', by simp [arI', harI_len],
                                          fun k hk hk_al => ?_, ?_, ?_⟩
                                        · dsimp only [arI']
                                          rw [List.getElem?_set_ne
                                            (by dsimp only at hk; rw [hns1'] at hk; omega)]
                                          exact hpresI k (hk.elim Or.inl
                                            fun h2 => Or.inr (by
                                              dsimp only at h2; rw [hns1'] at h2; omega)) hk_al
                                        · dsimp only; rw [hns1', hi1_val]; exact hpost
                                        · rw [← har_eq']
                                          simpa only [Std.ExtHashMap.sep_assoc] using hm'
                              · ftactic =>
                                  have hne0_raw := hc
                                  have hidx_e :
                                      (src.toNat + 3 + stI.i.toNat) % 2 ^ 64 *
                                        (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                      src.toNat + 3 + stI.i.toNat := by
                                    change (src.toNat + 3 + stI.i.toNat) % 2 ^ 64 * 4 % 2 ^ 64 / 4 =
                                      _
                                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                    omega
                                  have h_lit_raw :
                                      arI[(src.toNat + 3 + stI.i.toNat) % 2 ^ 64 *
                                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_e]; exact hsi_lt) =
                                      lit := h_ar_eq _ hsi_lt hidx_e
                                  have hlv_dom := hdom lit.toNat hlit_lt_cv
                                  have hlv_ff : vals[lit.toNat]?.getD 0#8 = 0xFF#8 := by
                                    have hne0 :
                                        (vals[lit.toNat]'hlit_vals).signExtend 32 ≠ 0#32 := by
                                      erw [← h_vals_eq _ hlit_vals
                                        (congrArg BitVec.toNat h_lit_raw)]
                                      exact hne0_raw
                                    have hng0 :
                                        (0#32).slt ((vals[lit.toNat]'hlit_vals).signExtend 32) =
                                        false := by
                                      erw [← h_vals_eq _ hlit_vals
                                        (congrArg BitVec.toNat h_lit_raw)]
                                      exact hng0_raw
                                    rw [List.getElem?_eq_getElem hlit_vals, Option.getD_some]
                                      at hlv_dom ⊢
                                    rcases hlv_dom with h0 | h1 | hff
                                    · exact absurd (by simp [h0]) hne0
                                    · exact absurd hng0 (by simp [h1])
                                    · exact hff
                                  have hent_neg : (cnfOfClauses F_cur).EntailsClause
                                      (cnfClause [lit.toNat ^^^ 1]) :=
                                    hfent lit.toNat hlit_lt_cv hlv_ff
                                  obtain ⟨hjl, hndK, hcovK, hsubK⟩ := hsatI
                                  refine ⟨by dsimp only; omega, arI, harI_len, hpresI, ?_, hmI⟩
                                  dsimp only; rw [hi1_val, htake_succ]
                                  refine ⟨hjl, hndK, fun x hx => ?_, fun l hl => ?_⟩
                                  · obtain ⟨h1, h2⟩ := hcovK x hx
                                    refine ⟨h1, ?_⟩
                                    rw [List.map_append]
                                    exact List.mem_append_left _ h2
                                  · rw [List.mem_append, List.mem_singleton] at hl
                                    rcases hl with hl | rfl
                                    · exact hsubK l hl
                                    · exact Or.inr ⟨hlit_lt_cv, hent_neg⟩
          · ftactic =>
              have hi_lt_le := stI.hi_le
              have hi_eq : stI.i.toNat = old_sz.toNat := by
                have h1 : ¬ stI.i.toNat < old_sz.toNat := by
                  simpa [BitVec.lt_def] using hc
                omega
              clear hLoopI Ji'
              sym =>
                fsteps
                ftactic =>
                  refine ⟨Nat.le_trans stI.hns_le (Nat.le_of_eq hi_eq), arI, harI_len, hpresI,
                    fun _ => ?_, hmI⟩
                  obtain ⟨hjl, hndK, _, hsubK⟩ := hsatI
                  have htake_all : olits.take stI.i.toNat = olits := by
                    rw [hi_eq, ← hol_len]; exact List.take_length
                  rw [htake_all] at hsubK
                  refine ⟨hjl, hndK, compactArena_entails_kept hent_ol fun l hl => ?_⟩
                  rcases hsubK l hl with hin | ⟨_, hunit⟩
                  · exact Or.inl hin
                  · exact Or.inr hunit

end LeanQbe.T.Examples.Kissat.Proofs.Compact
