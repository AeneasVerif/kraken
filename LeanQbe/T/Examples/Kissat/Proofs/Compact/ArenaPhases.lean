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
import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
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
open LeanQbe.T.FC hiding bv32_shr1_toNat
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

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

/-- `ArrVals` bundle populated on the `9` fields in `compactArenaArrs`. -/
@[expose] public def arenaArrVals (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) : ArrVals :=
  { ArrVals.empty with
    arena := ar, values := vals, level := lvl, reason := rsns,
    work_stk1 := ws1, watch_vec := wvec, watch_stk := wstk, last_learned := ll, wsort := ws }

public theorem arenaArrSet_eq {h : FullHdr} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} :
    ArrSet h compactArenaArrs (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) =
    (array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort ws) := by
  simp only [compactArenaArrs, arenaArrVals, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public theorem arenaArrSet_loopHdr {h : FullHdr} {wl wu nb oom : BitVec 64}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} :
    ArrSet (arenaLoopHdr h wl wu nb oom) compactArenaArrs
      (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) =
    (array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort ws) := by
  rw [arenaArrSet_eq]; rfl

public theorem arenaArrLensOk {h : FullHdr} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)}
    (har : ar.length = h.arena_cap.toNat) (hvals : vals.length = 2 * h.max_vars.toNat)
    (hlvl : lvl.length = h.max_vars.toNat) (hrsns : rsns.length = h.max_vars.toNat)
    (hws1 : ws1.length = 2 * h.max_vars.toNat) (hwvec : wvec.length = 4 * h.max_vars.toNat)
    (hwstk : wstk.length = h.wcap.toNat) (hll : ll.length = 16)
    (hws : ws.length = 2 * h.max_vars.toNat) :
    ArrLensOk h compactArenaArrs (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) :=
  fun a ha => by
  cases a with
  | arena => exact har
  | values => exact hvals
  | level => exact hlvl
  | reason => exact hrsns
  | work_stk1 => exact hws1
  | watch_vec => exact hwvec
  | watch_stk => exact hwstk
  | last_learned => exact hll
  | wsort => exact hws
  | _ => exact absurd ha (by decide)

public theorem arena_frame_upd {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactFrameOk F) {hp : BitVec 64} {h h1 h2 : FullHdr} (hrel : CompactFrameRel h1 h2)
    {ar lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h2.toBytes.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.last_learned ll ⋆
      (array (t := i32) h.wsort ws ⋆ (F hp h1 ⋆ R))))))))))) m) :
    (Eq (h2.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.last_learned ll ⋆
      (array (t := i32) h.wsort ws ⋆ (F hp h2 ⋆ R))))))))))) m :=
  sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
      sep_mono_r (fun _ => sep_mono_r (fun _ =>
        sep_mono (fun y hy => hF hp h1 h2 y hrel hy))))))))))) hm

public theorem arena_bv64_mul4_eq {x : BitVec 64} (h : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat / 4 = x.toNat := by grind

/-! ## 2. Extracted Sub-Expressions of `Src.Compact.kissat_compact_arena_body` -/

@[expose] public def arenaKeepBinExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (h src dst fred irred redd nsrc arP rsnsP : Val i64)
    (forced_v other_old : Val i32)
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
   (Expr.group (sig := [[]]) (fun _Js =>
    Blocks.cons (fun _p_42 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 504, ())⟩ fun p_43 =>
    Expr.load i64 (Arg.var p_43.fst) fun ld =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var ld, Arg.imm 1, ())⟩ fun p_44 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 504, ())⟩ fun p =>
    Expr.store (Arg.var p_44.fst) (Arg.var p.fst)
    (Expr.jump Jl (Arg.var nsrc, Arg.var dst, Arg.var fred, Arg.var irred, Arg.var redd, ())))
      Blocks.nil) fun Js =>
    Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
      (Arg.var forced_v, Arg.imm 4294967295, ())⟩ fun p =>
    Expr.jnz (Arg.var p.fst)
    (Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
       (Arg.var other_old, Arg.imm 4294967295, ())⟩ fun p =>
     Expr.jnz (Arg.var p.fst)
     (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var forced_v, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var rsnsP, Arg.var p.fst, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.and i32, (Arg.var other_old, Arg.imm 2147483647, ())⟩ fun p_42 =>
      Expr.let_ ⟨OpCode.or i32, (Arg.var p_42.fst, Arg.imm 2147483648, ())⟩ fun p_43 =>
      Expr.store (Arg.var p_43.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
     (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ()))
   (Expr.jump Js.fst ()))
  (Expr.jump Js.fst ())

@[expose] public def arenaKeepExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (h src dst fred irred redd nsrc arP rsnsP : Val i64) (hdr : Val i32)
    (sat : Val .bool) (new_sz forced_v other_old : Val i32)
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
     (arenaKeepBinExpr Val Cont h src dst fred irred redd nsrc arP rsnsP forced_v other_old J1 Jl)
     (Expr.group (sig := [[]]) (fun _Js =>
      Blocks.cons (fun _p =>
      Expr.let_ ⟨OpCode.mul i64, (Arg.var dst, Arg.imm 4, ())⟩ fun p =>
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
          Expr.jump Js.fst
            (Arg.var fred, Arg.var p.fst, Arg.var redd, ())))))) Blocks.nil) fun Js =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
        (Arg.var forced_v, Arg.imm 4294967295, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
      (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var forced_v, ())⟩ fun p =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var rsnsP, Arg.var p.fst, ())⟩ fun p =>
       Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var dst, ())⟩ fun p_30 =>
       Expr.store (Arg.var p_30.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
      (Expr.jump Js.fst ())))))

@[expose] public def arenaInnerExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (src dst nlits arP valsP lvlP rsnsP mapP : Val i64) (old_sz hdr : Val i32)
    (Ji : Cont [.bool, i32, i32, i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32, i32, i32]]) (fun Js_2 =>
  Blocks.cons (fun p =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
    (Arg.var p.snd.snd.snd.fst, Arg.var old_sz, ())⟩ fun p_26 =>
  Expr.jnz (Arg.var p_26.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var src, Arg.imm 3, ())⟩ fun p_27 =>
   Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.snd.snd.snd.fst, ())⟩ fun p_28 =>
   Expr.let_ ⟨OpCode.add i64, (Arg.var p_27.fst, Arg.var p_28.fst, ())⟩ fun p_29 =>
   Expr.let_ ⟨OpCode.mul i64, (Arg.var p_29.fst, Arg.imm 4, ())⟩ fun p_30 =>
   Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_30.fst, ())⟩ fun p_31 =>
   Expr.load i32 (Arg.var p_31.fst) fun ld_6 =>
   Expr.group (sig := [[.bool, i32, i32, i32, i32]]) (fun _Js =>
   Blocks.cons (fun p_32 =>
   Expr.let_ ⟨OpCode.add i32, (Arg.var p_32.snd.snd.snd.snd.fst, Arg.imm 1, ())⟩ fun p =>
   Expr.jump Js_2.fst (Arg.var p_32.snd.fst, Arg.var p_32.snd.snd.fst,
     Arg.var p_32.snd.snd.snd.fst, Arg.var p.fst, ())) Blocks.nil) fun Js_3 =>
   Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_6, ())⟩ fun p_32 =>
   Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_32.fst, Arg.var nlits, ())⟩
     fun p_33 =>
   Expr.jnz (Arg.var p_33.fst)
   (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_6, ())⟩ fun p_34 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p_34.fst, ())⟩ fun p_35 =>
    Expr.load i8 (Arg.var p_35.fst) fun ld_7 =>
    Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_6, Arg.imm 1, ())⟩ fun p_36 =>
    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_36.fst, ())⟩ fun p_37 =>
    Expr.let_ ⟨OpCode.mul i64, (Arg.var p_37.fst, Arg.imm 4, ())⟩ fun p_38 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var lvlP, Arg.var p_38.fst, ())⟩ fun p_39 =>
    Expr.load i32 (Arg.var p_39.fst) fun ld_8 =>
    Expr.group (sig := [[]]) (fun _Js =>
    Blocks.cons (fun _p_40 =>
    Expr.group (sig := [[]]) (fun _Js =>
    Blocks.cons (fun _p_41 =>
    Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_6, Arg.imm 1, ())⟩ fun p_42 =>
    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_42.fst, ())⟩ fun p_43 =>
    Expr.let_ ⟨OpCode.mul i64, (Arg.var p_43.fst, Arg.imm 4, ())⟩ fun p_44 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var mapP, Arg.var p_44.fst, ())⟩ fun p_45 =>
    Expr.load i32 (Arg.var p_45.fst) fun ld_9 =>
    Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
      (Arg.var ld_9, Arg.imm 4294967295, ())⟩ fun p_46 =>
    Expr.jnz (Arg.var p_46.fst)
    (Expr.jump Ji (Arg.imm true, Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
      Arg.var p.snd.snd.snd.fst, ()))
    (Expr.group (sig := [[i32, i32]]) (fun _Js =>
     Blocks.cons (fun p_47 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 3, ())⟩ fun p_48 =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_49 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var p_48.fst, Arg.var p_49.fst, ())⟩ fun p_50 =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var p_50.fst, Arg.imm 4, ())⟩ fun p_51 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_51.fst, ())⟩ fun p_52 =>
     Expr.let_ ⟨OpCode.shl i32, (Arg.var ld_9, Arg.imm 1, ())⟩ fun p_53 =>
     Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.imm 1, ())⟩ fun p_54 =>
     Expr.let_ ⟨OpCode.or i32, (Arg.var p_53.fst, Arg.var p_54.fst, ())⟩ fun p_55 =>
     Expr.store (Arg.var p_55.fst) (Arg.var p_52.fst)
     (Expr.let_ ⟨OpCode.add i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_56 =>
      Expr.jump Js_3.fst (Arg.imm false, Arg.var p_56.fst, Arg.var p_47.fst,
        Arg.var p_47.snd.fst, Arg.var p.snd.snd.snd.fst, ()))) Blocks.nil) fun Js =>
     Expr.let_ ⟨OpCode.and i32, (Arg.var hdr, Arg.imm 2097152, ())⟩ fun p_47 =>
     Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p_47.fst, Arg.imm 0, ())⟩
       fun p_48 =>
     Expr.jnz (Arg.var p_48.fst)
     (Expr.group (sig := [[i32, i32]]) (fun _Js_6 =>
      Blocks.cons (fun p_49 =>
      Expr.jump Js.fst (Arg.var p_49.fst, Arg.var p_49.snd.fst, ())) Blocks.nil) fun Js =>
      Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_49 =>
      Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_7, ())⟩ fun p_50 =>
      Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_49.fst, ())⟩ fun p_51 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.sgt i32 Ty.bool rfl, (Arg.var p_50.fst, Arg.var p_51.fst, ())⟩
        fun p_52 =>
      Expr.jnz (Arg.var p_52.fst)
      (Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl, (Arg.var ld_8, Arg.imm 0, ())⟩ fun p_53 =>
       Expr.jnz (Arg.var p_53.fst)
       (Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_6, Arg.imm 1, ())⟩ fun p_54 =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_54.fst, ())⟩ fun p_55 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_55.fst, Arg.imm 4, ())⟩ fun p_56 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var rsnsP, Arg.var p_56.fst, ())⟩ fun p_57 =>
        Expr.load i32 (Arg.var p_57.fst) fun ld =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_58 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var p_58.fst, Arg.var src, ())⟩
          fun p_59 =>
        Expr.jnz (Arg.var p_59.fst)
        (Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_6, Arg.imm 1, ())⟩ fun p_60 =>
         Expr.jump Js.fst (Arg.var p_60.fst, Arg.var p.snd.snd.fst, ()))
        (Expr.jump Js.fst (Arg.var p.snd.fst, Arg.var ld_6, ())))
       (Expr.jump Js.fst (Arg.var p.snd.fst, Arg.var ld_6, ())))
      (Expr.jump Js.fst (Arg.var p.snd.fst, Arg.var ld_6, ())))
     (Expr.jump Js.fst (Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ())))) Blocks.nil) fun Js_5 =>
    Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var ld_8, Arg.imm 0, ())⟩ fun p_41 =>
    Expr.jnz (Arg.var p_41.fst)
    (Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_42 =>
     Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_7, ())⟩ fun p_43 =>
     Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_42.fst, ())⟩ fun p_44 =>
     Expr.let_ ⟨OpCode.cmp CmpOp.slt i32 Ty.bool rfl, (Arg.var p_43.fst, Arg.var p_44.fst, ())⟩
       fun p_45 =>
     Expr.jnz (Arg.var p_45.fst)
     (Expr.let_ ⟨OpCode.add i32, (Arg.var p.snd.snd.snd.fst, Arg.imm 1, ())⟩ fun p_46 =>
      Expr.jump Js_2.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
        Arg.var p_46.fst, ()))
     (Expr.jump Js_5.fst ()))
    (Expr.jump Js_5.fst ())) Blocks.nil) fun Js_4 =>
    Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var ld_8, Arg.imm 0, ())⟩ fun p_40 =>
    Expr.jnz (Arg.var p_40.fst)
    (Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_41 =>
     Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_7, ())⟩ fun p_42 =>
     Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_41.fst, ())⟩ fun p_43 =>
     Expr.let_ ⟨OpCode.cmp CmpOp.sgt i32 Ty.bool rfl, (Arg.var p_42.fst, Arg.var p_43.fst, ())⟩
       fun p_44 =>
     Expr.jnz (Arg.var p_44.fst)
     (Expr.jump Ji (Arg.imm true, Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
       Arg.var p.snd.snd.snd.fst, ()))
     (Expr.jump Js_4.fst ()))
    (Expr.jump Js_4.fst ()))
   (Expr.jump Js_3.fst (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst,
     Arg.var p.snd.snd.fst, Arg.var p.snd.snd.snd.fst, ())))
  (Expr.jump Ji (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst,
    Arg.var p.snd.snd.fst, Arg.var p.snd.snd.snd.fst, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.imm 0, Arg.imm 4294967295, Arg.imm 4294967295, Arg.imm 0, ())

/-! ## 3. Shared Loop-Exit & Binary Watch Promotion (`arenaKeepBinExpr`) -/

/-- Shared exit-join postcondition `J1` across `kissat_compact_arena` and phase helpers. -/
@[expose] public def ArenaJ1Post (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (ncv : Nat) (inv : List (BitVec 32))
    (hp : BitVec 64) (h : FullHdr) (old_cv : BitVec 64)
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns_orig ws1 ll : List (BitVec 32)) (R : Mem 64 → Prop)
    (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (mE : Mem 64) : Prop :=
  xs.2.1.toNat ≤ h.arena_len.toNat ∧
  (xs.2.2.2.2.2.1 = 0#64 ∨ xs.2.2.2.2.2.1 = 2#64 ∨ xs.2.2.2.2.2.1 = 3#64) ∧
  (xs.2.2.2.2.2.1 = 2#64 → F0.Unsat) ∧
  ∃ (arE rsnsE wvecE wstkE wsE : List (BitVec 32)) (wlE wuE nbE oomE : BitVec 64),
    wlE.toNat ≤ h.wcap.toNat ∧ arE.length = h.arena_cap.toNat ∧
    rsnsE.length = h.max_vars.toNat ∧ wvecE.length = 4 * h.max_vars.toNat ∧
    wstkE.length = h.wcap.toNat ∧ wsE.length = 2 * h.max_vars.toNat ∧
    (xs.2.2.2.2.2.1 = 3#64 → oomE = 1#64) ∧
    CompactArenaPrefix ncv inv F_cur arE xs.2.1.toNat ∧
    CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlE.toNat wvecE wstkE ∧
    (xs.2.2.2.2.2.1 = 0#64 →
      CompactArenaReasonsInv F_cur old_cv.toNat ncv xs.1.toNat xs.2.1.toNat inv
        ar_orig arE vals lvl rsns_orig rsnsE ws1 ∧
      ∀ r ∈ arenaClauseRefs ar_orig h.arena_len.toNat, r < xs.1.toNat) ∧
    (Eq ((arenaLoopHdr h wlE wuE nbE oomE).At hp) ⋆
      ArrSet (arenaLoopHdr h wlE wuE nbE oomE) compactArenaArrs
        (arenaArrVals arE vals lvl rsnsE ws1 wvecE wstkE ll wsE) ⋆
      F hp (arenaLoopHdr h wlE wuE nbE oomE) ⋆ R) mE

/-- Shared outer-loop continuation invariant `Jl` across `kissat_compact_arena` helpers. -/
@[expose] public def ArenaJlPost (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F_cur : List (List Nat)) (ncv : Nat) (inv : List (BitVec 32))
    (hp : BitVec 64) (h : FullHdr) (old_cv : BitVec 64)
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns_orig ws1 ll : List (BitVec 32)) (R : Mem 64 → Prop)
    (xs : Tup Val [i64, i64, i64, i64, i64]) (m' : Mem 64) : Prop :=
  xs.2.1.toNat ≤ xs.1.toNat ∧ xs.1.toNat ≤ h.arena_len.toNat ∧
  (xs.1.toNat = h.arena_len.toNat ∨
    xs.1.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat) ∧
  ∃ (arL' rsnsL' wvecL' wstkL' wsL' : List (BitVec 32)) (wlL' wuL' nbL' oomL' : BitVec 64),
    wlL'.toNat ≤ h.wcap.toNat ∧ arL'.length = h.arena_cap.toNat ∧
    rsnsL'.length = h.max_vars.toNat ∧ wvecL'.length = 4 * h.max_vars.toNat ∧
    wstkL'.length = h.wcap.toNat ∧ wsL'.length = 2 * h.max_vars.toNat ∧
    (∀ j, xs.1.toNat ≤ j → j < h.arena_len.toNat → arL'[j]? = ar_orig[j]?) ∧
    CompactArenaPrefix ncv inv F_cur arL' xs.2.1.toNat ∧
    CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL'.toNat wvecL' wstkL' ∧
    CompactArenaReasonsInv F_cur old_cv.toNat ncv xs.1.toNat xs.2.1.toNat inv
      ar_orig arL' vals lvl rsns_orig rsnsL' ws1 ∧
    (Eq ((arenaLoopHdr h wlL' wuL' nbL' oomL').At hp) ⋆
      ArrSet (arenaLoopHdr h wlL' wuL' nbL' oomL') compactArenaArrs
        (arenaArrVals arL' vals lvl rsnsL' ws1 wvecL' wstkL' ll wsL') ⋆
      F hp (arenaLoopHdr h wlL' wuL' nbL' oomL') ⋆ R) m'

/-- Reason-tracking invariant guaranteed on exit from `arenaInnerExpr`. -/
@[expose] public def ArenaInnerReasonPost (old_cv src : Nat) (_inv : List (BitVec 32))
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8)) (lvl rsns_orig : List (BitVec 32))
    (sat : Bool) (new_sz : Nat) (keptU : List Nat) (forced_v other_old : BitVec 32) : Prop :=
  (∀ v < old_cv, ∀ s < 2,
    vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
    (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
    sat = false ∧ 2 ≤ new_sz ∧ forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat) ∧
  (sat = false → forced_v ≠ 0xFFFFFFFF#32 →
    ∃ s < 2, forced_v.toNat < old_cv ∧
      vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
      0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
      (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
      (new_sz = 2 →
        other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ arenaClauseLits ar_orig src ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat ∈ keptU ∧ (2 * forced_v.toNat + s) ∈ keptU) ∧
      (2 * forced_v.toNat + s) ∈ keptU ∧
      ∀ nq ∈ keptU, nq ∈ arenaClauseLits ar_orig src ∧
        (nq = 2 * forced_v.toNat + s ∨
          (0 < (lvl[nq / 2]?.getD 0#32).toNat ∧ nq ≠ 2 * forced_v.toNat + s)))

/-- Framed WP proof for promoting a shrunk 2-literal clause to binary watches (`new_sz = 2`). -/
public theorem kissat_compact_arena_keep_bin {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv : BitVec 64} {inv : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig rsnsL ws1 ll ar_orig : List (BitVec 32)} {R : Mem 64 → Prop}
    {arI wvecL wstkL wsL : List (BitVec 32)} {wlL wuL nbL oomL : BitVec 64}
    {src dst fred irred redd nsrc : BitVec 64} {old_sz new_sz forced_v other_old : BitVec 32}
    {nsrc_nat : Nat} {mI : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (harI_len : arI.length = h.arena_cap.toNat) (har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hncv_le : ncv ≤ old_cv.toNat) (hd_le : dst.toNat ≤ src.toNat)
    (hsrc_ref : src.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hnsrc_bounds : src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧ nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat))
    (hnsrc_eq : nsrc_nat = arenaNextOff ar_orig h.arena_len.toNat src.toNat)
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc64 : nsrc = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_mem :
      nsrc_nat = h.arena_len.toNat ∨ nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (har_tailI : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arI[j]? = ar_orig[j]?)
    (hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat)
    (hbinI : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invI : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arI vals lvl rsns_orig rsnsL ws1)
    (hns2 : new_sz.toNat = 2) (hns_le : new_sz.toNat ≤ old_sz.toNat)
    (hkl_lt : ∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hkl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
      false new_sz.toNat
      (((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv)))
      forced_v other_old)
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hJ1 : ∀ xs mE,
      ArenaJ1Post F F0 F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs mE →
      J1 xs mE)
    (hLoopL : ∀ xs m',
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - src.toNat →
      ArenaJlPost F F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs m' →
      Jl xs m') :
    wp Γ Q X (arenaKeepBinExpr Val Cont hp src dst fred irred redd nsrc h.arena h.reason
      forced_v other_old J1 Jl) mI := by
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
  rw [hkept2] at hkl_ent hreas
  have hkl_ent10 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [compactUnmapLit inv l1.toNat, compactUnmapLit inv l0.toNat]) := by
    refine entails_of_mem_or_false hkl_ent fun x hx => ?_
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨a, rfl | rfl, rfl⟩ := hx
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  have hbw0 := bv32_bin_word_props (show l1.toNat < 0x7FFFFFFF by omega)
  have hbw1 := bv32_bin_word_props (show l0.toNat < 0x7FFFFFFF by omega)
  have hd3_m4 : ((dst + 3#64) * 4#64).toNat / 4 = dst.toNat + 3 := by grind
  have hd4_m4 : ((dst + 4#64) * 4#64).toNat / 4 = dst.toNat + 4 := by grind
  have h_ar_eq : ∀ {i j} (hi : i < arI.length) (hj : j < arI.length),
      i = j → arI[i]'hi = arI[j]'hj := by rintro _ _ _ _ rfl; rfl
  have hno_other : ∀ v < old_cv.toNat, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src.toNat →
      forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat := fun v hv s hs hval hlvl hrs => by
    obtain ⟨_, _, h3, h4⟩ := hreas.1 v hv s hs hval hlvl hrs; exact ⟨h3, h4⟩
  have hforced_bin : forced_v ≠ 0xFFFFFFFF#32 →
      ∃ s < 2, forced_v.toNat < old_cv.toNat ∧
        vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
        0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
        (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src.toNat ∧
        other_old ≠ 0xFFFFFFFF#32 ∧
        other_old.toNat ∈ arenaClauseLits ar_orig src.toNat ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat / 2 < old_cv.toNat ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [2 * forced_v.toNat + s, other_old.toNat]) := by
    intro hfn
    obtain ⟨s, hs, hlt, hv, hl, hrs, h2, _⟩ := hreas.2 rfl hfn
    obtain ⟨ho_ne, ho_mem, ho_nep, ho_lvl, ho_in, hp_in⟩ := h2 hns2
    have hsrc_lt31 : src.toNat < 2 ^ 31 := by
      have := Dense.arenaScanRefs_mem_bounds hsrc_ref; omega
    have hne : (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
      have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
      intro h; rw [h] at hrs; omega
    have hbit : (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 := by
      ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_zero]
      by_cases h31 : i = 31
      · subst h31
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow (by omega), Bool.false_and]
      · have hz : (0x80000000#32 : BitVec 32)[i] = false := by
          rw [BitVec.getElem_eq_testBit_toNat,
            show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 by decide, Nat.testBit_two_pow]
          simp [Ne.symm h31]
        rw [hz, Bool.and_false]
    obtain ⟨_, _, _, _, _, _, hqs, _⟩ := hpre_r forced_v.toNat hlt s hs hv hl hne hbit
    rw [hrs] at hqs
    obtain ⟨_, ho_rest⟩ := hqs other_old.toNat ho_mem ho_nep
    have ho_pos : other_old.toNat / 2 < old_cv.toNat ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
      rcases ho_rest with hl0 | ⟨hws, hcv⟩
      · omega
      · exact ⟨hcv, hws⟩
    have ho_ent : (cnfOfClauses F_cur).EntailsClause
        (cnfClause [2 * forced_v.toNat + s, other_old.toNat]) := by
      refine entails_of_mem_or_false hkl_ent fun x hx => ?_
      rw [List.mem_map] at hp_in ho_in hx
      obtain ⟨xp, hxp, hxp_eq⟩ := hp_in
      obtain ⟨xo, hxo, hxo_eq⟩ := ho_in
      obtain ⟨y, hy, hy_eq⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp hxo hy
      rcases hy with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact Or.inl (by simp [hy_eq.symm.trans hxp_eq])
        · rcases hxo with rfl | rfl
          · exact Or.inl (by simp [hy_eq.symm.trans hxo_eq])
          · exact absurd (hxp_eq.symm.trans hxo_eq) ho_nep.symm
      · rcases hxp with rfl | rfl
        · rcases hxo with rfl | rfl
          · exact absurd (hxp_eq.symm.trans hxo_eq) ho_nep.symm
          · exact Or.inl (by simp [hy_eq.symm.trans hxo_eq])
        · exact Or.inl (by simp [hy_eq.symm.trans hxp_eq])
    exact ⟨s, hs, hlt, hv, hl, hrs, ho_ne, ho_mem, ho_nep, ho_lvl, ho_pos.1, ho_pos.2, ho_ent⟩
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
              (arenaArrVals arI vals lvl rsnsL ws1 wvecO wstkO ll wsO) ⋆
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
                  (arenaArrVals arI vals lvl rsnsL ws1 wvecO wstkO ll wsO) ⋆
                F hp (arenaLoopHdr h wlO wuO nbL 1#64) ⋆ R) mO' := by
              rw [arenaLoopHdr_set_oom h wlO wuO nbL oomL 1#64] at hmO'
              have hmO1 := arena_frame_upd hF (h := h) (h1 := hO)
                (h2 := arenaLoopHdr h wlO wuO nbL 1#64)
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩ hmO'
              simpa only [arenaArrSet_loopHdr, sep_assoc] using hmO1
            have h3ne2 : (3#64 : BitVec 64) ≠ 2#64 := by decide
            have h3ne0 : (3#64 : BitVec 64) ≠ 0#64 := by decide
            exact ⟨by dsimp only; omega, Or.inr (Or.inr rfl),
              fun h2 => absurd h2 h3ne2,
              arI, rsnsL, wvecO, wstkO, wsO, wlO, wuO, nbL, 1#64,
              hwlO, harI_len, hrsns_len, hwvO, hwsO, hwsO', fun _ => rfl, hpreI, hbinO,
              fun h0 => absurd h0 h3ne0, hmO''⟩
      · intro Jo hJo
        have hmI_arr : (Eq (hL.At hp) ⋆
            ArrSet hL compactArenaArrs
              (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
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
            refine ⟨hL, arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL, R,
              hmax_lt, hcap_lt, hwc_lt, hcur.symm ▸ hcv_le, hal_le, hwl_le,
              arenaArrLensOk harI_len hvals_len hlvl_len hrsns_len hws1_len hwv_len hws_len
                hll_len hwsL_len,
              by rw [show hL.cur_vars = old_cv from hcur, show hL.wlen = wlL from rfl]
                 exact hbinI.layout,
              fun _ => by rw [h_ar_d4]; exact hbw0.2.1, fun hc2 => absurd hc2 (by decide),
              hmI_arr, fun ok0 wl0 wu0 wvec0 wstk0 ws0 m0 hp0 hm0 => ?_⟩
            dsimp only at hp0 hm0
            change (Eq ((arenaLoopHdr h wl0 wu0 nbL oomL).At hp) ⋆
              ArrSet (arenaLoopHdr h wl0 wu0 nbL oomL) compactArenaArrs
                (arenaArrVals arI vals lvl rsnsL ws1 wvec0 wstk0 ll ws0) ⋆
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
                      ArrSet h0 compactArenaArrs
                        (arenaArrVals arI vals lvl rsnsL ws1 wvec0 wstk0 ll ws0) ⋆
                      F hp h0 ⋆ R) m0 := by
                    rw [arenaArrSet_loopHdr]; exact hm0
                  refine wp_call_of_spec _ _ (hpush _ m0 _ X ?_)
                  refine ⟨h0, arenaArrVals arI vals lvl rsnsL ws1 wvec0 wstk0 ll ws0, R,
                    hmax_lt, hcap_lt, hwc_lt, hcur.symm ▸ hcv_le, hal_le, hwl0,
                    arenaArrLensOk harI_len hvals_len hlvl_len hrsns_len hws1_len hwv0 hws0
                      hll_len hws0',
                    by rw [show h0.cur_vars = old_cv from hcur, show h0.wlen = wl0 from rfl]
                       exact hbin0'.layout,
                    fun _ => by rw [h_ar_d3]; exact hbw1.2.1, fun hc2 => absurd hc2 (by decide),
                    hm0_arr, fun ok1 wl1 wu1 wvec1 wstk1 ws1_new m1 hp1 hm1 => ?_⟩
                  dsimp only at hp1 hm1
                  change (Eq ((arenaLoopHdr h wl1 wu1 nbL oomL).At hp) ⋆
                    ArrSet (arenaLoopHdr h wl1 wu1 nbL oomL) compactArenaArrs
                      (arenaArrVals arI vals lvl rsnsL ws1 wvec1 wstk1 ll ws1_new) ⋆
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
                    · ftactic =>
                        let h1 := arenaLoopHdr h wl1 wu1 nbL oomL
                        refine wp_join_group (ts := []) (fun _ mB =>
                          ∃ rsnsB : List (BitVec 32), rsnsB.length = h.max_vars.toNat ∧
                            CompactArenaReasonsInv F_cur old_cv.toNat ncv nsrc_nat dst.toNat inv
                              ar_orig arI vals lvl rsns_orig rsnsB ws1 ∧
                            (Eq (h1.At hp) ⋆
                              ArrSet h1 compactArenaArrs
                                (arenaArrVals arI vals lvl rsnsB ws1 wvec1 wstk1 ll ws1_new) ⋆
                              F hp h1 ⋆ R) mB) ?_ ?_
                        · rintro _ ⟨⟩ mB ⟨rsnsB, hrsnsB_len, hr_invB, hmB⟩
                          rw [Blocks.get_here]
                          rw [arenaArrSet_loopHdr] at hmB
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hnsrc64, hnsrc_to]; omega
                            · ftactic =>
                                rename_i m' hm'
                                have hm1' :
                                    (Eq ((arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL).At hp) ⋆
                                      ArrSet (arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL)
                                        compactArenaArrs
                                        (arenaArrVals arI vals lvl rsnsB ws1
                                          wvec1 wstk1 ll ws1_new) ⋆
                                      F hp (arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL) ⋆ R) m' := by
                                  have hm1_u := arena_frame_upd hF (h := h) (h1 := h1)
                                    (h2 := arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL)
                                    ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩ hm'
                                  simpa only [arenaLoopHdr_set_num_binary,
                                    arenaArrSet_loopHdr, sep_assoc] using hm1_u
                                exact ⟨by dsimp only; rw [hnsrc64, hnsrc_to]
                                          exact Nat.le_trans hd_le (by omega),
                                  by rw [hnsrc64, hnsrc_to]; exact hnsrc2,
                                  by rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
                                  arI, rsnsB, wvec1, wstk1, ws1_new, wl1, wu1, nbL + 1#64, oomL,
                                  hwl1, harI_len, hrsnsB_len, hwv1, hws1_new_len, hws1',
                                  by rw [hnsrc64, hnsrc_to]; exact har_tailI,
                                  hpreI, hbin1', by rw [hnsrc64, hnsrc_to]; exact hr_invB, hm1'⟩
                        · intro Js_bin hJs_bin
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hfn : forced_v ≠ 0xFFFFFFFF#32 := by assumption
                                have ho_ne : other_old ≠ 0xFFFFFFFF#32 := hc
                                rename_i rsnsB heq_r _ hmB
                                let rsnsB' := rsnsL.set forced_v.toNat
                                  ((other_old &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
                                have hr_invB := compactArenaReasonsInv_step_bin
                                  hr_invI hpre_r (by omega) (by omega) hsrc_ref hnsrc_eq
                                  hno_other hforced_bin (rsnsL' := rsnsB') (by
                                    split
                                    · rfl
                                    · rename_i hneg; exact absurd ⟨hfn, ho_ne⟩ hneg)
                                refine ⟨rsnsB', by simp [rsnsB', hrsns_len], hr_invB, ?_⟩
                                rw [show rsnsB' = rsnsB from heq_r.symm]
                                dsimp only [h1]; rw [arenaArrSet_loopHdr]
                                simpa only [Std.ExtHashMap.sep_assoc] using hmB
                            · ftactic =>
                                have hf0 : ¬ forced_v ≠ 0xFFFFFFFF#32 := fun h => h hc
                                have hneg : ¬ (forced_v ≠ 0xFFFFFFFF#32 ∧
                                    other_old ≠ 0xFFFFFFFF#32) := fun h => hf0 h.1
                                have hr_invB := compactArenaReasonsInv_step_bin
                                  hr_invI hpre_r (by omega) (by omega) hsrc_ref hnsrc_eq
                                  hno_other hforced_bin (rsnsL' := rsnsL) (by
                                    simp only [hneg, ↓reduceIte])
                                refine ⟨rsnsL, hrsns_len, hr_invB, ?_⟩
                                dsimp only [h1]; rw [arenaArrSet_loopHdr]
                                simpa only [Std.ExtHashMap.sep_assoc] using hm1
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
    {lvl rsns_orig rsnsL ws1 ll ar_orig : List (BitVec 32)} {R : Mem 64 → Prop}
    {arL arI wvecL wstkL wsL : List (BitVec 32)} {wlL wuL nbL oomL : BitVec 64}
    {src dst fred irred redd nsrc : BitVec 64}
    {hdr old_sz new_sz forced_v other_old : BitVec 32} {sat : Bool}
    {nsrc_nat : Nat} {mI : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hncv_le : ncv ≤ old_cv.toNat) (hd_le : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h.arena_len.toNat)
    (hsrc_ref : src.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (hsz3 : 3 ≤ old_sz.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hnsrc_bounds : src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧ nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat))
    (hnsrc_eq : nsrc_nat = arenaNextOff ar_orig h.arena_len.toNat src.toNat)
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc64 : nsrc = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_mem :
      nsrc_nat = h.arena_len.toNat ∨ nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (hng : (hdr &&& 0x00080000#32) = 0#32)
    (har_tail : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hbinL : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hns_le : new_sz.toNat ≤ old_sz.toNat) (harI_len : arI.length = h.arena_cap.toNat)
    (hpresI : ∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < h.arena_len.toNat → arI[k]? = arL[k]?)
    (hsatI : sat = false →
      let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
      (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
      (kept.map (· / 2)).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (kept.map (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
      sat new_sz.toNat
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))
      forced_v other_old)
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hJ1 : ∀ xs mE,
      ArenaJ1Post F F0 F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs mE →
      J1 xs mE)
    (hLoopL : ∀ xs m',
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - src.toNat →
      ArenaJlPost F F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs m' →
      Jl xs m') :
    wp Γ Q X (arenaKeepExpr Val Cont hp src dst fred irred redd nsrc h.arena h.reason
      hdr sat new_sz forced_v other_old J1 Jl) mI := by
  obtain ⟨hnsrc1, hnsrc2, hnsrc3⟩ := hnsrc_bounds
  have hmx := hmax_lt; have hac := hcap_lt; have hwc := hwc_lt
  unfold dimacsBound at hmx hac hwc
  have hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat :=
    compactArenaPrefix_congr hpreL (by omega) fun i hi => hpresI i (Or.inl hi) (by omega)
  have hr_invI : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arI vals lvl rsns_orig rsnsL ws1 :=
    compactArenaReasonsInv_congr_ar hr_invL hpreL (Nat.le_refl _) (by omega)
      fun i hi => hpresI i (Or.inl hi) (by omega)
  have har_tailI : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arI[j]? = ar_orig[j]? :=
    fun j hj1 hj2 => (hpresI j (Or.inr (by omega)) hj2).trans (har_tail j (by omega) hj2)
  unfold arenaKeepExpr
  sym =>
    fstep
    · ftactic =>
        have hsat_t : sat = true := hc
        have hno_src : ∀ v < old_cv.toNat, ∀ s < 2,
            vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
            (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat ≠ src.toNat := fun v hv s hs hv1 hl hrs => by
          have := (hreas.1 v hv s hs hv1 hl hrs).1; simp [hsat_t] at this
        have hr_next := compactArenaReasonsInv_step_skip hr_invI hpre_r hsrc_ref hnsrc_eq hno_src
        exact hLoopL (nsrc, dst, fred, irred, redd, ()) mI
          (by dsimp only; rw [hnsrc64, hnsrc_to]; omega)
          ⟨by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
           by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
           by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
           arI, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len, hrsns_len,
           hwv_len, hws_len, hwsL_len, by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailI,
           hpreI, hbinL, by dsimp only; rw [hnsrc64, hnsrc_to]; exact hr_next, hmI⟩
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
              have h2ne0 : (2#64 : BitVec 64) ≠ 0#64 := by decide
              exact hJ1 (src, dst, fred, irred, redd, 2#64, ()) mI
                ⟨by dsimp only; omega, Or.inr (Or.inl rfl), fun _ => hunsat,
                 arI, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len,
                 hrsns_len, hwv_len, hws_len, hwsL_len, fun h2 => absurd h2 h2ne3,
                 hpreI, hbinL, fun h0 => absurd h0 h2ne0, hmI⟩
          · ftactic =>
              sym =>
                fstep; fstep
                · ftactic =>
                    have hns1 : new_sz.toNat = 1 := by
                      have heq : new_sz = 1#32 := hc
                      simp [heq]
                    have hno_src : ∀ v < old_cv.toNat, ∀ s < 2,
                        vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
                        (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat ≠ src.toNat :=
                      fun v hv s hs hv1 hl hrs => by
                        have := (hreas.1 v hv s hs hv1 hl hrs).2.1; omega
                    have hr_next := compactArenaReasonsInv_step_skip
                      hr_invI hpre_r hsrc_ref hnsrc_eq hno_src
                    exact hLoopL (nsrc, dst, fred, irred, redd, ()) mI
                      (by dsimp only; rw [hnsrc64, hnsrc_to]; omega)
                      ⟨by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
                       by dsimp only; rw [hnsrc64, hnsrc_to]; omega,
                       by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
                       arI, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len,
                       hrsns_len, hwv_len, hws_len, hwsL_len,
                       by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailI,
                       hpreI, hbinL, by dsimp only; rw [hnsrc64, hnsrc_to]; exact hr_next, hmI⟩
                · ftactic =>
                    sym =>
                      fstep; fstep
                      · ftactic =>
                          have hns2 : new_sz.toNat = 2 := by
                            have heq : new_sz = 2#32 := hc
                            simp [heq]
                          exact kissat_compact_arena_keep_bin hF hpush hmax_lt hcap_lt hwc_lt
                            hcur hcv_le hal_le hwl_le harI_len har0_len hvals_len hlvl_len
                            hrsns_len hws1_len hwv_len hws_len hll_len hwsL_len hncv_le hd_le
                            hsrc_ref hfit_src ⟨hnsrc1, hnsrc2, hnsrc3⟩ hnsrc_eq hnsrc_to hnsrc64
                            hnsrc_mem har_tailI hpreI hbinL hpre_r hr_invI hns2 hns_le
                            hkl_lt hkl_ent (hsat_f ▸ hreas) hmI hJ1 hLoopL
                      · ftactic =>
              have hne0 : new_sz ≠ 0#32 := by assumption
              have hne1 : new_sz ≠ 1#32 := by assumption
              have hne2 : new_sz ≠ 2#32 := by assumption
              have hns3 : 3 ≤ new_sz.toNat := by grind
              have hd_lt_cap : dst.toNat + 3 + new_sz.toNat ≤ h.arena_len.toNat := by omega
              have hd3_eq : (dst + 3#64 + new_sz.setWidth 64).toNat =
                  dst.toNat + 3 + new_sz.toNat := by grind
              have hd0_m4 : (dst * 4#64).toNat / 4 = dst.toNat := by grind
              have hd1_m4 : ((dst + 1#64) * 4#64).toNat / 4 = dst.toNat + 1 := by grind
              have hd2_m4 : ((dst + 2#64) * 4#64).toNat / 4 = dst.toNat + 2 := by grind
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
                  rw [List.getElem?_set_ne (by omega),
                    List.getElem?_set_self (by simp [harI_len]; omega), Option.getD_some]
                  rfl
                · dsimp only [arW]
                  rw [List.getElem?_set_self (by simp [harI_len]; omega), Option.getD_some]
                · intro j hj; dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega)]
                  exact hkl_lt j hj
                · rw [hdrop_eq]; exact hkl_nd
                · rw [hdrop_eq]; exact hkl_ent
              have hagreeW : ∀ i < dst.toNat, arW[i]? = arI[i]? := fun j hj => by
                dsimp only [arW]
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                  List.getElem?_set_ne (by omega)]
              have hszW : (arW[dst.toNat + 2]?.getD 0#32).toNat = new_sz.toNat := by
                dsimp only [arW]
                rw [List.getElem?_set_self (by simp [harI_len]; omega), Option.getD_some]
              have hdst_mem : dst.toNat ∈ arenaScanRefs arW (dst.toNat + 3 + new_sz.toNat) 0
                  (dst.toNat + 3 + new_sz.toNat) := by
                have hpreW_pre := compactArenaPrefix_congr hpreI (by simp [arW, harI_len]; omega)
                  hagreeW
                have hlastW : dst.toNat = 0 ∨
                    ∃ r ∈ arenaScanRefs arW dst.toNat 0 dst.toNat,
                      arenaNextOff arW dst.toNat r = dst.toNat := by
                  rcases hpreW_pre.dst_ok with hz | h3
                  · exact Or.inl hz
                  · right; exact arenaScanRefs_last (by omega) h3 fun r hr =>
                      (hpreW_pre.refs_wf r hr).2.2.2.2
                have hnxtsW : ∀ r ∈ arenaScanRefs arW dst.toNat 0 dst.toNat,
                    arenaNextOff arW (dst.toNat + 3 + new_sz.toNat) r =
                      arenaNextOff arW dst.toNat r := fun r hr => by
                  have hwf := hpreW_pre.refs_wf r hr
                  have hnsr := hpreW_pre.no_shrk r hr
                  have h1 : ¬ (r + 3 > dst.toNat) := by omega
                  have h1' : ¬ (r + 3 > dst.toNat + 3 + new_sz.toNat) := by omega
                  have h2 : ¬ (r + 3 + (arW[r + 2]?.getD 0#32).toNat > dst.toNat) := by omega
                  have h2' : ¬ (r + 3 + (arW[r + 2]?.getD 0#32).toNat >
                      dst.toNat + 3 + new_sz.toNat) := by omega
                  unfold arenaNextOff; simp [h1, h1', h2, h2', hnsr]
                have hnsW : (arW[dst.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
                  dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_self (by omega), Option.getD_some]; exact hclear.1
                rw [arenaScanRefs_eq_of_prefix hns3 hnsW hszW
                  (fun r hr => (hpreW_pre.refs_wf r hr).2.2.2.2) hlastW hnxtsW]
                simp
              have har_tailW :
                  ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arW[j]? = ar_orig[j]? :=
                fun j hj1 hj2 => by
                  dsimp only [arW]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega)]
                  exact har_tailI j hj1 hj2
              have harW_len : arW.length = h.arena_cap.toNat := by simp [arW, harI_len]
              let PostR : Tup Val [] → Mem 64 → Prop := fun _ mR =>
                ∃ rsnsR : List (BitVec 32), rsnsR.length = h.max_vars.toNat ∧
                  rsnsR = (if forced_v ≠ 0xFFFFFFFF#32 then
                    rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst.toNat) else rsnsL) ∧
                  (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
                    array (t := i32) h.arena arI ⋆ array (t := i8) h.values vals ⋆
                    array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsR ⋆
                    array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
                    array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
                    array (t := i32) h.wsort wsL ⋆
                    F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mR
              rw [arenaArrSet_loopHdr] at hmI
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := []) PostR ?_ ?_
                  · rintro _ ⟨⟩ mR ⟨rsnsR, hrsnsR_len, hrsnsR_eq, hmR⟩
                    rw [Blocks.get_here]
                    have hno_other : ∀ v < old_cv.toNat, ∀ s < 2,
                        vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
                        (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src.toNat →
                        forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat :=
                      fun v hv s hs hv1 hl hrs => by
                        obtain ⟨_, _, h3, h4⟩ := hreas.1 v hv s hs hv1 hl hrs; exact ⟨h3, h4⟩
                    have hforced_lg : forced_v ≠ 0xFFFFFFFF#32 →
                        ∃ s < 2, forced_v.toNat < old_cv.toNat ∧
                          vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
                          0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
                          (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src.toNat ∧
                          (∃ np ∈ arenaClauseLits arW dst.toNat,
                            compactUnmapLit inv np = 2 * forced_v.toNat + s) ∧
                          (∀ nq ∈ arenaClauseLits arW dst.toNat,
                            compactUnmapLit inv nq ∈ arenaClauseLits ar_orig src.toNat ∧
                            (compactUnmapLit inv nq = 2 * forced_v.toNat + s ∨
                              (0 < (lvl[(compactUnmapLit inv nq) / 2]?.getD 0#32).toNat ∧
                               compactUnmapLit inv nq ≠ 2 * forced_v.toNat + s))) := by
                      intro hfn
                      obtain ⟨s, hs, hlt, hv1, hl, hrs, _, hp_in, hall⟩ := hreas.2 hsat_f hfn
                      have hlitsW : arenaClauseLits arW dst.toNat =
                          ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat := by
                        unfold arenaClauseLits arenaClauseSize
                        rw [hszW, hdrop_eq]
                      rw [hlitsW]
                      refine ⟨s, hs, hlt, hv1, hl, hrs, ?_, fun nq hnq => ?_⟩
                      · rw [List.mem_map] at hp_in
                        obtain ⟨np, hnp1, hnp2⟩ := hp_in
                        exact ⟨np, hnp1, hnp2⟩
                      · exact hall (compactUnmapLit inv nq) (List.mem_map_of_mem hnq)
                    have hr_invW := compactArenaReasonsInv_step_large hr_invI hpre_r hpreI hpreW
                      (by omega) (by omega) hagreeW (by omega) hsrc_ref hnsrc_eq hszW hdst_mem
                      hno_other hforced_lg hrsnsR_eq
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i m1 pk1 heq1 _ _ m2 pk2 heq2 _ _ mW arW_raw heq3 _ hmW0
                        have harW_eq : arW_raw = arW := by
                          rw [heq3, heq2, heq1]; dsimp only [arW]
                          rw [hd0_m4, hd1_m4, hd2_m4]; rfl
                        rw [harW_eq] at hmW0
                        refine wp_join_group (ts := [i64, i64, i64])
                          (fun xs mW' =>
                            (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
                              array (t := i32) h.arena arW ⋆ array (t := i8) h.values vals ⋆
                              array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsR ⋆
                              array (t := i32) h.work_stk1 ws1 ⋆
                              array (t := i32) h.watch_vec wvecL ⋆
                              array (t := i32) h.watch_stk wstkL ⋆
                              array (t := i32) h.last_learned ll ⋆
                              array (t := i32) h.wsort wsL ⋆
                              F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mW') ?_ ?_
                        · rintro _ ⟨f, i, r, ⟨⟩⟩ mW' hmW
                          have hmW' : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
                              ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
                                (arenaArrVals arW vals lvl rsnsR ws1 wvecL wstkL ll wsL) ⋆
                              F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mW' := by
                            simpa only [arenaArrSet_loopHdr, sep_assoc] using hmW
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hnsrc64, hnsrc_to]; omega
                            · ftactic =>
                                exact ⟨by erw [hd3_eq]; rw [hnsrc64, hnsrc_to]; omega,
                                  by rw [hnsrc64, hnsrc_to]; omega,
                                  by rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
                                  arW, rsnsR, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL,
                                  hwl_le, harW_len, hrsnsR_len, hwv_len, hws_len, hwsL_len,
                                  by rw [hnsrc64, hnsrc_to]; exact har_tailW,
                                  by erw [hd3_eq]; exact hpreW, hbinL,
                                  by erw [hd3_eq]; rw [hnsrc64, hnsrc_to]; exact hr_invW, hmW'⟩
                        · intro Js hJs
                          sym =>
                            fsteps
                            · ftactic => simpa only [sep_assoc] using hmW0
                            · ftactic => simpa only [sep_assoc] using hmW0
                            · ftactic => simpa only [sep_assoc] using hmW0
                  · intro Js_r hJs_r
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hfn : forced_v ≠ 0xFFFFFFFF#32 := hc
                          have hfv_lt : forced_v.toNat < old_cv.toNat := by
                            obtain ⟨_, _, h3, _⟩ := hreas.2 hsat_f hfn; exact h3
                          have hfv_len : forced_v.toNat < rsnsL.length := by omega
                          have hfv_m4 : (forced_v.setWidth 64 * 4#64).toNat / 4 =
                              forced_v.toNat := by grind
                          sym =>
                            fsteps
                            ftactic =>
                              rename_i rsnsR heq_r _ hmR
                              have hsw : dst.setWidth 32 = BitVec.ofNat 32 dst.toNat := by grind
                              let rsnsR' := rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst.toNat)
                              have hrsnsR_eq : rsnsR = rsnsR' := by
                                rw [heq_r]; dsimp only [rsnsR']; rw [hsw]
                              refine ⟨rsnsR', by simp [rsnsR', hrsns_len],
                                by split
                                   · simp only [rsnsR']
                                   · rename_i hneg; exact absurd hfn hneg,
                                ?_⟩
                              rw [← hrsnsR_eq]
                              simpa only [Std.ExtHashMap.sep_assoc] using hmR
                      · ftactic =>
                          have hf0 : ¬ forced_v ≠ 0xFFFFFFFF#32 := fun h => h hc
                          refine ⟨rsnsL, hrsns_len, by simp [hf0], ?_⟩
                          simpa only [Std.ExtHashMap.sep_assoc] using hmI

/-! ## 5. Inner Literal Remapping & Filtering Loop (`arenaInnerExpr`) -/

private theorem arena_inner_post_step {arI arI' : List (BitVec 32)} {dst i new_sz ncv : Nat}
    {old_cv : Nat} {inv : List (BitVec 32)} {F_cur : List (List Nat)}
    {olits : List Nat} {lvl : List (BitVec 32)} {lnew lit : BitVec 32}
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
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])))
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
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) := by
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

private structure InnerReasonInv (old_cv src : Nat) (hdr : BitVec 32)
    (olits : List Nat) (vals : List (BitVec 8)) (lvl rsns_orig : List (BitVec 32))
    (i new_sz : Nat) (keptU : List Nat) (forced_v other_old : BitVec 32) : Prop where
  kept_sub : ∀ nq ∈ keptU, nq ∈ olits.take i
  kept_pos : ∀ nq ∈ keptU, ¬ ((lvl[nq / 2]?.getD 0#32).toNat = 0 ∧ vals[nq]?.getD 0#8 = 0xFF#8)
  fv_none : forced_v = 0xFFFFFFFF#32 →
    ∀ l ∈ olits.take i, ∀ v < old_cv, ∀ s < 2, l = 2 * v + s →
      vals[l]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src → False
  oo_pre : (hdr &&& 0x200000#32) ≠ 0#32 → 1 ≤ new_sz → forced_v = 0xFFFFFFFF#32 →
    other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ keptU
  fv_some : forced_v ≠ 0xFFFFFFFF#32 →
    ∃ s < 2, forced_v.toNat < old_cv ∧
      vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
      0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
      (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
      (2 * forced_v.toNat + s) ∈ keptU ∧
      (∀ nq ∈ keptU, nq = 2 * forced_v.toNat + s ∨
        (0 < (lvl[nq / 2]?.getD 0#32).toNat ∧ nq ≠ 2 * forced_v.toNat + s)) ∧
      (2 ≤ new_sz →
        other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ keptU ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s)

private theorem rsns_ne_ff_msb0 {r : BitVec 32} {src : Nat} (hrs : r.toNat = src)
    (hsrc31 : src < 2 ^ 31) : r ≠ 0xFFFFFFFF#32 ∧ (r &&& 0x80000000#32) = 0#32 := by
  have hne : r ≠ 0xFFFFFFFF#32 := by
    have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    intro h; rw [h] at hrs; omega
  have hbit : (r &&& 0x80000000#32) = 0#32 := by
    have hlt31 : r.toNat < 2 ^ 31 := by omega
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    by_cases h31 : i = 31
    · subst h31; rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hlt31, Bool.false_and]
    · have hz : (0x80000000#32 : BitVec 32)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat,
          show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 by decide, Nat.testBit_two_pow]
        simp [Ne.symm h31]
      rw [hz, Bool.and_false]
  exact ⟨hne, hbit⟩

private theorem arena_inner_sat_no_reason {old_cv src alen : Nat}
    {inv : List (BitVec 32)} {ar_orig : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig ws1 : List (BitVec 32)} {new_sz : Nat} {keptU : List Nat}
    {forced_v other_old : BitVec 32} {lit : Nat}
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen)
    (hlit_mem : lit ∈ arenaClauseLits ar_orig src)
    (hfail : ((lvl[lit / 2]?.getD 0#32).toNat = 0 ∧ vals[lit]?.getD 0#8 = 1#8) ∨
      ((ws1[lit / 2]?.getD 0xFFFFFFFF#32) = 0xFFFFFFFF#32 ∧
        ¬ ((lvl[lit / 2]?.getD 0#32).toNat = 0 ∧ vals[lit]?.getD 0#8 = 0xFF#8))) :
    ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig true
      new_sz keptU forced_v other_old := by
  refine ⟨fun v hv s hs hv1 hl0 hrs => False.elim ?_, fun hf => Bool.noConfusion hf⟩
  obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
  obtain ⟨_, hws_v, _, _, _, hp_mem, hq_all, _⟩ := hpre_r v hv s hs hv1 hl0 hrs_ne hrs_bit
  rw [hrs] at hp_mem hq_all
  rcases hfail with ⟨hl0_lit, hv1_lit⟩ | ⟨hws_lit, hnskip⟩
  · by_cases heq : lit = 2 * v + s
    · subst heq; simp [show (2 * v + s) / 2 = v by omega] at hl0_lit; omega
    · have hff := (hq_all lit hlit_mem heq).1
      rw [hv1_lit] at hff; cases hff
  · by_cases heq : lit = 2 * v + s
    · subst heq; simp [show (2 * v + s) / 2 = v by omega] at hws_lit; exact hws_v hws_lit
    · obtain ⟨hq_val, hq_lvl⟩ := hq_all lit hlit_mem heq
      rcases hq_lvl with h0 | ⟨hws_ne, _⟩
      · exact hnskip ⟨h0, hq_val⟩
      · exact hws_ne hws_lit

private theorem arena_inner_reason_skip {old_cv src : Nat} {hdr : BitVec 32}
    {olits : List Nat} {vals : List (BitVec 8)} {lvl rsns_orig : List (BitVec 32)}
    {i new_sz : Nat} {keptU : List Nat} {forced_v other_old lit : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig i new_sz keptU forced_v
      other_old)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (_hlvl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0)
    (hvalff : vals[lit.toNat]?.getD 0#8 = 0xFF#8) :
    InnerReasonInv old_cv src hdr olits vals lvl rsns_orig (i + 1) new_sz keptU
      forced_v other_old := by
  refine ⟨fun nq hnq => ?_, hinv.kept_pos, fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
    hinv.oo_pre, hinv.fv_some⟩
  · rw [htake_succ]; exact List.mem_append_left _ (hinv.kept_sub nq hnq)
  · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.fv_none hfn l hl v hv s hs heq hv1 hl0 hrs
    · rw [hvalff] at hv1; cases hv1

private theorem arena_inner_reason_keep {old_cv src alen : Nat} {hdr : BitVec 32}
    {olits : List Nat} {ar_orig : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig ws1 : List (BitVec 32)} {i new_sz : Nat} {keptU : List Nat}
    {forced_v other_old lit fv' oo' : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig i new_sz keptU forced_v
      other_old)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen) (hcv_lt : old_cv < 2 ^ 30)
    (hol_eq : olits = arenaClauseLits ar_orig src)
    (hhdr_eq : hdr = ar_orig[src]?.getD 0#32)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (hlit_lt : lit.toNat < 2 * old_cv)
    (hnot_skip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧ vals[lit.toNat]?.getD 0#8 = 0xFF#8))
    (hbranch : (fv', oo') =
      if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
      else if vals[lit.toNat]?.getD 0#8 = 1#8 ∧
          0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
          (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src
      then (lit >>> (1 : Nat), other_old) else (forced_v, lit)) :
    InnerReasonInv old_cv src hdr olits vals lvl rsns_orig (i + 1) (new_sz + 1)
      (keptU ++ [lit.toNat]) fv' oo' := by
  have hkept_sub' : ∀ nq ∈ keptU ++ [lit.toNat], nq ∈ olits.take (i + 1) := by
    intro nq hnq
    rw [htake_succ]; rw [List.mem_append, List.mem_singleton] at hnq ⊢
    rcases hnq with hnq | rfl
    · exact Or.inl (hinv.kept_sub nq hnq)
    · exact Or.inr rfl
  have hkept_pos' : ∀ nq ∈ keptU ++ [lit.toNat],
      ¬ ((lvl[nq / 2]?.getD 0#32).toNat = 0 ∧ vals[nq]?.getD 0#8 = 0xFF#8) := by
    intro nq hnq
    rw [List.mem_append, List.mem_singleton] at hnq
    rcases hnq with hnq | rfl
    · exact hinv.kept_pos nq hnq
    · exact hnot_skip
  have hlit_ne_ff : lit ≠ 0xFFFFFFFF#32 := by
    intro h; rw [h] at hlit_lt; have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    omega
  have hlit_lt_prev : ∀ nq ∈ keptU, nq / 2 ≠ lit.toNat / 2 := by
    intro nq hnq heq
    have hm1 := hinv.kept_sub nq hnq
    have hnd_take : ((olits.take (i + 1)).map (· / 2)).Nodup :=
      List.Pairwise.sublist (List.Sublist.map _ (List.take_sublist _ _)) hol_nd
    rw [htake_succ, List.map_append, List.map_singleton, List.nodup_append] at hnd_take
    exact hnd_take.2.2 _ (List.mem_map_of_mem hm1) _ (List.mem_singleton.mpr rfl) heq
  split at hbranch
  · rename_i hhdr0
    obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch
    rw [hfv_eq, hoo_eq]
    refine ⟨hkept_sub', hkept_pos', fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
      fun hnz => absurd hhdr0 hnz, fun hne => ?_⟩
    · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact hinv.fv_none hfn l hl v hv s hs heq hv1 hl0 hrs
      · obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r v hv s hs (by rwa [← heq]) hl0 hrs_ne hrs_bit
        rw [hrs] at hbit_hdr
        exact hbit_hdr (by unfold arenaHdr; rw [← hhdr_eq]; exact hhdr0)
    · obtain ⟨_, _, hf_lt, hvf, hlf, hrsf, _⟩ := hinv.fv_some hne
      obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
      obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r forced_v.toNat hf_lt _ ‹_› hvf hlf hrs_ne hrs_bit
      rw [hrsf] at hbit_hdr
      exact absurd (by unfold arenaHdr; rw [← hhdr_eq]; exact hhdr0) hbit_hdr
  · rename_i hhdr_nz
    split at hbranch
    · rename_i hhit0
      have hhit : (hdr &&& 0x200000#32) ≠ 0#32 ∧ vals[lit.toNat]?.getD 0#8 = 1#8 ∧
          0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
          (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src :=
        ⟨hhdr_nz, hhit0⟩
      obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch
      rw [hfv_eq, hoo_eq]
      have hfv_not_already : forced_v = 0xFFFFFFFF#32 := Classical.byContradiction fun hne => by
        obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, _⟩ := hinv.fv_some hne
        obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, _, _, hq_all, _⟩ :=
          hpre_r forced_v.toNat hf_lt sf hsf hvf hlf hrs_ne hrs_bit
        rw [hrsf, ← hol_eq] at hq_all
        have hlit_ol : lit.toNat ∈ olits := by
          have hmem_t : lit.toNat ∈ olits.take (i + 1) := by rw [htake_succ]; simp
          exact List.mem_of_mem_take hmem_t
        have hne_q : lit.toNat ≠ 2 * forced_v.toNat + sf := by
          have := hlit_lt_prev (2 * forced_v.toNat + sf) hmem_f
          intro heq; apply this; omega
        have hff := (hq_all lit.toNat hlit_ol hne_q).1
        rw [hhit.2.1] at hff; cases hff
      have hshr_ne : (lit >>> (1 : Nat)) ≠ 0xFFFFFFFF#32 := by
        intro h; have h1 : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bv32_shr1_toNat lit
        rw [h] at h1; have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
        omega
      have hshr_nat : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bv32_shr1_toNat lit
      obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hhit.2.2.2 (Nat.lt_trans hsrc_lt hal_lt)
      have hmod_lt : lit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
      have h2m : 2 * (lit.toNat / 2) + lit.toNat % 2 = lit.toNat := by omega
      obtain ⟨_, _, _, _, _, _, hq_all, _⟩ := hpre_r (lit.toNat / 2) (by omega) (lit.toNat % 2)
        hmod_lt (by rw [h2m]; exact hhit.2.1) hhit.2.2.1 hrs_ne hrs_bit
      rw [hhit.2.2.2, ← hol_eq] at hq_all
      refine ⟨hkept_sub', hkept_pos', fun h => absurd h hshr_ne, fun _ _ h => absurd h hshr_ne,
        fun _ => ?_⟩
      refine ⟨lit.toNat % 2, hmod_lt, by omega, by rw [hshr_nat, h2m]; exact hhit.2.1,
        by rw [hshr_nat]; exact hhit.2.2.1, by rw [hshr_nat]; exact hhit.2.2.2,
        by rw [hshr_nat, h2m]; simp, fun nq hnq => ?_, fun h2 => ?_⟩
      · rw [List.mem_append, List.mem_singleton] at hnq
        rcases hnq with hnq | rfl
        · have hnq_ne : nq ≠ lit.toNat := by
            intro heq; apply hlit_lt_prev nq hnq; omega
          have hnq_ol : nq ∈ olits := List.mem_of_mem_take (hinv.kept_sub nq hnq)
          have hff := (hq_all nq hnq_ol (by omega)).1
          have hpos_nq : 0 < (lvl[nq / 2]?.getD 0#32).toNat :=
            Classical.byContradiction fun hz => (hinv.kept_pos nq hnq) ⟨by omega, hff⟩
          right; rw [hshr_nat, h2m]; exact ⟨hpos_nq, hnq_ne⟩
        · left; rw [hshr_nat, h2m]
      · obtain ⟨ho_ne, ho_mem⟩ := hinv.oo_pre hhit.1 (by omega) hfv_not_already
        have ho_ne_l : other_old.toNat ≠ lit.toNat := by
          intro heq; apply hlit_lt_prev other_old.toNat ho_mem; omega
        refine ⟨ho_ne, List.mem_append_left _ ho_mem, ?_⟩
        rw [hshr_nat, h2m]; exact ho_ne_l
    · rename_i hnhit
      obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch
      rw [hfv_eq, hoo_eq]
      refine ⟨hkept_sub', hkept_pos', fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
        fun _ _ _ => ⟨hlit_ne_ff, by simp⟩, fun hne => ?_⟩
      · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact hinv.fv_none hfn l hl v hv s hs heq hv1 hl0 hrs
        · obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
          obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r v hv s hs (by rwa [← heq]) hl0 hrs_ne hrs_bit
          rw [hrs] at hbit_hdr
          have hv_eq : lit.toNat / 2 = v := by omega
          exact hnhit ⟨hv1, by rwa [hv_eq], by rwa [hv_eq]⟩
      · obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, hrest_f, _⟩ := hinv.fv_some hne
        obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, _, _, hq_all, _⟩ :=
          hpre_r forced_v.toNat hf_lt sf hsf hvf hlf hrs_ne hrs_bit
        rw [hrsf, ← hol_eq] at hq_all
        have hlit_ol : lit.toNat ∈ olits := by
          have hmem_t : lit.toNat ∈ olits.take (i + 1) := by rw [htake_succ]; simp
          exact List.mem_of_mem_take hmem_t
        have hlit_ne_f : lit.toNat ≠ 2 * forced_v.toNat + sf := by
          have := hlit_lt_prev (2 * forced_v.toNat + sf) hmem_f
          intro heq; apply this; omega
        have hff := (hq_all lit.toNat hlit_ol hlit_ne_f).1
        have hpos_lit : 0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat :=
          Classical.byContradiction fun hz => hnot_skip ⟨by omega, hff⟩
        refine ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, List.mem_append_left _ hmem_f, fun nq hnq => ?_,
          fun _ => ⟨hlit_ne_ff, by simp, hlit_ne_f⟩⟩
        rw [List.mem_append, List.mem_singleton] at hnq
        rcases hnq with hnq | rfl
        · exact hrest_f nq hnq
        · exact Or.inr ⟨hpos_lit, hlit_ne_f⟩

private theorem arena_inner_reason_exit {old_cv src alen : Nat} {hdr : BitVec 32}
    {inv : List (BitVec 32)} {ar_orig : List (BitVec 32)} {olits : List Nat}
    {vals : List (BitVec 8)} {lvl rsns_orig ws1 : List (BitVec 32)} {F_cur : List (List Nat)}
    {old_sz new_sz : Nat} {keptU : List Nat} {forced_v other_old : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig old_sz new_sz keptU
      forced_v other_old)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen)
    (hol_eq : olits = arenaClauseLits ar_orig src)
    (hol_len : olits.length = old_sz) (hol_nd : (olits.map (· / 2)).Nodup)
    (hlen_kept : keptU.length = new_sz)
    (hsubK : ∀ l ∈ olits, l ∈ keptU ∨
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) :
    ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig false new_sz keptU
      forced_v other_old := by
  have htake_all : olits.take old_sz = olits := by rw [← hol_len]; exact List.take_length
  have htwo_pos : ∀ {v s}, v < old_cv → s < 2 → vals[2 * v + s]?.getD 0#8 = 1#8 →
      0 < (lvl[v]?.getD 0#32).toNat → (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
      2 ≤ new_sz ∧ forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat := by
    intro v s hv hs hv1 hl0 hrs
    obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
    obtain ⟨_, _, _, _, _, hp_mem, hq_all, hcnt⟩ := hpre_r v hv s hs hv1 hl0 hrs_ne hrs_bit
    rw [hrs, ← hol_eq] at hp_mem hq_all hcnt
    have hfn_ne : forced_v ≠ 0xFFFFFFFF#32 := fun hff =>
      hinv.fv_none hff (2 * v + s) (by rwa [htake_all]) v hv s hs rfl hv1 hl0 hrs
    obtain ⟨sf, hsf, _, hvf, _, _, hmem_f, _⟩ := hinv.fv_some hfn_ne
    have hf_in_ol : 2 * forced_v.toNat + sf ∈ olits := by
      have := hinv.kept_sub _ hmem_f; rwa [htake_all] at this
    have hv_eq : v = forced_v.toNat := Classical.byContradiction fun hne => by
      have hp_ne : 2 * forced_v.toNat + sf ≠ 2 * v + s := by omega
      have hff := (hq_all _ hf_in_ol hp_ne).1
      rw [hvf] at hff; cases hff
    have hnd_ol : olits.Nodup := by
      have go : ∀ l : List Nat, (l.map (· / 2)).Nodup → l.Nodup := fun l hl => by
        induction l with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          exact List.nodup_cons.mpr ⟨fun hx => hl.1 (List.mem_map_of_mem hx), ih hl.2⟩
      exact go olits hol_nd
    let pfilt := olits.filter (fun q => decide (0 < (lvl[q / 2]?.getD 0#32).toNat))
    have hpfilt_nd : pfilt.Nodup := hnd_ol.filter _
    have hpfilt_len : 2 ≤ pfilt.length := by
      have hcf : ∀ (p : Nat → Bool) (l : List Nat), l.countP p = (l.filter p).length :=
        fun p l => by
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.countP_cons, List.filter_cons]; cases p x <;> simp [ih]
      dsimp only [pfilt]; rw [← hcf]; exact hcnt
    have h2_kept : 2 ≤ keptU.length := by
      match hp_eq : pfilt with
      | [] => simp at hpfilt_len
      | [_] => simp at hpfilt_len
      | a :: b :: t =>
        rw [List.nodup_cons] at hpfilt_nd
        have ha_filt : a ∈ pfilt := hp_eq ▸ List.mem_cons_self
        have ha_ol : a ∈ olits := (List.mem_filter.mp ha_filt).1
        have ha_pos : 0 < (lvl[a / 2]?.getD 0#32).toNat :=
          of_decide_eq_true (List.mem_filter.mp ha_filt).2
        have hb_filt : b ∈ pfilt := hp_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have hb_ol : b ∈ olits := (List.mem_filter.mp hb_filt).1
        have hb_pos : 0 < (lvl[b / 2]?.getD 0#32).toNat :=
          of_decide_eq_true (List.mem_filter.mp hb_filt).2
        have ha_k : a ∈ keptU := by
          rcases hsubK a ha_ol with h | ⟨_, hz, _⟩
          · exact h
          · omega
        have hb_k : b ∈ keptU := by
          rcases hsubK b hb_ol with h | ⟨_, hz, _⟩
          · exact h
          · omega
        have hab : a ≠ b := fun h => hpfilt_nd.1 (h ▸ List.mem_cons_self)
        cases keptU with
        | nil => cases ha_k
        | cons x xs =>
          cases xs with
          | nil =>
            simp at ha_k hb_k
            exact absurd (ha_k.trans hb_k.symm) hab
          | cons _ _ => simp
    exact ⟨hlen_kept ▸ h2_kept, hfn_ne, hv_eq⟩
  refine ⟨fun v hv s hs hv1 hl0 hrs => ⟨rfl, htwo_pos hv hs hv1 hl0 hrs⟩, fun _ hfn => ?_⟩
  obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, hrest_f, hoo_f⟩ := hinv.fv_some hfn
  refine ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, fun h2 => ?_, hmem_f, fun nq hnq => ?_⟩
  · obtain ⟨ho_ne, ho_mem, ho_nep⟩ := hoo_f (by omega)
    have ho_ol : other_old.toNat ∈ olits := by
      have := hinv.kept_sub _ ho_mem; rwa [htake_all] at this
    have ho_pos : 0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat := by
      rcases hrest_f _ ho_mem with heq | ⟨hp, _⟩
      · exact absurd heq ho_nep
      · exact hp
    exact ⟨ho_ne, hol_eq ▸ ho_ol, ho_nep, ho_pos, ho_mem, hmem_f⟩
  · have hnq_ol : nq ∈ olits := by have := hinv.kept_sub nq hnq; rwa [htake_all] at this
    exact ⟨hol_eq ▸ hnq_ol, hrest_f nq hnq⟩

private structure InnerSt (old_sz_n : Nat) where
  new_sz : BitVec 32
  forced_v : BitVec 32
  other_old : BitVec 32
  i : BitVec 32
  hi_le : i.toNat ≤ old_sz_n
  hns_le : new_sz.toNat ≤ i.toNat

private def ArenaInnerInv (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F_cur : List (List Nat)) (ncv : Nat) (hp : BitVec 64) (h : FullHdr)
    (old_cv src dst : BitVec 64) (inv lvl rsns_orig rsnsL ws1 wvecL wstkL ll wsL arL :
      List (BitVec 32)) (vals : List (BitVec 8)) (wlL wuL nbL oomL : BitVec 64)
    (R : Mem 64 → Prop) (old_sz hdr : BitVec 32) (olits : List Nat)
    (st : InnerSt old_sz.toNat) (mI : Mem 64) : Prop :=
  ∃ arI : List (BitVec 32), arI.length = h.arena_cap.toNat ∧
    (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + st.new_sz.toNat ≤ k) →
      k < h.arena_len.toNat → arI[k]? = arL[k]?) ∧
    (let kept := ((arI.drop (dst.toNat + 3)).take st.new_sz.toNat).map BitVec.toNat
     (∀ j < st.new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
     (kept.map (· / 2)).Nodup ∧
     (∀ x ∈ kept, x / 2 < ncv ∧
       (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take st.i.toNat).map (· / 2)) ∧
     (∀ l ∈ olits.take st.i.toNat, l ∈ kept.map (compactUnmapLit inv) ∨
       (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) ∧
     InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig st.i.toNat
       st.new_sz.toNat (kept.map (compactUnmapLit inv)) st.forced_v st.other_old) ∧
    (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆ array (t := i32) h.arena arI ⋆
      array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsnsL ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆
      array (t := i32) h.last_learned ll ⋆ array (t := i32) h.wsort wsL ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI

private theorem arena_inner_kept_branch {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {Js_3 : Cont [.bool, i32, i32, i32, i32]}
    {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv src dst : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 wvecL wstkL ll wsL arL ar_orig arI : List (BitVec 32)}
    {vals : List (BitVec 8)} {wlL wuL nbL oomL : BitVec 64} {R : Mem 64 → Prop}
    {old_sz hdr lit ld_8 ld_9 : BitVec 32} {ld_7 : BitVec 8} {olits : List Nat}
    {stI : InnerSt old_sz.toNat} {mI : Mem 64} {nv : Nat}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hcv_le : old_cv.toNat ≤ h.max_vars.toNat) (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (harI_len : arI.length = h.arena_cap.toNat) (_hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat) (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (_hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hd_le : dst.toNat ≤ src.toNat) (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hol_eq : olits = arenaClauseLits ar_orig src.toNat)
    (hhdr_eq : hdr = ar_orig[src.toNat]?.getD 0#32) (hol_nd : (olits.map (· / 2)).Nodup)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hi_lt : stI.i.toNat < old_sz.toNat) (hlit_lt_cv : lit.toNat < 2 * old_cv.toNat)
    (htake_succ : olits.take (stI.i.toNat + 1) = olits.take stI.i.toNat ++ [lit.toNat])
    (hnv : nv < ncv) (_hm_l : ws1[lit.toNat / 2]? = some (BitVec.ofNat 32 nv))
    (hi_l : inv[nv]? = some (BitVec.ofNat 32 (lit.toNat / 2)))
    (hld7 : ld_7 = vals[lit.toNat]?.getD 0#8)
    (hld8 : ld_8 = lvl[lit.toNat / 2]?.getD 0#32)
    (hld9 : ld_9 = BitVec.ofNat 32 nv)
    (hnot_skip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧ vals[lit.toNat]?.getD 0#8 = 0xFF#8))
    (hpresI : ∀ k, (k < dst.toNat ∨ dst.toNat + 3 + stI.new_sz.toNat ≤ k) →
      k < h.arena_len.toNat → arI[k]? = arL[k]?)
    (hjl : ∀ j < stI.new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hndK : ((((arI.drop (dst.toNat + 3)).take stI.new_sz.toNat).map BitVec.toNat).map
      (· / 2)).Nodup)
    (hcovK : ∀ x ∈ ((arI.drop (dst.toNat + 3)).take stI.new_sz.toNat).map BitVec.toNat,
      x / 2 < ncv ∧ (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take stI.i.toNat).map (· / 2))
    (hsubK : ∀ l ∈ olits.take stI.i.toNat,
      l ∈ (((arI.drop (dst.toNat + 3)).take stI.new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv) ∨
      (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])))
    (hri : InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig stI.i.toNat
      stI.new_sz.toNat
      ((((arI.drop (dst.toNat + 3)).take stI.new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))
      stI.forced_v stI.other_old)
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆ array (t := i32) h.arena arI ⋆
      array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsnsL ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆
      array (t := i32) h.last_learned ll ⋆ array (t := i32) h.wsort wsL ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hJs3 : ∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mJ : Mem 64),
      (xs.2.2.2.2.1 = stI.i ∧ ∃ hns : xs.2.1.toNat ≤ stI.i.toNat + 1,
        ArenaInnerInv F F_cur ncv hp h old_cv src dst inv lvl rsns_orig rsnsL ws1 wvecL
          wstkL ll wsL arL vals wlL wuL nbL oomL R old_sz hdr olits
          ⟨xs.2.1, xs.2.2.1, xs.2.2.2.1, stI.i + 1#32, by
            have := bv32_add1_bv_toNat (x := stI.i); omega, by
            have := bv32_add1_bv_toNat (x := stI.i); omega⟩ mJ) →
      Js_3 xs mJ) :
    wp Γ Q X
      (Expr.group (sig := [[i32, i32]]) (fun _Js =>
       Blocks.cons (fun p_47 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 3, ())⟩ fun p_48 =>
       Expr.let_ ⟨OpCode.zext 32 64, (Arg.var stI.new_sz, ())⟩ fun p_49 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var p_48.fst, Arg.var p_49.fst, ())⟩ fun p_50 =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p_50.fst, Arg.imm 4, ())⟩ fun p_51 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var h.arena, Arg.var p_51.fst, ())⟩ fun p_52 =>
       Expr.let_ ⟨OpCode.shl i32, (Arg.var ld_9, Arg.imm 1, ())⟩ fun p_53 =>
       Expr.let_ ⟨OpCode.and i32, (Arg.var lit, Arg.imm 1, ())⟩ fun p_54 =>
       Expr.let_ ⟨OpCode.or i32, (Arg.var p_53.fst, Arg.var p_54.fst, ())⟩ fun p_55 =>
       Expr.store (Arg.var p_55.fst) (Arg.var p_52.fst)
       (Expr.let_ ⟨OpCode.add i32, (Arg.var stI.new_sz, Arg.imm 1, ())⟩ fun p_56 =>
        Expr.jump Js_3 (Arg.imm false, Arg.var p_56.fst, Arg.var p_47.fst,
          Arg.var p_47.snd.fst, Arg.var stI.i, ()))) Blocks.nil) fun Js =>
       Expr.let_ ⟨OpCode.and i32, (Arg.var hdr, Arg.imm 2097152, ())⟩ fun p_47 =>
       Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p_47.fst, Arg.imm 0, ())⟩
         fun p_48 =>
       Expr.jnz (Arg.var p_48.fst)
       (Expr.group (sig := [[i32, i32]]) (fun _Js_6 =>
        Blocks.cons (fun p_49 =>
        Expr.jump Js.fst (Arg.var p_49.fst, Arg.var p_49.snd.fst, ())) Blocks.nil) fun Js =>
        Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_49 =>
        Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_7, ())⟩ fun p_50 =>
        Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_49.fst, ())⟩ fun p_51 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.sgt i32 Ty.bool rfl, (Arg.var p_50.fst, Arg.var p_51.fst, ())⟩
          fun p_52 =>
        Expr.jnz (Arg.var p_52.fst)
        (Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl, (Arg.var ld_8, Arg.imm 0, ())⟩
          fun p_53 =>
         Expr.jnz (Arg.var p_53.fst)
         (Expr.let_ ⟨OpCode.lshr i32, (Arg.var lit, Arg.imm 1, ())⟩ fun p_54 =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_54.fst, ())⟩ fun p_55 =>
          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_55.fst, Arg.imm 4, ())⟩ fun p_56 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var h.reason, Arg.var p_56.fst, ())⟩ fun p_57 =>
          Expr.load i32 (Arg.var p_57.fst) fun ld =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_58 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var p_58.fst, Arg.var src, ())⟩
            fun p_59 =>
          Expr.jnz (Arg.var p_59.fst)
          (Expr.let_ ⟨OpCode.lshr i32, (Arg.var lit, Arg.imm 1, ())⟩ fun p_60 =>
           Expr.jump Js.fst (Arg.var p_60.fst, Arg.var stI.other_old, ()))
          (Expr.jump Js.fst (Arg.var stI.forced_v, Arg.var lit, ())))
         (Expr.jump Js.fst (Arg.var stI.forced_v, Arg.var lit, ())))
        (Expr.jump Js.fst (Arg.var stI.forced_v, Arg.var lit, ())))
       (Expr.jump Js.fst (Arg.var stI.forced_v, Arg.var stI.other_old, ()))) mI := by
  have hmx := hmax_lt; have hac := hcap_lt
  unfold dimacsBound at hmx hac
  have hal_lt : h.arena_len.toNat < 2 ^ 31 := by omega
  have hsrc_lt : src.toNat < h.arena_len.toNat := by omega
  have hcv_lt : old_cv.toNat < 2 ^ 30 := by omega
  have hncv_le : ncv ≤ old_cv.toNat := hbij.ncv_le
  have hnv30 : nv < 2 ^ 30 := by omega
  have hpack := bv32_lit_pack hnv30 lit
  let lnew : BitVec 32 := (BitVec.ofNat 32 nv <<< 1#32) ||| (lit &&& 1#32)
  have hns_le := stI.hns_le
  have hi_le := stI.hi_le
  have hns1_eq : (stI.new_sz + 1).toNat = stI.new_sz.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hi1_val : (stI.i + 1#32).toNat = stI.i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hd_m4 : ((dst + 3#64 + stI.new_sz.setWidth 64) * 4#64).toNat / 4 =
      dst.toNat + 3 + stI.new_sz.toNat := by
    have hd3s : (dst + 3#64 + stI.new_sz.setWidth 64).toNat = dst.toNat + 3 + stI.new_sz.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [bv64_mul4_div4 (by rw [hd3s]; omega), hd3s]
  have hd_lt : dst.toNat + 3 + stI.new_sz.toNat < arI.length := by omega
  let arI' := arI.set (dst.toNat + 3 + stI.new_sz.toNat) lnew
  let keptU := (((arI.drop (dst.toNat + 3)).take stI.new_sz.toNat).map BitVec.toNat).map
    (compactUnmapLit inv)
  let PostK := fun (xs : Tup Val [i32, i32]) (mK : Mem 64) =>
    mK = mI ∧ InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig
      (stI.i.toNat + 1) (stI.new_sz.toNat + 1) (keptU ++ [lit.toNat]) xs.1 xs.2.1
  have hkeep_fn := fun fv' oo' hbr =>
    arena_inner_reason_keep (fv' := fv') (oo' := oo') hri hpre_r hal_lt hsrc_lt hcv_lt hol_eq
      hhdr_eq hol_nd htake_succ hlit_lt_cv hnot_skip hbr
  have hdom_l := hdom lit.toNat hlit_lt_cv
  have hlit_rsns : lit.toNat / 2 < rsnsL.length := by omega
  have hlit_s1_64 : ((lit >>> (1 : Nat)).setWidth 64).toNat = lit.toNat / 2 := by
    rw [BitVec.toNat_setWidth, bv32_shr1_toNat, Nat.mod_eq_of_lt (by omega)]
  have hlit_s1_m4 : ((lit >>> (1 : Nat)).setWidth 64 * 4#64).toNat / 4 = lit.toNat / 2 := by
    rw [bv64_mul4_div4 (by rw [hlit_s1_64]; omega), hlit_s1_64]
  have h_rsns_eq : ∀ {a b} (ha : a < rsnsL.length) (hb : b < rsnsL.length),
      a = b → rsnsL[a]'ha = rsnsL[b]'hb := by rintro _ _ _ _ rfl; rfl
  refine wp_join_group (ts := [i32, i32]) PostK ?_ ?_
  · rintro _ ⟨fv', oo', ⟨⟩⟩ mK ⟨hmK, hri'⟩
    cases hmK
    sym =>
      fsteps
      ftactic =>
        rename_i arI_raw heq_ar _ hm'
        have har_eq' : arI_raw = arI' := by
          rw [heq_ar]; dsimp only [arI', lnew]; rw [hd_m4, hld9]; rfl
        have hinv_new : (inv[lnew.toNat / 2]?.getD 0#32).toNat = lit.toNat / 2 := by
          have : lnew.toNat / 2 = nv := by rw [hpack]; omega
          rw [this, hi_l, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hum_new : compactUnmapLit inv lnew.toNat = lit.toNat := by
          have h1 := compactUnmapLit_pair (inv := inv) (nv := nv) (ov := lit.toNat / 2)
            (p := lit.toNat % 2)
            (by rw [hi_l, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            (Nat.mod_lt _ (by decide))
          rw [hpack, h1]; omega
        have hkept_eq' :
            ((((arI'.drop (dst.toNat + 3)).take (stI.new_sz.toNat + 1)).map BitVec.toNat).map
              (compactUnmapLit inv)) = keptU ++ [lit.toNat] := by
          have hlen_pre : (arI'.drop (dst.toNat + 3)).take stI.new_sz.toNat =
              (arI.drop (dst.toNat + 3)).take stI.new_sz.toNat := by
            refine List.ext_getElem (by simp [arI']) fun j hj _ => ?_
            simp only [List.length_take, List.length_drop, arI', List.length_set] at hj
            rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem (by simp [arI']; omega),
              ← List.getElem?_eq_getElem (by omega : dst.toNat + 3 + j < arI.length),
              List.getElem?_set_ne (by omega)]
          rw [drop_take_succ (xs := arI') (off := dst.toNat + 3) (n := stI.new_sz.toNat)
            (by simp [arI']; omega), hlen_pre]
          have hset : arI'[dst.toNat + 3 + stI.new_sz.toNat]'(by simp [arI']; exact hd_lt) =
              lnew := List.getElem_set_self _
          simp [keptU, hset, hum_new]
        have hlnew_lt : lnew.toNat < 2 * ncv := by rw [hpack]; omega
        have hpost := arena_inner_post_step hd_lt rfl hol_nd htake_succ hjl hndK hcovK hsubK
          hlnew_lt hinv_new hum_new (fun h1 h2 heq => compactBijOk_inv_inj hbij h1 h2 heq)
        refine ⟨rfl, by rw [hns1_eq]; omega,
          arI', by simp [arI', harI_len], fun k hk hk_al => ?_, ?_, ?_⟩
        · rw [List.getElem?_set_ne (by dsimp only at hk; rw [hns1_eq] at hk; omega)]
          exact hpresI k (hk.elim Or.inl fun h2 => Or.inr (by
            dsimp only at h2; rw [hns1_eq] at h2; omega)) hk_al
        · dsimp only; rw [hns1_eq, hi1_val]
          refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2, ?_⟩
          rw [hkept_eq']; exact hri'
        · rw [← har_eq']; simpa only [Std.ExtHashMap.sep_assoc] using hm'
  · intro Js hJs
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_group (ts := [i32, i32]) PostK
            (fun _ ⟨a, b, ⟨⟩⟩ m6 hm6 => hJs (a, b, ()) m6 hm6) ?_
          intro Js_6 hJs6
          have hhdr_nz : (hdr &&& 0x200000#32) ≠ 0#32 := hc
          have hhdr_f : ((hdr &&& 0x200000#32) = 0#32) = False := eq_false hhdr_nz
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hsgt hpos_hc
                have hpos_v : vals[lit.toNat]?.getD 0#8 = 1#8 := by
                  have hsgt' : (0#32 : BitVec 32).slt (ld_7.signExtend 32) = true := hsgt
                  rw [hld7] at hsgt'; exact (bv8_sext32_sgt0_iff hdom_l).mp hsgt'
                have hpos_l : 0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat := by
                  have hc0 : 0 < ld_8.toNat := hpos_hc
                  rwa [hld8] at hc0
                have hrl : (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat := by
                  rw [List.getElem?_eq_getElem hlit_rsns, Option.getD_some]
                  have heq := congrArg BitVec.toNat hc
                  erw [← h_rsns_eq _ hlit_rsns (bv32_shr1_toNat lit)]
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at heq
                  exact heq
                have hrs_eq := (compactArenaReasonsInv_rsns_eq_src hr_invL hpreL hsrc_lt
                  hal_lt hd_le (v := lit.toNat / 2) (s := lit.toNat % 2)
                  (by omega) (Nat.mod_lt _ (by decide))
                  (by rw [show 2 * (lit.toNat / 2) + lit.toNat % 2 = lit.toNat by omega]
                      exact hpos_v)
                  hpos_l).mp hrl
                refine ⟨rfl, hkeep_fn (lit >>> (1 : Nat)) stI.other_old ?_⟩
                split
                · rename_i h0; exact absurd h0 hhdr_nz
                · split
                  · rfl
                  · rename_i hneg; exact absurd ⟨hpos_v, hpos_l, hrs_eq⟩ hneg
            · ftactic =>
                rename_i hsgt hpos_hc
                have hpos_v : vals[lit.toNat]?.getD 0#8 = 1#8 := by
                  have hsgt' : (0#32 : BitVec 32).slt (ld_7.signExtend 32) = true := hsgt
                  rw [hld7] at hsgt'; exact (bv8_sext32_sgt0_iff hdom_l).mp hsgt'
                have hpos_l : 0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat := by
                  have hc0 : 0 < ld_8.toNat := hpos_hc
                  rwa [hld8] at hc0
                have hrl : (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ src.toNat := by
                  rw [List.getElem?_eq_getElem hlit_rsns, Option.getD_some]
                  intro heq; apply hc
                  have heq64 : (rsnsL[lit.toNat / 2]'hlit_rsns).setWidth 64 = src := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                    exact heq
                  erw [h_rsns_eq _ hlit_rsns (bv32_shr1_toNat lit)]; exact heq64
                have hrs_ne : (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ src.toNat :=
                  fun h => hrl ((compactArenaReasonsInv_rsns_eq_src hr_invL hpreL
                    hsrc_lt hal_lt hd_le (v := lit.toNat / 2) (s := lit.toNat % 2)
                    (by omega) (Nat.mod_lt _ (by decide))
                    (by rw [show 2 * (lit.toNat / 2) + lit.toNat % 2 = lit.toNat by omega]
                        exact hpos_v)
                    hpos_l).mpr h)
                refine ⟨rfl, hkeep_fn stI.forced_v lit ?_⟩
                split
                · rename_i h0; exact absurd h0 hhdr_nz
                · split
                  · rename_i hpos; exact absurd hpos.2.2 hrs_ne
                  · rfl
            · ftactic =>
                have hnl : ¬ 0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat := by
                  have hc0 : ¬ 0 < ld_8.toNat := hc
                  rwa [hld8] at hc0
                refine ⟨rfl, hkeep_fn stI.forced_v lit ?_⟩
                simp only [hhdr_f, hnl, and_false, false_and, ↓reduceIte]
            · ftactic =>
                have hnv : vals[lit.toNat]?.getD 0#8 ≠ 1#8 := by
                  intro hv1
                  have h1 := (bv8_sext32_sgt0_iff hdom_l).mpr hv1
                  rw [← hld7, hc] at h1; cases h1
                refine ⟨rfl, hkeep_fn stI.forced_v lit ?_⟩
                simp only [hhdr_f, hnv, false_and, ↓reduceIte]
      · ftactic =>
          have hhdr0 : (hdr &&& 0x200000#32) = 0#32 := hc
          refine ⟨rfl, hkeep_fn stI.forced_v stI.other_old ?_⟩
          simp only [hhdr0, ↓reduceIte]

/-- Framed WP proof for literal remapping & satisfied/falsified filtering (`arenaInnerExpr`). -/
public theorem kissat_compact_arena_inner {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {Ji : Cont [.bool, i32, i32, i32, i32]} {F_cur : List (List Nat)} {ncv : Nat}
    {hp : BitVec 64} {h : FullHdr} {old_cv nlits src dst : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 wvecL wstkL ll wsL arL ar_orig : List (BitVec 32)}
    {vals : List (BitVec 8)} {wlL wuL nbL oomL : BitVec 64} {R : Mem 64 → Prop}
    {old_sz hdr : BitVec 32} {olits : List Nat} {mL : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (harL_len : arL.length = h.arena_cap.toNat) (har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hfent : ∀ l < 2 * old_cv.toNat, (lvl[l / 2]?.getD 0#32).toNat = 0 →
      vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hd_le : dst.toNat ≤ src.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hol_eq : olits = arenaClauseLits ar_orig src.toNat)
    (hhdr_eq : hdr = ar_orig[src.toNat]?.getD 0#32)
    (hol_len : olits.length = old_sz.toNat)
    (hol_mem : ∀ j < old_sz.toNat,
      olits[j]? = (ar_orig[src.toNat + 3 + j]?).map BitVec.toNat)
    (hol_lt : ∀ l ∈ olits, l < 2 * old_cv.toNat)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (hent_ol : (cnfOfClauses F_cur).EntailsClause (cnfClause olits))
    (har_tail_inner : ∀ j, src.toNat + 3 ≤ j → j < src.toNat + 3 + old_sz.toNat →
      arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hmL : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      array (t := i32) h.arena arL ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mL)
    (hJi : ∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mI : Mem 64),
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
          ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
            xs.1 xs.2.1.toNat
            ((((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat).map
              (compactUnmapLit inv))
            xs.2.2.1 xs.2.2.2.1 ∧
          (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
            array (t := i32) h.arena arI ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
            array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
            array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
            array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI) →
      Ji xs mI) :
    wp Γ Q X
      (arenaInnerExpr Val Cont src dst nlits h.arena h.values h.level h.reason h.work_stk1
        old_sz hdr Ji) mL := by
  have hmx := hmax_lt; have hac := hcap_lt
  unfold dimacsBound at hmx hac
  have hal_lt : h.arena_len.toNat < 2 ^ 31 := by omega
  have hsrc_lt : src.toNat < h.arena_len.toNat := by omega
  have hcv_lt : old_cv.toNat < 2 ^ 30 := by omega
  unfold arenaInnerExpr
  let Inv := ArenaInnerInv F F_cur ncv hp h old_cv src dst inv lvl rsns_orig rsnsL ws1 wvecL
    wstkL ll wsL arL vals wlL wuL nbL oomL R old_sz hdr olits
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun st : InnerSt old_sz.toNat =>
          (st.new_sz, st.forced_v, st.other_old, st.i, ()))
        (fun st => old_sz.toNat - st.i.toNat) Inv (fun Ji' hLoopI => ?_) ?_
      · sym =>
          fsteps
          ftactic =>
            refine hLoopI ⟨0#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, Nat.zero_le _, Nat.zero_le _⟩
              mL ⟨arL, harL_len, fun _ _ _ => rfl, ?_, hmL⟩
            have hz0 : (0#32 : BitVec 32).toNat = 0 := rfl
            refine ⟨(fun j hj => by rw [hz0] at hj; exact absurd hj (Nat.not_lt_zero j)),
              (by dsimp only; rw [hz0, List.take_zero]; exact List.nodup_nil),
              (by dsimp only; rw [hz0, List.take_zero, List.map_nil]
                  exact fun _ hx => by cases hx),
              (by rw [hz0, List.take_zero]; exact fun _ hl => by cases hl), ?_⟩
            dsimp only; rw [hz0, List.take_zero]
            exact ⟨(fun _ h => by simp at h), (fun _ h => by simp at h),
              (fun _ _ hl => by cases hl), (fun _ h1 => by omega),
              (fun h => absurd rfl h)⟩
      · rintro Ji' stI mI ⟨arI, harI_len, hpresI, hsatI, hmI⟩ hLoopI
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : stI.i.toNat < old_sz.toNat := hc
              have hst_ns := stI.hns_le
              have hst_hi := stI.hi_le
              have hsi_eq : (src + 3#64 + stI.i.setWidth 64).toNat =
                  src.toNat + 3 + stI.i.toNat := by
                rw [BitVec.toNat_add, BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
                  BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              have hsi_m4 : ((src + 3#64 + stI.i.setWidth 64) * 4#64).toNat / 4 =
                  src.toNat + 3 + stI.i.toNat := by
                rw [bv64_mul4_div4 (by rw [hsi_eq]; omega), hsi_eq]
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
              have hidx_e : (src.toNat + 3 + stI.i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                  src.toNat + 3 + stI.i.toNat := by
                have hlt1 : src.toNat + 3 + stI.i.toNat < 2 ^ 64 := by omega
                have hlt2 : 4 < 2 ^ 64 := by decide
                have hlt3 : (src.toNat + 3 + stI.i.toNat) * 4 < 2 ^ 64 := by omega
                rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3]; omega
              have h_lit_raw :
                  arI[(src.toNat + 3 + stI.i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                    rw [hidx_e]; exact hsi_lt) = lit := h_ar_eq _ hsi_lt hidx_e
              have hi1_val : (stI.i + 1#32).toNat = stI.i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hi1_val_1 : (stI.i + 1).toNat = stI.i.toNat + 1 := hi1_val
              have hlit_vals : lit.toNat < vals.length := by omega
              have hlit_lvl : lit.toNat / 2 < lvl.length := by omega
              have hlit_ws1 : lit.toNat / 2 < ws1.length := by omega
              have hlit_z64 : (lit.setWidth 64).toNat = lit.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
              have hlit_s1_64 : ((lit >>> (1 : Nat)).setWidth 64).toNat = lit.toNat / 2 := by
                rw [BitVec.toNat_setWidth, bv32_shr1_toNat, Nat.mod_eq_of_lt (by omega)]
              have hlit_s1_m4 : ((lit >>> (1 : Nat)).setWidth 64 * 4#64).toNat / 4 =
                  lit.toNat / 2 := by
                rw [bv64_mul4_div4 (by rw [hlit_s1_64]; omega), hlit_s1_64]
              have h_vals_eq : ∀ {a b} (ha : a < vals.length) (hb : b < vals.length),
                  a = b → vals[a]'ha = vals[b]'hb := by rintro _ _ _ _ rfl; rfl
              have h_lvl_eq : ∀ {a b} (ha : a < lvl.length) (hb : b < lvl.length),
                  a = b → lvl[a]'ha = lvl[b]'hb := by rintro _ _ _ _ rfl; rfl
              have h_ws1_eq : ∀ {a b} (ha : a < ws1.length) (hb : b < ws1.length),
                  a = b → ws1[a]'ha = ws1[b]'hb := by rintro _ _ _ _ rfl; rfl
              have hws1_raw_eq :
                  ws1[(arI[(src.toNat + 3 + stI.i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4] >>>
                    1).toNat]'(by rw [h_lit_raw, bv32_shr1_toNat]; exact hlit_ws1) =
                    ws1[lit.toNat / 2]'hlit_ws1 :=
                h_ws1_eq _ hlit_ws1 (by rw [h_lit_raw, bv32_shr1_toNat])
              have hlvl_raw_eq :
                  lvl[(arI[(src.toNat + 3 + stI.i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4] >>>
                    1).toNat]'(by rw [h_lit_raw, bv32_shr1_toNat]; exact hlit_lvl) =
                    lvl[lit.toNat / 2]'hlit_lvl :=
                h_lvl_eq _ hlit_lvl (by rw [h_lit_raw, bv32_shr1_toNat])
              have hvals_raw_eq :
                  vals[(arI[(src.toNat + 3 + stI.i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                    4]).toNat]'(by rw [h_lit_raw]; exact hlit_vals) =
                    vals[lit.toNat]'hlit_vals :=
                h_vals_eq _ hlit_vals (by rw [h_lit_raw])
              sym =>
                fsteps_nogrp
                ftactic =>
                  let PostJ := fun (xs : Tup Val [.bool, i32, i32, i32, i32]) (mJ : Mem 64) =>
                    xs.2.2.2.2.1 = stI.i ∧ ∃ hns : xs.2.1.toNat ≤ stI.i.toNat + 1,
                      Inv ⟨xs.2.1, xs.2.2.1, xs.2.2.2.1, stI.i + 1#32,
                        by rw [hi1_val]; omega, by rw [hi1_val]; exact hns⟩ mJ
                  refine wp_join_group (ts := [.bool, i32, i32, i32, i32]) PostJ ?_ ?_
                  · rintro _ ⟨_, nsz', fv', oo', ii', ⟨⟩⟩ mJ ⟨hii', hns', hinv'⟩
                    dsimp only at hii'; subst hii'
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hLoopI ⟨nsz', fv', oo', stI.i + 1#32, by rw [hi1_val]; omega,
                          by rw [hi1_val]; exact hns'⟩ mJ (by dsimp only; rw [hi1_val]; omega) hinv'
                  · intro Js_3 hJs3
                    have hlit_lt64 : lit.toNat < 2 * old_cv.toNat := hlit_lt_cv
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        let PostJ4 := fun (_ : Tup Val []) (m4 : Mem 64) =>
                          m4 = mI ∧ ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
                            vals[lit.toNat]?.getD 0#8 = 1#8)
                        refine wp_join_group (ts := []) PostJ4 ?_ ?_
                        · rintro _ ⟨⟩ m4 ⟨hm4, hnsat0⟩
                          cases hm4
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              let PostJ5 := fun (_ : Tup Val []) (m5 : Mem 64) =>
                                m5 = mI ∧ ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
                                  vals[lit.toNat]?.getD 0#8 = 0xFF#8)
                              refine wp_join_group (ts := []) PostJ5 ?_ ?_
                              · rintro _ ⟨⟩ m5 ⟨hm5, hnskip⟩
                                cases hm5
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hws_ff : ws1[lit.toNat / 2]? = some 0xFFFFFFFF#32 := by
                                        have hc0 := hc
                                        rw [hws1_raw_eq] at hc0
                                        rw [List.getElem?_eq_getElem hlit_ws1]
                                        exact congrArg some hc0
                                      have hws_get : ws1[lit.toNat / 2]?.getD 0xFFFFFFFF#32 =
                                          0xFFFFFFFF#32 := by rw [hws_ff, Option.getD_some]
                                      refine ⟨Nat.le_trans hst_ns hst_hi, arI, harI_len,
                                        hpresI, fun hf => Bool.noConfusion hf, ?_, hmI⟩
                                      exact arena_inner_sat_no_reason hpre_r hal_lt hsrc_lt
                                        (hol_eq ▸ hlit_mem) (Or.inr ⟨hws_get, hnskip⟩)
                                  · ftactic =>
                                      have hneq_raw := hc
                                      have hmap_ne : ws1[lit.toNat / 2]? ≠ some 0xFFFFFFFF#32 := by
                                        intro heq
                                        rw [List.getElem?_eq_getElem hlit_ws1] at heq
                                        rw [hws1_raw_eq] at hneq_raw
                                        exact hneq_raw (Option.some.inj heq)
                                      rcases hbij.map_ok (lit.toNat / 2) (by omega) with
                                          hff | ⟨nv, hnv, _hnv_le, hm_l, hi_l⟩
                                      · exact absurd hff hmap_ne
                                      · obtain ⟨hjl, hndK, hcovK, hsubK, hri⟩ := hsatI
                                        let litG :=
                                          arI[((src + 3#64 + stI.i.setWidth 64) * 4#64).toNat / 4]'
                                            (by rw [hsi_m4]; exact hsi_lt)
                                        have hlg : litG = lit := h_lit_eq
                                        have hld7 :
                                            vals[litG.toNat]'(by rw [hlg]; exact hlit_vals) =
                                            vals[litG.toNat]?.getD 0#8 := by
                                          rw [List.getElem?_eq_getElem
                                              (by rw [hlg]; exact hlit_vals),
                                            Option.getD_some]
                                        have hld8 :
                                            lvl[(litG >>> (1 : Nat)).toNat]'(by
                                              rw [hlg, bv32_shr1_toNat]; exact hlit_lvl) =
                                            lvl[litG.toNat / 2]?.getD 0#32 := by
                                          rw [List.getElem?_eq_getElem
                                              (by rw [hlg]; exact hlit_lvl),
                                            Option.getD_some]
                                          exact h_lvl_eq _ (by rw [hlg]; exact hlit_lvl)
                                            (bv32_shr1_toNat litG)
                                        have hld9 :
                                            ws1[(litG >>> (1 : Nat)).toNat]'(by
                                              rw [hlg, bv32_shr1_toNat]; exact hlit_ws1) =
                                            BitVec.ofNat 32 nv := by
                                          rw [h_ws1_eq _ hlit_ws1 (by rw [bv32_shr1_toNat, hlg])]
                                          have h1 := hm_l
                                          rw [List.getElem?_eq_getElem hlit_ws1] at h1
                                          exact Option.some.inj h1
                                        dsimp only
                                        exact arena_inner_kept_branch hmax_lt hcap_lt hcv_le hal_le
                                          harI_len hvals_len hlvl_len hrsns_len hws1_len hbij hdom
                                          hd_le hfit_src hol_eq hhdr_eq hol_nd hpreL hpre_r hr_invL
                                          hi_lt (by rw [h_lit_eq]; exact hlit_lt_cv)
                                          (by rw [h_lit_eq]; exact htake_succ) hnv
                                          (by rw [h_lit_eq]; exact hm_l)
                                          (by rw [h_lit_eq]; exact hi_l) hld7 hld8 hld9
                                          (by rw [h_lit_eq]; exact hnskip) hpresI hjl hndK hcovK
                                          hsubK hri hmI hJs3
                              · intro Js_5 hJs5
                                have hdom_l := hdom lit.toNat hlit_lt_cv
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      rename_i hl_hc
                                      have hl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 := by
                                        rw [hlvl_raw_eq] at hl_hc
                                        rw [List.getElem?_eq_getElem hlit_lvl, Option.getD_some,
                                          hl_hc]; rfl
                                      have hff : vals[lit.toNat]?.getD 0#8 = 0xFF#8 := by
                                        have hslt := hc
                                        rw [hvals_raw_eq, ← Option.getD_some
                                          (a := vals[lit.toNat]'hlit_vals) (b := 0#8),
                                          ← List.getElem?_eq_getElem hlit_vals] at hslt
                                        exact (bv8_sext32_slt0_iff hdom_l).mp hslt
                                      have hent_neg : (cnfOfClauses F_cur).EntailsClause
                                          (cnfClause [lit.toNat ^^^ 1]) :=
                                        hfent lit.toNat hlit_lt_cv hl0 hff
                                      obtain ⟨hjl, hndK, hcovK, hsubK, hri⟩ := hsatI
                                      refine hLoopI ⟨stI.new_sz, stI.forced_v, stI.other_old,
                                        stI.i + 1, by rw [hi1_val_1]; omega,
                                        by rw [hi1_val_1]; omega⟩ mI
                                        (by dsimp only; rw [hi1_val_1]; omega) ?_
                                      refine ⟨arI, harI_len, hpresI, ?_, hmI⟩
                                      dsimp only; rw [hi1_val_1, htake_succ]
                                      refine ⟨hjl, hndK, (fun x hx => ?_), (fun l hl => ?_), ?_⟩
                                      · obtain ⟨h1, h2⟩ := hcovK x hx
                                        refine ⟨h1, ?_⟩
                                        rw [List.map_append]; exact List.mem_append_left _ h2
                                      · rw [List.mem_append, List.mem_singleton] at hl
                                        rcases hl with hl | rfl
                                        · exact hsubK l hl
                                        · exact Or.inr ⟨hlit_lt_cv, hl0, hent_neg⟩
                                      · exact arena_inner_reason_skip hri htake_succ hl0 hff
                                  · ftactic =>
                                      refine ⟨rfl, fun ⟨_, hff⟩ => by
                                        have hs0 := (bv8_sext32_slt0_iff hdom_l).mpr
                                          hff
                                        rw [List.getElem?_eq_getElem hlit_vals,
                                          Option.getD_some] at hs0
                                        have hc0 := hc
                                        rw [hvals_raw_eq, hs0] at hc0; cases hc0⟩
                                  · ftactic =>
                                      refine ⟨rfl, fun ⟨hl0, _⟩ => by
                                        apply hc
                                        have h0 : lvl[lit.toNat / 2]'hlit_lvl = 0#32 := by
                                          apply BitVec.eq_of_toNat_eq
                                          rw [List.getElem?_eq_getElem hlit_lvl,
                                            Option.getD_some] at hl0
                                          exact hl0
                                        rw [hlvl_raw_eq]; exact h0⟩
                        · intro Js_4 hJs4
                          have hdom_l := hdom lit.toNat hlit_lt_cv
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i hl_hc
                                have hl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 := by
                                  rw [hlvl_raw_eq] at hl_hc
                                  rw [List.getElem?_eq_getElem hlit_lvl, Option.getD_some,
                                    hl_hc]; rfl
                                have hv1 : vals[lit.toNat]?.getD 0#8 = 1#8 := by
                                  have hsgt := hc
                                  rw [hvals_raw_eq, ← Option.getD_some
                                    (a := vals[lit.toNat]'hlit_vals) (b := 0#8),
                                    ← List.getElem?_eq_getElem hlit_vals] at hsgt
                                  exact (bv8_sext32_sgt0_iff hdom_l).mp hsgt
                                refine ⟨Nat.le_trans hst_ns hst_hi, arI, harI_len,
                                  hpresI, fun hf => Bool.noConfusion hf, ?_, hmI⟩
                                exact arena_inner_sat_no_reason hpre_r hal_lt hsrc_lt
                                  (hol_eq ▸ hlit_mem) (Or.inl ⟨hl0, hv1⟩)
                            · ftactic =>
                                refine ⟨rfl, fun ⟨_, hv1⟩ => by
                                  have hs0 := (bv8_sext32_sgt0_iff hdom_l).mpr hv1
                                  rw [List.getElem?_eq_getElem hlit_vals, Option.getD_some] at hs0
                                  have hc0 := hc
                                  rw [hvals_raw_eq, hs0] at hc0; cases hc0⟩
                            · ftactic =>
                                refine ⟨rfl, fun ⟨hl0, _⟩ => by
                                  apply hc
                                  have h0 : lvl[lit.toNat / 2]'hlit_lvl = 0#32 := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [List.getElem?_eq_getElem hlit_lvl,
                                      Option.getD_some] at hl0
                                    exact hl0
                                  rw [hlvl_raw_eq]; exact h0⟩
          · ftactic =>
              have hi_lt_le := stI.hi_le
              have hns_i := stI.hns_le
              have hi_eq : stI.i.toNat = old_sz.toNat := by omega
              clear hLoopI Ji'
              sym =>
                fsteps
                ftactic =>
                  obtain ⟨hjl, hndK, _, hsubK, hri⟩ := hsatI
                  have htake_all : olits.take stI.i.toNat = olits := by
                    rw [hi_eq, ← hol_len]; exact List.take_length
                  rw [htake_all] at hsubK; rw [hi_eq] at hri
                  have hlen_kept :
                      ((((arI.drop (dst.toNat + 3)).take stI.new_sz.toNat).map BitVec.toNat).map
                        (compactUnmapLit inv)).length = stI.new_sz.toNat := by
                    simp only [List.length_map, List.length_take, List.length_drop]
                    exact Nat.min_eq_left (by omega)
                  refine ⟨Nat.le_trans hns_i (Nat.le_of_eq hi_eq), arI, harI_len,
                    hpresI, (fun _ => ?_), ?_, hmI⟩
                  · refine ⟨hjl, hndK, compactArena_entails_kept hent_ol fun l hl => ?_⟩
                    rcases hsubK l hl with hin | ⟨_, _, hunit⟩
                    · exact Or.inl hin
                    · exact Or.inr hunit
                  · exact arena_inner_reason_exit hri hpre_r hal_lt hsrc_lt hol_eq hol_len hol_nd
                      hlen_kept hsubK

end LeanQbe.T.Examples.Kissat.Proofs.Compact
