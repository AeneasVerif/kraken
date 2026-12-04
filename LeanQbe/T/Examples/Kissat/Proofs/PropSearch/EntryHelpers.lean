/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_ignore_hot
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.OuterHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.OuterLoop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Shared Entry-Wrapper Expressions & WP Proofs (`Proofs.PropSearch.EntryHelpers`)

Factors the entry guards (`prop >= tend`, `oom != 0`, and `probing != 0`) above
`outerLoopBodyExpr` for `kissat_propagate_ignore_hot`, `kissat_propagate_ignore`,
`kissat_propagate_beyond_conflicts`, and `kissat_search_propagate`.

Zero `Src.*` imports, zero `Proof.*` imports, zero hub imports (`R9`),
zero `public section` (`R2`), `framecalc.check = true` (`R7`).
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
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- Parameterized entry AST for `kissat_propagate_ignore_hot`, `kissat_propagate_ignore`, and
`kissat_propagate_beyond_conflicts`. -/
@[expose] public def propEntryExpr (mode : PropSearchMode) (hasIgnoreCheck : Bool)
    (ignoreArg : Arg Val i64) (hp : BitVec 64) : Expr Val Cont [i64] :=
  outerLd i64 hp 152 fun prop =>
  outerLd i64 hp 144 fun tend =>
  outerCmp64 CmpOp.uge (Arg.var prop) (Arg.var tend) fun c1 =>
  Expr.jnz (Arg.var c1) (Expr.ret (Arg.imm 0#64, ())) (
  outerLd i64 hp 760 fun oom =>
  outerCmp64 CmpOp.ne (Arg.var oom) (Arg.imm 0#64) fun c2 =>
  Expr.jnz (Arg.var c2) (Expr.ret (Arg.imm 2#64, ())) (
  outerLoopBodyExpr mode hasIgnoreCheck ignoreArg hp prop tend))

/-- Entry AST for `kissat_search_propagate`. -/
@[expose] public def searchEntryExpr (hp : BitVec 64) : Expr Val Cont [i64] :=
  outerLd i64 hp 152 fun prop =>
  outerLd i64 hp 144 fun tend =>
  outerCmp64 CmpOp.uge (Arg.var prop) (Arg.var tend) fun c1 =>
  Expr.jnz (Arg.var c1) (Expr.ret (Arg.imm 0#64, ())) (
  outerLd i64 hp 760 fun oom =>
  outerCmp64 CmpOp.ne (Arg.var oom) (Arg.imm 0#64) fun c2 =>
  Expr.jnz (Arg.var c2) (Expr.ret (Arg.imm 2#64, ())) (
  outerLd i64 hp 520 fun prob =>
  outerCmp64 CmpOp.ne (Arg.var prob) (Arg.imm 0#64) fun c3 =>
  Expr.jnz (Arg.var c3)
    (@Expr.call Val Cont [i64] "kissat_propagate_ignore_hot" [i64, i64] [i64]
      (Arg.var hp, Arg.imm 0xFFFFFFFF#64, ()) fun r => Expr.ret (Arg.var r.1, ())) (
  outerLoopBodyExpr modeSearch false (Arg.imm 0xFFFFFFFF#64) hp prop tend)))

/-- Shared FrameCalc WP theorem for `propEntryExpr`. -/
public theorem propEntryExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hasIgnoreCheck : Bool} {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop}
    (hWm : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hAddTicks : mode.dynProb = true → Γ.Has "kissat_add_ticks" addTicksSpec)
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hm6 : M6Geom hp ext) (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena) (hdm : h.dense_mode = 0#64)
    (hdyn : mode.dynProb = false → h.probing = 0#64)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true → mode.useIgnore = false → ignoreVal = 4294967295#64)
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false ∧ ignoreVal = 4294967295#64)
    (hm : (PropSearchM6Mem hp h ext vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals)
      (mFin : Mem 64),
      SearchPropPost (!mode.stopOnConfl) ignoreVal F0 F_cur hp h hFin ext ext' vs vsFin r →
      (PropSearchM6Mem hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) :
    wp Γ Q X (propEntryExpr mode hasIgnoreCheck ignoreArg hp) m := by
  dsimp only [PropSearchM6Mem] at hm
  dsimp only [propEntryExpr, outerLd, outerCmp64, cLet, cLd]
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 0#64 h ext vs m
          (searchPropPost_noop hm6 hb hl hcw hwat hnd (by assumption)) hm
    · ftactic =>
        have hlt : h.propagated.toNat < h.trail_end.toNat := Nat.lt_of_not_le (by assumption)
        exact hQ 2#64 h ext vs m
          (searchPropPost_entry_oom hm6 hb hl hcw hwat hnd hlt (by assumption)) hm
    · ftactic =>
        have hlt : h.propagated.toNat < h.trail_end.toNat := Nat.lt_of_not_le (by assumption)
        exact outerLoopBodyExpr_wp hWm hAddTicks hFlushSlow hFlushWatches hPushOvf hm6 hb hl
          hcw hwat hnd hdm hlt hdyn rfl rfl (by assumption) hign_arg hign_mode hno_ign hm hQ

/-- Shared FrameCalc WP theorem for `searchEntryExpr`. -/
public theorem searchEntryExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {hp : BitVec 64} {R : Mem 64 → Prop}
    (hIgnoreHot : Γ.Has "kissat_propagate_ignore_hot" propagateIgnoreHotSpec)
    (hWm : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hm6 : M6Geom hp ext) (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena) (hdm : h.dense_mode = 0#64)
    (hm : (PropSearchM6Mem hp h ext vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals)
      (mFin : Mem 64),
      SearchPropPost false 0xFFFFFFFF#64 F0 F_cur hp h hFin ext ext' vs vsFin r →
      (PropSearchM6Mem hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) :
    wp Γ Q X (searchEntryExpr hp) m := by
  dsimp only [PropSearchM6Mem] at hm
  dsimp only [searchEntryExpr, outerLd, outerCmp64, cLet, cLd]
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 0#64 h ext vs m
          (searchPropPost_noop hm6 hb hl hcw hwat hnd (by assumption)) hm
    · ftactic =>
        have hlt : h.propagated.toNat < h.trail_end.toNat := Nat.lt_of_not_le (by assumption)
        exact hQ 2#64 h ext vs m
          (searchPropPost_entry_oom hm6 hb hl hcw hwat hnd hlt (by assumption)) hm
    · ftactic =>
        c0_hcall hIgnoreHot
        refine ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hcw, hwat, hnd, hdm, hm,
          fun r h' ext' vs' m' hpost hm'' => hQ r h' ext' vs' m' hpost hm''⟩
    · ftactic =>
        have hlt : h.propagated.toNat < h.trail_end.toNat := Nat.lt_of_not_le (by assumption)
        have hpr_z : h.probing = 0#64 := by assumption
        exact outerLoopBodyExpr_wp hWm (fun ht => by cases ht)
          hFlushSlow hFlushWatches hPushOvf hm6 hb hl hcw hwat hnd hdm hlt
          (fun _ => hpr_z) rfl rfl (by assumption) (Or.inr rfl)
          (fun ht => by cases ht) (fun _ => ⟨rfl, rfl⟩) hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
