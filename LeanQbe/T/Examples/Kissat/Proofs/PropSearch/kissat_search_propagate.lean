/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_search_propagate
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_ignore_hot
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_propagate_ignore_hot
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.OuterHelpers
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Soundness Proof for `kissat_search_propagate`
(`Proofs.PropSearch.kissat_search_propagate`)

Verifies `Src.PropSearch.kissat_search_propagate_body` (with 1-watch-ahead clause prefetch,
unit-assignment watch prefetch, 1-entry-ahead delayed-flush prefetch, and
`clits = ar + (cref + 3)` base hoisting) against `Spec.PropSearch.searchPropagateSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap Std.Sat LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64 LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Backtrack LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Src.PropSearch LeanQbe.T.Examples.Kissat.Proofs.Dense

private noncomputable def searchEntryNewExpr (hp : BitVec 64) : Expr Val Cont [i64] :=
  outerLd i64 hp 152 fun prop => outerLd i64 hp 144 fun tend =>
  outerCmp64 CmpOp.uge (Arg.var prop) (Arg.var tend) fun c1 =>
  Expr.jnz (Arg.var c1) (searchRootFlushExpr true 0#64 hp) (
  outerLd i64 hp 760 fun oom =>
  outerCmp64 CmpOp.ne (Arg.var oom) (Arg.imm 0#64) fun c2 =>
  Expr.jnz (Arg.var c2) (Expr.ret (Arg.imm 2#64, ())) (
  outerLd i64 hp 520 fun prob =>
  outerCmp64 CmpOp.ne (Arg.var prob) (Arg.imm 0#64) fun c3 =>
  Expr.jnz (Arg.var c3)
    (@Expr.call Val Cont [i64] "kissat_propagate_ignore_hot" [i64, i64] [i64]
      (Arg.var hp, Arg.imm 0xFFFFFFFF#64, ()) (fun r => Expr.ret (Arg.var r.1, ())) .auto) (
  outerLoopBodyNewExpr modeSearch (Arg.imm 0xFFFFFFFF#64)
    (postOvfFlushLoopConflNewExpr modeSearch.dynProb modeSearch.hasReplSelf false
      (Arg.imm 0xFFFFFFFF#64)) hp prop tend)))

private theorem searchPropPost_weaken_probing {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h h' : FullHdr} {ext ext' : List (BitVec 64)} {vs vs' : ArrVals}
    {r : BitVec 64} (hpr_nz : h.probing ≠ 0#64)
    (hp0 : SearchPropPost false false 0xFFFFFFFF#64 F0 F_cur hp h h' ext ext' vs vs' r) :
    SearchPropPost true false 0xFFFFFFFF#64 F0 F_cur hp h h' ext ext' vs vs' r :=
  { m6 := hp0.m6, ext_step := hp0.ext_step, hdr := hp0.hdr, bounds := hp0.bounds
    lens := hp0.lens, unowned := hp0.unowned, glue_used_23_eq := hp0.glue_used_23_eq
    core := hp0.core, watch_ok := hp0.watch_ok, nodup := hp0.nodup, arena_perm := hp0.arena_perm
    values_pres := hp0.values_pres, level_pres_vals := hp0.level_pres_vals
    trail_ext := fun _ => hp0.trail_ext (Or.inl rfl)
    rsns_pres := fun _ => hp0.rsns_pres (Or.inl rfl)
    delayed_zero := hp0.delayed_zero, fuel_le := hp0.fuel_le, ret_cases := hp0.ret_cases
    confl_beyond := hp0.confl_beyond
    on_0 := fun hr =>
      let ⟨hp_te, hnd, ho, hf⟩ := hp0.on_0 hr
      ⟨hp_te, fun hnb => ⟨fun hcond => absurd hcond.2.2 hpr_nz,
        fun _ => (hnd hnb).2 (fun hbad => by cases hbad.1)⟩, ho, hf⟩
    on_1 := hp0.on_1, on_2 := hp0.on_2, noop := fun hpe _ => hp0.noop hpe (Or.inl rfl)
    noop_flush := fun _ _ hpr0 => absurd hpr0 hpr_nz
    no_large_pres := hp0.no_large_pres, on_2_trail := hp0.on_2_trail }

private theorem searchPropOomPost_noop {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} (hm6 : M6Geom hp ext)
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hoom : h.oom ≠ 0#64) : SearchPropOomPost F0 F_cur hp h h ext ext vs vs 0#64 :=
  { m6 := hm6, ext_step := M6ExtStep.refl h ext, hdr := PropSearchHdrPres.refl h
    bounds := hb, lens := hl, unowned _ _ := rfl, glue_used_23_eq := rfl
    core := hw, nodup := hnd, arena_perm := arenaPermEq_refl h.arena_len.toNat vs.arena
    fuel_le := Nat.le_refl _, ret_cases := Or.inl rfl, oom_nz := hoom, r_ne_1 := by decide }

private theorem searchPropOomPost_noop_flush {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} (hm6 : M6Geom hp ext)
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hcl0 : h.cur_level = 0#64) (hoom : h.oom ≠ 0#64) :
    let h' := (((((h.set_trail_end 0#64).set_propagated 0#64).set_unflushed 0#64).set_confl_ref
      0xFFFFFFFF#64).set_confl_type 0#64)
    SearchPropOomPost F0 F_cur hp h h' ext ext vs vs 0#64 :=
  { m6 := hm6, ext_step := M6ExtStep.refl h ext, hdr := ⟨by cases h; rfl⟩
    bounds :=
      { dense :=
          { max_vars_lt := hb.dense.max_vars_lt, arena_cap_lt := hb.dense.arena_cap_lt
            wcap_lt := hb.dense.wcap_lt, cur_vars_le := hb.dense.cur_vars_le
            arena_len_le := hb.dense.arena_len_le, wlen_le := hb.dense.wlen_le
            trail_end_le := Nat.zero_le _, propagated_le := Nat.le_refl _ }
        delayed_cap_lt := hb.delayed_cap_lt }
    lens := arrLensOk_congr_hdr (by cases h; rfl) hl, unowned _ _ := rfl, glue_used_23_eq := rfl
    core := coreWitnessInv_flush_trail_zero hw hcl0, nodup := hnd
    arena_perm := arenaPermEq_refl h.arena_len.toNat vs.arena, fuel_le := Nat.le_refl _
    ret_cases := Or.inl rfl, oom_nz := hoom, r_ne_1 := by decide }

private theorem searchPropOomPost_entry_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} (hm6 : M6Geom hp ext)
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hoom : h.oom ≠ 0#64) : SearchPropOomPost F0 F_cur hp h h ext ext vs vs 2#64 :=
  { m6 := hm6, ext_step := M6ExtStep.refl h ext, hdr := PropSearchHdrPres.refl h
    bounds := hb, lens := hl, unowned _ _ := rfl, glue_used_23_eq := rfl
    core := hw, nodup := hnd, arena_perm := arenaPermEq_refl h.arena_len.toNat vs.arena
    fuel_le := Nat.le_refl _, ret_cases := Or.inr (Or.inr rfl), oom_nz := hoom
    r_ne_1 := by decide }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem kissat_search_propagate_body_eq (hp : BitVec 64) :
    @kissat_search_propagate_body Val Cont (hp, ()) = searchEntryNewExpr hp := by
  rfl

/-- FrameCalc WP soundness proof for `kissat_search_propagate`. -/
public theorem kissat_search_propagate_wp (Γ : Env)
    (hIgnoreHot : Γ.Has "kissat_propagate_ignore_hot" propagateIgnoreHotSpec)
    (hWm : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hExtGet : Γ.Has "kissat_ext_get64" extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" extSet64Spec) :
    ∀ a m Q X, searchPropagateSpec a m Q X →
      Func.wp Γ kissat_search_propagate_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hcw, hwat, hnd, hdm, hm, hQ⟩
  unfold Func.wp; rw [kissat_search_propagate_body_eq]
  dsimp only [PropSearchM6Mem] at hm
  dsimp only [searchEntryNewExpr, outerLd, outerCmp64, cLet, cLd]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hge : h.trail_end.toNat ≤ h.propagated.toNat := by assumption
        refine searchRootFlushExpr_wp (hMem := h) (hufReg := fun hf => by cases hf)
          (S := array64 (hp - 2304#64) ext ⋆ ArrSet h propSearchArrs vs ⋆ R)
          (by framecalc using hm) ?_
        intro flushed h' m' hflT hflF hm'
        cases flushed with
        | false =>
          obtain ⟨hneg, heq⟩ := hflF rfl; rw [heq] at hm'
          refine hQ 0#64 h ext vs m' (fun hwat0 => searchPropPost_noop hm6 hb hl hcw hwat0 hnd hge
            (by rcases hneg with hcl | hun | hpr
                · exact Or.inr (Or.inl hcl)
                · exact Or.inr (Or.inr (Or.inl hun))
                · exact Or.inr (Or.inr (Or.inr hpr))))
            (fun hnz => searchPropOomPost_noop hm6 hb hl hcw hnd hnz) (by framecalc using hm')
        | true =>
          obtain ⟨hcl0, hun, hpr0, heq⟩ := hflT rfl; rw [heq] at hm'
          let hFl := (((((h.set_trail_end 0#64).set_propagated 0#64).set_unflushed 0#64
            ).set_confl_ref 0xFFFFFFFF#64).set_confl_type 0#64)
          rw [ArrSet.congr_hdr (h := h) (h' := hFl) (by cases h; rfl)] at hm'
          exact hQ 0#64 hFl ext vs m'
            (fun hwat0 => searchPropPost_noop_flush hm6 hb hl hcw hwat0 hnd hge hcl0 hun hpr0)
            (fun hnz => searchPropOomPost_noop_flush hm6 hb hl hcw hnd hcl0 hnz)
            (by framecalc using hm')
    · ftactic =>
        have hlt : h.propagated.toNat < h.trail_end.toNat := Nat.lt_of_not_le (by assumption)
        have hoom_nz : h.oom ≠ 0#64 := by assumption
        exact hQ 2#64 h ext vs m
          (fun hwat0 => searchPropPost_entry_oom hm6 hb hl hcw hwat0 hnd hlt hoom_nz)
          (fun hnz => searchPropOomPost_entry_oom hm6 hb hl hcw hnd hnz) hm
    · ftactic =>
        have hoom_z : h.oom = 0#64 := by assumption
        have hpr_nz : h.probing ≠ 0#64 := by assumption
        c0_hcall hIgnoreHot
        exact ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hcw, hwat hoom_z, hnd, hdm, hm,
          fun r h' ext' vs' m' hpost hm'' =>
            hQ r h' ext' vs' m' (fun _ => searchPropPost_weaken_probing hpr_nz hpost)
              (fun hnz => absurd hoom_z hnz) hm''⟩
    · ftactic =>
        have hoom_z : h.oom = 0#64 := by assumption
        have hlt : h.propagated.toNat < h.trail_end.toNat := Nat.lt_of_not_le (by assumption)
        have hpr_z : h.probing = 0#64 := by assumption
        exact outerLoopBodyNewExpr_wp (mode := modeSearch) (hasIgnoreCheck := false)
          (ignoreArg := Arg.imm 0xFFFFFFFF#64) (ignoreVal := 0xFFFFFFFF#64)
          hWm (fun ht => by cases ht) hFlushSlow (fun _ => hExtGet) (fun _ => hExtSet)
          (fun hwv har hws hnl hinv hpM hc0 hc1 hst hnlv hnon him hni hm0 hj1 =>
            postOvfFlushLoopConflNewExpr_wp hFlushWatches hPushOvf hDeact hwv har hws hnl rfl
              hinv hpM hc0 hc1 hst hnlv hnon (Or.inr rfl) him hni hm0 hj1)
          (fun _ => rfl) hm6 hb hl hcw (hwat hoom_z) hnd hdm hlt (fun _ => hpr_z) rfl rfl
          (by assumption) (Or.inr rfl) (fun ht => by cases ht) (fun _ => ⟨rfl, rfl⟩) hm
          (fun r hFin ext' vsFin mFin hpost hmFin =>
            hQ r hFin ext' vsFin mFin (fun _ => hpost) (fun hnz => absurd hoom_z hnz) hmFin)

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
