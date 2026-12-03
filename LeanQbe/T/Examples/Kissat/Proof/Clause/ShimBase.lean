/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proof.Clause.Helpers
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts4

/-!
# Stage-2b Legacy Bridge Primitives for `Kissat.Clause` (`Proof.Clause.ShimBase`)

Pure arena/watch invariant bridges, `ArrSet` frame carving & `mkClauseState`
reconstruction, `FullHdr` bounds invariants, and dependency spec adapters
refining `Proof.Clause.Spec.deps` onto `Proofs.Clause.*SpecWith`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proof.Clause.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure Arena/Watch Projection Bridges & Header Helpers -/

public theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem arenaSkipShrk_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ p fuel, Spec.Arena.arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel
  | _, 0 => rfl
  | p, fuel + 1 => by
    unfold Spec.Arena.arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact arenaSkipShrk_eq_legacy ar alen (p + 1) fuel
      · rfl
    · rfl

private theorem arenaNextOff_eq_legacy (ar : List (BitVec 32)) (alen cref : Nat) :
    Spec.Arena.arenaNextOff ar alen cref = fullArenaNextOff ar alen cref := by
  unfold Spec.Arena.arenaNextOff fullArenaNextOff
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · exact arenaSkipShrk_eq_legacy ar alen _ _
      · rfl

private theorem arenaScanRefs_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, Spec.Dense.arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold Spec.Dense.arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_legacy, arenaScanRefs_eq_legacy]
    · rfl

public theorem arenaClauseRefs_eq_legacy (k : FullCoreState) :
    Spec.Dense.arenaClauseRefs k.arena k.arena_len = fullArenaClauseRefsCore k :=
  arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

public theorem watchStackLayout_of_legacy {k : FullCoreState}
    (h : Proof.Spec.WatchStackLayout k) :
    Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk :=
  { bounds := h.bounds, pos_off := h.pos_off, disjoint := h.disjoint,
    no_sentinel := h.no_sentinel }

public theorem watchStackLayout_to_legacy {k : FullCoreState}
    (h : Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk) :
    Proof.Spec.WatchStackLayout k :=
  { bounds := h.bounds, pos_off := h.pos_off, disjoint := h.disjoint,
    no_sentinel := h.no_sentinel }

private theorem watchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.WatchSliceOk F_cur k lit p rem) :
    Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs.symm ▸ h5) ih

private theorem watchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.WatchSliceOk F_cur k lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs ▸ h5) ih

public theorem watchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.WatchesInv F_cur k) :
    Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩

public theorem watchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk) :
    Proof.Spec.WatchesInv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, fun l hl => watchSliceOk_to_legacy (h.slices l hl)⟩

public theorem arenaClausesInv_of_legacy {fcfg : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : FullArenaClausesInv fcfg F_cur k) :
    Spec.Dense.ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena := by
  have hrefs := arenaClauseRefs_eq_legacy k
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hrefs] at hr
    have hwf := h.refs_wf r hr
    simp only [arenaNextOff_eq_legacy] at hwf ⊢
    exact hwf
  · rw [hrefs] at hr; exact h.shrk_term r hr
  · rw [hrefs] at hr; exact h.lits_lt r hr
  · rw [hrefs] at hr; exact h.entails r hr

public theorem arenaVarsNodup_to_legacy {s : FullState}
    (h : Spec.Dense.ArenaVarsNodup s.core.arena_len s.core.arena) :
    FullArenaVarsNodup s := fun r hr hng => by
  change r ∈ fullArenaClauseRefsCore s.core at hr
  rw [← arenaClauseRefs_eq_legacy] at hr
  exact h r hr hng

public theorem arenaVarsNodup_of_legacy {s : FullState} (h : FullArenaVarsNodup s) :
    Spec.Dense.ArenaVarsNodup s.core.arena_len s.core.arena := fun r hr hng => by
  rw [arenaClauseRefs_eq_legacy] at hr
  exact h r hr hng

public theorem hdr_cap_toNat_eqs (fcfg : FullCfg) (s : FullState) :
    let h := toFullHdr fcfg s
    h.max_vars.toNat = fcfg.max_vars ∧
    h.arena_cap.toNat = fcfg.arena_cap ∧
    h.wcap.toNat = fcfg.wcap ∧
    h.delayed_cap.toNat = fcfg.delayed_cap ∧
    h.scratch_cap.toNat = fcfg.scratch_cap ∧
    h.red_cap.toNat = fcfg.red_cap ∧
    h.extend_cap.toNat = fcfg.extend_cap := by
  have hm := fcfg.hmaxv; have ha := fcfg.harena; have hw := fcfg.hwcap
  have hd := fcfg.hdel; have hs := fcfg.hscr; have hr := fcfg.hred; have he := fcfg.hext
  unfold dimacsBound at hm ha hw hd hs hr he
  dsimp only [toFullHdr]
  exact ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega)⟩

public theorem hdr_cur_toNat_eqs (fcfg : FullCfg) (s : FullState) (hlen : s.LengthsOk fcfg) :
    let h := toFullHdr fcfg s
    h.cur_vars.toNat = s.core.cur_vars ∧
    h.arena_len.toNat = s.core.arena_len ∧
    h.wlen.toNat = s.core.wlen ∧
    h.trail_end.toNat = s.core.trail_end ∧
    h.propagated.toNat = s.core.propagated ∧
    h.tmp_len.toNat = s.core.tmp_len ∧
    h.min_clr_len.toNat = s.core.min_clr_len := by
  have hm := fcfg.hmaxv; have ha := fcfg.harena; have hw := fcfg.hwcap
  unfold dimacsBound at hm ha hw
  have hcv := hlen.core_ok.cur_vars_le; have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le; have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le; have htl := hlen.core_ok.tmp_len_le
  have hmc := hlen.core_ok.min_clr_len_le
  dsimp only [toFullHdr]
  exact ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega)⟩

@[expose] public def fullHdrCoreOk (h : FullHdr) : Prop :=
  h.max_vars.toNat < 2 * dimacsBound ∧
  h.arena_cap.toNat < 2 * dimacsBound ∧
  h.wcap.toNat < 2 * dimacsBound ∧
  h.cur_vars.toNat ≤ h.max_vars.toNat ∧
  h.arena_len.toNat ≤ h.arena_cap.toNat ∧
  h.wlen.toNat ≤ h.wcap.toNat ∧
  h.trail_end.toNat ≤ h.cur_vars.toNat ∧
  h.propagated.toNat ≤ h.trail_end.toNat ∧
  h.tmp_len.toNat ≤ h.max_vars.toNat ∧
  h.min_clr_len.toNat ≤ h.max_vars.toNat

public theorem fullHdrCoreOk_of_legacy {fcfg : FullCfg} {s : FullState}
    (hlen : s.LengthsOk fcfg) : fullHdrCoreOk (toFullHdr fcfg s) := by
  obtain ⟨hmv, hac, hwc, _, _, _, _⟩ := hdr_cap_toNat_eqs fcfg s
  obtain ⟨hcv, hal, hwl, hte, hpr, htl, hmc⟩ := hdr_cur_toNat_eqs fcfg s hlen
  exact ⟨hmv.symm ▸ fcfg.hmaxv, hac.symm ▸ fcfg.harena, hwc.symm ▸ fcfg.hwcap,
    by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    by rw [hal, hac]; exact hlen.core_ok.arena_len_le,
    by rw [hwl, hwc]; exact hlen.core_ok.wlen_le,
    by rw [hte, hcv]; exact hlen.core_ok.trail_end_le,
    by rw [hpr, hte]; exact hlen.core_ok.propagated_le,
    by rw [htl, hmv]; exact hlen.core_ok.tmp_len_le,
    by rw [hmc, hmv]; exact hlen.core_ok.min_clr_len_le⟩

public theorem fullHdrCoreOk_set_arena_len {h : FullHdr} {al : BitVec 64}
    (hW : fullHdrCoreOk h) (hal : al.toNat ≤ h.arena_cap.toNat) :
    fullHdrCoreOk (h.set_arena_len al) := by
  rcases hW with ⟨hmv, hac, hwc, hcv, _, hwl, hte, hpr, htl, hmc⟩
  exact ⟨hmv, hac, hwc, hcv, hal, hwl, hte, hpr, htl, hmc⟩

public theorem fullHdrCoreOk_pushWatchHdr {h : FullHdr} {wlen' wu' : BitVec 64}
    (hW : fullHdrCoreOk h) (hwl' : wlen'.toNat ≤ h.wcap.toNat) :
    fullHdrCoreOk (pushWatchHdr h wlen' wu') := by
  rcases hW with ⟨hmv, hac, hwc, hcv, hal, _, hte, hpr, htl, hmc⟩
  exact ⟨hmv, hac, hwc, hcv, hal, hwl', hte, hpr, htl, hmc⟩

public theorem arrLensOk_of_legacy {fcfg : FullCfg} {s : FullState}
    (hlen : s.LengthsOk fcfg) {as : List ArrayFieldTag} (hmin : .min_stk ∉ as) :
    ArrLensOk (toFullHdr fcfg s) as (toArrVals s) := by
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec⟩ := hdr_cap_toNat_eqs fcfg s
  intro a ha
  cases a with
  | min_stk => exact absurd ha hmin
  | values => exact hlen.core_ok.vals_len.trans (by simp [expectedArrLen, hmv])
  | lit_mark => exact hlen.core_ok.lit_mark_len.trans (by simp [expectedArrLen, hmv])
  | mark => exact hlen.core_ok.mrk_len.trans (by simp [expectedArrLen, hmv])
  | flags => exact hlen.core_ok.flags_len.trans (by simp [expectedArrLen, hmv])
  | level => exact hlen.core_ok.lvl_len.trans (by simp [expectedArrLen, hmv])
  | reason => exact hlen.core_ok.rsns_len.trans (by simp [expectedArrLen, hmv])
  | trail => exact hlen.core_ok.trl_len.trans (by simp [expectedArrLen, hmv])
  | trail_pos => exact hlen.core_ok.trail_pos_len.trans (by simp [expectedArrLen, hmv])
  | tmp_lits => exact hlen.core_ok.tmp_len_arr.trans (by simp [expectedArrLen, hmv])
  | min_clr => exact hlen.core_ok.min_clr_len_arr.trans (by simp [expectedArrLen, hmv])
  | frame_trail => exact hlen.core_ok.frame_trail_len.trans (by simp [expectedArrLen, hmv])
  | frame_dec => exact hlen.core_ok.frame_dec_len.trans (by simp [expectedArrLen, hmv])
  | watch_vec => exact hlen.core_ok.wvec_len.trans (by simp [expectedArrLen, hmv])
  | repr => exact hlen.core_ok.repr_len.trans (by simp [expectedArrLen, hmv])
  | arena => exact hlen.core_ok.arena_len_arr.trans (by simp [expectedArrLen, hac])
  | watch_stk => exact hlen.core_ok.wstk_len_arr.trans (by simp [expectedArrLen, hwc])
  | walk_vals => exact hlen.scratch_ok.walk_vals_len.trans (by simp [expectedArrLen, hmv])
  | phases => exact hlen.scratch_ok.phases_len.trans (by simp [expectedArrLen, hmv])
  | phases_target =>
    exact hlen.scratch_ok.phases_target_len.trans (by simp [expectedArrLen, hmv])
  | phases_best => exact hlen.scratch_ok.phases_best_len.trans (by simp [expectedArrLen, hmv])
  | walk_best => exact hlen.scratch_ok.walk_best_len.trans (by simp [expectedArrLen, hmv])
  | heap => exact hlen.scratch_ok.heap_len_arr.trans (by simp [expectedArrLen, hmv])
  | pos => exact hlen.scratch_ok.pos_len.trans (by simp [expectedArrLen, hmv])
  | shrink_stk => exact hlen.scratch_ok.shrink_stk_len.trans (by simp [expectedArrLen, hmv])
  | q_prev => exact hlen.scratch_ok.q_prev_len.trans (by simp [expectedArrLen, hmv])
  | q_next => exact hlen.scratch_ok.q_next_len.trans (by simp [expectedArrLen, hmv])
  | q_stamp => exact hlen.scratch_ok.q_stamp_len.trans (by simp [expectedArrLen, hmv])
  | wsort => exact hlen.scratch_ok.wsort_len.trans (by simp [expectedArrLen, hmv])
  | work_stk1 => exact hlen.scratch_ok.work_stk1_len.trans (by simp [expectedArrLen, hmv])
  | work_stk2 => exact hlen.scratch_ok.work_stk2_len.trans (by simp [expectedArrLen, hmv])
  | tarjan_mark => exact hlen.scratch_ok.tarjan_mark_len.trans (by simp [expectedArrLen, hmv])
  | tarjan_reach =>
    exact hlen.scratch_ok.tarjan_reach_len.trans (by simp [expectedArrLen, hmv])
  | score => exact hlen.scratch_ok.score_len.trans (by simp [expectedArrLen, hmv])
  | sim_sig => exact hlen.scratch_ok.sim_sig_len.trans (by simp [expectedArrLen, hmv])
  | glue_used => exact hlen.scratch_ok.glue_used_len.trans (by simp [expectedArrLen])
  | last_learned => exact hlen.scratch_ok.last_learned_len.trans (by simp [expectedArrLen])
  | delayed => exact hlen.scratch_ok.delayed_len_arr.trans (by simp [expectedArrLen, hdc])
  | red_refs => exact hlen.scratch_ok.red_refs_len.trans (by simp [expectedArrLen, hrc])
  | extend_stk => exact hlen.scratch_ok.extend_stk_len.trans (by simp [expectedArrLen, hec])
  | scratch_buf => exact hlen.scratch_ok.scratch_buf_len.trans (by simp [expectedArrLen, hsc])

/-! ## 2. Frame Carving & State Reconstruction -/

@[expose] public def clauseHoleFrame (fcfg : FullCfg) (s0 : FullState)
    (as : List ArrayFieldTag) : BitVec 64 → FullHdr → Mem 64 → Prop :=
  fun hp h m =>
    (hp = fcfg.hdr ∧ (toFullHdr fcfg s0).CfgEq h) ∧
    (ArrSet (toFullHdr fcfg s0) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s0) ⋆ fcfg.pad) m

public theorem clauseHoleFrame_cfgEq (fcfg : FullCfg) (s0 : FullState)
    (as : List ArrayFieldTag) :
    ∀ hp h1 h2, h1.CfgEq h2 →
      clauseHoleFrame fcfg s0 as hp h1 = clauseHoleFrame fcfg s0 as hp h2 := by
  intro hp h1 h2 h12
  funext m
  unfold clauseHoleFrame
  exact propext
    ⟨fun ⟨⟨he, hc⟩, hm⟩ => ⟨⟨he, hc.trans h12⟩, hm⟩,
     fun ⟨⟨he, hc⟩, hm⟩ => ⟨⟨he, hc.trans h12.symm⟩, hm⟩⟩

private theorem clauseHoleFrame_sep {fcfg : FullCfg} {s0 : FullState}
    {as : List ArrayFieldTag} {hp : BitVec 64} {h : FullHdr} {P R : Mem 64 → Prop}
    {m : Mem 64} :
    (P ⋆ clauseHoleFrame fcfg s0 as hp h ⋆ R) m ↔
      (hp = fcfg.hdr ∧ (toFullHdr fcfg s0).CfgEq h) ∧
      ((ArrSet (toFullHdr fcfg s0) (ArrayFieldTag.all.filter (· ∉ as))
        (toArrVals s0) ⋆ fcfg.pad) ⋆ (R ⋆ P)) m := by
  unfold clauseHoleFrame
  rw [sep_assoc, sep_comm P, sep_assoc, sep_pure_l]

private theorem clauseHoleFrame_sep3 {fcfg : FullCfg} {s0 : FullState}
    {as : List ArrayFieldTag} {hp : BitVec 64} {h : FullHdr} {P1 P2 R : Mem 64 → Prop}
    {m : Mem 64} :
    (P1 ⋆ P2 ⋆ clauseHoleFrame fcfg s0 as hp h ⋆ R) m ↔
      (hp = fcfg.hdr ∧ (toFullHdr fcfg s0).CfgEq h) ∧
      ((ArrSet (toFullHdr fcfg s0) (ArrayFieldTag.all.filter (· ∉ as))
        (toArrVals s0) ⋆ fcfg.pad) ⋆ (R ⋆ (P1 ⋆ P2))) m := by
  exact clauseHoleFrame_sep (P := P1 ⋆ P2)

@[expose] public def mkClauseState (s0 : FullState) (as : List ArrayFieldTag)
    (h : FullHdr) (vs : ArrVals) : FullState :=
  { core :=
      { d_cur := h.d.cur, d_val := h.d.val, cur_vars := h.cur_vars.toNat,
        unassigned := h.unassigned, arena_len := h.arena_len.toNat, wlen := h.wlen.toNat,
        wusable := h.wusable, arena_garbage := h.arena_garbage,
        first_reducible := h.first_reducible, num_irred := h.num_irred,
        num_redundant := h.num_redundant, num_binary := h.num_binary,
        unflushed := h.unflushed, probing := h.probing, trail_end := h.trail_end.toNat,
        propagated := h.propagated.toNat, cur_level := h.cur_level.toNat, fuel := h.fuel,
        confl_ref := h.confl_ref, confl_type := h.confl_type, confl_lit0 := h.confl_lit0,
        confl_lit1 := h.confl_lit1, tmp_cnt := h.tmp_cnt.toNat, tmp_len := h.tmp_len.toNat,
        min_clr_len := h.min_clr_len.toNat, min_clr_full := h.min_clr_full,
        oom := h.oom, dense_mode := h.dense_mode, inconsistent := h.inconsistent,
        vals := if .values ∈ as then vs.values else s0.core.vals,
        lit_mark := if .lit_mark ∈ as then vs.lit_mark else s0.core.lit_mark,
        mrk := if .mark ∈ as then vs.mark else s0.core.mrk,
        flags := if .flags ∈ as then vs.flags else s0.core.flags,
        lvl := if .level ∈ as then vs.level else s0.core.lvl,
        rsns := if .reason ∈ as then vs.reason else s0.core.rsns,
        trl := if .trail ∈ as then vs.trail else s0.core.trl,
        trail_pos := if .trail_pos ∈ as then vs.trail_pos else s0.core.trail_pos,
        tmp := if .tmp_lits ∈ as then vs.tmp_lits else s0.core.tmp,
        min_clr := if .min_clr ∈ as then vs.min_clr else s0.core.min_clr,
        frame_trail := if .frame_trail ∈ as then vs.frame_trail else s0.core.frame_trail,
        frame_dec := if .frame_dec ∈ as then vs.frame_dec else s0.core.frame_dec,
        wvec := if .watch_vec ∈ as then vs.watch_vec else s0.core.wvec,
        repr := if .repr ∈ as then vs.repr else s0.core.repr,
        min_stk := s0.core.min_stk,
        arena := if .arena ∈ as then vs.arena else s0.core.arena,
        wstk := if .watch_stk ∈ as then vs.watch_stk else s0.core.wstk }
    scratch :=
      { heap_len := h.heap_len.toNat, scinc := h.scinc, rel_period := h.rel_period,
        rel_limit := h.rel_limit, rel_wait := h.rel_wait, rel_u := h.rel_u,
        rel_v := h.rel_v, rel_trigger := h.rel_trigger, conflicts := h.conflicts,
        learned_lits := h.learned_lits, min_removed := h.min_removed,
        delayed_len := h.delayed_len.toNat, stable := h.stable, switched := h.switched,
        mode_count := h.mode_count, mode_confl_lim := h.mode_confl_lim,
        mode_tick_lim := h.mode_tick_lim, mode_saved_ticks := h.mode_saved_ticks,
        search_ticks := h.search_ticks, q_first := h.q_first, q_last := h.q_last,
        q_search_idx := h.q_search_idx, q_search_stamp := h.q_search_stamp,
        q_cur_stamp := h.q_cur_stamp, target_assigned := h.target_assigned,
        best_assigned := h.best_assigned, rephase_limit := h.rephase_limit,
        rephased := h.rephased, reduce_limit := h.reduce_limit, reductions := h.reductions,
        tier1 := h.tier1, tier2 := h.tier2, restarts := h.restarts,
        restart_limit := h.restart_limit, ema_fast_biased := h.ema_fast_biased,
        ema_fast_exp := h.ema_fast_exp, ema_slow_biased := h.ema_slow_biased,
        ema_slow_exp := h.ema_slow_exp, extend_len := h.extend_len.toNat,
        rng_state := h.rng_state, chrono_levels := h.chrono_levels, otfs_cnt := h.otfs_cnt,
        eager_sub_cnt := h.eager_sub_cnt, probe_limit := h.probe_limit, probings := h.probings,
        elim_limit := h.elim_limit, eliminations := h.eliminations, elim_bound := h.elim_bound,
        iterating := h.iterating, hbr_cnt := h.hbr_cnt, trans_cnt := h.trans_cnt,
        viv_cnt := h.viv_cnt, subst_cnt := h.subst_cnt, cong_cnt := h.cong_cnt,
        sweep_cnt := h.sweep_cnt, bve_cnt := h.bve_cnt, bce_cnt := h.bce_cnt,
        bva_cnt := h.bva_cnt, walk_cnt_stat := h.walk_cnt_stat,
        fwd_sub_cnt := h.fwd_sub_cnt, fwd_str_cnt := h.fwd_str_cnt, ant_sz := h.ant_sz,
        res_sz := h.res_sz,
        walk_vals := if .walk_vals ∈ as then vs.walk_vals else s0.scratch.walk_vals,
        phases := if .phases ∈ as then vs.phases else s0.scratch.phases,
        phases_target :=
          if .phases_target ∈ as then vs.phases_target else s0.scratch.phases_target,
        phases_best := if .phases_best ∈ as then vs.phases_best else s0.scratch.phases_best,
        walk_best := if .walk_best ∈ as then vs.walk_best else s0.scratch.walk_best,
        heap := if .heap ∈ as then vs.heap else s0.scratch.heap,
        pos := if .pos ∈ as then vs.pos else s0.scratch.pos,
        shrink_stk := if .shrink_stk ∈ as then vs.shrink_stk else s0.scratch.shrink_stk,
        q_prev := if .q_prev ∈ as then vs.q_prev else s0.scratch.q_prev,
        q_next := if .q_next ∈ as then vs.q_next else s0.scratch.q_next,
        q_stamp := if .q_stamp ∈ as then vs.q_stamp else s0.scratch.q_stamp,
        wsort := if .wsort ∈ as then vs.wsort else s0.scratch.wsort,
        work_stk1 := if .work_stk1 ∈ as then vs.work_stk1 else s0.scratch.work_stk1,
        work_stk2 := if .work_stk2 ∈ as then vs.work_stk2 else s0.scratch.work_stk2,
        tarjan_mark := if .tarjan_mark ∈ as then vs.tarjan_mark else s0.scratch.tarjan_mark,
        tarjan_reach :=
          if .tarjan_reach ∈ as then vs.tarjan_reach else s0.scratch.tarjan_reach,
        score := if .score ∈ as then vs.score else s0.scratch.score,
        sim_sig := if .sim_sig ∈ as then vs.sim_sig else s0.scratch.sim_sig,
        glue_used := if .glue_used ∈ as then vs.glue_used else s0.scratch.glue_used,
        last_learned :=
          if .last_learned ∈ as then vs.last_learned else s0.scratch.last_learned,
        delayed := if .delayed ∈ as then vs.delayed else s0.scratch.delayed,
        red_refs := if .red_refs ∈ as then vs.red_refs else s0.scratch.red_refs,
        extend_stk := if .extend_stk ∈ as then vs.extend_stk else s0.scratch.extend_stk,
        scratch_buf := if .scratch_buf ∈ as then vs.scratch_buf else s0.scratch.scratch_buf } }

private theorem mkClauseState_toFullHdr {fcfg : FullCfg} {s0 : FullState}
    {as : List ArrayFieldTag} {h : FullHdr} {vs : ArrVals}
    (hcfg : (toFullHdr fcfg s0).CfgEq h) :
    toFullHdr fcfg (mkClauseState s0 as h vs) = h := by
  have hm := hcfg
  dsimp only [FullHdr.CfgEq, FullHdr.cfg, toFullHdr] at hm
  rcases h with ⟨⟨d_mv, d_nc, d_cur, d_val⟩, rest⟩
  cases s0
  simp only [FullHdrCfg.mk.injEq] at hm
  rcases hm with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl⟩
  dsimp only [toFullHdr, mkClauseState, toKissatDimacs]
  simp only [BitVec.ofNat_toNat]
  rfl

private theorem mkClauseState_arrSet_in {s0 : FullState} {as : List ArrayFieldTag}
    {h : FullHdr} {vs : ArrVals} (hmin : .min_stk ∉ as) :
    ArrSet h as (toArrVals (mkClauseState s0 as h vs)) = ArrSet h as vs := by
  apply ArrSet.congr_vals
  intro a ha
  cases a <;>
    simp only [toArrVals, mkClauseState, ArrVals.get, ha, ↓reduceIte] at * <;>
    first | rfl | exact absurd ha hmin

private theorem mkClauseState_get_in {s0 : FullState} {as : List ArrayFieldTag}
    {h : FullHdr} {vs : ArrVals} {a : ArrayFieldTag} (ha : a ∈ as) (hmin : a ≠ .min_stk) :
    (toArrVals (mkClauseState s0 as h vs)).get a = vs.get a := by
  cases a <;> simp only [toArrVals, mkClauseState, ArrVals.get, ha, ↓reduceIte] <;>
    first | rfl | exact absurd rfl hmin

private theorem mkClauseState_get_out {s0 : FullState} {as : List ArrayFieldTag}
    {h : FullHdr} {vs : ArrVals} {a : ArrayFieldTag} (ha : a ∉ as) :
    (toArrVals (mkClauseState s0 as h vs)).get a = (toArrVals s0).get a := by
  cases a <;> simp only [toArrVals, mkClauseState, ArrVals.get, ha, ↓reduceIte] <;> rfl

private theorem mkClauseState_arrSet_out {fcfg : FullCfg} {s0 : FullState}
    {as : List ArrayFieldTag} {h : FullHdr} {vs : ArrVals}
    (hcfg : (toFullHdr fcfg s0).CfgEq h) :
    ArrSet h (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals (mkClauseState s0 as h vs)) =
      ArrSet (toFullHdr fcfg s0) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s0) := by
  rw [ArrSet.congr_hdr hcfg.symm]
  apply ArrSet.congr_vals
  intro a ha
  rw [List.mem_filter] at ha
  have hnot : a ∉ as := by simpa using ha.2
  cases a <;> simp only [toArrVals, mkClauseState, ArrVals.get, hnot, ↓reduceIte] <;> rfl

private theorem mkClauseState_lengthsOk {fcfg : FullCfg} {s0 : FullState}
    {as : List ArrayFieldTag} {h : FullHdr} {vs : ArrVals}
    (hlen0 : s0.LengthsOk fcfg) (hcfg : (toFullHdr fcfg s0).CfgEq h)
    (hW : fullHdrCoreOk h) (hlen : ArrLensOk h as vs) (_hmin : .min_stk ∉ as) :
    (mkClauseState s0 as h vs).LengthsOk fcfg := by
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec⟩ := hdr_cap_toNat_eqs fcfg s0
  have hcfg' := hcfg
  dsimp only [FullHdr.CfgEq, FullHdr.cfg] at hcfg'
  have heqv : h.max_vars.toNat = fcfg.max_vars := by
    rw [← hmv]; exact congrArg (·.max_vars.toNat) hcfg'
  have heqa : h.arena_cap.toNat = fcfg.arena_cap := by
    rw [← hac]; exact congrArg (·.arena_cap.toNat) hcfg'
  have heqw : h.wcap.toNat = fcfg.wcap := by
    rw [← hwc]; exact congrArg (·.wcap.toNat) hcfg'
  have heqd : h.delayed_cap.toNat = fcfg.delayed_cap := by
    rw [← hdc]; exact congrArg (·.delayed_cap.toNat) hcfg'
  have heqs : h.scratch_cap.toNat = fcfg.scratch_cap := by
    rw [← hsc]; exact congrArg (·.scratch_cap.toNat) hcfg'
  have heqr : h.red_cap.toNat = fcfg.red_cap := by
    rw [← hrc]; exact congrArg (·.red_cap.toNat) hcfg'
  have heqe : h.extend_cap.toNat = fcfg.extend_cap := by
    rw [← hec]; exact congrArg (·.extend_cap.toNat) hcfg'
  rcases hW with ⟨_, _, _, hcv, hal, hwl, hte, hpr, htl, hmc⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hlen0.core_ok.min_stk_len, ?_, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp only [mkClauseState]
    · split <;> first | exact hlen0.core_ok.vals_len |
        exact (hlen .values (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.lit_mark_len |
        exact (hlen .lit_mark (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.mrk_len |
        exact (hlen .mark (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.flags_len |
        exact (hlen .flags (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.lvl_len |
        exact (hlen .level (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.rsns_len |
        exact (hlen .reason (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.trl_len |
        exact (hlen .trail (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.trail_pos_len |
        exact (hlen .trail_pos (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.tmp_len_arr |
        exact (hlen .tmp_lits (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.min_clr_len_arr |
        exact (hlen .min_clr (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.frame_trail_len |
        exact (hlen .frame_trail (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.frame_dec_len |
        exact (hlen .frame_dec (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.wvec_len |
        exact (hlen .watch_vec (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.repr_len |
        exact (hlen .repr (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.core_ok.arena_len_arr |
        exact (hlen .arena (by assumption)).trans (by simp [expectedArrLen, heqa])
    · split <;> first | exact hlen0.core_ok.wstk_len_arr |
        exact (hlen .watch_stk (by assumption)).trans
          (by simp [expectedArrLen, heqw])
    · omega
    · omega
    · omega
    · exact hte
    · exact hpr
    · omega
    · omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [mkClauseState]
    · split <;> first | exact hlen0.scratch_ok.walk_vals_len |
        exact (hlen .walk_vals (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.phases_len |
        exact (hlen .phases (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.phases_target_len |
        exact (hlen .phases_target (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.phases_best_len |
        exact (hlen .phases_best (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.walk_best_len |
        exact (hlen .walk_best (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.heap_len_arr |
        exact (hlen .heap (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.pos_len |
        exact (hlen .pos (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.shrink_stk_len |
        exact (hlen .shrink_stk (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.q_prev_len |
        exact (hlen .q_prev (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.q_next_len |
        exact (hlen .q_next (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.q_stamp_len |
        exact (hlen .q_stamp (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.wsort_len |
        exact (hlen .wsort (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.work_stk1_len |
        exact (hlen .work_stk1 (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.work_stk2_len |
        exact (hlen .work_stk2 (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.tarjan_mark_len |
        exact (hlen .tarjan_mark (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.tarjan_reach_len |
        exact (hlen .tarjan_reach (by assumption)).trans
          (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.score_len |
        exact (hlen .score (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.sim_sig_len |
        exact (hlen .sim_sig (by assumption)).trans (by simp [expectedArrLen, heqv])
    · split <;> first | exact hlen0.scratch_ok.glue_used_len |
        exact (hlen .glue_used (by assumption)).trans (by simp [expectedArrLen])
    · split <;> first | exact hlen0.scratch_ok.last_learned_len |
        exact (hlen .last_learned (by assumption)).trans (by simp [expectedArrLen])
    · split <;> first | exact hlen0.scratch_ok.delayed_len_arr |
        exact (hlen .delayed (by assumption)).trans (by simp [expectedArrLen, heqd])
    · split <;> first | exact hlen0.scratch_ok.red_refs_len |
        exact (hlen .red_refs (by assumption)).trans (by simp [expectedArrLen, heqr])
    · split <;> first | exact hlen0.scratch_ok.extend_stk_len |
        exact (hlen .extend_stk (by assumption)).trans
          (by simp [expectedArrLen, heqe])
    · split <;> first | exact hlen0.scratch_ok.scratch_buf_len |
        exact (hlen .scratch_buf (by assumption)).trans
          (by simp [expectedArrLen, heqs])

public theorem fullMem_to_clauseFrame {fcfg : FullCfg} {s0 : FullState}
    {as : List ArrayFieldTag} (hnd : as.Nodup) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem fcfg s0 ⋆ R) m) :
    (Eq ((toFullHdr fcfg s0).At fcfg.hdr) ⋆ ArrSet (toFullHdr fcfg s0) as (toArrVals s0) ⋆
      clauseHoleFrame fcfg s0 as fcfg.hdr (toFullHdr fcfg s0) ⋆ R) m := by
  rw [fullMem_carve_arrSet fcfg s0 as hnd] at hm
  rw [clauseHoleFrame_sep3]
  refine ⟨⟨rfl, FullHdr.CfgEq.refl _⟩, ?_⟩
  framecalc using hm

public theorem fullMem_of_clauseFrame {fcfg : FullCfg} {s0 : FullState}
    {as : List ArrayFieldTag} (hnd : as.Nodup) (hmin : .min_stk ∉ as)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ clauseHoleFrame fcfg s0 as hp h ⋆ R) m) :
    hp = fcfg.hdr ∧ (toFullHdr fcfg s0).CfgEq h ∧
      (FullMem fcfg (mkClauseState s0 as h vs) ⋆ R) m := by
  rw [clauseHoleFrame_sep3] at hm
  rcases hm with ⟨⟨rfl, hcfg⟩, hm2⟩
  refine ⟨rfl, hcfg, ?_⟩
  rw [fullMem_carve_arrSet fcfg (mkClauseState s0 as h vs) as hnd,
    mkClauseState_toFullHdr hcfg, mkClauseState_arrSet_in hmin,
    mkClauseState_arrSet_out hcfg]
  framecalc using hm2

public theorem fullMem_of_clauseFrame_state {fcfg : FullCfg} {s0 s1 : FullState}
    {as : List ArrayFieldTag} (hnd : as.Nodup)
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : (toFullHdr fcfg s0).CfgEq (toFullHdr fcfg s1))
    (h_out : ∀ a, a ∉ as → (toArrVals s1).get a = (toArrVals s0).get a)
    (hm : (Eq ((toFullHdr fcfg s1).At hp) ⋆
      ArrSet (toFullHdr fcfg s1) as (toArrVals s1) ⋆
      clauseHoleFrame fcfg s0 as hp (toFullHdr fcfg s1) ⋆ R) m) :
    (FullMem fcfg s1 ⋆ R) m := by
  rw [clauseHoleFrame_sep3] at hm
  rcases hm with ⟨⟨rfl, _⟩, hm2⟩
  rw [fullMem_carve_arrSet fcfg s1 as hnd]
  have hout : ArrSet (toFullHdr fcfg s1) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s1) =
      ArrSet (toFullHdr fcfg s0) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s0) := by
    rw [ArrSet.congr_hdr hcfg.symm]
    apply ArrSet.congr_vals
    intro a ha
    rw [List.mem_filter] at ha
    exact h_out a (by simpa using ha.2)
  rw [hout]
  framecalc using hm2

public theorem clauseFrame_of_fullMem_state {fcfg : FullCfg} {s0 s1 : FullState}
    {as : List ArrayFieldTag} (hnd : as.Nodup) {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : (toFullHdr fcfg s0).CfgEq (toFullHdr fcfg s1))
    (h_out : ∀ a, a ∉ as → (toArrVals s1).get a = (toArrVals s0).get a)
    (hm : (FullMem fcfg s1 ⋆ R) m) :
    (Eq ((toFullHdr fcfg s1).At fcfg.hdr) ⋆
      ArrSet (toFullHdr fcfg s1) as (toArrVals s1) ⋆
      clauseHoleFrame fcfg s0 as fcfg.hdr (toFullHdr fcfg s1) ⋆ R) m := by
  rw [fullMem_carve_arrSet fcfg s1 as hnd] at hm
  have hout : ArrSet (toFullHdr fcfg s1) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s1) =
      ArrSet (toFullHdr fcfg s0) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s0) := by
    rw [ArrSet.congr_hdr hcfg.symm]
    apply ArrSet.congr_vals
    intro a ha
    rw [List.mem_filter] at ha
    exact h_out a (by simpa using ha.2)
  rw [hout] at hm
  rw [clauseHoleFrame_sep3]
  refine ⟨⟨rfl, hcfg⟩, ?_⟩
  framecalc using hm

public theorem entails_swap2 {F_cur : List (List Nat)} {a b : Nat}
    (h : (cnfOfClauses F_cur).EntailsClause (cnfClause [a, b])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [b, a]) :=
  CNF.entails_clause_def.mpr fun τ hτ => by
    obtain ⟨l, hl, hsat⟩ :=
      (clause_sat_cnfClause_iff τ [a, b]).mp (CNF.entails_clause_def.mp h τ hτ)
    refine (clause_sat_cnfClause_iff τ [b, a]).mpr ⟨l, ?_, hsat⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    exact hl.symm

public theorem clauseTrailOk_of_fullWitness {fcfg : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState}
    (hw : FullWitnessInv fcfg F0 F_cur s.core) (hlen : s.LengthsOk fcfg) :
    ClauseTrailOk F0 F_cur (toFullHdr fcfg s) (toArrVals s) := by
  obtain ⟨hmv, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs fcfg s
  obtain ⟨hcv, _, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs fcfg s hlen
  have hcl : (toFullHdr fcfg s).cur_level.toNat = s.core.cur_level := by
    have hm := fcfg.hmaxv; unfold dimacsBound at hm
    have hcv_le := hlen.core_ok.cur_vars_le
    have hte_le := hlen.core_ok.trail_end_le
    have hcl_le := hw.cur_level_le
    dsimp only [toFullHdr]
    exact ofNat64_toNat_of_lt (by omega)
  refine
    ⟨by rw [hcv]; exact hw.ext_sound,
     fun hi => hw.inconsistent_sound hi,
     by rw [hcl, hte]; exact hw.cur_level_le,
     fun i hi => by rw [hte] at hi; rw [hcv]; exact hw.trail_lits_lt i hi,
     fun i j hi hj => by rw [hte] at hi hj; exact hw.trail_vars_nodup i j hi hj,
     fun l hl => by rw [hcv] at hl; exact hw.vals_domain l hl,
     fun l hl => by
       rw [hcv] at hl; simp only [toArrVals, hte]; exact hw.vals_true_iff l hl,
     fun l hl => by
       rw [hcv] at hl; simp only [toArrVals, hte]; exact hw.vals_false_iff l hl,
     fun i hi => by rw [hte] at hi; rw [hcl]; exact hw.lvl_le i hi,
     fun i j hi hj => by rw [hte] at hi hj; exact hw.dec_earliest i j hi hj,
     fun L h1 hL => by
       rw [hcl] at hL; simp only [toArrVals, hte]; exact hw.levels_inhabited L h1 hL,
     fun i hi h0 => by rw [hte] at hi; exact hw.level0_sound i hi h0,
     fun i hi => by rw [hte] at hi; exact hw.trail_pos_inv i hi,
     fun i hi h0 => by rw [hte] at hi; exact hw.level0_rsn_none i hi h0,
     fun L hL => by rw [hcl] at hL; rw [hte]; exact hw.frame_trail_lt L hL,
     fun L1 L2 h12 h2 => by rw [hcl] at h2; exact hw.frame_trail_mono L1 L2 h12 h2,
     fun L h1 hL i hi => by rw [hcl] at hL; exact hw.frame_trail_before_lt L h1 hL i hi⟩

/-! ## 3. Dependency Adapters from `Proof.Clause.Spec.deps` -/

public theorem deps_sat_arena {Γ : Env} (h : Γ.Sat Proof.Clause.Spec.deps) :
    Γ.Sat Proof.Arena.Spec.specs :=
  fun e he => h e (List.mem_append_left _ (List.mem_append_left _ he))

public theorem deps_sat_backtrack {Γ : Env} (h : Γ.Sat Proof.Clause.Spec.deps) :
    Γ.Sat Proof.Backtrack.Spec.specs :=
  fun e he => h e (List.mem_append_left _ (List.mem_append_right _ he))

public theorem deps_sat_watch {Γ : Env} (h : Γ.Sat Proof.Clause.Spec.deps) :
    Γ.Sat Proof.Watch.Spec.specs :=
  fun e he => h e (List.mem_append_right _ he)

public theorem allocClauseSpec_of_full {Γ : Env} {fcfg : FullCfg} {s0 : FullState}
    (hlen0 : s0.LengthsOk fcfg)
    (hAlloc : Γ.Has "kissat_allocate_clause" fullAllocClSpec) :
    Γ.Has "kissat_allocate_clause"
      (allocClauseSpecWith newClauseArrs
        (clauseHoleFrame fcfg s0 newClauseArrs) fullHdrCoreOk) := by
  refine hAlloc.of_le ?_
  rintro ⟨hp, sz, glue, red, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hal_le, har_len, hac_62, _, _, _, _, hlen, hW, hm, hQ⟩
  obtain ⟨rfl, hcfg, hm_full⟩ :=
    fullMem_of_clauseFrame newClauseArrs_nodup (by decide) hm
  let s := mkClauseState s0 newClauseArrs h vs
  have hslen : s.LengthsOk fcfg :=
    mkClauseState_lengthsOk hlen0 hcfg hW hlen (by decide)
  obtain ⟨_, hac, _, _, _, _, _⟩ := hdr_cap_toNat_eqs fcfg s0
  have hcap_eq : h.arena_cap.toNat = fcfg.arena_cap := by
    have h1 := congrArg (·.arena_cap.toNat) hcfg
    dsimp only [FullHdr.cfg] at h1
    rw [h1, hac]
  have hal_eq : s.core.arena_len = h.arena_len.toNat := rfl
  refine ⟨fcfg, s, R, rfl, hslen, hm_full, ?_⟩
  rw [← hcap_eq, hal_eq]
  by_cases hoom : h.arena_cap.toNat - h.arena_len.toNat < 3 + sz.toNat
  · simp only [hoom, ↓reduceIte] at hQ ⊢
    exact hQ
  · simp only [hoom, ↓reduceIte] at hQ ⊢
    intro arena' m' hslen' hpre hbit1 hbit2 _ hsrch hsz hm'
    have har'_len : arena'.length = h.arena_cap.toNat := by
      rw [hcap_eq]; exact hslen'.core_ok.arena_len_arr
    let alen' := h.arena_len + 3#64 + sz.setWidth 64
    have h3n : (3#64 : BitVec 64).toNat = 3 := rfl
    have hsz64 : (sz.setWidth 64).toNat = sz.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hal'_nat : alen'.toNat = h.arena_len.toNat + 3 + sz.toNat := by
      dsimp only [alen']
      rw [BitVec.toNat_add, BitVec.toNat_add, h3n, hsz64,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    let s' : FullState :=
      { core := { s.core with arena_len := s.core.arena_len + 3 + sz.toNat, arena := arena' }
        scratch := s.scratch }
    change (FullMem fcfg s' ⋆ R) m' at hm'
    have hs'_hdr : toFullHdr fcfg s' = h.set_arena_len alen' := by
      have hal_eq' : BitVec.ofNat 64 (s.core.arena_len + 3 + sz.toNat) = alen' := by
        apply BitVec.eq_of_toNat_eq
        rw [hal'_nat, ofNat64_toNat_of_lt (by omega)]; rfl
      have h1 : toFullHdr fcfg s' = (toFullHdr fcfg s).set_arena_len alen' := by
        dsimp only [s', toFullHdr, FullHdr.set_arena_len]; rw [hal_eq']
      rw [h1, mkClauseState_toFullHdr (as := newClauseArrs) (vs := vs) hcfg]
    have hcfg' : (toFullHdr fcfg s0).CfgEq (toFullHdr fcfg s') := by
      rw [hs'_hdr]; exact hcfg.trans rfl
    have hout : ∀ a, a ∉ newClauseArrs → (toArrVals s').get a = (toArrVals s0).get a := by
      intro a ha
      rw [← mkClauseState_get_out (s0 := s0) (as := newClauseArrs) (h := h) (vs := vs) ha]
      cases a <;> first | rfl | exact False.elim (ha (by decide))
    have hm_carve :=
      clauseFrame_of_fullMem_state newClauseArrs_nodup hcfg' hout hm'
    rw [hs'_hdr] at hm_carve
    have harr_eq : ArrSet (h.set_arena_len alen') newClauseArrs (toArrVals s') =
        ArrSet (h.set_arena_len alen') newClauseArrs { vs with arena := arena' } := by
      apply ArrSet.congr_vals
      intro a ha
      have hmin_a : a ≠ .min_stk := fun e => by subst e; exact absurd ha (by decide)
      cases a <;>
        first | rfl | exact mkClauseState_get_in (h := h) ha hmin_a | exact absurd ha (by decide)
    rw [harr_eq] at hm_carve
    have hpre' : ∀ i < h.arena_len.toNat, arena'[i]? = vs.arena[i]? := fun i hi => by
      have hpi := hpre i hi
      simpa only [s, mkClauseState, show .arena ∈ newClauseArrs by decide, ↓reduceIte] using hpi
    have hal_bv : BitVec.ofNat 64 h.arena_len.toNat = h.arena_len := by simp
    rw [hal_bv]
    exact hQ arena' m' har'_len hpre' hbit1 hbit2 hsrch hsz hm_carve

public theorem pushWatchSpec_of_full {Γ : Env} {fcfg : FullCfg} {s0 : FullState}
    {as : List ArrayFieldTag} (hnd : as.Nodup) (hmin : .min_stk ∉ as)
    (hsub : watchSortArrs ⊆ as)
    (hlen0 : s0.LengthsOk fcfg)
    (hPush : Γ.Has "kissat_push_watch" fullWatchPushSpec) :
    Γ.Has "kissat_push_watch"
      (pushWatchSpecWith as (clauseHoleFrame fcfg s0 as) fullHdrCoreOk) := by
  refine hPush.of_le ?_
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hwc, hcv, hwl, hlen, hlay, hc1, hc2, hW, hm, hQ⟩
  obtain ⟨rfl, hcfg, hm_full⟩ := fullMem_of_clauseFrame hnd hmin hm
  let s := mkClauseState s0 as h vs
  have hslen : s.LengthsOk fcfg := mkClauseState_lengthsOk hlen0 hcfg hW hlen hmin
  have hwv_in : .watch_vec ∈ as := hsub (by decide)
  have hws_in : .watch_stk ∈ as := hsub (by decide)
  have hslay : Proof.Spec.WatchStackLayout s.core := by
    refine watchStackLayout_to_legacy ?_
    simpa only [s, mkClauseState, hwv_in, hws_in, ↓reduceIte] using hlay
  refine ⟨fcfg, s, R, rfl, hslen, hslay, hc1, hc2, hm_full, ?_⟩
  intro ok wvec' wstk' wlen' wu' wsort' m'
  dsimp only
  intro hslen' hlay' hother htrue hfalse hm'
  obtain ⟨_, _, hwc_eq, _, _, _, _⟩ := hdr_cap_toNat_eqs fcfg s0
  have hwcap_h : h.wcap.toNat = fcfg.wcap := by
    have h1 := congrArg (·.wcap.toNat) hcfg
    dsimp only [FullHdr.cfg] at h1
    rw [h1, hwc_eq]
  have hmaxv_h : h.max_vars.toNat = fcfg.max_vars := by
    obtain ⟨hmv_eq, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs fcfg s0
    have h1 := congrArg (·.max_vars.toNat) hcfg
    dsimp only [FullHdr.cfg] at h1
    rw [h1, hmv_eq]
  have hwl'_lt : wlen' < 2 ^ 64 := by
    have hw : wlen' ≤ fcfg.wcap := hslen'.core_ok.wlen_le
    have := fcfg.hwcap; unfold dimacsBound at this; omega
  let wlen'_bv := BitVec.ofNat 64 wlen'
  let s' : FullState :=
    { core := { s.core with wlen := wlen', wusable := wu', wvec := wvec', wstk := wstk' }
      scratch := { s.scratch with wsort := wsort' } }
  change (FullMem fcfg s' ⋆ R) m' at hm'
  have hs'_hdr : toFullHdr fcfg s' = pushWatchHdr h wlen'_bv wu' := by
    have h1 : toFullHdr fcfg s' = pushWatchHdr (toFullHdr fcfg s) wlen'_bv wu' := rfl
    rw [h1, mkClauseState_toFullHdr (as := as) (vs := vs) hcfg]
  have hwlen'_nat : wlen'_bv.toNat = wlen' := ofNat64_toNat_of_lt hwl'_lt
  have hlay'' : Spec.Dense.WatchStackLayout h.cur_vars.toNat wlen'_bv.toNat wvec' wstk' := by
    have h1 := watchStackLayout_of_legacy hlay'
    change Spec.Dense.WatchStackLayout h.cur_vars.toNat wlen' wvec' wstk' at h1
    rwa [hwlen'_nat]
  have hpost : PushWatchPost h vs.watch_vec vs.watch_stk lit w0 w1 cnt ok wlen'_bv
      wvec' wstk' wsort' :=
    ⟨by rw [hwlen'_nat, hwcap_h]; exact hslen'.core_ok.wlen_le,
     by rw [hmaxv_h]; exact hslen'.core_ok.wvec_len,
     by rw [hwcap_h]; exact hslen'.core_ok.wstk_len_arr,
     by rw [hmaxv_h]; exact hslen'.scratch_ok.wsort_len,
     hlay'',
     fun l hl hne => by
       simpa only [s', s, mkClauseState, hwv_in, hws_in, ↓reduceIte,
         Proof.Spec.fullWatchSize, Proof.Spec.fullWatchOff,
         Proof.Spec.fullWatchSizeCore, Proof.Spec.fullWatchOffCore,
         Spec.Dense.watchSize, Spec.Dense.watchOff] using hother l hl hne,
     fun hok => by
       simpa only [s', s, mkClauseState, hwv_in, hws_in, ↓reduceIte,
         Proof.Spec.fullWatchSize, Proof.Spec.fullWatchOff,
         Proof.Spec.fullWatchSizeCore, Proof.Spec.fullWatchOffCore,
         Spec.Dense.watchSize, Spec.Dense.watchOff] using htrue hok,
     fun hok hl => by
       simpa only [s', s, mkClauseState, hwv_in, hws_in, ↓reduceIte,
         Proof.Spec.fullWatchSize, Proof.Spec.fullWatchOff,
         Proof.Spec.fullWatchSizeCore, Proof.Spec.fullWatchOffCore,
         Spec.Dense.watchSize, Spec.Dense.watchOff] using (hfalse hok).1 hl⟩
  have hcfg' : (toFullHdr fcfg s0).CfgEq (toFullHdr fcfg s') := by
    rw [hs'_hdr]; exact hcfg.trans rfl
  have hout : ∀ a, a ∉ as → (toArrVals s').get a = (toArrVals s0).get a := by
    intro a ha
    have hna : a ≠ .watch_vec ∧ a ≠ .watch_stk ∧ a ≠ .wsort :=
      ⟨fun h1 => ha (hsub (by simp [watchSortArrs, h1])),
       fun h1 => ha (hsub (by simp [watchSortArrs, h1])),
       fun h1 => ha (hsub (by simp [watchSortArrs, h1]))⟩
    rw [← mkClauseState_get_out (s0 := s0) (as := as) (h := h) (vs := vs) ha]
    cases a <;>
      first | rfl | exact absurd rfl hna.1 | exact absurd rfl hna.2.1 | exact absurd rfl hna.2.2
  have hm_carve := clauseFrame_of_fullMem_state hnd hcfg' hout hm'
  rw [hs'_hdr] at hm_carve
  have harr_eq : ArrSet (pushWatchHdr h wlen'_bv wu') as (toArrVals s') =
      ArrSet (pushWatchHdr h wlen'_bv wu') as
        { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } := by
    apply ArrSet.congr_vals
    intro a ha
    have hmin_a : a ≠ .min_stk := fun e => hmin (e ▸ ha)
    cases a with
    | watch_vec | watch_stk | wsort => rfl
    | min_stk => exact absurd ha hmin
    | _ => exact mkClauseState_get_in (h := h) ha hmin_a
  rw [harr_eq] at hm_carve
  exact hQ ok wlen'_bv wu' wvec' wstk' wsort' m' hpost hm_carve

public theorem popWatchSpec_of_full {Γ : Env} {fcfg : FullCfg} {s0 : FullState}
    (hlen0 : s0.LengthsOk fcfg)
    (hPop : Γ.Has "kissat_pop_watch" Proof.Watch.Spec.fullWatchPopC0Spec) :
    Γ.Has "kissat_pop_watch"
      (popWatchSpecWith newClauseArrs (clauseHoleFrame fcfg s0 newClauseArrs) fullHdrCoreOk) := by
  refine hPop.of_le ?_
  rintro ⟨hp, lit, cnt, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hwc, hcv, hwl, hlen, hlay, hlt, hc0, hcs, hW, hm, hQ⟩
  obtain ⟨rfl, hcfg, hm_full⟩ :=
    fullMem_of_clauseFrame newClauseArrs_nodup (by decide) hm
  let s := mkClauseState s0 newClauseArrs h vs
  have hslen : s.LengthsOk fcfg := mkClauseState_lengthsOk hlen0 hcfg hW hlen (by decide)
  have hslay : Proof.Spec.WatchStackLayout s.core := by
    refine watchStackLayout_to_legacy ?_
    simpa only [s, mkClauseState, show .watch_vec ∈ newClauseArrs by decide,
      show .watch_stk ∈ newClauseArrs by decide, ↓reduceIte] using hlay
  refine ⟨fcfg, s, R, rfl, hslen, hslay, hlt, hc0, hcs, hm_full, ?_⟩
  intro wvec' wstk' wu' m'
  dsimp only
  intro hslen' hlay' hother hoff hsz hslice hm'
  obtain ⟨hmv_eq, _, hwc_eq, _, _, _, _⟩ := hdr_cap_toNat_eqs fcfg s0
  have hwcap_h : h.wcap.toNat = fcfg.wcap := by
    have h1 := congrArg (·.wcap.toNat) hcfg
    dsimp only [FullHdr.cfg] at h1
    rw [h1, hwc_eq]
  have hmaxv_h : h.max_vars.toNat = fcfg.max_vars := by
    have h1 := congrArg (·.max_vars.toNat) hcfg
    dsimp only [FullHdr.cfg] at h1
    rw [h1, hmv_eq]
  let s' : FullState :=
    { core := { s.core with wusable := wu', wvec := wvec', wstk := wstk' }
      scratch := s.scratch }
  change (FullMem fcfg s' ⋆ R) m' at hm'
  have hs'_hdr : toFullHdr fcfg s' = h.set_wusable wu' := by
    have h1 : toFullHdr fcfg s' = (toFullHdr fcfg s).set_wusable wu' := rfl
    rw [h1, mkClauseState_toFullHdr (as := newClauseArrs) (vs := vs) hcfg]
  have hlay'' : Spec.Dense.WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' :=
    watchStackLayout_of_legacy hlay'
  have hpost : PopWatchPost h vs.watch_vec vs.watch_stk lit cnt wvec' wstk' :=
    ⟨by rw [hmaxv_h]; exact hslen'.core_ok.wvec_len,
     by rw [hwcap_h]; exact hslen'.core_ok.wstk_len_arr,
     hlay'',
     fun l hl hne => by
       simpa only [s', s, mkClauseState, show .watch_vec ∈ newClauseArrs by decide,
         show .watch_stk ∈ newClauseArrs by decide, ↓reduceIte,
         Proof.Spec.fullWatchSize, Proof.Spec.fullWatchOff,
         Proof.Spec.fullWatchSizeCore, Proof.Spec.fullWatchOffCore,
         Spec.Dense.watchSize, Spec.Dense.watchOff] using hother l hl hne,
     by simpa only [s', s, mkClauseState, show .watch_vec ∈ newClauseArrs by decide,
          show .watch_stk ∈ newClauseArrs by decide, ↓reduceIte,
          Proof.Spec.fullWatchOff, Proof.Spec.fullWatchOffCore, Spec.Dense.watchOff] using hoff,
     by simpa only [s', s, mkClauseState, show .watch_vec ∈ newClauseArrs by decide,
          show .watch_stk ∈ newClauseArrs by decide, ↓reduceIte,
          Proof.Spec.fullWatchSize, Proof.Spec.fullWatchSizeCore, Spec.Dense.watchSize] using hsz,
     by simpa only [s', s, mkClauseState, show .watch_vec ∈ newClauseArrs by decide,
          show .watch_stk ∈ newClauseArrs by decide, ↓reduceIte,
          Proof.Spec.fullWatchSize, Proof.Spec.fullWatchOff,
          Proof.Spec.fullWatchSizeCore, Proof.Spec.fullWatchOffCore,
          Spec.Dense.watchSize, Spec.Dense.watchOff] using hslice⟩
  have hcfg' : (toFullHdr fcfg s0).CfgEq (toFullHdr fcfg s') := by
    rw [hs'_hdr]; exact hcfg.trans rfl
  have hout : ∀ a, a ∉ newClauseArrs → (toArrVals s').get a = (toArrVals s0).get a := by
    intro a ha
    rw [← mkClauseState_get_out (s0 := s0) (as := newClauseArrs) (h := h) (vs := vs) ha]
    cases a <;> first | rfl | exact False.elim (ha (by decide))
  have hm_carve := clauseFrame_of_fullMem_state newClauseArrs_nodup hcfg' hout hm'
  rw [hs'_hdr] at hm_carve
  have harr_eq : ArrSet (h.set_wusable wu') newClauseArrs (toArrVals s') =
      ArrSet (h.set_wusable wu') newClauseArrs
        { vs with watch_vec := wvec', watch_stk := wstk' } := by
    apply ArrSet.congr_vals
    intro a ha
    have hmin_a : a ≠ .min_stk := fun e => by subst e; exact absurd ha (by decide)
    cases a with
    | watch_vec | watch_stk => rfl
    | min_stk => exact absurd ha (by decide)
    | _ => exact mkClauseState_get_in (s0 := s0) (h := h) ha hmin_a
  rw [harr_eq] at hm_carve
  exact hQ wu' wvec' wstk' m' hpost hm_carve

public theorem hasBinSpec_of_full {Γ : Env} {fcfg : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState} {oom0 : BitVec 64}
    (hlen0 : s0.LengthsOk fcfg)
    (hw0 : FullWitnessInv fcfg F0 F_cur { s0.core with oom := oom0 })
    (hHasBin : Γ.Has "kissat_has_binary" fullHasBinSpec) :
    Γ.Has "kissat_has_binary"
      (hasBinSpecWith addBinArrs (clauseHoleFrame fcfg s0 addBinArrs)
        (fun h' vs' => h' = toFullHdr fcfg s0 ∧ vs' = toArrVals s0)) := by
  refine hHasBin.of_le ?_
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨h, vs, R, _, _, _, _, _, _, ⟨rfl, rfl⟩, hm, hQ⟩
  have hm_full : (FullMem fcfg s0 ⋆ R) m :=
    fullMem_of_clauseFrame_state addBinArrs_nodup (FullHdr.CfgEq.refl _) (fun _ _ => rfl) hm
  refine ⟨fcfg, F0, F_cur, s0, R, ?_, hlen0, ⟨oom0, hw0⟩, hm_full, fun ok _ => hQ ok⟩
  rw [clauseHoleFrame_sep3] at hm
  exact hm.1.1

public theorem assignAtLevelSpec_of_full {Γ : Env} {fcfg : FullCfg} {s0 : FullState}
    {as : List ArrayFieldTag} (hnd : as.Nodup) (hmin : .min_stk ∉ as)
    (hsub : assignLvlArrs ⊆ as)
    (hlen0 : s0.LengthsOk fcfg)
    (hAssign : Γ.Has "kissat_assign_at_level" fullAssignLvlSpec) :
    Γ.Has "kissat_assign_at_level"
      (assignAtLevelSpecWith as (clauseHoleFrame fcfg s0 as) fullHdrCoreOk) := by
  refine hAssign.of_le ?_
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hcv, hte, hlt, hz, hal, hlen, hW, hm, hQ⟩
  obtain ⟨rfl, hcfg, hm_full⟩ := fullMem_of_clauseFrame hnd hmin hm
  let s := mkClauseState s0 as h vs
  have hslen : s.LengthsOk fcfg := mkClauseState_lengthsOk hlen0 hcfg hW hlen hmin
  obtain ⟨hmv_eq, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs fcfg s0
  have hmaxv_h : h.max_vars.toNat = fcfg.max_vars := by
    have h1 := congrArg (·.max_vars.toNat) hcfg
    dsimp only [FullHdr.cfg] at h1
    rw [h1, hmv_eq]
  have hguard : ¬ (s.core.cur_vars ≤ lit.toNat / 2 ∨
      fcfg.max_vars ≤ s.core.trail_end ∨ s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) := by
    have hval_eq : s.core.vals = vs.values := by
      simp only [s, mkClauseState, show .values ∈ as from hsub (by decide), ↓reduceIte]
    have hte_eq : s.core.trail_end = h.trail_end.toNat := rfl
    have hcv_eq : s.core.cur_vars = h.cur_vars.toNat := rfl
    rw [hval_eq, hte_eq, hcv_eq]
    intro hc
    rcases hc with h1 | h2 | h3
    · omega
    · omega
    · exact h3 hz
  refine ⟨fcfg, s, R, rfl, hslen, hm_full, ?_⟩
  rw [ite_eq_right hguard]
  simp only [hal, ↓reduceIte]
  intro flags' unass' phases' m' hfl hph hm'
  let v := lit.toNat / 2
  let unfl' := h.unflushed + 1#64
  let s' : FullState :=
    { core :=
        { s.core with
          unassigned := unass', unflushed := unfl', trail_end := s.core.trail_end + 1,
          vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 255#8,
          flags := flags', lvl := s.core.lvl.set v 0#32,
          rsns := s.core.rsns.set v 4294967295#32, trl := s.core.trl.set s.core.trail_end lit,
          trail_pos := s.core.trail_pos.set v (BitVec.ofNat 32 s.core.trail_end) }
      scratch := { s.scratch with phases := phases' } }
  change (FullMem fcfg s' ⋆ R) m' at hm'
  have hte64 : s.core.trail_end + 1 < 2 ^ 64 := by
    have := hslen.core_ok.trail_end_le
    have := hslen.core_ok.cur_vars_le
    have := fcfg.hmaxv; unfold dimacsBound at this; omega
  have hs'_hdr : toFullHdr fcfg s' = assignLvlHdr h unass' unfl' := by
    have hh0 := mkClauseState_toFullHdr (as := as) (vs := vs) hcfg
    have hte1_bv : BitVec.ofNat 64 (s.core.trail_end + 1) =
        (toFullHdr fcfg s).trail_end + 1#64 := by
      rw [hh0]
      apply BitVec.eq_of_toNat_eq
      rw [ofNat64_toNat_of_lt hte64, BitVec.toNat_add]
      have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1n, Nat.mod_eq_of_lt (by change h.trail_end.toNat + 1 < 2 ^ 64; exact hte64)]; rfl
    have h1 : toFullHdr fcfg s' = assignLvlHdr (toFullHdr fcfg s) unass' unfl' := by
      dsimp only [s', toFullHdr, assignLvlHdr, FullHdr.set_trail_end, FullHdr.set_unassigned,
        FullHdr.set_unflushed]
      rw [hte1_bv]; rfl
    rw [h1, hh0]
  have hcfg' : (toFullHdr fcfg s0).CfgEq (toFullHdr fcfg s') := by
    rw [hs'_hdr]; exact hcfg.trans rfl
  have hout : ∀ a, a ∉ as → (toArrVals s').get a = (toArrVals s0).get a := by
    intro a ha
    have hna : a ≠ .values ∧ a ≠ .flags ∧ a ≠ .level ∧ a ≠ .reason ∧
        a ≠ .trail ∧ a ≠ .trail_pos ∧ a ≠ .phases :=
      ⟨fun e => ha (hsub (by simp [assignLvlArrs, e])),
       fun e => ha (hsub (by simp [assignLvlArrs, e])),
       fun e => ha (hsub (by simp [assignLvlArrs, e])),
       fun e => ha (hsub (by simp [assignLvlArrs, e])),
       fun e => ha (hsub (by simp [assignLvlArrs, e])),
       fun e => ha (hsub (by simp [assignLvlArrs, e])),
       fun e => ha (hsub (by simp [assignLvlArrs, e]))⟩
    rw [← mkClauseState_get_out (s0 := s0) (as := as) (h := h) (vs := vs) ha]
    cases a <;>
      first | rfl | exact absurd rfl hna.1 | exact absurd rfl hna.2.1 |
        exact absurd rfl hna.2.2.1 | exact absurd rfl hna.2.2.2.1 |
        exact absurd rfl hna.2.2.2.2.1 | exact absurd rfl hna.2.2.2.2.2.1 |
        exact absurd rfl hna.2.2.2.2.2.2
  have hm_carve := clauseFrame_of_fullMem_state hnd hcfg' hout hm'
  rw [hs'_hdr] at hm_carve
  let vs' : ArrVals :=
    { vs with
      values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      flags := flags', level := vs.level.set v 0#32
      reason := vs.reason.set v 0xFFFFFFFF#32
      trail := vs.trail.set h.trail_end.toNat lit
      trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
      phases := phases' }
  have harr_eq : ArrSet (assignLvlHdr h unass' unfl') as (toArrVals s') =
      ArrSet (assignLvlHdr h unass' unfl') as vs' := by
    apply ArrSet.congr_vals
    intro a ha
    have hmin_a : a ≠ .min_stk := fun e => hmin (e ▸ ha)
    have h_vals : s.core.vals = vs.values :=
      mkClauseState_get_in (h := h) (a := .values) (hsub (by decide)) (by decide)
    have h_trl : s.core.trl = vs.trail :=
      mkClauseState_get_in (h := h) (a := .trail) (hsub (by decide)) (by decide)
    have h_tp : s.core.trail_pos = vs.trail_pos :=
      mkClauseState_get_in (h := h) (a := .trail_pos) (hsub (by decide)) (by decide)
    have h_lvl : s.core.lvl = vs.level :=
      mkClauseState_get_in (h := h) (a := .level) (hsub (by decide)) (by decide)
    have h_rsn : s.core.rsns = vs.reason :=
      mkClauseState_get_in (h := h) (a := .reason) (hsub (by decide)) (by decide)
    have hte_eq : s.core.trail_end = h.trail_end.toNat := rfl
    cases a with
    | values =>
      dsimp only [toArrVals, vs', s', ArrVals.get]
      rw [h_vals]
    | trail =>
      dsimp only [toArrVals, vs', s', ArrVals.get]
      rw [hte_eq, h_trl]
    | trail_pos =>
      dsimp only [toArrVals, vs', s', ArrVals.get]
      rw [hte_eq, h_tp]
    | level =>
      dsimp only [toArrVals, vs', s', ArrVals.get]
      rw [h_lvl]
    | reason =>
      dsimp only [toArrVals, vs', s', ArrVals.get]
      rw [h_rsn]
    | flags => rfl
    | phases => rfl
    | _ =>
      dsimp only [toArrVals, vs', s', ArrVals.get]
      first | exact mkClauseState_get_in (h := h) ha hmin_a | exact absurd ha hmin
  rw [harr_eq] at hm_carve
  exact hQ flags' phases' unass' unfl' m' (by rw [hmaxv_h]; exact hfl)
    (by rw [hmaxv_h]; exact hph) hm_carve

@[expose] public def assignUnitStateRel (s s1 : FullState) : Prop :=
  { s1 with
    core := { s.core with
      unassigned := s1.core.unassigned, trail_end := s1.core.trail_end,
      propagated := s1.core.propagated, cur_level := s1.core.cur_level,
      vals := s1.core.vals, lvl := s1.core.lvl, rsns := s1.core.rsns,
      trl := s1.core.trl, trail_pos := s1.core.trail_pos }
    scratch := { s.scratch with
      heap_len := s1.scratch.heap_len, target_assigned := s1.scratch.target_assigned,
      best_assigned := s1.scratch.best_assigned,
      q_search_idx := s1.scratch.q_search_idx,
      q_search_stamp := s1.scratch.q_search_stamp,
      phases_target := s1.scratch.phases_target,
      phases_best := s1.scratch.phases_best,
      heap := s1.scratch.heap, pos := s1.scratch.pos } } = s1

public theorem assignUnitStateRel_trans {s0 s1 s2 : FullState}
    (h01 : assignUnitStateRel s0 s1) (h12 : assignUnitStateRel s1 s2) :
    assignUnitStateRel s0 s2 := by
  rcases s0 with ⟨c0, sc0⟩; rcases s1 with ⟨c1, sc1⟩; rcases s2 with ⟨c2, sc2⟩
  dsimp only [assignUnitStateRel] at h01 h12 ⊢
  cases c0; cases c1; cases c2; cases sc0; cases sc1; cases sc2
  simp only [FullState.mk.injEq, FullCoreState.mk.injEq, FullScratch.mk.injEq] at h01 h12 ⊢
  simp_all

public theorem assignUnitStateRel_ext {s0 s1 s2 : FullState}
    (h01 : assignUnitStateRel s0 s1)
    (h12 : { s2 with
      core := { s1.core with
        unassigned := s2.core.unassigned, unflushed := s2.core.unflushed,
        trail_end := s2.core.trail_end, propagated := s2.core.propagated,
        cur_level := s2.core.cur_level, inconsistent := s2.core.inconsistent,
        vals := s2.core.vals, flags := s2.core.flags, lvl := s2.core.lvl,
        rsns := s2.core.rsns, trl := s2.core.trl, trail_pos := s2.core.trail_pos }
      scratch := { s1.scratch with
        heap_len := s2.scratch.heap_len, target_assigned := s2.scratch.target_assigned,
        best_assigned := s2.scratch.best_assigned,
        q_search_idx := s2.scratch.q_search_idx,
        q_search_stamp := s2.scratch.q_search_stamp,
        phases := s2.scratch.phases, phases_target := s2.scratch.phases_target,
        phases_best := s2.scratch.phases_best,
        heap := s2.scratch.heap, pos := s2.scratch.pos } } = s2) :
    { s2 with
      core := { s0.core with
        unassigned := s2.core.unassigned, unflushed := s2.core.unflushed,
        trail_end := s2.core.trail_end, propagated := s2.core.propagated,
        cur_level := s2.core.cur_level, inconsistent := s2.core.inconsistent,
        vals := s2.core.vals, flags := s2.core.flags, lvl := s2.core.lvl,
        rsns := s2.core.rsns, trl := s2.core.trl, trail_pos := s2.core.trail_pos }
      scratch := { s0.scratch with
        heap_len := s2.scratch.heap_len, target_assigned := s2.scratch.target_assigned,
        best_assigned := s2.scratch.best_assigned,
        q_search_idx := s2.scratch.q_search_idx,
        q_search_stamp := s2.scratch.q_search_stamp,
        phases := s2.scratch.phases, phases_target := s2.scratch.phases_target,
        phases_best := s2.scratch.phases_best,
        heap := s2.scratch.heap, pos := s2.scratch.pos } } = s2 := by
  rcases s0 with ⟨c0, sc0⟩; rcases s1 with ⟨c1, sc1⟩; rcases s2 with ⟨c2, sc2⟩
  dsimp only [assignUnitStateRel] at h01
  cases c0; cases c1; cases c2; cases sc0; cases sc1; cases sc2
  simp only [FullState.mk.injEq, FullCoreState.mk.injEq, FullScratch.mk.injEq] at h01 h12 ⊢
  simp_all

@[expose] public def assignUnitBtPred (fcfg : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 : FullState) (h1 : FullHdr) (vs1 : ArrVals) : Prop :=
  ∃ s1 : FullState,
    h1 = toFullHdr fcfg s1 ∧ vs1 = toArrVals s1 ∧
    (toFullHdr fcfg s0).CfgEq h1 ∧
    (∀ a, a ∉ assignUnitArrs → vs1.get a = (toArrVals s0).get a) ∧
    assignUnitStateRel s0 s1 ∧
    s1.LengthsOk fcfg ∧
    (∃ oom1, (s0.core.oom ≠ 0#64 → oom1 = s0.core.oom) ∧
      FullWitnessInv fcfg F0 F_cur { s1.core with oom := oom1 }) ∧
    (FullWitnessInv fcfg F0 F_cur s0.core → FullWitnessInv fcfg F0 F_cur s1.core) ∧
    (0 < s1.core.cur_level → FullWitnessInv fcfg F0 F_cur s1.core)

public theorem backtrackSpec_of_full {Γ : Env} {fcfg : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState}
    (hBt : Γ.Has "kissat_backtrack" fullBacktrackSpec) :
    Γ.Has "kissat_backtrack"
      (backtrackSpecWith assignUnitArrs (clauseHoleFrame fcfg s0 assignUnitArrs)
        (assignUnitBtPred fcfg F0 F_cur s0) (fun _ _ => assignUnitBtPred fcfg F0 F_cur s0)) := by
  refine hBt.of_le ?_
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hcv, hte, hpr, hcl_lt, hne_lvl, hlen, hW, rfl, hm, hQ⟩
  rcases hW with
    ⟨s1, rfl, rfl, hcfg1, hout1, hrel1, hs1_len, ⟨oom1, hoom1, hw1⟩, hw1_fn, hw1_pos⟩
  have hm_full : (FullMem fcfg s1 ⋆ R) m :=
    fullMem_of_clauseFrame_state assignUnitArrs_nodup hcfg1 hout1 hm
  have hzero_lt : (0#64 : BitVec 64).toNat < s1.core.cur_level →
      (0#64 : BitVec 64).toNat < fcfg.max_vars := fun hpos => by
    have : s1.core.cur_level ≤ s1.core.trail_end := hw1.cur_level_le
    have := hs1_len.core_ok.trail_end_le
    have := hs1_len.core_ok.cur_vars_le
    change 0 < fcfg.max_vars; omega
  have hcl_s1 : s1.core.cur_level < 2 ^ 64 := by
    have : s1.core.cur_level ≤ s1.core.trail_end := hw1.cur_level_le
    have := hs1_len.core_ok.trail_end_le
    have := hs1_len.core_ok.cur_vars_le
    have := fcfg.hmaxv; unfold dimacsBound at this; omega
  have hpos_s1 : 0 < s1.core.cur_level := by
    have h1 : (toFullHdr fcfg s1).cur_level.toNat ≠ 0 := fun hz =>
      hne_lvl (by rw [← BitVec.toNat_inj]; exact hz)
    dsimp only [toFullHdr] at h1
    rw [ofNat64_toNat_of_lt hcl_s1] at h1
    omega
  have hhp : hp = fcfg.hdr := by rw [clauseHoleFrame_sep3] at hm; exact hm.1.1
  subst hhp
  refine ⟨fcfg, s1, R, rfl, hs1_len, hcl_s1, hzero_lt, hw1.trail_lits_lt, hm_full, ?_⟩
  · intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m'
    dsimp only
    intro hslen' hte' hpr' hcl' _ hsc _ _ hw_cb _ hm'
    obtain ⟨ta', ba', pt', pb', hp', ps', hl', qsi', qss', rfl⟩ := hsc
    let s2 : FullState :=
      { core :=
          { s1.core with
            unassigned := unass', trail_end := te', propagated := prop', cur_level := cl',
            vals := vals', lvl := lvl', rsns := rsns', trl := trl', trail_pos := tp' }
        scratch :=
          { s1.scratch with
            heap_len := hl', target_assigned := ta', best_assigned := ba',
            q_search_idx := qsi', q_search_stamp := qss', phases_target := pt',
            phases_best := pb', heap := hp', pos := ps' } }
    change (FullMem fcfg s2 ⋆ R) m' at hm'
    have hw2_pos : FullWitnessInv fcfg F0 F_cur s2.core :=
      hw_cb F0 F_cur (hw1_pos hpos_s1) (Nat.zero_le _)
    have hw2_oom : ∃ oom2, (s0.core.oom ≠ 0#64 → oom2 = s0.core.oom) ∧
        FullWitnessInv fcfg F0 F_cur { s2.core with oom := oom2 } :=
      ⟨s2.core.oom, fun _ => (congrArg (fun st => st.core.oom) hrel1).symm, hw2_pos⟩
    have hcl0 : cl' = 0 := by simp at hcl'; exact hcl'
    have hte_bv : (BitVec.ofNat 64 te').toNat = te' := by
      have := hs1_len.core_ok.trail_end_le
      have := hs1_len.core_ok.cur_vars_le
      have := fcfg.hmaxv; unfold dimacsBound at this
      exact ofNat64_toNat_of_lt (by omega)
    have hpr_bv : (BitVec.ofNat 64 prop').toNat = prop' := by
      have := hs1_len.core_ok.trail_end_le
      have := hs1_len.core_ok.cur_vars_le
      have := fcfg.hmaxv; unfold dimacsBound at this
      exact ofNat64_toNat_of_lt (by omega)
    have hs2_hdr : toFullHdr fcfg s2 =
        backtrackHdr (toFullHdr fcfg s1) (BitVec.ofNat 64 te') (BitVec.ofNat 64 prop')
          (BitVec.ofNat 64 cl') unass' ta' ba' (BitVec.ofNat 64 hl') qsi' qss' := rfl
    have hcfg2 : (toFullHdr fcfg s0).CfgEq (toFullHdr fcfg s2) := by
      rw [hs2_hdr]; exact hcfg1.trans rfl
    have hout2 : ∀ a, a ∉ assignUnitArrs → (toArrVals s2).get a = (toArrVals s0).get a := by
      intro a ha
      rw [← hout1 a ha]
      cases a <;> first | rfl | exact False.elim (ha (by decide))
    have hrel2 : assignUnitStateRel s0 s2 :=
      assignUnitStateRel_trans hrel1 rfl
    have hpost : BacktrackPostOk (toFullHdr fcfg s1) (toFullHdr fcfg s2)
        (toArrVals s1) (toArrVals s2) :=
      ⟨arrLensOk_of_legacy hslen' (by decide),
       fun a ha => by
         cases a <;> first | rfl | exact False.elim (ha (by decide)),
       by rw [hs2_hdr]; change (BitVec.ofNat 64 te').toNat ≤ (toFullHdr fcfg s1).trail_end.toNat
          rw [hte_bv, (hdr_cur_toNat_eqs fcfg s1 hs1_len).2.2.2.1]; exact hte',
       by rw [hs2_hdr]; change (BitVec.ofNat 64 prop').toNat ≤ (BitVec.ofNat 64 te').toNat
          rw [hpr_bv, hte_bv]; exact hpr',
       by rw [hs2_hdr]; change BitVec.ofNat 64 cl' = 0#64; rw [hcl0]⟩
    have hW2 : assignUnitBtPred fcfg F0 F_cur s0 (toFullHdr fcfg s2) (toArrVals s2) :=
      ⟨s2, rfl, rfl, hcfg2, hout2, hrel2, hslen', hw2_oom, fun _ => hw2_pos, fun _ => hw2_pos⟩
    have hm_carve := clauseFrame_of_fullMem_state assignUnitArrs_nodup hcfg2 hout2 hm'
    rw [hs2_hdr] at hm_carve hpost hW2
    exact hQ (BitVec.ofNat 64 te') (BitVec.ofNat 64 prop') (BitVec.ofNat 64 cl') unass'
      ta' ba' (BitVec.ofNat 64 hl') qsi' qss' (toArrVals s2) m' hpost hW2 hm_carve

end LeanQbe.T.Examples.Kissat.Proof.Clause.Shim
