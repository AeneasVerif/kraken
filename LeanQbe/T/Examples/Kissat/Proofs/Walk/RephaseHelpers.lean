/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_rephase
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Memory, Witness & Callee Wrappers for `kissat_rephase`
(`Proofs.Walk.RephaseHelpers`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports, `0` `Src.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Vivify

/-! ## 1. `RephaseMem` & `RephaseArrMem` -/

/-- `ArrSet`-indexed `29`-array (`+ M6HdrExt`) memory predicate for `kissat_rephase`. -/
public abbrev RephaseMem (h : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkArrs vs ⋆ R) m

/-- The `3` phase arrays touched by `kissat_rephase`'s direct loops
(`phases`, `phases_target`, `phases_best`). -/
@[expose] public def walkRephaseArrs : List ArrayFieldTag :=
  [.phases, .phases_target, .phases_best]

public theorem walkRephaseArrs_nodup : walkRephaseArrs.Nodup := by decide
public theorem walkRephaseArrs_sub : walkRephaseArrs ⊆ walkArrs := by decide

/-- Unfolded memory predicate exposing `phases`, `phases_target`, `phases_best`. -/
public abbrev RephaseArrMem (h : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64))
    (vsBase vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆
    array (t := i8) h.phases vs.phases ⋆
    array (t := i8) h.phases_target vs.phases_target ⋆
    array (t := i8) h.phases_best vs.phases_best ⋆
    (array64 (hp - 2304#64) ext ⋆
      ArrSet h (walkArrs.filter (· ∉ walkRephaseArrs)) vsBase ⋆ R)) m

private theorem walkRephaseArrs_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h walkRephaseArrs vs =
      (array (t := i8) h.phases vs.phases ⋆
        array (t := i8) h.phases_target vs.phases_target ⋆
        array (t := i8) h.phases_best vs.phases_best ⋆ emp) := by
  simp only [ArrSet, walkRephaseArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp]
  ac_rfl

public theorem walk_rephase_enter_arr {h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RephaseMem h hp ext vs R m) :
    RephaseArrMem h hp ext vs vs R m := by
  have hc := walk_carve_x walkRephaseArrs_sub walkArrs_nodup walkRephaseArrs_nodup hm
  rw [walkRephaseArrs_eq] at hc
  unfold RephaseArrMem
  exact by framecalc using hc

public theorem walk_rephase_exit_arr {h0 h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)}
    {vsBase vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hun : ∀ a, a ∉ walkRephaseArrs → vs a = vsBase a)
    (hm : RephaseArrMem h hp ext vsBase vs R m) :
    RephaseMem h hp ext vs R m := by
  have hc : (Eq (h.At hp) ⋆ ArrSet h walkRephaseArrs vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h0 (walkArrs.filter (· ∉ walkRephaseArrs)) vsBase ⋆ R)) m := by
    rw [walkRephaseArrs_eq, ArrSet.congr_hdr hcfg]
    unfold RephaseArrMem at hm
    exact by framecalc using hm
  exact walk_merge_x walkRephaseArrs_sub walkArrs_nodup walkRephaseArrs_nodup hcfg hun hc

/-! ## 2. `RephaseInv`, Field Helpers & Final Packaging -/

/-- Full invariant carried across `kissat_rephase`'s backtrack, dispatch, and copy loops. -/
public structure RephaseInv (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 h : FullHdr)
    (hp : BitVec 64) (ext : List (BitVec 64)) (vs0 vs : ArrVals) : Prop where
  hdr_eq : h =
    rephaseHdr h0 h.unassigned h.trail_end h.propagated h.cur_level h.unflushed h.wlen h.wusable
      h.num_binary h.heap_len h.q_search_idx h.q_search_stamp h.q_first h.q_last
      h.target_assigned h.best_assigned h.oom h.fuel h.confl_type h.confl_ref h.confl_lit0
      h.confl_lit1 h.search_ticks h.arena_garbage h.num_irred h.conflicts h.inconsistent
      h.walk_cnt_stat h.rephased h.rephase_limit
  geom : M6Geom hp ext
  bounds : WalkHdrBounds h
  del_lt : h.delayed_cap.toNat < dimacsBound
  lens : ArrLensOk h walkArrs vs
  unowned : ∀ a, a ∉ walkArrs → vs a = vs0 a
  glue_23_eq : vs.glue_used[23]? = vs0.glue_used[23]?
  core : CoreWitnessInv F0 F_cur h vs
  wlok : DenseWatchLargeOk h vs
  lit_mark : LitMarksClear h.max_vars.toNat vs.lit_mark
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  perm : ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vs.arena
  cl_le : h.cur_level.toNat ≤ h0.cur_level.toNat
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat

public theorem walkRephaseInv_of_init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs0 : ArrVals}
    (hg : M6Geom hp ext) (hb : WalkHdrBounds h0) (hdel : h0.delayed_cap.toNat < dimacsBound)
    (hlen : ArrLensOk h0 walkArrs vs0) (hcw : CoreWitnessInv F0 F_cur h0 vs0)
    (hwat : DenseWatchLargeOk h0 vs0)
    (hlm : LitMarksClear h0.max_vars.toNat vs0.lit_mark)
    (hnd : ArenaVarsNodup h0.arena_len.toNat vs0.arena) :
    RephaseInv F0 F_cur h0 h0 hp ext vs0 vs0 :=
  { hdr_eq := by cases h0; rfl
    geom := hg
    bounds := hb
    del_lt := hdel
    lens := hlen
    unowned := fun _ _ => rfl
    glue_23_eq := rfl
    core := hcw
    wlok := hwat
    lit_mark := hlm
    nodup := hnd
    perm := arenaRefsGarbPerm_refl
    cl_le := Nat.le_refl _
    fuel_le := Nat.le_refl _ }

public theorem walkRephaseInv_fields {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    (inv : RephaseInv F0 F_cur h0 h hp ext vs0 vs) (hdm0 : h0.dense_mode = 0#64) :
    h.CfgEq h0 ∧ h.cur_vars = h0.cur_vars ∧ h.max_vars = h0.max_vars ∧
    h.arena_len = h0.arena_len ∧ h.dense_mode = 0#64 := by
  have hcfg : h.CfgEq h0 := by rw [inv.hdr_eq]; cases h0; rfl
  have hcv : h.cur_vars = h0.cur_vars := by rw [inv.hdr_eq]; cases h0; rfl
  have hmx : h.max_vars = h0.max_vars := by rw [inv.hdr_eq]; cases h0; rfl
  have hal : h.arena_len = h0.arena_len := by rw [inv.hdr_eq]; cases h0; rfl
  have hdm : h.dense_mode = 0#64 := by rw [inv.hdr_eq]; cases h0; exact hdm0
  exact ⟨hcfg, hcv, hmx, hal, hdm⟩

public abbrev RephasePostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr)
    (hp : BitVec 64) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Tup Val [] → Mem 64 → Prop) :
    Prop :=
  ∀ (unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom' fuel'
      ctype' cref' c0' c1' st' ag' ni' cfl' inc' wcnt' rep' rlim' : BitVec 64)
    (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
    let h' := rephaseHdr h0 unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql'
      ta' ba' oom' fuel' ctype' cref' c0' c1' st' ag' ni' cfl' inc' wcnt' rep' rlim'
    M6Geom hp ext' → WalkHdrBounds h' → ArrLensOk h' walkArrs vs' →
    (∀ a, a ∉ walkArrs → vs' a = vs0 a) → vs'.glue_used[23]? = vs0.glue_used[23]? →
    CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
    LitMarksClear h'.max_vars.toNat vs'.lit_mark → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vs'.arena →
    (h0.stable ≠ 0#64 → cl' = 0#64) → cl'.toNat ≤ h0.cur_level.toNat →
    h'.fuel.toNat ≤ h0.fuel.toNat → (h'.cur_level ≠ 0#64 → vs'.frame_dec = vs0.frame_dec) →
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkArrs vs' ⋆ R) m' →
    Q () m'

public theorem walkRephase_ret_unstable {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {hp : BitVec 64} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : Tup Val [] → Mem 64 → Prop} {m : Mem 64}
    (hg : M6Geom hp ext0) (hb : WalkHdrBounds h0) (hlen : ArrLensOk h0 walkArrs vs0)
    (hcw : CoreWitnessInv F0 F_cur h0 vs0)
    (hwat : DenseWatchLargeOk h0 vs0)
    (hlm : LitMarksClear h0.max_vars.toNat vs0.lit_mark)
    (hnd : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hst0 : h0.stable = 0#64)
    (hm : (Eq ((h0.set_rephase_limit h0.mode_confl_lim).toBytes.At hp) ⋆
      (array64 (hp - 2304#64) ext0 ⋆ (ArrSet h0 walkArrs vs0 ⋆ R))) m)
    (hQ : RephasePostQ F0 F_cur h0 hp vs0 R Q) : Q () m := by
  let h1 := h0.set_rephase_limit h0.mode_confl_lim
  have hSpec : h1 = rephaseHdr h0 h0.unassigned h0.trail_end h0.propagated h0.cur_level
      h0.unflushed h0.wlen h0.wusable h0.num_binary h0.heap_len h0.q_search_idx
      h0.q_search_stamp h0.q_first h0.q_last h0.target_assigned h0.best_assigned h0.oom h0.fuel
      h0.confl_type h0.confl_ref h0.confl_lit0 h0.confl_lit1 h0.search_ticks h0.arena_garbage
      h0.num_irred h0.conflicts h0.inconsistent h0.walk_cnt_stat h0.rephased h0.mode_confl_lim := by
    dsimp only [h1]; cases h0; rfl
  have hcfg : h0.CfgEq h1 := by cases h0; rfl
  have hm' : RephaseMem h1 hp ext0 vs0 R m := by
    unfold RephaseMem FullHdr.At
    rw [← ArrSet.congr_hdr hcfg]
    exact by framecalc using hm
  rw [hSpec] at hm'
  exact hQ h0.unassigned h0.trail_end h0.propagated h0.cur_level h0.unflushed h0.wlen
    h0.wusable h0.num_binary h0.heap_len h0.q_search_idx h0.q_search_stamp h0.q_first h0.q_last
    h0.target_assigned h0.best_assigned h0.oom h0.fuel h0.confl_type h0.confl_ref h0.confl_lit0
    h0.confl_lit1 h0.search_ticks h0.arena_garbage h0.num_irred h0.conflicts h0.inconsistent
    h0.walk_cnt_stat h0.rephased h0.mode_confl_lim ext0 vs0 m
    hg (walkHdrBounds_of_cfgEq (hSpec ▸ hcfg) hb (by cases h0; rfl) (by cases h0; rfl)
      (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl))
    (arrLensOk_congr_hdr (hSpec ▸ hcfg) hlen) (fun _ _ => rfl) rfl
    (walk_coreWitnessInv_congr hcw (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl)
      (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (denseWatchLargeOk_congr hwat (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl)
      (by cases h0; rfl) rfl rfl rfl)
    (by
      have hmv : h1.max_vars = h0.max_vars := by cases h0; rfl
      rw [hSpec] at hmv; exact hmv ▸ hlm)
    (by
      have hal : h1.arena_len = h0.arena_len := by cases h0; rfl
      rw [hSpec] at hal; exact hal ▸ hnd)
    arenaRefsGarbPerm_refl (fun hne => absurd hst0 hne)
    (Nat.le_refl _) (Nat.le_refl _) (fun _ => rfl) hm'

public theorem walkRephase_set_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    (inv : RephaseInv F0 F_cur h0 h hp ext vs0 vs)
    (hcfg : h.CfgEq h')
    (h'eq : h' = rephaseHdr h0 h'.unassigned h'.trail_end h'.propagated h'.cur_level h'.unflushed
      h'.wlen h'.wusable h'.num_binary h'.heap_len h'.q_search_idx h'.q_search_stamp h'.q_first
      h'.q_last h'.target_assigned h'.best_assigned h'.oom h'.fuel h'.confl_type h'.confl_ref
      h'.confl_lit0 h'.confl_lit1 h'.search_ticks h'.arena_garbage h'.num_irred h'.conflicts
      h'.inconsistent h'.walk_cnt_stat h'.rephased h'.rephase_limit)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hpr : h'.propagated = h.propagated)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hin : h'.inconsistent = h.inconsistent) (hfu : h'.fuel = h.fuel)
    (hoom : h'.oom = h.oom) :
    RephaseInv F0 F_cur h0 h' hp ext vs0 vs :=
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hdel : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  { hdr_eq := h'eq
    geom := inv.geom
    bounds := walkHdrBounds_of_cfgEq hcfg inv.bounds hcv hal hwl hte hpr
    del_lt := hdel ▸ inv.del_lt
    lens := arrLensOk_congr_hdr hcfg inv.lens
    unowned := inv.unowned
    glue_23_eq := inv.glue_23_eq
    core := walk_coreWitnessInv_congr inv.core hcv hal hwl hte hcl hdm hin
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    wlok := denseWatchLargeOk_congr inv.wlok hdm hcv hal hoom rfl rfl rfl
    lit_mark := hmx ▸ inv.lit_mark
    nodup := hal ▸ inv.nodup
    perm := inv.perm
    cl_le := hcl ▸ inv.cl_le
    fuel_le := hfu ▸ inv.fuel_le }

public theorem walkRephase_set_phases {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {ph' : List (BitVec 8)} (inv : RephaseInv F0 F_cur h0 h hp ext vs0 vs)
    (hlen : ph'.length = vs.phases.length) :
    RephaseInv F0 F_cur h0 h hp ext vs0 { vs with phases := ph' } :=
  let vs' : ArrVals := { vs with phases := ph' }
  { hdr_eq := inv.hdr_eq
    geom := inv.geom
    bounds := inv.bounds
    del_lt := inv.del_lt
    lens := fun a ha => by
      have hl := inv.lens a ha
      cases a <;> first | exact hl | (change ph'.length = _; rw [hlen]; exact hl)
    unowned := fun a ha => by
      have : vs' a = vs a := by cases a <;> first | rfl | exact absurd (by decide) ha
      exact this.trans (inv.unowned a ha)
    glue_23_eq := inv.glue_23_eq
    core := walk_coreWitnessInv_congr inv.core rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    wlok := denseWatchLargeOk_congr inv.wlok rfl rfl rfl rfl rfl rfl rfl
    lit_mark := inv.lit_mark
    nodup := inv.nodup
    perm := inv.perm
    cl_le := inv.cl_le
    fuel_le := inv.fuel_le }

public theorem walkRephase_set_phases_target {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {pt' : List (BitVec 8)} (inv : RephaseInv F0 F_cur h0 h hp ext vs0 vs)
    (hlen : pt'.length = vs.phases_target.length) :
    RephaseInv F0 F_cur h0 h hp ext vs0 { vs with phases_target := pt' } :=
  let vs' : ArrVals := { vs with phases_target := pt' }
  { hdr_eq := inv.hdr_eq
    geom := inv.geom
    bounds := inv.bounds
    del_lt := inv.del_lt
    lens := fun a ha => by
      have hl := inv.lens a ha
      cases a <;> first | exact hl | (change pt'.length = _; rw [hlen]; exact hl)
    unowned := fun a ha => by
      have : vs' a = vs a := by cases a <;> first | rfl | exact absurd (by decide) ha
      exact this.trans (inv.unowned a ha)
    glue_23_eq := inv.glue_23_eq
    core := walk_coreWitnessInv_congr inv.core rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    wlok := denseWatchLargeOk_congr inv.wlok rfl rfl rfl rfl rfl rfl rfl
    lit_mark := inv.lit_mark
    nodup := inv.nodup
    perm := inv.perm
    cl_le := inv.cl_le
    fuel_le := inv.fuel_le }

public theorem walkRephase_apply_ret {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Tup Val [] → Mem 64 → Prop} {m : Mem 64}
    (inv : RephaseInv F0 F_cur h0 h hp ext vs0 vs)
    (hm : RephaseMem h hp ext vs R m)
    (hstable : h0.stable ≠ 0#64 → h.cur_level = 0#64)
    (hfd : h.cur_level ≠ 0#64 → vs.frame_dec = vs0.frame_dec)
    (hQ : RephasePostQ F0 F_cur h0 hp vs0 R Q) : Q () m := by
  have hm' : (Eq ((rephaseHdr h0 h.unassigned h.trail_end h.propagated h.cur_level h.unflushed
      h.wlen h.wusable h.num_binary h.heap_len h.q_search_idx h.q_search_stamp h.q_first h.q_last
      h.target_assigned h.best_assigned h.oom h.fuel h.confl_type h.confl_ref h.confl_lit0
      h.confl_lit1 h.search_ticks h.arena_garbage h.num_irred h.conflicts h.inconsistent
      h.walk_cnt_stat h.rephased h.rephase_limit).At hp) ⋆
      array64 (hp - 2304#64) ext ⋆
      ArrSet (rephaseHdr h0 h.unassigned h.trail_end h.propagated h.cur_level h.unflushed
        h.wlen h.wusable h.num_binary h.heap_len h.q_search_idx h.q_search_stamp h.q_first h.q_last
        h.target_assigned h.best_assigned h.oom h.fuel h.confl_type h.confl_ref h.confl_lit0
        h.confl_lit1 h.search_ticks h.arena_garbage h.num_irred h.conflicts h.inconsistent
        h.walk_cnt_stat h.rephased h.rephase_limit) walkArrs vs ⋆
      R) m := by
    rw [← inv.hdr_eq]; exact hm
  exact hQ h.unassigned h.trail_end h.propagated h.cur_level h.unflushed h.wlen h.wusable
    h.num_binary h.heap_len h.q_search_idx h.q_search_stamp h.q_first h.q_last h.target_assigned
    h.best_assigned h.oom h.fuel h.confl_type h.confl_ref h.confl_lit0 h.confl_lit1 h.search_ticks
    h.arena_garbage h.num_irred h.conflicts h.inconsistent h.walk_cnt_stat h.rephased
    h.rephase_limit ext vs m
    inv.geom (by rw [← inv.hdr_eq]; exact inv.bounds) (by rw [← inv.hdr_eq]; exact inv.lens)
    inv.unowned inv.glue_23_eq (by rw [← inv.hdr_eq]; exact inv.core)
    (by rw [← inv.hdr_eq]; exact inv.wlok) (by rw [← inv.hdr_eq]; exact inv.lit_mark)
    (by rw [← inv.hdr_eq]; exact inv.nodup) inv.perm hstable inv.cl_le inv.fuel_le
    (by rw [← inv.hdr_eq]; exact hfd) hm'

/-! ## 3. Small-Footprint Callee Call Wrappers for `kissat_rephase` -/

public theorem walkRephase_call_backtrack0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [] → Expr Val Cont rs}
    (hBt : Γ.Has "kissat_backtrack" (backtrackArrSetSpec walkArrs))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, 0#64, ()))
    (inv : RephaseInv F0 F_cur h0 h hp ext vs0 vs)
    (hdm : h.dense_mode = 0#64) (hm : RephaseMem h hp ext vs R m)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.cur_level = 0#64 →
      RephaseInv F0 F_cur h0 h' hp ext vs0 vs' →
      RephaseMem h' hp ext vs' R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "kissat_backtrack" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hmx := inv.bounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv := inv.bounds.dense.cur_vars_le
  have hte := inv.bounds.dense.trail_end_le
  have hok : BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score 0#64 :=
    { cur_vars_le := hcv, max_vars_lt := by omega
      trail_end_le := hte
      target_lvl_lt := fun hlt => by
        change 0 < h.cur_level.toNat at hlt
        change 0 < h.max_vars.toNat
        have hcl := inv.core.cur_level_le; omega
      vals_len :=
        have hlen : vs.values.length = 2 * h.max_vars.toNat := inv.lens .values (by decide)
        by rw [hlen]; exact Nat.mul_le_mul_left 2 hcv
      ptgt_len :=
        have hlen : vs.phases_target.length = h.max_vars.toNat :=
          inv.lens .phases_target (by decide)
        by rw [hlen]; exact hcv
      pbst_len :=
        have hlen : vs.phases_best.length = h.max_vars.toNat := inv.lens .phases_best (by decide)
        by rw [hlen]; exact hcv
      fl_len :=
        have hlen : vs.flags.length = h.max_vars.toNat := inv.lens .flags (by decide)
        by rw [hlen]; exact hcv
      lvl_len :=
        have hlen : vs.level.length = h.max_vars.toNat := inv.lens .level (by decide)
        by rw [hlen]; exact hcv
      rsns_len :=
        have hlen : vs.reason.length = h.max_vars.toNat := inv.lens .reason (by decide)
        by rw [hlen]; exact hcv
      trl_len :=
        have hlen : vs.trail.length = h.max_vars.toNat := inv.lens .trail (by decide)
        by rw [hlen]; exact hcv
      tpos_len :=
        have hlen : vs.trail_pos.length = h.max_vars.toNat := inv.lens .trail_pos (by decide)
        by rw [hlen]; exact hcv
      qs_len :=
        have hlen : vs.q_stamp.length = h.max_vars.toNat := inv.lens .q_stamp (by decide)
        by rw [hlen]; exact hcv
      ftrl_len :=
        have hlen : vs.frame_trail.length = h.max_vars.toNat + 1 :=
          inv.lens .frame_trail (by decide)
        by rw [hlen]; exact Nat.le_refl _
      hp_len :=
        have hlen : vs.heap.length = h.max_vars.toNat := inv.lens .heap (by decide)
        by rw [hlen]; exact hcv
      ps_len :=
        have hlen : vs.pos.length = h.max_vars.toNat := inv.lens .pos (by decide)
        by rw [hlen]; exact hcv
      sc_len :=
        have hlen : vs.score.length = h.max_vars.toNat := inv.lens .score (by decide)
        by rw [hlen]; exact hcv }
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h walkArrs vs ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m := by
    unfold RephaseMem at hm; exact by framecalc using hm
  refine hBt (hp, 0#64, ()) m _ X ⟨h, vs, array64 (hp - 2304#64) ext ⋆ R, hok, hm1, ?_⟩
  dsimp only
  split
  · rename_i hcl_le
    have hcl0 : h.cur_level = 0#64 := by
      apply BitVec.eq_of_toNat_eq; have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    exact hk h vs m hcl0 inv hm
  · rename_i hcl_gt
    have hlt : (0#64 : BitVec 64).toNat < h.cur_level.toNat := by
      have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
      m' hpost hm'
    let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' 0#64
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    have hpost_all := hpost
    obtain ⟨hpt_len, hpb_len, hraw⟩ := hpost_all
    obtain ⟨hvl, hll, hrl, htrl, htpl, hhpl, hpsl, hte_le, hpr_le, _⟩ := hraw
    have hcfg : h.CfgEq h' := by cases h; rfl
    have hmx' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg.symm
    have hac' : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg.symm
    have hwc' : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg.symm
    have hsc' : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg.symm
    have hcv' : h'.cur_vars = h.cur_vars := by cases h; rfl
    have hal' : h'.arena_len = h.arena_len := by cases h; rfl
    have hwl' : h'.wlen = h.wlen := by cases h; rfl
    have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
    have hinc' : h'.inconsistent = h.inconsistent := by cases h; rfl
    have hcl' : h'.cur_level = 0#64 := by cases h; rfl
    have hfu' : h'.fuel = h.fuel := by cases h; rfl
    have hoom' : h'.oom = h.oom := by cases h; rfl
    have hdel' : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
    have hbd' : WalkHdrBounds h' :=
      { dense :=
          { max_vars_lt := by rw [hmx']; exact inv.bounds.dense.max_vars_lt
            arena_cap_lt := by rw [hac']; exact inv.bounds.dense.arena_cap_lt
            wcap_lt := by rw [hwc']; exact inv.bounds.dense.wcap_lt
            cur_vars_le := by rw [hcv']; exact inv.bounds.dense.cur_vars_le
            arena_len_le := by rw [hal']; exact inv.bounds.dense.arena_len_le
            wlen_le := by rw [hwl']; exact inv.bounds.dense.wlen_le
            trail_end_le := by rw [hcv']; exact Nat.le_trans hte_le inv.bounds.dense.trail_end_le
            propagated_le := hpr_le }
        scratch_cap_lt := by rw [hsc']; exact inv.bounds.scratch_cap_lt }
    have hlen' : ArrLensOk h' walkArrs vs' := fun a ha => by
      have hl := arrLensOk_congr_hdr hcfg inv.lens a ha
      cases a <;> first | exact hl |
        (dsimp only [vs', ArrVals.get, ArrayFieldTag.elemTy, Val] at hl ⊢;
          first | rwa [hvl] | rwa [hpt_len] | rwa [hpb_len] | rwa [hll] | rwa [hrl] |
            rwa [htrl] | rwa [htpl] | rwa [hhpl] | rwa [hpsl])
    have hun' : ∀ a, a ∉ walkArrs → vs' a = vs0 a := fun a ha => by
      have heq : vs' a = vs a := by cases a <;> first | rfl | exact absurd (by decide) ha
      exact heq.trans (inv.unowned a ha)
    have htrl_len : vs.trail.length = h.max_vars.toNat := inv.lens .trail (by decide)
    have hcw' : CoreWitnessInv F0 F_cur h' vs' :=
      coreWitnessInv_of_backtrack inv.core (by rw [htrl_len]; exact Nat.le_trans hte hcv)
        hlt hcv' hal' hwl' hdm' hinc' hcl' rfl rfl rfl rfl hpost
    have inv' : RephaseInv F0 F_cur h0 h' hp ext vs0 vs' :=
      { hdr_eq := by
          have h1 := congrArg (fun x =>
            backtrackHdrSet x ta' ba' hl' unass' qsi' qss' te' prop' 0#64)
            inv.hdr_eq
          change h' = _ at h1; change h' = _
          rw [h1]; cases h; cases h0; rfl
        geom := inv.geom
        bounds := hbd'
        del_lt := hdel' ▸ inv.del_lt
        lens := hlen'
        unowned := hun'
        glue_23_eq := inv.glue_23_eq
        core := hcw'
        wlok := denseWatchLargeOk_congr inv.wlok hdm' hcv' hal' hoom' rfl rfl rfl
        lit_mark := by
          have hlm : vs'.lit_mark = vs.lit_mark := rfl
          rw [hmx', hlm]; exact inv.lit_mark
        nodup := hal' ▸ inv.nodup
        perm := inv.perm
        cl_le := by change 0 ≤ h0.cur_level.toNat; exact Nat.zero_le _
        fuel_le := hfu' ▸ inv.fuel_le }
    have hm_post : RephaseMem h' hp ext vs' R m' := by
      unfold RephaseMem; exact by framecalc using hm'
    exact hk h' vs' m' hcl' inv' hm_post

public theorem walkRephase_call_flushTrail {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hFlush : Γ.Has "kissat_flush_trail" PropSearch.flushTrailSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ()))
    (inv : RephaseInv F0 F_cur h0 h hp ext vs0 vs)
    (hdm : h.dense_mode = 0#64) (hcl : h.cur_level = 0#64) (hm : RephaseMem h hp ext vs R m)
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      h'.cur_level = 0#64 →
      RephaseInv F0 F_cur h0 h' hp ext' vs0 vs' →
      RephaseMem h' hp ext' vs' R m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_flush_trail" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hsub : flushTrailArrs ⊆ walkArrs := by decide
  have hm_carve : (FlushTrailM6Mem hp h ext vs ⋆
      (ArrSet h (walkArrs.filter (· ∉ flushTrailArrs)) vs ⋆ R)) m := by
    have hc := walk_carve_x hsub walkArrs_nodup flushTrailArrs_nodup hm
    unfold FlushTrailM6Mem
    exact by framecalc using hc
  have hpb : PropSearchHdrBounds h :=
    ⟨inv.bounds.dense, by have := inv.del_lt; unfold dimacsBound at *; omega⟩
  refine hFlush (hp, ()) m _ X
    ⟨F0, F_cur, h, ext, vs, ArrSet h (walkArrs.filter (· ∉ flushTrailArrs)) vs ⋆ R,
      inv.geom, hpb, fun a ha => inv.lens a (hsub ha), inv.core, fun _ => inv.wlok,
      inv.nodup, hdm, hm_carve,
      fun r h' ext' vs' m' hg' _ hpres hpb' hlen' hun' hgl' _ hcw_ne hcw_20 hwlok' hnd' hperm'
          hr _ hfl' _ _ _ h20 hr0 hr1 hm' => ?_⟩
  have hcfg : h.CfgEq h' := hpres.cfg
  have hsc' : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hmx' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hdel' : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hal0 : h.arena_len = h0.arena_len := by rw [inv.hdr_eq]; cases h0; rfl
  have hcl' : h'.cur_level = 0#64 := by
    rcases hr with rfl | rfl | rfl
    · exact (hr0 rfl).1
    · exact (hr1 rfl).1
    · exact (h20 rfl).2.2.2 hcl
  have hcw' : CoreWitnessInv F0 F_cur h' vs' := by
    by_cases h20_eq : r = 20#64
    · exact hcw_20 h20_eq
    · exact hcw_ne h20_eq
  have hlm' : LitMarksClear h'.max_vars.toNat vs'.lit_mark := by
    have heq : vs'.lit_mark = vs.lit_mark := hun' .lit_mark (by decide)
    rw [heq, hmx']; exact inv.lit_mark
  have hhdr' : h' = rephaseHdr h0 h'.unassigned h'.trail_end h'.propagated h'.cur_level
      h'.unflushed h'.wlen h'.wusable h'.num_binary h'.heap_len h'.q_search_idx h'.q_search_stamp
      h'.q_first h'.q_last h'.target_assigned h'.best_assigned h'.oom h'.fuel h'.confl_type
      h'.confl_ref h'.confl_lit0 h'.confl_lit1 h'.search_ticks h'.arena_garbage h'.num_irred
      h'.conflicts h'.inconsistent h'.walk_cnt_stat h'.rephased h'.rephase_limit := by
    have h1 := hpres.exact_eq
    rw [inv.hdr_eq] at h1
    rw [h1]; cases h0; rfl
  have inv' : RephaseInv F0 F_cur h0 h' hp ext' vs0 vs' :=
    { hdr_eq := hhdr'
      geom := hg'
      bounds := ⟨hpb'.dense, hsc' ▸ inv.bounds.scratch_cap_lt⟩
      del_lt := hdel' ▸ inv.del_lt
      lens := walk_arrLensOk_merge hcfg inv.lens hlen' hun'
      unowned := walk_unowned_trans inv.unowned (walk_unowned_mono hsub hun')
      glue_23_eq := hgl'.trans inv.glue_23_eq
      core := hcw'
      wlok := hwlok'.1 inv.wlok
      lit_mark := hlm'
      nodup := hnd'
      perm := arenaRefsGarbPerm_trans inv.perm (hal0 ▸ arenaPermEq_to_arenaRefsGarbPerm hperm')
      cl_le := by rw [hcl']; exact Nat.zero_le _
      fuel_le := Nat.le_trans hfl' inv.fuel_le }
  have hm_m : RephaseMem h' hp ext' vs' R m' := by
    have hm1 : (Eq (h'.At hp) ⋆ ArrSet h' flushTrailArrs vs' ⋆
        (array64 (hp - 2304#64) ext' ⋆
          ArrSet h (walkArrs.filter (· ∉ flushTrailArrs)) vs ⋆ R)) m' := by
      unfold FlushTrailM6Mem at hm'; exact by framecalc using hm'
    exact walk_merge_x hsub walkArrs_nodup flushTrailArrs_nodup hcfg hun' hm1
  exact hk r h' ext' vs' m' hcl' inv' hm_m

public theorem walkRephase_call_walk {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [] → Expr Val Cont rs}
    (hWalk : Γ.Has "kissat_walk" walkSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ()))
    (inv : RephaseInv F0 F_cur h0 h hp ext vs0 vs)
    (hdm : h.dense_mode = 0#64) (hcl : h.cur_level = 0#64) (hm : RephaseMem h hp ext vs R m)
    (hk : ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      h'.cur_level = h.cur_level → h'.phases = h.phases → h'.cur_vars = h.cur_vars →
      RephaseInv F0 F_cur h0 h' hp ext' vs0 vs' →
      RephaseMem h' hp ext' vs' R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "kissat_walk" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  refine hWalk (hp, ()) m _ X
    ⟨h, F0, F_cur, ext, vs, R, inv.geom, inv.bounds, inv.del_lt, inv.lens, inv.core,
      inv.wlok, inv.lit_mark, inv.nodup, hdm, hcl, hm,
      fun unass' te' prop' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom' fuel'
          ctype' cref' c0' c1' st' ag' ni' inc' wcnt' ext' vs' m' hg' hb' hlen' hun' hgl'
          hcw' hwat' hlm' hnd' hperm' hfu' _ hm' => ?_⟩
  let h' := walkHdr h unass' te' prop' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom'
    fuel' ctype' cref' c0' c1' st' ag' ni' inc' wcnt'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hdel' : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hal0 : h.arena_len = h0.arena_len := by rw [inv.hdr_eq]; cases h0; rfl
  have hcl' : h'.cur_level = h.cur_level := by cases h; rfl
  have inv' : RephaseInv F0 F_cur h0 h' hp ext' vs0 vs' :=
    { hdr_eq := by
        have h1 := congrArg (fun x =>
          walkHdr x unass' te' prop' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom'
            fuel' ctype' cref' c0' c1' st' ag' ni' inc' wcnt')
          inv.hdr_eq
        change h' = _ at h1; change h' = _
        rw [h1]; cases h; cases h0; rfl
      geom := hg'
      bounds := hb'
      del_lt := hdel' ▸ inv.del_lt
      lens := hlen'
      unowned := walk_unowned_trans inv.unowned hun'
      glue_23_eq := hgl'.trans inv.glue_23_eq
      core := hcw'
      wlok := hwat'
      lit_mark := hlm'
      nodup := hnd'
      perm := arenaRefsGarbPerm_trans inv.perm (hal0 ▸ hperm')
      cl_le := hcl' ▸ inv.cl_le
      fuel_le := Nat.le_trans hfu' inv.fuel_le }
  exact hk h' ext' vs' m' hcl' (by cases h; rfl) (by cases h; rfl) inv' hm'

public theorem walkRephase_call_nlogpown {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call "kissat_nlogpown" args k) m :=
  wp_call_of_spec args k (hNlog (vals args) m _ X fun r => hk r)

public theorem walkRephase_call_f64mul {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call "f64u_mul" args k) m :=
  wp_call_of_spec args k (hMul (vals args) m _ X fun r => hk r)

public theorem walkRephase_call_f64tou64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call "f64u_to_u64" args k) m :=
  wp_call_of_spec args k (hTo (vals args) m _ X fun r => hk r)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
