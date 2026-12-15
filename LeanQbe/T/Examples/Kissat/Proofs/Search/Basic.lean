/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Lucky
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Spec.Extend.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Invariant, Subset & Header-Update Helpers for `Proofs.Search`
(`Proofs.Search.Basic`)

Provides `FullMem`-free bridges between `Spec.Search` (`SearchHdrBounds`, `SearchSparseInv`,
`SearchPrepMem`, `SearchMem`) and the upstream subsystem contracts (`Spec.Lucky`, `Spec.Compact`,
`Spec.Reduce`, `Spec.Analyze`, `Spec.Extend`), plus `SearchCoreView` transport across mutable
header scalar updates and level-0 conflict UNSAT extraction (`0` `Proof.*` imports,
`0` `Src.*` imports, `0` module-wide `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Spec.Search

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact

public theorem preprocessArrs_nodup : preprocessArrs.Nodup := by decide
public theorem searchArrs_nodup : searchArrs.Nodup := by decide
public theorem preprocessArrs_subset_searchArrs : preprocessArrs ⊆ searchArrs := by decide
public theorem compactArrs_subset_preprocessArrs : compactArrs ⊆ preprocessArrs := by decide

/-- Project `CompactHdrBounds` from `SearchHdrBounds` whenever `h.extend_len ≤ h.extend_cap`. -/
public theorem SearchHdrBounds.toCompactHdrBounds {h : FullHdr} (hb : SearchHdrBounds h)
    (hel : h.extend_len.toNat ≤ h.extend_cap.toNat) : CompactHdrBounds h where
  dense := hb.dense
  extend_cap_lt := hb.extend_cap_lt
  extend_len_le := hel
  delayed_cap_lt := hb.delayed_cap_lt

/-- `SearchFrameDecOk` holds vacuously at decision level `0`. -/
public theorem searchFrameDecOk_of_zero {h : FullHdr} (hl0 : h.cur_level = 0#64)
    (fd : List (BitVec 32)) : SearchFrameDecOk h fd := fun L h1 hL => by
  have hz : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  omega

public theorem SearchSparseInvW.toSparse {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : SearchSparseInvW F0 F_cur h vs) :
    SearchSparseInv F0 h vs :=
  ⟨F_cur, hw⟩

end LeanQbe.T.Examples.Kissat.Spec.Search

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Spec.Search

/-! ## 1. `SearchCoreView` Transport Across Mutable Header Stores -/

/-- Projection of all `FullHdr` configuration, cursor, capacity, and conflict fields inspected
by `SearchHdrBounds`, `ArrLensOk`, and `SearchSparseInv`. Preserved definitionally (`rfl`) under
scratch/schedule/fuel/rng header stores. -/
public structure SearchCoreView where
  cfg : FullHdrCfg
  cur_vars : BitVec 64
  arena_len : BitVec 64
  first_reducible : BitVec 64
  wlen : BitVec 64
  trail_end : BitVec 64
  propagated : BitVec 64
  cur_level : BitVec 64
  tmp_len : BitVec 64
  min_clr_len : BitVec 64
  extend_len : BitVec 64
  dense_mode : BitVec 64
  inconsistent : BitVec 64
  oom : BitVec 64

/-- Reducible projection `FullHdr → SearchCoreView`. -/
@[expose, reducible] public def searchView (h : FullHdr) : SearchCoreView :=
  ⟨h.cfg, h.cur_vars, h.arena_len, h.first_reducible, h.wlen, h.trail_end, h.propagated,
   h.cur_level, h.tmp_len, h.min_clr_len, h.extend_len, h.dense_mode, h.inconsistent, h.oom⟩

public theorem searchHdrBounds_of_view {h h' : FullHdr}
    (hv : searchView h' = searchView h) (hb : SearchHdrBounds h) :
    SearchHdrBounds h' := by
  have hmv : h'.d.mv = h.d.mv := congrArg (fun v => v.cfg.mv) hv
  have hnc : h'.d.nc = h.d.nc := congrArg (fun v => v.cfg.nc) hv
  have hmax : h'.max_vars = h.max_vars := congrArg (fun v => v.cfg.max_vars) hv
  have hbva : h'.bva_cap = h.bva_cap := congrArg (fun v => v.cfg.bva_cap) hv
  have har : h'.arena_cap = h.arena_cap := congrArg (fun v => v.cfg.arena_cap) hv
  have hwc : h'.wcap = h.wcap := congrArg (fun v => v.cfg.wcap) hv
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg (fun v => v.cfg.delayed_cap) hv
  have hrd : h'.red_cap = h.red_cap := congrArg (fun v => v.cfg.red_cap) hv
  have hex : h'.extend_cap = h.extend_cap := congrArg (fun v => v.cfg.extend_cap) hv
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg (fun v => v.cfg.scratch_cap) hv
  have hcv : h'.cur_vars = h.cur_vars := congrArg SearchCoreView.cur_vars hv
  have hal : h'.arena_len = h.arena_len := congrArg SearchCoreView.arena_len hv
  have hfr : h'.first_reducible = h.first_reducible := congrArg SearchCoreView.first_reducible hv
  have hwl : h'.wlen = h.wlen := congrArg SearchCoreView.wlen hv
  have hte : h'.trail_end = h.trail_end := congrArg SearchCoreView.trail_end hv
  have hpr : h'.propagated = h.propagated := congrArg SearchCoreView.propagated hv
  have htl : h'.tmp_len = h.tmp_len := congrArg SearchCoreView.tmp_len hv
  have hmc : h'.min_clr_len = h.min_clr_len := congrArg SearchCoreView.min_clr_len hv
  exact
    { dense :=
        { max_vars_lt := hmax ▸ hb.dense.max_vars_lt
          arena_cap_lt := har ▸ hb.dense.arena_cap_lt
          wcap_lt := hwc ▸ hb.dense.wcap_lt
          cur_vars_le := hcv ▸ hmax ▸ hb.dense.cur_vars_le
          arena_len_le := hal ▸ har ▸ hb.dense.arena_len_le
          wlen_le := hwl ▸ hwc ▸ hb.dense.wlen_le
          trail_end_le := hte ▸ hcv ▸ hb.dense.trail_end_le
          propagated_le := hpr ▸ hte ▸ hb.dense.propagated_le }
      tmp_len_le := htl ▸ hmax ▸ hb.tmp_len_le
      min_clr_len_le := hmc ▸ hmax ▸ hb.min_clr_len_le
      mv_lt := hmv ▸ hb.mv_lt
      nc_lt := hnc ▸ hb.nc_lt
      bva_sum := hmv ▸ hbva ▸ hmax ▸ hb.bva_sum
      delayed_cap_lt := hdl ▸ hb.delayed_cap_lt
      red_cap_lt := hrd ▸ hb.red_cap_lt
      extend_cap_lt := hex ▸ hb.extend_cap_lt
      scratch_cap_lt := hsc ▸ hb.scratch_cap_lt }

public theorem arrLensOk_of_cfgEq {h h' : FullHdr} (hc : h.CfgEq h')
    {as : List ArrayFieldTag} {vs : ArrVals} (hl : ArrLensOk h as vs) :
    ArrLensOk h' as vs := fun a ha => by
  rw [expectedArrLen_congr_hdr hc a]
  exact hl a ha

public theorem searchSparseInvW_of_view {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hv : searchView h' = searchView h)
    (hw : SearchSparseInvW F0 F_cur h vs) :
    SearchSparseInvW F0 F_cur h' vs := by
  have hmax : h'.max_vars = h.max_vars := congrArg (fun v => v.cfg.max_vars) hv
  have hex : h'.extend_cap = h.extend_cap := congrArg (fun v => v.cfg.extend_cap) hv
  have hcv : h'.cur_vars = h.cur_vars := congrArg SearchCoreView.cur_vars hv
  have hal : h'.arena_len = h.arena_len := congrArg SearchCoreView.arena_len hv
  have hfr : h'.first_reducible = h.first_reducible := congrArg SearchCoreView.first_reducible hv
  have hwl : h'.wlen = h.wlen := congrArg SearchCoreView.wlen hv
  have hte : h'.trail_end = h.trail_end := congrArg SearchCoreView.trail_end hv
  have hcl : h'.cur_level = h.cur_level := congrArg SearchCoreView.cur_level hv
  have hel : h'.extend_len = h.extend_len := congrArg SearchCoreView.extend_len hv
  have hdm : h'.dense_mode = h.dense_mode := congrArg SearchCoreView.dense_mode hv
  have hoom : h'.oom = h.oom := congrArg SearchCoreView.oom hv
  have hin : h'.inconsistent = h.inconsistent := congrArg SearchCoreView.inconsistent hv
  have hcw : CoreWitnessInv F0 F_cur h' vs :=
    { ext_sound := hcv ▸ hw.witness.ext_sound
      inconsistent_sound := hin ▸ hw.witness.inconsistent_sound
      arena := hcv ▸ hal ▸ hw.witness.arena
      watches := hcv ▸ hal ▸ hwl ▸ hdm ▸ hw.witness.watches
      cur_level_le := hcl ▸ hte ▸ hw.witness.cur_level_le
      trail_lits_lt := hte ▸ hcv ▸ hw.witness.trail_lits_lt
      trail_vars_nodup := hte ▸ hw.witness.trail_vars_nodup
      vals_domain := hcv ▸ hw.witness.vals_domain
      vals_neg_iff := hcv ▸ hw.witness.vals_neg_iff
      trail_vals_true := hte ▸ hw.witness.trail_vals_true
      vals_pos_on_trail := hcv ▸ hte ▸ hw.witness.vals_pos_on_trail
      vals_lvl_le := hcv ▸ hcl ▸ hw.witness.vals_lvl_le
      dec_earliest := hte ▸ hw.witness.dec_earliest
      levels_inhabited := hcl ▸ hte ▸ hw.witness.levels_inhabited
      vals_level0_sound := hcv ▸ hw.witness.vals_level0_sound
      trail_pos_inv := hte ▸ hw.witness.trail_pos_inv
      vals_level0_rsn_none := hcv ▸ hw.witness.vals_level0_rsn_none
      frame_trail_lt := hcl ▸ hte ▸ hw.witness.frame_trail_lt
      frame_trail_mono := hcl ▸ hw.witness.frame_trail_mono
      frame_trail_before_lt := hcl ▸ hw.witness.frame_trail_before_lt
      reason_inv := hte ▸ hcv ▸ hal ▸ hw.witness.reason_inv
      reason_lit_mem := hte ▸ hw.witness.reason_lit_mem
      srch_ok := hal ▸ hw.witness.srch_ok }
  exact
    { witness := hcw
      watch_ok := Proofs.Dense.denseWatchLargeOk_congr hw.watch_ok hdm hcv hal hoom rfl rfl rfl
      frame_dec_ok := fun L h1 hL => hcv ▸ hw.frame_dec_ok L h1 (hcl ▸ hL)
      marks_clear := ⟨fun v hv => hw.marks_clear.1 v (hmax ▸ hv),
        fun l hl => hw.marks_clear.2 l (hmax ▸ hl)⟩
      arena_nodup := hal ▸ hw.arena_nodup
      last_learned := hal ▸ hw.last_learned
      first_red_ok := hal ▸ hfr ▸ hw.first_red_ok
      extend_len_le := hel ▸ hex ▸ hw.extend_len_le
      dense_zero := hdm ▸ hw.dense_zero
      swp_sched_len_le := hmax ▸ hw.swp_sched_len_le }

public theorem searchSparseInv_of_view {F0 : CNF Nat} {h h' : FullHdr} {vs : ArrVals}
    (hv : searchView h' = searchView h) (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h' vs :=
  let ⟨F_cur, hw⟩ := hsp
  ⟨F_cur, searchSparseInvW_of_view hv hw⟩

public theorem searchHdrBounds_cur_vars_lt_2p60 {h : FullHdr} (hb : SearchHdrBounds h) :
    h.cur_vars.toNat < 2 ^ 60 := by
  have h1 := hb.dense.cur_vars_le
  have h2 := hb.dense.max_vars_lt
  unfold dimacsBound at h2
  omega

public theorem searchHdrBounds_nat_lt_2p64 {h : FullHdr} (hb : SearchHdrBounds h) :
    h.cur_vars.toNat < 2 ^ 64 ∧ h.cur_level.toNat < 2 ^ 64 ∧
      h.trail_end.toNat < 2 ^ 64 ∧ h.propagated.toNat < 2 ^ 64 := by
  have hcv := searchHdrBounds_cur_vars_lt_2p60 hb
  have hte := hb.dense.trail_end_le
  have hpr := hb.dense.propagated_le
  exact ⟨by omega, h.cur_level.isLt, by omega, by omega⟩

public theorem bv64_sub1_toNat_lt {x : BitVec 64} (hne : x ≠ 0#64) :
    (x - 1#64).toNat < x.toNat := by
  have h0 : 0 < x.toNat :=
    Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
  have hle : (1#64 : BitVec 64) ≤ x := BitVec.le_def.mpr h0
  rw [BitVec.toNat_sub_of_le hle]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  omega

/-! ## 2. Bridges Between `Spec.Dense` and `Spec.Reduce` Arena/Watch Projections -/

private theorem reduce_arenaScanRefs_eq_dense (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, Spec.Reduce.arenaScanRefs ar alen pos fuel =
      Spec.Dense.arenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold Spec.Reduce.arenaScanRefs Spec.Dense.arenaScanRefs
    split
    · rw [reduce_arenaScanRefs_eq_dense]
    · rfl

public theorem reduce_arenaClauseRefs_eq_dense (h : FullHdr) (ar : List (BitVec 32)) :
    Spec.Reduce.arenaClauseRefs h ar = Spec.Dense.arenaClauseRefs ar h.arena_len.toNat :=
  reduce_arenaScanRefs_eq_dense ar h.arena_len.toNat 0 h.arena_len.toNat

/-! ## 3. UNSAT Extraction Helpers (`inconsistent` and Level-0 Conflict) -/

public theorem searchSparseInv_inconsistent_unsat {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    (hsp : SearchSparseInv F0 h vs) (hinc : h.inconsistent ≠ 0#64) : F0.Unsat := by
  obtain ⟨F_cur, hw⟩ := hsp
  exact hw.witness.ext_sound.2 (hw.witness.inconsistent_sound hinc)

public theorem level0_unsat_of_conflict {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : SearchSparseInvW F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) (hc : LearnConflictOkW F_cur h vs) : F0.Unsat := by
  apply hw.witness.ext_sound.2
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hfalse : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0xFF#8 → ¬(cnfClause [l]).Sat α := by
    intro l hl hval hsl
    have hv : litVar (l ^^^ 1) = litVar l := litVar_litNeg l
    have hdiv : (l ^^^ 1) / 2 = l / 2 := hv
    have hlt : l ^^^ 1 < 2 * h.cur_vars.toNat := by omega
    have htrue : vs.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hw.witness.vals_neg_iff l hl).mp hval
    have hlvl0 : (vs.level[(l ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by
      have := hw.witness.vals_lvl_le (l ^^^ 1) hlt htrue
      omega
    have hent := hw.witness.vals_level0_sound (l ^^^ 1) hlt htrue hlvl0
    rw [CNF.entails_clause_def] at hent
    have h1s := hent α hsat
    have h1 := (sat_cnfClause_singleton α (l ^^^ 1)).mp h1s
    have h2 := (sat_cnfClause_singleton α l).mp hsl
    have hs : litSign (l ^^^ 1) = !(litSign l) := litSign_litNeg l
    rw [hv, hs, Bool.not_not] at h1
    simp [h1] at h2
  rcases hc with ⟨_, hl0_lt, hl1_lt, hv0, hv1, hent⟩ | ⟨_, href, hng, hvs⟩
  · rw [CNF.entails_clause_def] at hent
    have hcl := hent α hsat
    rw [clause_sat_cnfClause_iff] at hcl
    rcases hcl with ⟨l, hlmem, hlsat⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlmem
    rcases hlmem with rfl | rfl
    · exact hfalse _ hl0_lt hv0 ((sat_cnfClause_singleton α _).mpr hlsat)
    · exact hfalse _ hl1_lt hv1 ((sat_cnfClause_singleton α _).mpr hlsat)
  · have hng' : Spec.Dense.arenaClauseGarb vs.arena h.confl_ref.toNat = false := hng
    have href' : h.confl_ref.toNat ∈ Spec.Dense.arenaClauseRefs vs.arena h.arena_len.toNat := by
      rwa [← reduce_arenaClauseRefs_eq_dense h vs.arena]
    have hent := hw.witness.arena.entails h.confl_ref.toNat href' hng'
    rw [CNF.entails_clause_def] at hent
    have hcl := hent α hsat
    rw [clause_sat_cnfClause_iff] at hcl
    obtain ⟨l, hlmem, hlsat⟩ := hcl
    have hlt := hw.witness.arena.lits_lt h.confl_ref.toNat href' hng' l hlmem
    exact hfalse l hlt (hvs l hlmem) ((sat_cnfClause_singleton α l).mpr hlsat)

/-! ## 4. Bridges Between `CoreWitnessInv` and `ReduceSparseCoreInvW` -/

private theorem watchSlice_to_reduce {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : Spec.Dense.WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk lit p rem) :
    Spec.Reduce.SparseWatchSliceOk F_cur h ar wstk lit p rem := by
  induction hs with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large h1 h2 h3 h4 ((reduce_arenaClauseRefs_eq_dense h ar).symm ▸ h5) ih

private theorem watchSlice_of_reduce {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : Spec.Reduce.SparseWatchSliceOk F_cur h ar wstk lit p rem) :
    Spec.Dense.WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk lit p rem := by
  induction hs with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large h1 h2 h3 h4 ((reduce_arenaClauseRefs_eq_dense h ar) ▸ h5) ih

public theorem coreWitnessInv_toReduceCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hwat : DenseWatchLargeOk h vs)
    (hd : h.dense_mode = 0#64) (hnd : Spec.Dense.ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : Spec.Dense.LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned) :
    ReduceSparseCoreInvW F0 F_cur h vs := by
  have hwt := hw.watches
  simp only [ModeWatchesInv, hd, ↓reduceIte] at hwt
  have hr := reduce_arenaClauseRefs_eq_dense h vs.arena
  exact
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      dense_zero := hd
      arena := ⟨hw.arena.len_ok,
        fun r hm => hw.arena.refs_wf r (hr ▸ hm),
        fun r hm => hw.arena.shrk_term r (hr ▸ hm),
        fun r hm => hw.arena.lits_lt r (hr ▸ hm),
        fun r hm => hw.arena.entails r (hr ▸ hm)⟩
      arena_nodup := fun r hm => hnd r (hr ▸ hm)
      watches := ⟨hwt.layout.bounds, hwt.layout.pos_off, hwt.layout.disjoint,
        hwt.layout.no_sentinel, fun l hl => watchSlice_to_reduce (hwt.slices l hl),
        hr ▸ hw.srch_ok, fun l hl => hr ▸ hwat hd l hl⟩
      last_learned := fun i hi => by
        have := hll i hi
        dsimp only at this ⊢
        rwa [hr]
      cur_level_le := hw.cur_level_le
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := hw.vals_pos_on_trail
      vals_lvl_le := hw.vals_lvl_le
      dec_earliest := hw.dec_earliest
      levels_inhabited := hw.levels_inhabited
      vals_level0_sound := hw.vals_level0_sound
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := hw.vals_level0_rsn_none
      frame_trail_lt := hw.frame_trail_lt
      frame_trail_mono := hw.frame_trail_mono
      frame_trail_before_lt := hw.frame_trail_before_lt
      reason_inv := fun idx hidx hne => by
        have hrs := hw.reason_inv idx hidx hne
        dsimp only at hrs ⊢
        split at hrs <;> split
        · exact hrs
        · simp_all
        · simp_all
        · rwa [hr]
      reason_lit_mem := hw.reason_lit_mem }

public theorem reduceCore_to_coreWitness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (rc : ReduceSparseCoreInvW F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h vs := by
  have hwat : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk := by
    simp only [ModeWatchesInv, rc.dense_zero, ↓reduceIte]
    exact ⟨⟨rc.watches.bounds, rc.watches.pos_off, rc.watches.disjoint,
      rc.watches.no_sentinel⟩, fun l hl => watchSlice_of_reduce (rc.watches.slices l hl)⟩
  have hr := reduce_arenaClauseRefs_eq_dense h vs.arena
  exact
    { ext_sound := rc.ext_sound
      inconsistent_sound := rc.inconsistent_sound
      arena := ⟨rc.arena.len_ok,
        fun r hm => rc.arena.refs_wf r (hr.symm ▸ hm),
        fun r hm => rc.arena.shrk_term r (hr.symm ▸ hm),
        fun r hm => rc.arena.lits_lt r (hr.symm ▸ hm),
        fun r hm => rc.arena.entails r (hr.symm ▸ hm)⟩
      watches := hwat
      cur_level_le := rc.cur_level_le
      trail_lits_lt := rc.trail_lits_lt
      trail_vars_nodup := rc.trail_vars_nodup
      vals_domain := rc.vals_domain
      vals_neg_iff := rc.vals_neg_iff
      trail_vals_true := rc.trail_vals_true
      vals_pos_on_trail := rc.vals_pos_on_trail
      vals_lvl_le := rc.vals_lvl_le
      dec_earliest := rc.dec_earliest
      levels_inhabited := rc.levels_inhabited
      vals_level0_sound := rc.vals_level0_sound
      trail_pos_inv := rc.trail_pos_inv
      vals_level0_rsn_none := rc.vals_level0_rsn_none
      frame_trail_lt := rc.frame_trail_lt
      frame_trail_mono := rc.frame_trail_mono
      frame_trail_before_lt := rc.frame_trail_before_lt
      reason_inv := fun idx hidx hne => by
        have hrs := rc.reason_inv idx hidx hne
        dsimp only at hrs ⊢
        split at hrs <;> split
        · exact hrs
        · simp_all
        · simp_all
        · rwa [← hr]
      reason_lit_mem := rc.reason_lit_mem
      srch_ok := hr.symm ▸ rc.watches.srch_ok }

public theorem reduceCore_to_denseWatchLargeOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (rc : ReduceSparseCoreInvW F0 F_cur h vs) :
    DenseWatchLargeOk h vs := fun _ l hl =>
  (reduce_arenaClauseRefs_eq_dense h vs.arena).symm ▸ rc.watches.large_pairs_ok l hl

public theorem reduceArenaNodup_to_dense {h : FullHdr} {ar : List (BitVec 32)}
    (hnd : Spec.Reduce.ArenaVarsNodup h ar) :
    Spec.Dense.ArenaVarsNodup h.arena_len.toNat ar := fun r hr =>
  hnd r ((reduce_arenaClauseRefs_eq_dense h ar).symm ▸ hr)

public theorem reduceLastLearned_to_dense {h : FullHdr} {ar ll : List (BitVec 32)}
    (hll : Spec.Reduce.LastLearnedWf h ar ll) :
    Spec.Dense.LastLearnedWf h.arena_len.toNat ar ll := fun i hi => by
  have := hll i hi
  dsimp only at this ⊢
  rwa [← reduce_arenaClauseRefs_eq_dense h ar]

public theorem reduceFirstRedOk_to_dense {h : FullHdr} {ar : List (BitVec 32)}
    (hfr : Spec.Reduce.FirstReducibleOk h ar) :
    Spec.Dense.FirstReducibleOk h.arena_len.toNat h.first_reducible ar := by
  unfold Spec.Reduce.FirstReducibleOk Spec.Dense.FirstReducibleOk at *
  rwa [← reduce_arenaClauseRefs_eq_dense h ar]

public theorem reduceFirstRedOk_of_dense {h : FullHdr} {ar : List (BitVec 32)}
    (hfr : Spec.Dense.FirstReducibleOk h.arena_len.toNat h.first_reducible ar) :
    Spec.Reduce.FirstReducibleOk h ar := by
  unfold Spec.Reduce.FirstReducibleOk Spec.Dense.FirstReducibleOk at *
  rwa [reduce_arenaClauseRefs_eq_dense h ar]

/-! ## 5. `ArrSet` & `SearchSparseInv` Bridges for `Lucky`, `Compact`, `Reduce`, `Analyze` -/

public theorem preprocessArrs_merge_eq {h : FullHdr} {vs vs' : ArrVals}
    {sub : List ArrayFieldTag} (hsub : sub ⊆ preprocessArrs) (hnd : sub.Nodup)
    (heq : ∀ a ∉ sub, vs' a = vs a) :
    (ArrSet h sub vs' ⋆ ArrSet h (preprocessArrs.filter (· ∉ sub)) vs) =
      ArrSet h preprocessArrs vs' := by
  have h1 : ArrSet h (preprocessArrs.filter (· ∉ sub)) vs =
      ArrSet h (preprocessArrs.filter (· ∉ sub)) vs' :=
    ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq a ha.2).symm
  rw [h1]
  exact ArrSet.merge sub hsub preprocessArrs_nodup hnd

public theorem searchArrs_carve_preprocess (h : FullHdr) (vs : ArrVals) :
    ArrSet h searchArrs vs =
      (ArrSet h preprocessArrs vs ⋆ ArrSet h (searchArrs.filter (· ∉ preprocessArrs)) vs) :=
  ArrSet.carve preprocessArrs preprocessArrs_subset_searchArrs searchArrs_nodup preprocessArrs_nodup

public theorem searchArrs_merge_preprocess {h : FullHdr} {vs vs' : ArrVals}
    (heq : ∀ a ∉ preprocessArrs, vs' a = vs a) :
    (ArrSet h preprocessArrs vs' ⋆ ArrSet h (searchArrs.filter (· ∉ preprocessArrs)) vs) =
      ArrSet h searchArrs vs' := by
  have h1 : ArrSet h (searchArrs.filter (· ∉ preprocessArrs)) vs =
      ArrSet h (searchArrs.filter (· ∉ preprocessArrs)) vs' :=
    ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq a ha.2).symm
  rw [h1]
  exact ArrSet.merge preprocessArrs preprocessArrs_subset_searchArrs searchArrs_nodup
    preprocessArrs_nodup

public theorem arrLensOk_subset {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hl : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hl a (hsub ha)

public theorem arrLensOk_compat_merge {h h' : FullHdr} {sub as : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : CompactCfgCompat h h')
    (hsub : ArrLensOk h' sub vs') (hall : ArrLensOk h as vs)
    (heq : ∀ a ∉ sub, vs' a = vs a) :
    ArrLensOk h' as vs' := by
  intro a ha
  by_cases hm : a ∈ sub
  · exact hsub a hm
  · rw [heq a hm, hc.expectedArrLen_eq a]
    exact hall a ha

public theorem arrLensOk_toLucky {h : FullHdr} {vs : ArrVals}
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hel : h.extend_len.toNat ≤ h.extend_cap.toNat) :
    LuckyLengthsOk h vs :=
  have hget : ∀ a ∈ preprocessArrs, (vs a).length = expectedArrLen h a := hl
  { max_vars_lt := by have := hb.dense.max_vars_lt; unfold dimacsBound at this ⊢; omega
    arena_cap_lt := hb.dense.arena_cap_lt
    wcap_lt := hb.dense.wcap_lt
    delayed_cap_lt := by have := hb.delayed_cap_lt; unfold dimacsBound at this ⊢; omega
    scratch_cap_lt := hb.scratch_cap_lt
    cur_vars_le := hb.dense.cur_vars_le
    arena_len_le := hb.dense.arena_len_le
    wlen_le := hb.dense.wlen_le
    trail_end_le := hb.dense.trail_end_le
    propagated_le := hb.dense.propagated_le
    values_len := hget .values (by decide)
    flags_len := hget .flags (by decide)
    level_len := hget .level (by decide)
    reason_len := hget .reason (by decide)
    trail_len := hget .trail (by decide)
    trail_pos_len := hget .trail_pos (by decide)
    frame_trail_len := hget .frame_trail (by decide)
    watch_vec_len := hget .watch_vec (by decide)
    arena_len_arr := hget .arena (by decide)
    watch_stk_len := hget .watch_stk (by decide)
    phases_len := hget .phases (by decide)
    phases_target_len := hget .phases_target (by decide)
    phases_best_len := hget .phases_best (by decide)
    heap_len_arr := hget .heap (by decide)
    pos_len := hget .pos (by decide)
    q_stamp_len := hget .q_stamp (by decide)
    wsort_len := hget .wsort (by decide)
    score_len := hget .score (by decide)
    glue_used_len := hget .glue_used (by decide)
    last_learned_len := hget .last_learned (by decide)
    delayed_len_arr := hget .delayed (by decide)
    scratch_buf_len := hget .scratch_buf (by decide)
    red_cap_lt := hb.red_cap_lt
    extend_cap_lt := hb.extend_cap_lt
    extend_len_le := hel
    mv_le_max := by have := hb.bva_sum; omega
    bva_cap_eq := by have := hb.bva_sum; omega
    frame_dec_len := hget .frame_dec (by decide)
    walk_best_len := hget .walk_best (by decide)
    q_prev_len := hget .q_prev (by decide)
    q_next_len := hget .q_next (by decide)
    work_stk1_len := hget .work_stk1 (by decide)
    work_stk2_len := hget .work_stk2 (by decide)
    red_refs_len := hget .red_refs (by decide)
    extend_stk_len := hget .extend_stk (by decide)
    tmp_len_le := hb.tmp_len_le
    lit_mark_len := hget .lit_mark (by decide)
    tmp_lits_len := hget .tmp_lits (by decide)
    min_clr_len_le := hb.min_clr_len_le
    mark_len := hget .mark (by decide)
    min_clr_len_arr := hget .min_clr (by decide)
    repr_len := hget .repr (by decide)
    shrink_stk_len := hget .shrink_stk (by decide)
    tarjan_mark_len := hget .tarjan_mark (by decide)
    tarjan_reach_len := hget .tarjan_reach (by decide) }

public theorem searchSparseInv_toLucky {F0 : CNF Nat} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hm6 : M6Geom hp ext)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hsp : SearchSparseInv F0 h vs) :
    LuckySparseInv F0 hp h ext vs := by
  obtain ⟨F_cur, hw⟩ := hsp
  exact ⟨F_cur,
    { m6 := hm6
      lengths := arrLensOk_toLucky hb hl hw.extend_len_le
      core := coreWitnessInv_toReduceCore hw.witness hw.watch_ok hw.dense_zero hw.arena_nodup
        hw.last_learned
      first_red_ok := reduceFirstRedOk_of_dense hw.first_red_ok
      frame_dec_ok := hw.frame_dec_ok
      mark_zero := hw.marks_clear.1
      lit_mark_zero := hw.marks_clear.2 }⟩

public theorem searchHdrBounds_of_cfgEq_lucky {h h' : FullHdr} {vs' : ArrVals}
    (hc : h.CfgEq h') (_hcv : h'.cur_vars = h.cur_vars)
    (hb : SearchHdrBounds h) (hl : LuckyLengthsOk h' vs') :
    SearchHdrBounds h' :=
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hc
  have hnc : h'.d.nc = h.d.nc := congrArg FullHdrCfg.nc hc
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have hbva : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hc
  have hdel : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc
  { dense :=
      { max_vars_lt := hmax ▸ hb.dense.max_vars_lt
        arena_cap_lt := hl.arena_cap_lt
        wcap_lt := hl.wcap_lt
        cur_vars_le := hl.cur_vars_le
        arena_len_le := hl.arena_len_le
        wlen_le := hl.wlen_le
        trail_end_le := hl.trail_end_le
        propagated_le := hl.propagated_le }
    tmp_len_le := hl.tmp_len_le
    min_clr_len_le := hl.min_clr_len_le
    mv_lt := hmv ▸ hb.mv_lt
    nc_lt := hnc ▸ hb.nc_lt
    bva_sum := hmv ▸ hbva ▸ hmax ▸ hb.bva_sum
    delayed_cap_lt := hdel ▸ hb.delayed_cap_lt
    red_cap_lt := hl.red_cap_lt
    extend_cap_lt := hl.extend_cap_lt
    scratch_cap_lt := hl.scratch_cap_lt }

public theorem arrLensOk_ofLucky {h h' : FullHdr} {vs vs' : ArrVals}
    (hc : h.CfgEq h') (hl0 : ArrLensOk h preprocessArrs vs)
    (hl : LuckyLengthsOk h' vs') (heq : ∀ a ∉ luckyArrays, vs' a = vs a) :
    ArrLensOk h' preprocessArrs vs' := by
  intro a ha
  by_cases hm : a ∈ luckyArrays
  · cases a <;> first
      | exact absurd hm (by decide)
      | (dsimp only [expectedArrLen]; first
          | exact hl.values_len | exact hl.lit_mark_len | exact hl.mark_len
          | exact hl.flags_len | exact hl.level_len | exact hl.reason_len
          | exact hl.trail_len | exact hl.trail_pos_len | exact hl.tmp_lits_len
          | exact hl.min_clr_len_arr | exact hl.frame_trail_len | exact hl.frame_dec_len
          | exact hl.watch_vec_len | exact hl.repr_len | exact hl.arena_len_arr
          | exact hl.watch_stk_len | exact hl.phases_len | exact hl.phases_target_len
          | exact hl.phases_best_len | exact hl.walk_best_len | exact hl.heap_len_arr
          | exact hl.pos_len | exact hl.shrink_stk_len | exact hl.q_prev_len
          | exact hl.q_next_len | exact hl.q_stamp_len | exact hl.wsort_len
          | exact hl.work_stk1_len | exact hl.work_stk2_len | exact hl.tarjan_mark_len
          | exact hl.tarjan_reach_len | exact hl.score_len | exact hl.glue_used_len
          | exact hl.last_learned_len
          | exact hl.delayed_len_arr
          | exact hl.red_refs_len
          | exact hl.extend_stk_len
          | exact hl.scratch_buf_len)
  · rw [heq a hm, expectedArrLen_congr_hdr hc a]
    exact hl0 a ha

public theorem searchSparseInv_ofLucky {F0 : CNF Nat} {hp : BitVec 64} {h' : FullHdr}
    {ext' : List (BitVec 64)} {vs' : ArrVals}
    (hgu : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1)
    (hsp : LuckySparseInv F0 hp h' ext' vs') :
    SearchSparseInv F0 h' vs' := by
  obtain ⟨F_cur, hw⟩ := hsp
  exact ⟨F_cur,
    { witness := reduceCore_to_coreWitness hw.core
      watch_ok := reduceCore_to_denseWatchLargeOk hw.core
      frame_dec_ok := hw.frame_dec_ok
      marks_clear := ⟨hw.mark_zero, hw.lit_mark_zero⟩
      arena_nodup := reduceArenaNodup_to_dense hw.core.arena_nodup
      last_learned := reduceLastLearned_to_dense hw.core.last_learned
      first_red_ok := reduceFirstRedOk_to_dense hw.first_red_ok
      extend_len_le := hw.lengths.extend_len_le
      dense_zero := hw.core.dense_zero
      swp_sched_len_le := hgu }⟩

public theorem searchHdrBounds_of_compact {h h' : FullHdr}
    (hb : SearchHdrBounds h) (hf : CompactHdrFrame h h') (hcb : CompactHdrBounds h') :
    SearchHdrBounds h' :=
  have hmv : h'.d.mv.toNat ≤ h.d.mv.toNat := hf.compat.mv_le
  have hnc : h'.d.nc = h.d.nc := congrArg FullHdrCfg.nc hf.compat.cfg_eq
  have hmax : h'.max_vars = h.max_vars := hf.compat.max_vars_eq
  have hred : h'.red_cap = h.red_cap := hf.compat.red_cap_eq
  have hscr : h'.scratch_cap = h.scratch_cap := hf.compat.scratch_cap_eq
  { dense := hcb.dense
    tmp_len_le := by rw [hf.tmp_len, hmax]; exact hb.tmp_len_le
    min_clr_len_le := by rw [hf.min_clr_len, hmax]; exact hb.min_clr_len_le
    mv_lt := lt_of_le_of_lt hmv hb.mv_lt
    nc_lt := hnc ▸ hb.nc_lt
    bva_sum := by
      rcases hf.compat.bva_upd with ⟨hm, hbv⟩ | hsum
      · rw [hm, hbv, hmax]; exact hb.bva_sum
      · rw [hmax]; exact hsum
    delayed_cap_lt := hcb.delayed_cap_lt
    red_cap_lt := hred ▸ hb.red_cap_lt
    extend_cap_lt := hcb.extend_cap_lt
    scratch_cap_lt := hscr ▸ hb.scratch_cap_lt }

public theorem arrVals_merge_eq_left {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ sub) :
    (ArrVals.ofFn fun b => if b ∈ sub then vs' b else vs b) a = vs' a := by
  rw [ArrVals.get_ofFn, ite_eq_left ha]

public theorem arrVals_merge_eq_right {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ sub) :
    (ArrVals.ofFn fun b => if b ∈ sub then vs' b else vs b) a = vs a := by
  rw [ArrVals.get_ofFn, ite_eq_right ha]

public theorem coreWitnessInv_congr_compact {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} (heq : ∀ a ∈ compactArrs, vs' a = vs a)
    (hw : CoreWitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h vs' :=
  have hv : vs'.values = vs.values := heq .values (by decide)
  have hl : vs'.level = vs.level := heq .level (by decide)
  have hr : vs'.reason = vs.reason := heq .reason (by decide)
  have ht : vs'.trail = vs.trail := heq .trail (by decide)
  have htp : vs'.trail_pos = vs.trail_pos := heq .trail_pos (by decide)
  have hft : vs'.frame_trail = vs.frame_trail := heq .frame_trail (by decide)
  have hwv : vs'.watch_vec = vs.watch_vec := heq .watch_vec (by decide)
  have ha : vs'.arena = vs.arena := heq .arena (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := heq .watch_stk (by decide)
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := ha ▸ hw.arena
    watches := ha ▸ hwv ▸ hws ▸ hw.watches
    cur_level_le := hw.cur_level_le
    trail_lits_lt := ht ▸ hw.trail_lits_lt
    trail_vars_nodup := ht ▸ hw.trail_vars_nodup
    vals_domain := hv ▸ hw.vals_domain
    vals_neg_iff := hv ▸ hw.vals_neg_iff
    trail_vals_true := hv ▸ ht ▸ hw.trail_vals_true
    vals_pos_on_trail := hv ▸ hl ▸ ht ▸ hw.vals_pos_on_trail
    vals_lvl_le := hv ▸ hl ▸ hw.vals_lvl_le
    dec_earliest := ht ▸ hl ▸ hr ▸ hw.dec_earliest
    levels_inhabited := ht ▸ hl ▸ hw.levels_inhabited
    vals_level0_sound := hv ▸ hl ▸ hw.vals_level0_sound
    trail_pos_inv := ht ▸ htp ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hv ▸ hl ▸ hr ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft ▸ hw.frame_trail_lt
    frame_trail_mono := hft ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft ▸ ht ▸ hl ▸ hw.frame_trail_before_lt
    reason_inv := hv ▸ hr ▸ ht ▸ hl ▸ ha ▸ hw.reason_inv
    reason_lit_mem := ht ▸ hr ▸ ha ▸ hw.reason_lit_mem
    srch_ok := ha ▸ hw.srch_ok }

public theorem searchSparseInv_congr_lucky {F0 : CNF Nat} {h : FullHdr} {vs vs' : ArrVals}
    (heq : ∀ a ∈ luckyArrays, vs' a = vs a) (hgu_eq : vs'.glue_used = vs.glue_used)
    (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h vs' := by
  obtain ⟨F_cur, hw⟩ := hsp
  have hc : ∀ a ∈ compactArrs, vs' a = vs a := fun a ha =>
    heq a ((by decide : compactArrs ⊆ luckyArrays) ha)
  have hfd : vs'.frame_dec = vs.frame_dec := heq .frame_dec (by decide)
  have hmk : vs'.mark = vs.mark := heq .mark (by decide)
  have hlm : vs'.lit_mark = vs.lit_mark := heq .lit_mark (by decide)
  have har : vs'.arena = vs.arena := heq .arena (by decide)
  have hwv : vs'.watch_vec = vs.watch_vec := heq .watch_vec (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := heq .watch_stk (by decide)
  have hll : vs'.last_learned = vs.last_learned := heq .last_learned (by decide)
  exact ⟨F_cur,
    { witness := coreWitnessInv_congr_compact hc hw.witness
      watch_ok := Proofs.Dense.denseWatchLargeOk_congr hw.watch_ok rfl rfl rfl rfl har hwv hws
      frame_dec_ok := hfd ▸ hw.frame_dec_ok
      marks_clear := ⟨hmk ▸ hw.marks_clear.1, hlm ▸ hw.marks_clear.2⟩
      arena_nodup := har ▸ hw.arena_nodup
      last_learned := har ▸ hll ▸ hw.last_learned
      first_red_ok := har ▸ hw.first_red_ok
      extend_len_le := hw.extend_len_le
      dense_zero := hw.dense_zero
      swp_sched_len_le := hgu_eq ▸ hw.swp_sched_len_le }⟩

public theorem searchSparseInv_of_compact {F0 : CNF Nat} {h h' : FullHdr} {vs vs' : ArrVals}
    (hc : CompactCfgCompat h h') (hmk : MarksClear h vs)
    (heq : ∀ a ∉ compactArrs, vs' a = vs a)
    (hcb : CompactHdrBounds h')
    (hw : ∃ F_cur', CoreWitnessInv F0 F_cur' h' vs')
    (hwat : DenseWatchLargeOk h' vs')
    (hnd : Spec.Dense.ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hll : Spec.Dense.LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned)
    (hfrok : Spec.Dense.FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena)
    (hdm : h'.dense_mode = 0#64) (hl0 : h'.cur_level = 0#64)
    (hgu : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) :
    SearchSparseInv F0 h' vs' := by
  obtain ⟨F_cur', hw'⟩ := hw
  have hmax : h'.max_vars = h.max_vars := hc.max_vars_eq
  have hmk_eq : vs'.mark = vs.mark := heq .mark (by decide)
  have hlm_eq : vs'.lit_mark = vs.lit_mark := heq .lit_mark (by decide)
  exact ⟨F_cur',
    { witness := hw'
      watch_ok := hwat
      frame_dec_ok := searchFrameDecOk_of_zero hl0 vs'.frame_dec
      marks_clear := ⟨fun v hv => by rw [hmk_eq]; exact hmk.1 v (hmax ▸ hv),
        fun l hl => by rw [hlm_eq]; exact hmk.2 l (hmax ▸ hl)⟩
      arena_nodup := hnd
      last_learned := hll
      first_red_ok := hfrok
      extend_len_le := hcb.extend_len_le
      dense_zero := hdm
      swp_sched_len_le := hgu }⟩

public theorem searchHdrBounds_of_reduce {h h' : FullHdr} {vs' : ArrVals}
    (hc : ReduceCfgCompat h h') (hb : SearchHdrBounds h) (hl : ReduceLengthsOk h' vs')
    (htl : h'.tmp_len = h.tmp_len) (hmc : h'.min_clr_len = h.min_clr_len) :
    SearchHdrBounds h' :=
  have hmv : h'.d.mv.toNat ≤ h.d.mv.toNat := hc.mv_le
  have hnc : h'.d.nc = h.d.nc := congrArg FullHdrCfg.nc hc.cfg_eq
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc.cfg_eq
  have hdel : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc.cfg_eq
  have hmv_max : h'.d.mv.toNat ≤ h'.max_vars.toNat :=
    hmax ▸ Nat.le_trans hmv (by have := hb.bva_sum; omega)
  { dense :=
      { max_vars_lt := hmax ▸ hb.dense.max_vars_lt
        arena_cap_lt := hl.arena_cap_lt
        wcap_lt := hl.wcap_lt
        cur_vars_le := hl.cur_vars_le
        arena_len_le := hl.arena_len_le
        wlen_le := hl.wlen_le
        trail_end_le := hl.trail_end_le
        propagated_le := hl.propagated_le }
    tmp_len_le := by rw [htl, hmax]; exact hb.tmp_len_le
    min_clr_len_le := by rw [hmc, hmax]; exact hb.min_clr_len_le
    mv_lt := lt_of_le_of_lt hmv hb.mv_lt
    nc_lt := hnc ▸ hb.nc_lt
    bva_sum := by have := hl.bva_cap_eq; omega
    delayed_cap_lt := hdel ▸ hb.delayed_cap_lt
    red_cap_lt := hl.red_cap_lt
    extend_cap_lt := hl.extend_cap_lt
    scratch_cap_lt := hl.scratch_cap_lt }

public theorem reduceCfgCompat_to_compact {h h' : FullHdr} (hc : ReduceCfgCompat h h')
    (hmv : h.d.mv.toNat ≤ h.max_vars.toNat) :
    CompactCfgCompat h h' :=
  ⟨hc.cfg_eq, hc.mv_le, Or.inr (by
    have hle : h'.d.mv.toNat ≤ h.max_vars.toNat := Nat.le_trans hc.mv_le hmv
    have hbva := hc.bva_cap_eq
    omega)⟩

public theorem searchSparseInv_of_reduce {F0 : CNF Nat} {hp : BitVec 64} {h h' : FullHdr}
    {ext' : List (BitVec 64)} {vs vs' : ArrVals}
    (hc : ReduceCfgCompat h h') (hmk : MarksClear h vs)
    (heq : ∀ a ∉ reduceArrays, vs' a = vs a)
    (hgu : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1)
    (hinv : ReduceInv F0 hp h' ext' vs') :
    SearchSparseInv F0 h' vs' := by
  obtain ⟨F_cur', hw⟩ := hinv
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc.cfg_eq
  have hmk_eq : vs'.mark = vs.mark := heq .mark (by decide)
  have hlm_eq : vs'.lit_mark = vs.lit_mark := heq .lit_mark (by decide)
  exact ⟨F_cur',
    { witness := reduceCore_to_coreWitness hw.core
      watch_ok := reduceCore_to_denseWatchLargeOk hw.core
      frame_dec_ok := hw.frame_dec_ok
      marks_clear := ⟨fun v hv => by rw [hmk_eq]; exact hmk.1 v (hmax ▸ hv),
        fun l hl => by rw [hlm_eq]; exact hmk.2 l (hmax ▸ hl)⟩
      arena_nodup := reduceArenaNodup_to_dense hw.core.arena_nodup
      last_learned := reduceLastLearned_to_dense hw.core.last_learned
      first_red_ok := reduceFirstRedOk_to_dense hw.first_red_ok
      extend_len_le := hw.lengths.extend_len_le
      dense_zero := hw.core.dense_zero
      swp_sched_len_le := hgu }⟩

public theorem arrLensOk_of_reduce {h h' : FullHdr} {vs vs' : ArrVals}
    (hc : ReduceCfgCompat h h') (hmv : h.d.mv.toNat ≤ h.max_vars.toNat)
    (hl0 : ArrLensOk h preprocessArrs vs) (hl : ReduceLengthsOk h' vs')
    (heq : ∀ a ∉ reduceArrays, vs' a = vs a) :
    ArrLensOk h' preprocessArrs vs' := by
  intro a ha
  by_cases hm : a ∈ reduceArrays
  · cases a <;> first
      | exact absurd hm (by decide)
      | (dsimp only [expectedArrLen]; first
          | exact hl.values_len | exact hl.flags_len | exact hl.level_len | exact hl.reason_len
          | exact hl.trail_len | exact hl.trail_pos_len | exact hl.frame_trail_len
          | exact hl.frame_dec_len | exact hl.watch_vec_len | exact hl.arena_len_arr
          | exact hl.watch_stk_len | exact hl.phases_len | exact hl.phases_target_len
          | exact hl.phases_best_len | exact hl.walk_best_len | exact hl.heap_len_arr
          | exact hl.pos_len | exact hl.q_prev_len | exact hl.q_next_len | exact hl.q_stamp_len
          | exact hl.wsort_len | exact hl.work_stk1_len | exact hl.work_stk2_len
          | exact hl.score_len
          | exact hl.glue_used_len
          | exact hl.last_learned_len
          | exact hl.delayed_len_arr
          | exact hl.red_refs_len | exact hl.extend_stk_len | exact hl.scratch_buf_len)
  · rw [heq a hm, (reduceCfgCompat_to_compact hc hmv).expectedArrLen_eq a]
    exact hl0 a ha

public theorem searchSparseInvW_toReduceInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hw : SearchSparseInvW F0 F_cur h vs) :
    ReduceInvW F0 F_cur hp h ext vs :=
  let hll := arrLensOk_toLucky hb hl hw.extend_len_le
  { m6 := hm6
    lengths := hll.toReduceLengthsOk
    core := coreWitnessInv_toReduceCore hw.witness hw.watch_ok hw.dense_zero hw.arena_nodup
      hw.last_learned
    frame_dec_ok := hw.frame_dec_ok
    first_red_ok := reduceFirstRedOk_of_dense hw.first_red_ok }

public theorem searchSparseInvW_toAnalyze {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hw : SearchSparseInvW F0 F_cur h vs) :
    AnalyzeSparseInvW F0 F_cur hp h ext vs :=
  let hll := arrLensOk_toLucky hb hl hw.extend_len_le
  { m6 := hm6
    lengths :=
      { toLearnClauseLengthsOk := hll.toLearnClauseLengthsOk
        min_clr_len_le := hll.min_clr_len_le
        mark_len := hll.mark_len
        min_clr_len_arr := hll.min_clr_len_arr
        repr_len := hll.repr_len
        shrink_stk_len := hll.shrink_stk_len }
    core := coreWitnessInv_toReduceCore hw.witness hw.watch_ok hw.dense_zero hw.arena_nodup
      hw.last_learned
    first_red_ok := reduceFirstRedOk_of_dense hw.first_red_ok
    frame_dec_ok := hw.frame_dec_ok
    mrk_zero := hw.marks_clear.1
    lit_mark_zero := hw.marks_clear.2 }

public theorem searchHdrBounds_of_analyze {h h' : FullHdr} {vs' : ArrVals}
    (hc : h.CfgEq h') (_hcv : h'.cur_vars = h.cur_vars)
    (hb : SearchHdrBounds h) (hl : AnalyzeLengthsOk h' vs') :
    SearchHdrBounds h' :=
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hc
  have hnc : h'.d.nc = h.d.nc := congrArg FullHdrCfg.nc hc
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have hbva : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hc
  have hdel : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc
  { dense :=
      { max_vars_lt := hmax ▸ hb.dense.max_vars_lt
        arena_cap_lt := hl.arena_cap_lt
        wcap_lt := hl.wcap_lt
        cur_vars_le := hl.cur_vars_le
        arena_len_le := hl.arena_len_le
        wlen_le := hl.wlen_le
        trail_end_le := hl.trail_end_le
        propagated_le := hl.propagated_le }
    tmp_len_le := hl.tmp_len_le
    min_clr_len_le := hl.min_clr_len_le
    mv_lt := hmv ▸ hb.mv_lt
    nc_lt := hnc ▸ hb.nc_lt
    bva_sum := hmv ▸ hbva ▸ hmax ▸ hb.bva_sum
    delayed_cap_lt := hdel ▸ hb.delayed_cap_lt
    red_cap_lt := hl.red_cap_lt
    extend_cap_lt := hl.extend_cap_lt
    scratch_cap_lt := hl.scratch_cap_lt }

public theorem arrLensOk_of_analyze {h h' : FullHdr} {vs vs' : ArrVals}
    (hc : h.CfgEq h') (hl0 : ArrLensOk h preprocessArrs vs)
    (hl : AnalyzeLengthsOk h' vs') (heq : ∀ a ∉ analyzeArrays, vs' a = vs a) :
    ArrLensOk h' preprocessArrs vs' := by
  intro a ha
  by_cases hm : a ∈ analyzeArrays
  · cases a <;> first
      | exact absurd hm (by decide)
      | (dsimp only [expectedArrLen]; first
          | exact hl.values_len | exact hl.lit_mark_len | exact hl.mark_len
          | exact hl.flags_len | exact hl.level_len | exact hl.reason_len
          | exact hl.trail_len | exact hl.trail_pos_len | exact hl.tmp_lits_len
          | exact hl.min_clr_len_arr | exact hl.frame_trail_len | exact hl.frame_dec_len
          | exact hl.watch_vec_len | exact hl.repr_len | exact hl.arena_len_arr
          | exact hl.watch_stk_len | exact hl.phases_len | exact hl.phases_target_len
          | exact hl.phases_best_len | exact hl.walk_best_len | exact hl.heap_len_arr
          | exact hl.pos_len | exact hl.shrink_stk_len | exact hl.q_prev_len
          | exact hl.q_next_len | exact hl.q_stamp_len | exact hl.wsort_len
          | exact hl.work_stk1_len | exact hl.work_stk2_len | exact hl.score_len
          | exact hl.glue_used_len
          | exact hl.last_learned_len
          | exact hl.delayed_len_arr
          | exact hl.red_refs_len
          | exact hl.extend_stk_len | exact hl.scratch_buf_len)
  · rw [heq a hm, expectedArrLen_congr_hdr hc a]
    exact hl0 a ha

public theorem searchSparseInv_of_analyze {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h' : FullHdr} {ext' : List (BitVec 64)} {vs' : ArrVals}
    (hgu : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1)
    (hsp : AnalyzeSparseInvW F0 F_cur hp h' ext' vs') :
    SearchSparseInv F0 h' vs' :=
  ⟨F_cur,
    { witness := reduceCore_to_coreWitness hsp.core
      watch_ok := reduceCore_to_denseWatchLargeOk hsp.core
      frame_dec_ok := hsp.frame_dec_ok
      marks_clear := ⟨hsp.mrk_zero, hsp.lit_mark_zero⟩
      arena_nodup := reduceArenaNodup_to_dense hsp.core.arena_nodup
      last_learned := reduceLastLearned_to_dense hsp.core.last_learned
      first_red_ok := reduceFirstRedOk_to_dense hsp.first_red_ok
      extend_len_le := hsp.lengths.extend_len_le
      dense_zero := hsp.core.dense_zero
      swp_sched_len_le := hgu }⟩

/-- Number of literals `< n` with nonzero `values` entry (`values[l]?.getD 0 ≠ 0`). -/
@[expose] public def searchAssignedLitCount (n : Nat) (vals : List (BitVec 8)) : Nat :=
  (List.range n).countP fun l => vals[l]?.getD 0#8 != 0#8

public theorem searchAssignedLitCount_le (n : Nat) (vals : List (BitVec 8)) :
    searchAssignedLitCount n vals ≤ n := by
  unfold searchAssignedLitCount
  exact Nat.le_trans List.countP_le_length (by simp)

public theorem searchAssignedLitCount_mono {n : Nat} {vals vals' : List (BitVec 8)}
    (hpres : ∀ l < n, vals[l]?.getD 0#8 ≠ 0#8 → vals'[l]? = vals[l]?) :
    searchAssignedLitCount n vals ≤ searchAssignedLitCount n vals' := by
  unfold searchAssignedLitCount
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    have h1 := ih (fun l hl => hpres l (Nat.lt_succ_of_lt hl))
    simp only [List.countP_cons, List.countP_nil, bne_iff_ne, ne_eq]
    by_cases hz : vals[k]?.getD 0#8 = 0#8
    · simp [hz]; omega
    · have hkeq := hpres k (Nat.lt_succ_self k) hz
      simp [hz, hkeq]; omega

public theorem searchAssignedLitCount_lt {n : Nat} {vals vals' : List (BitVec 8)}
    (hpres : ∀ l < n, vals[l]?.getD 0#8 ≠ 0#8 → vals'[l]? = vals[l]?)
    {l0 : Nat} (hl0 : l0 < n) (hz : vals[l0]?.getD 0#8 = 0#8)
    (hnz : vals'[l0]?.getD 0#8 ≠ 0#8) :
    searchAssignedLitCount n vals < searchAssignedLitCount n vals' := by
  unfold searchAssignedLitCount
  induction n with
  | zero => exact absurd hl0 (Nat.not_lt_zero _)
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, bne_iff_ne, ne_eq]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl0) with hlt | rfl
    · have hsub := ih (fun l hl => hpres l (Nat.lt_succ_of_lt hl)) hlt
      by_cases hzk : vals[k]?.getD 0#8 = 0#8
      · simp [hzk]; omega
      · have hkeq := hpres k (Nat.lt_succ_self k) hzk
        simp [hzk, hkeq]; omega
    · have hsub := searchAssignedLitCount_mono (n := l0) (vals := vals) (vals' := vals')
        (fun l hl => hpres l (Nat.lt_succ_of_lt hl))
      simp only [searchAssignedLitCount] at hsub
      simp [hz, hnz]; omega

end LeanQbe.T.Examples.Kissat.Proofs.Search
