/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Small-Footprint Upstream Callee Specs for `Proofs.Reduce` (`Proofs.Reduce.Deps`)

Minimal small-footprint (`ArrSet` / `FullHdr` / `M6Geom` / pure) callee contracts for the Wave 2/3
upstream callees of `kissat_reduce` and `kissat_reduce_purge` whose canonical `Spec/*` modules have
not yet landed (`Limits.isqrt`, `Float64.f64u_*`, `Tiers.compute_and_set_tier_limits`,
`Internal.classify`, `Backtrack.backtrack`, `PropSearch.search_propagate`,
`Collect.sparse_collect`).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Reduce

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena

public theorem reducePurgeArrays_nodup : reducePurgeArrays.Nodup := by decide

public theorem reduceArrays_nodup : reduceArrays.Nodup := by decide

public theorem ReduceCfgCompat.of_cfgEq {h h' : FullHdr} (hc : h.CfgEq h')
    (hbva : h.bva_cap.toNat = h.max_vars.toNat - h.d.mv.toNat) :
    ReduceCfgCompat h h' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
  · have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hc
    rw [hmv]; exact Nat.le_refl _
  · have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hc
    have hb : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hc
    rw [hmv, hb]; exact hbva

public theorem ReduceCfgCompat.refl {h : FullHdr}
    (hbva : h.bva_cap.toNat = h.max_vars.toNat - h.d.mv.toNat) :
    ReduceCfgCompat h h :=
  ReduceCfgCompat.of_cfgEq rfl hbva

public theorem ReduceCfgCompat.ptr_eq {h h' : FullHdr} (hc : ReduceCfgCompat h h')
    (a : ArrayFieldTag) : ArrayFieldTag.ptr h' a = ArrayFieldTag.ptr h a := by
  have heq := hc.cfg_eq
  cases a
  · exact congrArg FullHdrCfg.values heq
  · exact congrArg FullHdrCfg.lit_mark heq
  · exact congrArg FullHdrCfg.mark heq
  · exact congrArg FullHdrCfg.flags heq
  · exact congrArg FullHdrCfg.level heq
  · exact congrArg FullHdrCfg.reason heq
  · exact congrArg FullHdrCfg.trail heq
  · exact congrArg FullHdrCfg.trail_pos heq
  · exact congrArg FullHdrCfg.tmp_lits heq
  · exact congrArg FullHdrCfg.min_clr heq
  · exact congrArg FullHdrCfg.frame_trail heq
  · exact congrArg FullHdrCfg.frame_dec heq
  · exact congrArg FullHdrCfg.watch_vec heq
  · exact congrArg FullHdrCfg.repr heq
  · exact congrArg FullHdrCfg.min_stk heq
  · exact congrArg FullHdrCfg.arena heq
  · exact congrArg FullHdrCfg.watch_stk heq
  · exact congrArg FullHdrCfg.walk_vals heq
  · exact congrArg FullHdrCfg.phases heq
  · exact congrArg FullHdrCfg.phases_target heq
  · exact congrArg FullHdrCfg.phases_best heq
  · exact congrArg FullHdrCfg.walk_best heq
  · exact congrArg FullHdrCfg.heap heq
  · exact congrArg FullHdrCfg.pos heq
  · exact congrArg FullHdrCfg.shrink_stk heq
  · exact congrArg FullHdrCfg.q_prev heq
  · exact congrArg FullHdrCfg.q_next heq
  · exact congrArg FullHdrCfg.q_stamp heq
  · exact congrArg FullHdrCfg.wsort heq
  · exact congrArg FullHdrCfg.work_stk1 heq
  · exact congrArg FullHdrCfg.work_stk2 heq
  · exact congrArg FullHdrCfg.tarjan_mark heq
  · exact congrArg FullHdrCfg.tarjan_reach heq
  · exact congrArg FullHdrCfg.score heq
  · exact congrArg FullHdrCfg.sim_sig heq
  · exact congrArg FullHdrCfg.glue_used heq
  · exact congrArg FullHdrCfg.last_learned heq
  · exact congrArg FullHdrCfg.delayed heq
  · exact congrArg FullHdrCfg.red_refs heq
  · exact congrArg FullHdrCfg.extend_stk heq
  · exact congrArg FullHdrCfg.scratch_buf heq

public theorem ReduceCfgCompat.arrSet_eq {h h' : FullHdr} (hc : ReduceCfgCompat h h')
    {as : List ArrayFieldTag} {vs : ArrVals} :
    ArrSet h' as vs = ArrSet h as vs := by
  unfold ArrSet
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [arrAtom_eq_array, hc.ptr_eq a]

public theorem ReduceCfgCompat.swpSchedRegion_eq {h h' : FullHdr} (hc : ReduceCfgCompat h h') :
    swpSchedRegion h' = swpSchedRegion h :=
  swpSchedRegion_congr (congrArg FullHdrCfg.arena hc.cfg_eq)
    (congrArg FullHdrCfg.max_vars hc.cfg_eq)

public theorem SparseWatchesInv.toSlices {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} (hw : SparseWatchesInv F_cur h ar wvec wstk) :
    SparseWatchSlicesInv F_cur h ar wvec wstk :=
  ⟨hw.bounds, hw.pos_off, hw.disjoint, hw.no_sentinel, hw.slices⟩

public theorem SparseWatchLargePairs0.of_watches {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hoom : h.oom = 0#64)
    (hw : SparseWatchesInv F_cur h vs.arena vs.watch_vec vs.watch_stk) :
    SparseWatchLargePairs0 h vs := fun _ l hl => by
  have hwp := hw.large_pairs_ok l hl
  rwa [hoom] at hwp

public theorem SparseWatchLargePairs0.congr {h h' : FullHdr} {vs vs' : ArrVals}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hdm : h'.dense_mode = h.dense_mode)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk)
    (hp : SparseWatchLargePairs0 h vs) : SparseWatchLargePairs0 h' vs' := fun hdm' l hl => by
  have h0 := hp (hdm ▸ hdm') l (hcv ▸ hl)
  unfold arenaClauseRefs at h0 ⊢
  rwa [← hal, ← hcv, ← har, ← hwv, ← hws] at h0

public theorem ReduceSparseCoreInvW.lvl_le {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : ReduceSparseCoreInvW F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat :=
  hw.vals_lvl_le _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi)

public theorem ReduceSparseCoreInvW.level0_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : ReduceSparseCoreInvW F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.trail[i]?.getD 0#32).toNat]) :=
  hw.vals_level0_sound _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi) hl0

public theorem ReduceSparseCoreInvW.level0_rsn_none {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : ReduceSparseCoreInvW F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
  hw.vals_level0_rsn_none _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi) hl0

public theorem ReduceInvW.toInv {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : ReduceInvW F0 F_cur hp h ext vs) :
    ReduceInv F0 hp h ext vs :=
  ⟨F_cur, hinv⟩

end LeanQbe.T.Examples.Kissat.Spec.Reduce

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-! ## 1. Pure Zero-Memory Callee Specs (`isqrt`, `f64u_*`) -/

/-- Pure 1-argument `u64 → u64` specification (`kissat_isqrt`, `f64u_log10_u64`, `f64u_from_u64`,
`f64u_to_u64`). -/
@[expose] public def pure1Spec : Spec [i64] [i64] :=
  fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

/-- Pure 2-argument `(u64, u64) → u64` specification (`f64u_sub`, `f64u_div`, `f64u_mul`). -/
@[expose] public def pure2Spec : Spec [i64, i64] [i64] :=
  fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

public theorem pure1Spec_xfree : Spec.XFree pure1Spec := by xfree

public theorem pure2Spec_xfree : Spec.XFree pure2Spec := by xfree

/-! ## 2. Header + `M6HdrExt` Callee Specs (`compute_and_set_tier_limits`, `classify`) -/

/-- Small-footprint `FullHdr + M6HdrExt` specification of `kissat_compute_and_set_tier_limits(h)`:
updates only `h.tier1`, `h.tier2`, and `M6HdrExt`, touching zero solver arrays. -/
@[expose] public def tierLimitsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (t1' t2' : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' →
        (Eq (((h.set_tier1 t1').set_tier2 t2').At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Small-footprint `FullHdr + M6HdrExt` specification of `kissat_classify(h)`: preserves `h`
verbatim and updates only `M6HdrExt`, touching zero solver arrays. -/
@[expose] public def classifySpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Small-footprint `FullHdr` specification of `kissat_dec_clause_count(h, hdr)`:
decrements `num_redundant` or `num_irred` when `(hdr &&& PH_GARB) = 0`. -/
@[expose] public def decClauseCountSpec : Spec [i64, i32] [] :=
  fun (hp, _hdr, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ h' m', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.trail_end = h.trail_end →
        h'.propagated = h.propagated → h'.cur_level = h.cur_level →
        h'.arena_len = h.arena_len → h'.wlen = h.wlen → h'.fuel = h.fuel →
        h'.oom = h.oom → h'.tmp_len = h.tmp_len → h'.probing = h.probing →
        h'.min_clr_len = h.min_clr_len → h'.extend_len = h.extend_len →
        h'.dense_mode = h.dense_mode → h'.inconsistent = h.inconsistent →
        h'.unflushed = h.unflushed → h'.tier1 = h.tier1 → h'.tier2 = h.tier2 →
        h'.arena_garbage = h.arena_garbage → h'.first_reducible = h.first_reducible →
        h'.reductions = h.reductions →
        (Eq (h'.At hp) ⋆ R) m' → Q () m'

public theorem decClauseCountSpec_xfree : Spec.XFree decClauseCountSpec := by xfree

/-! ## 3. Shared Reason-Marking Predicate & Exact Sub-Footprints (`⊆ reducePurgeArrays`) -/

/-- Every active positive-level arena reason clause on the trail has `PH_RSN` (`0x00200000`) set. -/
@[expose] public def ReasonsMarked (h : FullHdr) (vs : ArrVals) : Prop :=
  ∀ idx < h.trail_end.toNat,
    let v := (vs.trail[idx]?.getD 0#32).toNat / 2
    0 < (vs.level[v]?.getD 0#32).toNat →
    let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
    (arenaHdr vs.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32

/-- Exact `13`-array transitive footprint of `kissat_backtrack` (via `kissat_push_heap`). -/
@[expose] public def backtrackArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .phases_target, .phases_best, .heap, .pos, .q_stamp, .score]

/-- Exact `19`-array transitive footprint of `kissat_search_propagate` (with `M6HdrExt`). -/
@[expose] public def propSearchArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos,
   .watch_vec, .arena, .watch_stk, .phases, .q_prev, .q_next, .q_stamp,
   .heap, .pos, .score, .glue_used, .wsort, .delayed]

/-- Exact `22`-array transitive footprint of `kissat_sparse_collect` and
`kissat_sparse_collect_reduce`. -/
@[expose] public def sparseCollectArrays : List ArrayFieldTag :=
  [.arena, .flags, .level, .values, .reason, .trail, .trail_pos, .phases,
   .phases_target, .phases_best, .q_prev, .q_next, .q_stamp, .frame_trail,
   .heap, .pos, .score, .watch_vec, .watch_stk, .wsort, .last_learned, .scratch_buf]

public theorem backtrackArrays_nodup : backtrackArrays.Nodup := by decide
public theorem propSearchArrays_nodup : propSearchArrays.Nodup := by decide
public theorem sparseCollectArrays_nodup : sparseCollectArrays.Nodup := by decide

public theorem backtrackArrays_subset_purge : backtrackArrays ⊆ reducePurgeArrays := by decide
public theorem propSearchArrays_subset_purge : propSearchArrays ⊆ reducePurgeArrays := by decide
public theorem sparseCollectArrays_subset_purge :
    sparseCollectArrays ⊆ reducePurgeArrays := by decide

public theorem backtrackArrays_subset_reduce : backtrackArrays ⊆ reduceArrays := by decide
public theorem propSearchArrays_subset_reduce : propSearchArrays ⊆ reduceArrays := by decide
public theorem sparseCollectArrays_subset_reduce : sparseCollectArrays ⊆ reduceArrays := by decide

/-! ## 4. Small-Footprint `ArrSet` Contracts (`backtrack`, `search_propagate`, `sparse_collect`) -/

/-- Capacity and array-length bounds for the `13` arrays of `kissat_backtrack`. -/
public structure BacktrackLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  values_len : vs.values.length = 2 * h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  level_len : vs.level.length = h.max_vars.toNat
  reason_len : vs.reason.length = h.max_vars.toNat
  trail_len : vs.trail.length = h.max_vars.toNat
  trail_pos_len : vs.trail_pos.length = h.max_vars.toNat
  frame_trail_len : vs.frame_trail.length = h.max_vars.toNat + 1
  phases_target_len : vs.phases_target.length = h.max_vars.toNat
  phases_best_len : vs.phases_best.length = h.max_vars.toNat
  heap_len_arr : vs.heap.length = h.max_vars.toNat
  pos_len : vs.pos.length = h.max_vars.toNat
  q_stamp_len : vs.q_stamp.length = h.max_vars.toNat
  score_len : vs.score.length = h.max_vars.toNat

/-- Postcondition package for `kissat_backtrack(h, target_lvl)` over `backtrackArrays`. -/
public structure BacktrackPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) (target_lvl : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  lengths : BacktrackLengthsOk h' vs'
  unowned_eq : ∀ a, a ∉ backtrackArrays → vs' a = vs a
  core : ReduceSparseCoreInvW F0 F_cur h' vs'
  cur_level_eq : h'.cur_level.toNat = min h.cur_level.toNat target_lvl.toNat
  trail_end_le : h'.trail_end.toNat ≤ h.trail_end.toNat
  cur_vars_eq : h'.cur_vars = h.cur_vars
  arena_len_eq : h'.arena_len = h.arena_len
  wlen_eq : h'.wlen = h.wlen
  fuel_eq : h'.fuel = h.fuel
  oom_eq : h'.oom = h.oom
  tmp_len_eq : h'.tmp_len = h.tmp_len
  probing_eq : h'.probing = h.probing
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len
  extend_len_eq : h'.extend_len = h.extend_len
  unflushed_eq : h'.unflushed = h.unflushed
  first_reducible_eq : h'.first_reducible = h.first_reducible

/-- Small-footprint `ArrSet` (`13`-array) specification of `kissat_backtrack(h, target_lvl)`. -/
@[expose] public def backtrackSpec : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      BacktrackLengthsOk h vs ∧
      ReduceSparseCoreInvW F0 F_cur h vs ∧
      target_lvl.toNat ≤ h.cur_level.toNat ∧
      (target_lvl.toNat < h.cur_level.toNat → target_lvl.toNat < h.max_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h backtrackArrays vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BacktrackPost F0 F_cur h h' vs vs' target_lvl →
        (Eq (h'.At hp) ⋆ ArrSet h' backtrackArrays vs' ⋆ R) m' →
        Q () m'

public theorem backtrackSpec_xfree : Spec.XFree backtrackSpec := by xfree

/-- Capacity and array-length bounds for the `19` arrays of `kissat_search_propagate`. -/
public structure PropSearchLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  delayed_cap_lt : h.delayed_cap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  values_len : vs.values.length = 2 * h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  level_len : vs.level.length = h.max_vars.toNat
  reason_len : vs.reason.length = h.max_vars.toNat
  trail_len : vs.trail.length = h.max_vars.toNat
  trail_pos_len : vs.trail_pos.length = h.max_vars.toNat
  watch_vec_len : vs.watch_vec.length = 4 * h.max_vars.toNat
  arena_len_arr : vs.arena.length = h.arena_cap.toNat
  watch_stk_len : vs.watch_stk.length = h.wcap.toNat
  phases_len : vs.phases.length = h.max_vars.toNat
  q_prev_len : vs.q_prev.length = h.max_vars.toNat
  q_next_len : vs.q_next.length = h.max_vars.toNat
  q_stamp_len : vs.q_stamp.length = h.max_vars.toNat
  heap_len_arr : vs.heap.length = h.max_vars.toNat
  pos_len : vs.pos.length = h.max_vars.toNat
  score_len : vs.score.length = h.max_vars.toNat
  wsort_len : vs.wsort.length = 2 * h.max_vars.toNat
  delayed_len_arr : vs.delayed.length = 3 * h.delayed_cap.toNat
  glue_used_len : vs.glue_used.length = 64

/-- Postcondition package for `kissat_search_propagate(h)` over `M6HdrExt + propSearchArrays`. -/
public structure SearchPropPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  m6 : M6Geom hp ext'
  lengths : PropSearchLengthsOk h' vs'
  unowned_eq : ∀ a, a ∉ propSearchArrays → vs' a = vs a
  core : ReduceSparseCoreInvW F0 F_cur h' vs'
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 2#64
  cur_level_eq : h'.cur_level = h.cur_level
  cur_vars_eq : h'.cur_vars = h.cur_vars
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  values_pres : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?
  tmp_len_eq : h'.tmp_len = h.tmp_len
  probing_eq : h'.probing = h.probing
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len
  extend_len_eq : h'.extend_len = h.extend_len
  on_0 : r = 0#64 → h'.propagated = h'.trail_end ∧ (h.oom = 0#64 → h'.oom = 0#64)
  on_1_root : r = 1#64 → h.cur_level = 0#64 → F0.Unsat
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  first_reducible_eq : h'.first_reducible = h.first_reducible
  arena_refs_eq : arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena

/-- Small-footprint `M6HdrExt + ArrSet` (`12`-array) specification of
`kissat_search_propagate(h)`. -/
@[expose] public def searchPropagateSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      PropSearchLengthsOk h vs ∧
      ReduceSparseCoreInvW F0 F_cur h vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h propSearchArrays vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        SearchPropPost F0 F_cur hp h h' ext' vs vs' r →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' propSearchArrays vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem searchPropagateSpec_xfree : Spec.XFree searchPropagateSpec := by xfree

/-- Capacity and array-length bounds for the `22` arrays of `kissat_sparse_collect` and
`kissat_sparse_collect_reduce`. -/
public structure SparseCollectLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  delayed_cap_lt : h.delayed_cap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  values_len : vs.values.length = 2 * h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  level_len : vs.level.length = h.max_vars.toNat
  reason_len : vs.reason.length = h.max_vars.toNat
  trail_len : vs.trail.length = h.max_vars.toNat
  trail_pos_len : vs.trail_pos.length = h.max_vars.toNat
  frame_trail_len : vs.frame_trail.length = h.max_vars.toNat + 1
  watch_vec_len : vs.watch_vec.length = 4 * h.max_vars.toNat
  arena_len_arr : vs.arena.length = h.arena_cap.toNat
  watch_stk_len : vs.watch_stk.length = h.wcap.toNat
  phases_len : vs.phases.length = h.max_vars.toNat
  phases_target_len : vs.phases_target.length = h.max_vars.toNat
  phases_best_len : vs.phases_best.length = h.max_vars.toNat
  q_prev_len : vs.q_prev.length = h.max_vars.toNat
  q_next_len : vs.q_next.length = h.max_vars.toNat
  q_stamp_len : vs.q_stamp.length = h.max_vars.toNat
  heap_len_arr : vs.heap.length = h.max_vars.toNat
  pos_len : vs.pos.length = h.max_vars.toNat
  score_len : vs.score.length = h.max_vars.toNat
  wsort_len : vs.wsort.length = 2 * h.max_vars.toNat
  last_learned_len : vs.last_learned.length = 16
  scratch_buf_len : vs.scratch_buf.length = h.scratch_cap.toNat

/-- Postcondition package for `kissat_sparse_collect` / `kissat_sparse_collect_reduce`
over `sparseCollectArrays`. -/
public structure SparseCollectPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  lengths : SparseCollectLengthsOk h' vs'
  unowned_eq : ∀ a, a ∉ sparseCollectArrays → vs' a = vs a
  core : ReduceSparseCoreInvW F0 F_cur h' vs'
  first_red_ok : FirstReducibleOk h' vs'.arena
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64
  cur_level_eq : h'.cur_level.toNat ≤ h.cur_level.toNat
  cur_vars_eq : h'.cur_vars = h.cur_vars
  fuel_eq : h'.fuel = h.fuel
  tmp_len_eq : h'.tmp_len = h.tmp_len
  probing_eq : h'.probing = h.probing
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len
  extend_len_eq : h'.extend_len = h.extend_len
  oom_zero : r = 0#64 ∨ r = 1#64 → h'.oom = 0#64
  pos_level : 0 < h'.cur_level.toNat →
    h'.cur_level = h.cur_level ∧ r ≠ 1#64 ∧ r ≠ 2#64 ∧ vs'.values = vs.values ∧
    vs'.level = vs.level ∧ vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧
    h'.trail_end = h.trail_end
  values_pres : h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?
  on_1 : r = 1#64 →
    h'.cur_level = 0#64 ∧
    ∃ l < 2 * h'.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 = 1#8 ∧
      (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)
  on_2 : r = 2#64 → F0.Unsat
  on_3 : r = 3#64 → h'.oom ≠ 0#64

/-- Small-footprint `ArrSet` (`22`-array) specification of `kissat_sparse_collect(h)`. -/
@[expose] public def sparseCollectSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SparseCollectLengthsOk h vs ∧
      ReduceSparseCoreInvW F0 F_cur h vs ∧
      (0 < h.cur_level.toNat → ReasonsMarked h vs) ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrays vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SparseCollectPost F0 F_cur h h' vs vs' r →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrays vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`22`-array) specification of
`kissat_sparse_collect_reduce(h, use_first_red)`. -/
@[expose] public def sparseCollectReduceSpec : Spec [i64, .bool] [i64] :=
  fun (hp, _, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SparseCollectLengthsOk h vs ∧
      ReduceSparseCoreInvW F0 F_cur h vs ∧
      (0 < h.cur_level.toNat → ReasonsMarked h vs) ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrays vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SparseCollectPost F0 F_cur h h' vs vs' r →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrays vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem sparseCollectSpec_xfree : Spec.XFree sparseCollectSpec := by xfree

public theorem sparseCollectReduceSpec_xfree : Spec.XFree sparseCollectReduceSpec := by xfree

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
