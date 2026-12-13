/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Shared Reduce Invariants, Footprints & Frame Helpers (`Spec.Reduce.Base`)

Pure domain definitions, `Spec.ArrSet` footprint bundles, Option D `FullHdr.CfgEq` /
`ReduceCfgCompat` frame relations, and sparse CDCL witness invariants for the `5` C0 functions in
`Reduce` (small-footprint, zero `: Spec` contracts, zero legacy imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reduce

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena

/-! ## 1. R1 Comparator, Sift & Sort Definitions -/

/-- Clause-header glue bitmask (`PH_GLUE_MASK = 0x7FFFFu`). -/
@[expose] def phGlueMask : BitVec 32 := 0x0007FFFF#32

/-- Pure comparator computed by `kissat_reducible_less(ar, a, b)`: larger glue first, then larger
clause size. -/
@[expose] def reducibleLess (ar : List (BitVec 32)) (a b : BitVec 32) : Bool :=
  let ga := ar[a.toNat]?.getD 0#32 &&& phGlueMask
  let gb := ar[b.toNat]?.getD 0#32 &&& phGlueMask
  if ga != gb then decide (gb.toNat < ga.toNat)
  else decide ((ar[(b + 2#32).toNat]?.getD 0#32).toNat < (ar[(a + 2#32).toNat]?.getD 0#32).toNat)

/-- Every clause ref in `rr[0 ..< n)` has its 3-word header inside `ar`. -/
@[expose] def RedRefsBounded (ar rr : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ k < n, (rr[k]?.getD 0#32).toNat + 2 < ar.length

/-- Every entry in `rr'[0 ..< n)` comes from `rr[0 ..< n)`. -/
@[expose] def RedRefsSubset (rr rr' : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ k < n, ∃ j < n, rr'[k]? = rr[j]?

/-- Minimal precondition for `kissat_sort_reducibles(h, n)` across insertion, radix, and heapsort
branches. -/
structure SortRedsOk (h : FullHdr) (ar rr sb : List (BitVec 32)) (n : BitVec 64) : Prop where
  n_le : n.toNat ≤ rr.length
  n_lt : n.toNat < 2 ^ 32
  sb_len : sb.length = h.scratch_cap.toNat
  sb_lt : h.scratch_cap.toNat < 2 ^ 62
  refs_ok : RedRefsBounded ar rr n.toNat

/-- Minimal spatial footprint of `kissat_sort_reducibles`: `FullHdr` at `hp`, read-only `arena`,
mutable `red_refs`, and mutable `scratch_buf`. -/
abbrev SortRedsMem (hp : BitVec 64) (h : FullHdr) (ar rr sb : List (BitVec 32)) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆
    array (t := i32) h.scratch_buf sb

/-! ## 2. Wide `ArrSet` Footprints & Option D Header Compatibility (`reduce` / `reduce_purge`) -/

/-- Exact `24`-array transitive footprint of `kissat_reduce_purge`. -/
@[expose] def reducePurgeArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec, .arena,
   .watch_stk, .phases, .phases_target, .phases_best, .heap, .pos, .q_prev, .q_next, .q_stamp,
   .wsort, .score, .glue_used, .last_learned, .delayed, .scratch_buf]

/-- Exact `30`-array transitive footprint of `kissat_reduce` (adds `6` arrays used by sorting and
optional variable compaction). -/
@[expose] def reduceArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail, .frame_dec, .watch_vec,
   .arena, .watch_stk, .phases, .phases_target, .phases_best, .walk_best, .heap, .pos, .q_prev,
   .q_next, .q_stamp, .wsort, .work_stk1, .work_stk2, .score, .glue_used, .last_learned, .delayed,
   .red_refs, .extend_stk, .scratch_buf]

theorem reducePurgeArrays_length : reducePurgeArrays.length = 24 := by decide
theorem reducePurgeArrays_nodup : reducePurgeArrays.Nodup := by decide
theorem reduceArrays_length : reduceArrays.length = 30 := by decide
theorem reduceArrays_nodup : reduceArrays.Nodup := by decide
theorem reducePurgeArrays_subset : reducePurgeArrays ⊆ reduceArrays := by decide

/-- Spatial footprint of `kissat_reduce_purge`: `FullHdr`, `2,304`-byte `M6HdrExt` prefix, and
the `24` arrays in `reducePurgeArrays`. -/
abbrev ReducePurgeMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h reducePurgeArrays vs

/-- Spatial footprint of `kissat_reduce`: `FullHdr`, `2,304`-byte `M6HdrExt` prefix, the `30`
arrays in `reduceArrays`, and the `[h.arena - ub .. h.arena)` `swp_sched` region. -/
abbrev ReduceMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h reduceArrays vs ⋆ swpSchedRegion h

/-- Header-configuration compatibility across optional variable compaction: all `50` array
pointers and capacity words remain identical, while `d.mv` may shrink (`h'.d.mv ≤ h.d.mv`) and
`bva_cap` tracks `h.max_vars - h'.d.mv`. -/
structure ReduceCfgCompat (h h' : FullHdr) : Prop where
  cfg_eq : { h'.cfg with mv := h.d.mv, bva_cap := h.bva_cap } = h.cfg
  mv_le : h'.d.mv.toNat ≤ h.d.mv.toNat
  bva_cap_eq : h'.bva_cap.toNat = h.max_vars.toNat - h'.d.mv.toNat

theorem ReduceCfgCompat.of_cfgEq {h h' : FullHdr} (hc : h.CfgEq h')
    (hbva : h.bva_cap.toNat = h.max_vars.toNat - h.d.mv.toNat) :
    ReduceCfgCompat h h' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
  · have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hc
    rw [hmv]; exact Nat.le_refl _
  · have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hc
    have hb : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hc
    rw [hmv, hb]; exact hbva

theorem ReduceCfgCompat.refl {h : FullHdr}
    (hbva : h.bva_cap.toNat = h.max_vars.toNat - h.d.mv.toNat) :
    ReduceCfgCompat h h :=
  ReduceCfgCompat.of_cfgEq rfl hbva

theorem ReduceCfgCompat.ptr_eq {h h' : FullHdr} (hc : ReduceCfgCompat h h')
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

theorem ReduceCfgCompat.arrSet_eq {h h' : FullHdr} (hc : ReduceCfgCompat h h')
    {as : List ArrayFieldTag} {vs : ArrVals} :
    ArrSet h' as vs = ArrSet h as vs := by
  unfold ArrSet
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [arrAtom_eq_array, hc.ptr_eq a]

theorem ReduceCfgCompat.swpSchedRegion_eq {h h' : FullHdr} (hc : ReduceCfgCompat h h') :
    swpSchedRegion h' = swpSchedRegion h :=
  swpSchedRegion_congr (congrArg FullHdrCfg.arena hc.cfg_eq)
    (congrArg FullHdrCfg.max_vars hc.cfg_eq)

/-! ## 3. Small-Footprint Arena, Watch & Sparse CDCL Invariants over `(FullHdr, ArrVals)` -/

/-- Clause header word at `cref` in `ar`. -/
@[expose] def arenaHdr (ar : List (BitVec 32)) (cref : Nat) : BitVec 32 :=
  ar[cref]?.getD 0#32

/-- Clause literal count at `cref + 2` in `ar`. -/
@[expose] def arenaClauseSize (ar : List (BitVec 32)) (cref : Nat) : Nat :=
  (ar[cref + 2]?.getD 0#32).toNat

/-- Garbage flag (`PH_GARB = 0x00080000u`) at `cref` in `ar`. -/
@[expose] def arenaClauseGarb (ar : List (BitVec 32)) (cref : Nat) : Bool :=
  (arenaHdr ar cref &&& 0x00080000#32) != 0#32

/-- Clause literals stored at `ar[cref + 3 ..< cref + 3 + size)`. -/
@[expose] def arenaClauseLits (ar : List (BitVec 32)) (cref : Nat) : List Nat :=
  ((ar.drop (cref + 3)).take (arenaClauseSize ar cref)).map BitVec.toNat

/-- Linear scan of arena clause offsets via `Spec.Arena.arenaNextOff`. -/
@[expose] def arenaScanRefs (ar : List (BitVec 32)) (alen pos : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    if pos + 3 ≤ alen then pos :: arenaScanRefs ar alen (arenaNextOff ar alen pos) fuel
    else []

/-- Canonical list of block offsets in `ar[0 ..< h.arena_len)`. -/
@[expose] def arenaClauseRefs (h : FullHdr) (ar : List (BitVec 32)) : List Nat :=
  arenaScanRefs ar h.arena_len.toNat 0 h.arena_len.toNat

/-- `PH_SHRK`-aware arena clause-database soundness invariant over `(h, ar)`. -/
structure ArenaClausesInv (F_cur : List (List Nat)) (h : FullHdr)
    (ar : List (BitVec 32)) : Prop where
  len_ok : h.arena_len.toNat = 0 ∨ 3 ≤ h.arena_len.toNat
  refs_wf : ∀ r ∈ arenaClauseRefs h ar,
    r + 3 ≤ h.arena_len.toNat ∧ 3 ≤ arenaClauseSize ar r ∧
    r + 3 + arenaClauseSize ar r ≤ arenaNextOff ar h.arena_len.toNat r ∧
    arenaNextOff ar h.arena_len.toNat r ≤ h.arena_len.toNat ∧
    (arenaNextOff ar h.arena_len.toNat r = h.arena_len.toNat ∨
      arenaNextOff ar h.arena_len.toNat r + 3 ≤ h.arena_len.toNat)
  shrk_term : ∀ r ∈ arenaClauseRefs h ar,
    (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 →
    ∃ t, r + 3 + arenaClauseSize ar r ≤ t ∧ t < h.arena_len.toNat ∧
      ar[t]? = some 0xFFFFFFFF#32
  lits_lt : ∀ r ∈ arenaClauseRefs h ar, arenaClauseGarb ar r = false →
    ∀ l ∈ arenaClauseLits ar r, l < 2 * h.cur_vars.toNat
  entails : ∀ r ∈ arenaClauseRefs h ar, arenaClauseGarb ar r = false →
    (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar r))

/-- Every non-garbage arena clause has pairwise distinct variables. -/
@[expose] def ArenaVarsNodup (h : FullHdr) (ar : List (BitVec 32)) : Prop :=
  ∀ r ∈ arenaClauseRefs h ar, arenaClauseGarb ar r = false →
    ((arenaClauseLits ar r).map (· / 2)).Nodup

/-- Watch-list offset of literal `l` in `watch_vec`. -/
@[expose] def watchOff (wvec : List (BitVec 32)) (l : Nat) : Nat :=
  (wvec[2 * l]?.getD 0#32).toNat

/-- Watch-list length of literal `l` in `watch_vec`. -/
@[expose] def watchSize (wvec : List (BitVec 32)) (l : Nat) : Nat :=
  (wvec[2 * l + 1]?.getD 0#32).toNat

/-- Sparse 2WL slice (`dense_mode = 0`): binary watch (`bit 31` set) or 2-word large watch
`(w0, cref)` with `cref ∈ arenaClauseRefs h ar`. -/
inductive SparseWatchSliceOk (F_cur : List (List Nat)) (h : FullHdr)
    (ar wstk : List (BitVec 32)) (lit : Nat) : Nat → Nat → Prop where
  | empty {p} : SparseWatchSliceOk F_cur h ar wstk lit p 0
  | bin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      SparseWatchSliceOk F_cur h ar wstk lit (p + 1) rem →
      SparseWatchSliceOk F_cur h ar wstk lit p (rem + 1)
  | large {p rem w0 cref} :
      wstk[p]? = some w0 → wstk[p + 1]? = some cref →
      (w0 &&& 0x80000000#32) = 0#32 → cref.toNat < 0x80000000 →
      cref.toNat ∈ arenaClauseRefs h ar →
      SparseWatchSliceOk F_cur h ar wstk lit (p + 2) rem →
      SparseWatchSliceOk F_cur h ar wstk lit p (rem + 2)

/-- Slice-only sparse 2WL layout + slice invariant (without `srch_ok` / `large_pairs_ok`). -/
structure SparseWatchSlicesInv (F_cur : List (List Nat)) (h : FullHdr)
    (ar wvec wstk : List (BitVec 32)) : Prop where
  bounds : ∀ l < 2 * h.cur_vars.toNat, watchOff wvec l + watchSize wvec l ≤ h.wlen.toNat
  pos_off : ∀ l < 2 * h.cur_vars.toNat, 0 < watchSize wvec l → 1 ≤ watchOff wvec l
  disjoint : ∀ l1 l2, l1 < 2 * h.cur_vars.toNat → l2 < 2 * h.cur_vars.toNat → l1 ≠ l2 →
    0 < watchSize wvec l1 → 0 < watchSize wvec l2 →
    watchOff wvec l1 + watchSize wvec l1 ≤ watchOff wvec l2 ∨
    watchOff wvec l2 + watchSize wvec l2 ≤ watchOff wvec l1
  no_sentinel : ∀ l < 2 * h.cur_vars.toNat, ∀ idx < watchSize wvec l,
    wstk[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32
  slices : ∀ l < 2 * h.cur_vars.toNat,
    SparseWatchSliceOk F_cur h ar wstk l (watchOff wvec l) (watchSize wvec l)

/-- Sparse 2WL watch-stack layout and slice invariant over `[0 ..< 2 * h.cur_vars)`. -/
structure SparseWatchesInv (F_cur : List (List Nat)) (h : FullHdr)
    (ar wvec wstk : List (BitVec 32)) : Prop where
  bounds : ∀ l < 2 * h.cur_vars.toNat, watchOff wvec l + watchSize wvec l ≤ h.wlen.toNat
  pos_off : ∀ l < 2 * h.cur_vars.toNat, 0 < watchSize wvec l → 1 ≤ watchOff wvec l
  disjoint : ∀ l1 l2, l1 < 2 * h.cur_vars.toNat → l2 < 2 * h.cur_vars.toNat → l1 ≠ l2 →
    0 < watchSize wvec l1 → 0 < watchSize wvec l2 →
    watchOff wvec l1 + watchSize wvec l1 ≤ watchOff wvec l2 ∨
    watchOff wvec l2 + watchSize wvec l2 ≤ watchOff wvec l1
  no_sentinel : ∀ l < 2 * h.cur_vars.toNat, ∀ idx < watchSize wvec l,
    wstk[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32
  slices : ∀ l < 2 * h.cur_vars.toNat,
    SparseWatchSliceOk F_cur h ar wstk l (watchOff wvec l) (watchSize wvec l)
  srch_ok : arenaLargeSrchOk (arenaClauseRefs h ar) ar
  large_pairs_ok : ∀ l < 2 * h.cur_vars.toNat,
    arenaWatchLargePairsOk (arenaClauseRefs h ar) ar h.oom h.cur_vars.toNat l
      (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))

theorem SparseWatchesInv.toSlices {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} (hw : SparseWatchesInv F_cur h ar wvec wstk) :
    SparseWatchSlicesInv F_cur h ar wvec wstk :=
  ⟨hw.bounds, hw.pos_off, hw.disjoint, hw.no_sentinel, hw.slices⟩

/-- Watch large-pair invariant instantiated at `oom = 0#64` (used across `Deduce`/`Analyze` retry
cycles where `h.oom` may not be preserved across specs). -/
@[expose] def SparseWatchLargePairs0 (h : FullHdr) (vs : ArrVals) : Prop :=
  h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
    arenaWatchLargePairsOk (arenaClauseRefs h vs.arena) vs.arena 0#64 h.cur_vars.toNat l
      (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))

theorem SparseWatchLargePairs0.of_watches {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hoom : h.oom = 0#64) (hw : SparseWatchesInv F_cur h vs.arena vs.watch_vec vs.watch_stk) :
    SparseWatchLargePairs0 h vs := fun _ l hl => by
  have hwp := hw.large_pairs_ok l hl
  rwa [hoom] at hwp

theorem SparseWatchLargePairs0.congr {h h' : FullHdr} {vs vs' : ArrVals}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hdm : h'.dense_mode = h.dense_mode)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk)
    (hp : SparseWatchLargePairs0 h vs) : SparseWatchLargePairs0 h' vs' := fun hdm' l hl => by
  have h0 := hp (hdm ▸ hdm') l (hcv ▸ hl)
  unfold arenaClauseRefs at h0 ⊢
  rwa [← hal, ← hcv, ← har, ← hwv, ← hws] at h0

/-- Every active slot in `last_learned[0 ..< 8]` is `0xFFFFFFFF#32` or a valid arena ref. -/
@[expose] def LastLearnedWf (h : FullHdr) (ar ll : List (BitVec 32)) : Prop :=
  ∀ i < 8,
    let cr := ll[i]?.getD 0xFFFFFFFF#32
    cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ arenaClauseRefs h ar

/-- `first_reducible` is either sentinel `0xFFFFFFFF#64` or a valid arena clause ref. -/
@[expose] def FirstReducibleOk (h : FullHdr) (ar : List (BitVec 32)) : Prop :=
  h.first_reducible = 0xFFFFFFFF#64 ∨ h.first_reducible.toNat ∈ arenaClauseRefs h ar

/-- Decision-literal bounds for `frame_dec[1 ..= cur_level]`. -/
@[expose] def FrameDecOk (h : FullHdr) (fd : List (BitVec 32)) : Prop :=
  ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat → (fd[L]?.getD 0#32).toNat < 2 * h.cur_vars.toNat

/-- Capacity and array-length bounds for the `21` arrays owned by `kissat_reduce_purge`. -/
structure ReducePurgeLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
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
  heap_len_arr : vs.heap.length = h.max_vars.toNat
  pos_len : vs.pos.length = h.max_vars.toNat
  q_prev_len : vs.q_prev.length = h.max_vars.toNat
  q_next_len : vs.q_next.length = h.max_vars.toNat
  q_stamp_len : vs.q_stamp.length = h.max_vars.toNat
  wsort_len : vs.wsort.length = 2 * h.max_vars.toNat
  score_len : vs.score.length = h.max_vars.toNat
  glue_used_len : vs.glue_used.length = 64
  last_learned_len : vs.last_learned.length = 16
  delayed_len_arr : vs.delayed.length = 3 * h.delayed_cap.toNat
  scratch_buf_len : vs.scratch_buf.length = h.scratch_cap.toNat

/-- Capacity and array-length bounds for all `30` arrays owned by `kissat_reduce`. -/
structure ReduceLengthsOk (h : FullHdr) (vs : ArrVals) : Prop extends
    ReducePurgeLengthsOk h vs where
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  extend_len_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  mv_le_max : h.d.mv.toNat ≤ h.max_vars.toNat
  bva_cap_eq : h.bva_cap.toNat = h.max_vars.toNat - h.d.mv.toNat
  frame_dec_len : vs.frame_dec.length = h.max_vars.toNat + 1
  walk_best_len : vs.walk_best.length = h.max_vars.toNat
  work_stk1_len : vs.work_stk1.length = 2 * h.max_vars.toNat
  work_stk2_len : vs.work_stk2.length = 2 * h.max_vars.toNat
  red_refs_len : vs.red_refs.length = h.red_cap.toNat
  extend_stk_len : vs.extend_stk.length = h.extend_cap.toNat

/-- Witnessed sparse-mode CDCL soundness invariant depending ONLY on `FullHdr` and the `10` core
arrays inside `reducePurgeArrays`. -/
structure ReduceSparseCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  inconsistent_sound : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  dense_zero : h.dense_mode = 0#64
  arena : ArenaClausesInv F_cur h vs.arena
  arena_nodup : ArenaVarsNodup h vs.arena
  watches : SparseWatchesInv F_cur h vs.arena vs.watch_vec vs.watch_stk
  last_learned : LastLearnedWf h vs.arena vs.last_learned
  cur_level_le : h.cur_level.toNat ≤ h.trail_end.toNat
  trail_lits_lt : ∀ i < h.trail_end.toNat,
    (vs.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  trail_vars_nodup : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 → i = j
  vals_domain : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8
  vals_neg_iff : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 0xFF#8 ↔ vs.values[l ^^^ 1]?.getD 0#8 = 1#8
  trail_vals_true : ∀ i < h.trail_end.toNat,
    vs.values[(vs.trail[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8
  vals_pos_on_trail : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 →
    0 < (vs.level[l / 2]?.getD 0#32).toNat →
    ∃ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat = l
  vals_lvl_le : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 →
    (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
  dec_earliest : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
    (0 < (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      vs.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) →
    j ≤ i
  levels_inhabited : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
    ∃ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L
  vals_level0_sound : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 →
    (vs.level[l / 2]?.getD 0#32).toNat = 0 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l])
  trail_pos_inv : ∀ i < h.trail_end.toNat,
    (vs.trail_pos[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i
  vals_level0_rsn_none : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 →
    (vs.level[l / 2]?.getD 0#32).toNat = 0 →
    vs.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
  frame_trail_lt : ∀ L ≤ h.cur_level.toNat,
    (if L = 0 then 0 else (vs.frame_trail[L]?.getD 0#32).toNat) ≤ h.trail_end.toNat
  frame_trail_mono : ∀ L1 L2, L1 ≤ L2 → L2 ≤ h.cur_level.toNat →
    (if L1 = 0 then 0 else (vs.frame_trail[L1]?.getD 0#32).toNat) ≤
    (if L2 = 0 then 0 else (vs.frame_trail[L2]?.getD 0#32).toNat)
  frame_trail_before_lt : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
    ∀ i < (vs.frame_trail[L]?.getD 0#32).toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < L
  reason_inv : ∀ idx < h.trail_end.toNat,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
      else
        rsn.toNat ∈ arenaClauseRefs h vs.arena ∧ arenaClauseGarb vs.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
          q = p ∨
          ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat
  reason_lit_mem : ∀ idx < h.trail_end.toNat,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      p ∈ arenaClauseLits vs.arena rsn.toNat

theorem ReduceSparseCoreInvW.lvl_le {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : ReduceSparseCoreInvW F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat :=
  hw.vals_lvl_le _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi)

theorem ReduceSparseCoreInvW.level0_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : ReduceSparseCoreInvW F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.trail[i]?.getD 0#32).toNat]) :=
  hw.vals_level0_sound _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi) hl0

theorem ReduceSparseCoreInvW.level0_rsn_none {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : ReduceSparseCoreInvW F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
  hw.vals_level0_rsn_none _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi) hl0

/-- Complete witnessed sparse invariant for `kissat_reduce_purge`. -/
structure ReducePurgeInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : ReducePurgeLengthsOk h vs
  core : ReduceSparseCoreInvW F0 F_cur h vs

/-- Complete witnessed sparse invariant for `kissat_reduce`. -/
structure ReduceInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : ReduceLengthsOk h vs
  core : ReduceSparseCoreInvW F0 F_cur h vs
  frame_dec_ok : FrameDecOk h vs.frame_dec
  first_red_ok : FirstReducibleOk h vs.arena

/-- Existentially witnessed sparse invariant for `kissat_reduce` (after optional compaction). -/
@[expose] def ReduceInv (F0 : CNF Nat) (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop :=
  ∃ F_cur, ReduceInvW F0 F_cur hp h ext vs

theorem ReduceInvW.toInv {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : ReduceInvW F0 F_cur hp h ext vs) :
    ReduceInv F0 hp h ext vs :=
  ⟨F_cur, hinv⟩

/-! ## 4. Shared Postcondition Packages (`ReduceTrailPres`, `ReducePurgePost`, `ReduceForcePost`) -/

/-- Trail preservation whenever `kissat_reduce` (`force = true`) or `kissat_reduce_purge`
returns at a positive decision level. -/
@[expose] def ReduceTrailPres (h h' : FullHdr) (vs vs' : ArrVals) : Prop :=
  0 < h'.cur_level.toNat →
    h'.cur_level = h.cur_level ∧ vs'.values = vs.values ∧
    vs'.level = vs.level ∧ vs'.trail = vs.trail ∧
    vs'.trail_pos = vs.trail_pos ∧ h'.trail_end = h.trail_end

/-- Postcondition package for `kissat_reduce_purge` (preserves `FullHdr.CfgEq`, `F_cur`, and
unowned header scalars; `tmp_lits`/`work_stk1`/`work_stk2`/`mark`/`lit_mark`/`frame_dec` sit in
the opaque frame `R`). -/
structure ReducePurgePost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  invW : ReducePurgeInvW F0 F_cur hp h' ext' vs'
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 20#64
  unsat_of_20 : r = 20#64 → F0.Unsat
  cur_level_le : h'.cur_level.toNat ≤ h.cur_level.toNat
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  cur_vars_eq : h'.cur_vars = h.cur_vars
  tmp_len_eq : h'.tmp_len = h.tmp_len
  probing_eq : h'.probing = h.probing
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len
  extend_len_eq : h'.extend_len = h.extend_len
  oom_pres : r = 1#64 → h.oom = 0#64 → h'.oom = 0#64
  trail_pres : ReduceTrailPres h h' vs vs'
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  first_red_pres : FirstReducibleOk h vs.arena → FirstReducibleOk h' vs'.arena

/-- Strengthened postcondition for `kissat_reduce(h, true)` (no compaction; preserves `h.cfg`,
`F_cur`, and scratch/extend arrays untouched on the non-compacting path). -/
structure ReduceForcePost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  invW : ReduceInvW F0 F_cur hp h' ext' vs'
  cur_level_le : h'.cur_level.toNat ≤ h.cur_level.toNat
  cur_vars_eq : h'.cur_vars = h.cur_vars
  tmp_len_eq : h'.tmp_len = h.tmp_len
  probing_eq : h'.probing = h.probing
  min_clr_len_eq : h'.min_clr_len = h.min_clr_len
  extend_len_eq : h'.extend_len = h.extend_len
  work_stk1_eq : vs'.work_stk1 = vs.work_stk1
  work_stk2_eq : vs'.work_stk2 = vs.work_stk2
  frame_dec_eq : vs'.frame_dec = vs.frame_dec
  extend_stk_eq : vs'.extend_stk = vs.extend_stk
  oom_pres : r = 1#64 → h.oom = 0#64 → h'.oom = 0#64
  trail_pres : ReduceTrailPres h h' vs vs'
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?

end LeanQbe.T.Examples.Kissat.Spec.Reduce
