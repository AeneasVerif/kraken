/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Shared Sparse Propagation & Flush Footprints, Bounds, and Invariants (`Spec.PropSearch.Base`)

Pure constants, exact `Spec.ArrSet` array footprints (`delayedFlushArrs`, `propSearchArrs`,
`flushTrailArrs`), header bounds & exact deterministic header update helpers, `M6HdrExt` tick
relations, split-watch / delayed-watch / conflict / trail-extension invariants, and factored
postcondition packages shared by all `8` specifications under `Spec/PropSearch/*.lean`.

Zero `: Spec` declarations, zero `Src.*` imports, zero `Proof.*` imports, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.PropSearch

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. Watch & Arena Constants -/

/-- Binary-watch tag bit in `watch_stk` (`PW_BIN_FLAG = 0x80000000`). -/
@[expose] public def pwBinFlag : BitVec 32 := 0x80000000#32

/-- Literal mask for binary-watch entries in `watch_stk` (`PW_LIT_MASK = 0x7FFFFFFF`). -/
@[expose] public def pwLitMask : BitVec 32 := 0x7FFFFFFF#32

/-- Garbage header bit in `arena[cref]` (`PH_GARB = 0x00080000`). -/
@[expose] public def phGarb : BitVec 32 := 0x00080000#32

/-! ## 2. Exact Array Footprints (`Spec.ArrSet`) -/

/-- Exact `4`-array footprint of `kissat_flush_delayed_slow` and `kissat_flush_delayed_watches`
(`watchPushArrs` plus read-only `.delayed`). -/
@[expose] public def delayedFlushArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .wsort, .delayed]

/-- Exact `19`-array transitive footprint of `kissat_propagate_ignore_hot`,
`kissat_propagate_ignore`, `kissat_search_propagate`, and `kissat_propagate_beyond_conflicts`. -/
@[expose] public def propSearchArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos,
   .watch_vec, .arena, .watch_stk, .phases, .q_prev, .q_next, .q_stamp,
   .heap, .pos, .score, .glue_used, .wsort, .delayed]

/-- Exact `22`-array transitive footprint of `kissat_flush_trail`. -/
@[expose] public def flushTrailArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .watch_vec, .arena, .watch_stk, .phases, .phases_target, .phases_best,
   .heap, .pos, .q_prev, .q_next, .q_stamp, .score, .glue_used, .wsort, .delayed]

public theorem delayedFlushArrs_nodup : delayedFlushArrs.Nodup := by decide
public theorem propSearchArrs_nodup : propSearchArrs.Nodup := by decide
public theorem flushTrailArrs_nodup : flushTrailArrs.Nodup := by decide
public theorem watchPushArrs_subset_delayedFlush : watchPushArrs ⊆ delayedFlushArrs := by decide
public theorem delayedFlushArrs_subset_propSearch : delayedFlushArrs ⊆ propSearchArrs := by decide
public theorem propSearchArrs_subset_flushTrail : propSearchArrs ⊆ flushTrailArrs := by decide

/-- Spatial footprint of `kissat_propagate_watch_overflow`: `FullHdr` and the `3` arrays in
`watchPushArrs`. -/
public abbrev WatchPushMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs

/-- Spatial footprint of `kissat_flush_delayed_slow` and `kissat_flush_delayed_watches`:
`FullHdr` and the `4` arrays in `delayedFlushArrs`. -/
public abbrev DelayedFlushMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h delayedFlushArrs vs

/-- Spatial footprint of `kissat_propagate_ignore_hot`, `kissat_propagate_ignore`,
`kissat_search_propagate`, and `kissat_propagate_beyond_conflicts`: `FullHdr`, `2,304`-byte
`M6HdrExt`, and `19` arrays in `propSearchArrs`. -/
public abbrev PropSearchM6Mem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h propSearchArrs vs

/-- Spatial footprint of `kissat_flush_trail`: `FullHdr`, `2,304`-byte `M6HdrExt`, and the `22`
arrays in `flushTrailArrs`. -/
public abbrev FlushTrailM6Mem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h flushTrailArrs vs

/-! ## 3. Capacity Bounds, Header Updaters, Header Frames & `M6HdrExt` Tick Relation -/

/-- Capacity and cursor bounds required across all `PropSearch` functions. -/
public structure PropSearchHdrBounds (h : FullHdr) : Prop where
  dense : DenseHdrBounds h
  delayed_cap_lt : h.delayed_cap.toNat < 2 * dimacsBound

public theorem PropSearchHdrBounds.toWatchHdrBounds {h : FullHdr}
    (hb : PropSearchHdrBounds h) : WatchHdrBounds h where
  max_vars_lt := hb.dense.max_vars_lt
  wcap_lt := hb.dense.wcap_lt
  cur_vars_le := hb.dense.cur_vars_le
  wlen_le := hb.dense.wlen_le

public theorem PropSearchHdrBounds.ofDenseCaps {h : FullHdr}
    (hb : DenseHdrBounds h) (hc : DenseM6CapBounds h) : PropSearchHdrBounds h where
  dense := hb
  delayed_cap_lt := by have := hc.delayed_cap_lt; unfold dimacsBound at *; omega

/-- Exact `FullHdr` update performed by `kissat_propagate_ignore_hot`,
`kissat_propagate_ignore`, `kissat_search_propagate`, and `kissat_propagate_beyond_conflicts`. -/
@[expose] public noncomputable def propSearchHdr (h : FullHdr)
    (unass unfl wlen wu fuel ctype cref c0 c1 oom te prop st qsi qss qf ql hl : BitVec 64) :
    FullHdr :=
  (((((((((((((((((h.set_unassigned unass).set_unflushed unfl).set_wlen wlen).set_wusable
    wu).set_fuel fuel).set_confl_type ctype).set_confl_ref cref).set_confl_lit0
    c0).set_confl_lit1 c1).set_oom oom).set_trail_end te).set_propagated prop).set_search_ticks
    st).set_q_search_idx qsi).set_q_search_stamp qss).set_q_first qf).set_q_last
    ql).set_heap_len hl

/-- Exact header preservation across `kissat_propagate_ignore_hot`, `kissat_propagate_ignore`,
`kissat_search_propagate`, and `kissat_propagate_beyond_conflicts`. -/
public structure PropSearchHdrPres (h h' : FullHdr) : Prop where
  exact_eq : h' = propSearchHdr h h'.unassigned h'.unflushed h'.wlen h'.wusable
    h'.fuel h'.confl_type h'.confl_ref h'.confl_lit0 h'.confl_lit1 h'.oom
    h'.trail_end h'.propagated h'.search_ticks h'.q_search_idx h'.q_search_stamp
    h'.q_first h'.q_last h'.heap_len

public theorem PropSearchHdrPres.refl (h : FullHdr) : PropSearchHdrPres h h := by
  refine ⟨?_⟩
  cases h; rfl

public theorem PropSearchHdrPres.trans {h1 h2 h3 : FullHdr}
    (h12 : PropSearchHdrPres h1 h2) (h23 : PropSearchHdrPres h2 h3) :
    PropSearchHdrPres h1 h3 := by
  refine ⟨?_⟩
  rw [h23.exact_eq, h12.exact_eq]
  cases h1; rfl

public theorem PropSearchHdrPres.cfg {h h' : FullHdr} (hp : PropSearchHdrPres h h') :
    h.CfgEq h' := by
  rw [hp.exact_eq]; rfl

public theorem PropSearchHdrPres.toDenseHdrFrame {h h' : FullHdr}
    (hp : PropSearchHdrPres h h') : DenseHdrFrame h h' := by
  rw [hp.exact_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem PropSearchHdrPres.cur_vars {h h' : FullHdr} (hp : PropSearchHdrPres h h') :
    h'.cur_vars = h.cur_vars := by rw [hp.exact_eq]; rfl

public theorem PropSearchHdrPres.cur_level {h h' : FullHdr} (hp : PropSearchHdrPres h h') :
    h'.cur_level = h.cur_level := by rw [hp.exact_eq]; rfl

public theorem PropSearchHdrPres.arena_len {h h' : FullHdr} (hp : PropSearchHdrPres h h') :
    h'.arena_len = h.arena_len := by rw [hp.exact_eq]; rfl

public theorem PropSearchHdrPres.probing {h h' : FullHdr} (hp : PropSearchHdrPres h h') :
    h'.probing = h.probing := by rw [hp.exact_eq]; rfl

public theorem PropSearchHdrPres.dense_mode {h h' : FullHdr} (hp : PropSearchHdrPres h h') :
    h'.dense_mode = h.dense_mode := by rw [hp.exact_eq]; rfl

public theorem PropSearchHdrPres.inconsistent {h h' : FullHdr}
    (hp : PropSearchHdrPres h h') : h'.inconsistent = h.inconsistent := by
  rw [hp.exact_eq]; rfl

public theorem PropSearchHdrPres.delayed_len {h h' : FullHdr}
    (hp : PropSearchHdrPres h h') : h'.delayed_len = h.delayed_len := by
  rw [hp.exact_eq]; rfl

public theorem PropSearchHdrPres.stable {h h' : FullHdr} (hp : PropSearchHdrPres h h') :
    h'.stable = h.stable := by rw [hp.exact_eq]; rfl

public theorem PropSearchHdrPres.switched {h h' : FullHdr} (hp : PropSearchHdrPres h h') :
    h'.switched = h.switched := by rw [hp.exact_eq]; rfl

/-- Exact `FullHdr` update performed by `kissat_flush_trail`. -/
@[expose] public noncomputable def flushTrailHdr (h : FullHdr)
    (ta ba hl unass qsi qss qf ql te prop cl unfl wlen wu fuel ctype cref c0 c1 oom st cfl inc :
      BitVec 64) : FullHdr :=
  let h1 := Spec.Backtrack.backtrackHdrSet h ta ba hl unass qsi qss te prop cl
  let h2 := propSearchHdr h1 unass unfl wlen wu fuel ctype cref c0 c1 oom te prop st
    qsi qss qf ql hl
  (h2.set_conflicts cfl).set_inconsistent inc

/-- Exact header preservation across `kissat_flush_trail`. -/
public structure FlushTrailHdrPres (h h' : FullHdr) : Prop where
  exact_eq : h' = flushTrailHdr h h'.target_assigned h'.best_assigned h'.heap_len
    h'.unassigned h'.q_search_idx h'.q_search_stamp h'.q_first h'.q_last
    h'.trail_end h'.propagated h'.cur_level
    h'.unflushed h'.wlen h'.wusable h'.fuel h'.confl_type h'.confl_ref h'.confl_lit0
    h'.confl_lit1 h'.oom h'.search_ticks h'.conflicts h'.inconsistent

public theorem FlushTrailHdrPres.cfg {h h' : FullHdr} (hp : FlushTrailHdrPres h h') :
    h.CfgEq h' := by
  rw [hp.exact_eq]; rfl

public theorem FlushTrailHdrPres.toDenseHdrFrame {h h' : FullHdr}
    (hp : FlushTrailHdrPres h h') : DenseHdrFrame h h' := by
  rw [hp.exact_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem FlushTrailHdrPres.cur_vars {h h' : FullHdr} (hp : FlushTrailHdrPres h h') :
    h'.cur_vars = h.cur_vars := by rw [hp.exact_eq]; rfl

public theorem FlushTrailHdrPres.arena_len {h h' : FullHdr} (hp : FlushTrailHdrPres h h') :
    h'.arena_len = h.arena_len := by rw [hp.exact_eq]; rfl

public theorem FlushTrailHdrPres.probing {h h' : FullHdr} (hp : FlushTrailHdrPres h h') :
    h'.probing = h.probing := by rw [hp.exact_eq]; rfl

public theorem FlushTrailHdrPres.dense_mode {h h' : FullHdr} (hp : FlushTrailHdrPres h h') :
    h'.dense_mode = h.dense_mode := by rw [hp.exact_eq]; rfl

public theorem FlushTrailHdrPres.delayed_len {h h' : FullHdr}
    (hp : FlushTrailHdrPres h h') : h'.delayed_len = h.delayed_len := by
  rw [hp.exact_eq]; rfl

public theorem FlushTrailHdrPres.extend_len {h h' : FullHdr}
    (hp : FlushTrailHdrPres h h') : h'.extend_len = h.extend_len := by
  rw [hp.exact_eq]; rfl

/-- Exact `M6HdrExt` relation across `kissat_propagate_*` and `kissat_flush_trail`: either
unchanged (always true when `h.probing = 0#64`), or `kissat_add_ticks(h, ticks)` when
`h.probing ≠ 0#64`. -/
@[expose] public def M6ExtStep (h : FullHdr) (ext ext' : List (BitVec 64)) : Prop :=
  ext' = ext ∨
  (h.probing ≠ 0#64 ∧ ∃ ticks : BitVec 64,
    ext' = Spec.Tiers.addTicksExt h.switched h.probing h.stable ext ticks)

public theorem M6ExtStep.refl (h : FullHdr) (ext : List (BitVec 64)) :
    M6ExtStep h ext ext := Or.inl rfl

public theorem M6ExtStep.of_probing_zero {h : FullHdr} {ext ext' : List (BitVec 64)}
    (hs : M6ExtStep h ext ext') (hp0 : h.probing = 0#64) : ext' = ext := by
  rcases hs with rfl | ⟨hne, _⟩
  · rfl
  · exact absurd hp0 hne

public theorem M6ExtStep.toW2aRel {h : FullHdr} {ext ext' : List (BitVec 64)}
    (hs : M6ExtStep h ext ext') : M6ExtW2aRel ext ext' := by
  rcases hs with rfl | ⟨hne, ticks, rfl⟩
  · exact fun hi => ⟨hi, fun _ _ _ => rfl⟩
  · intro hi
    have hidx : Spec.Tiers.addTicksIdx h.probing h.stable = 29 := by
      unfold Spec.Tiers.addTicksIdx Spec.Tiers.m6WmProbingTicks
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      rfl
    have hm : Spec.Tiers.m6Ensure h.switched ext = ext := by
      unfold Spec.Tiers.m6Ensure
      simp only [hi.2, ↓reduceIte]
    unfold Spec.Tiers.addTicksExt
    rw [hm, hidx]
    have hlt29 : 29 < ext.length := by rw [hi.1]; omega
    refine ⟨⟨by simp [hi.1], by simp [List.getElem?_set_ne, hi.2]⟩, fun k hk1 hk8 => ?_⟩
    exact List.getElem?_set_ne (by omega)

/-! ## 4. Split-Watch, Delayed-Watch, Conflict & Trail Invariants -/

/-- Split watch invariant while scanning and compacting `not_lit`'s watch list `[off .. end_v)`. -/
public structure SplitWatchesInv (F_cur : List (List Nat)) (cur_vars alen wlen : Nat)
    (ar wvec wstk : List (BitVec 32)) (not_lit off q p end_v : Nat) : Prop where
  layout : WatchStackLayout cur_vars wlen wvec wstk
  off_eq : watchOff wvec not_lit = off
  sz_eq : watchSize wvec not_lit = end_v - off
  sz_pos : 0 < end_v - off
  q_ge : off ≤ q
  q_le_p : q ≤ p
  p_le_end : p ≤ end_v
  other_slices : ∀ l < 2 * cur_vars, l ≠ not_lit →
    WatchSliceOk F_cur cur_vars alen ar wstk l (watchOff wvec l) (watchSize wvec l)
  kept_slice : WatchSliceOk F_cur cur_vars alen ar wstk not_lit off (q - off)
  rem_slice : WatchSliceOk F_cur cur_vars alen ar wstk not_lit p (end_v - p)

/-- Structural validity of delayed large-clause watch triples `del[0 ..< 3 * dlen)`. -/
@[expose] public def DelayedWatchesOk (cur_vars alen : Nat)
    (ar del : List (BitVec 32)) (dlen skip_lit : Nat) : Prop :=
  ∀ j < dlen,
    let repl := (del[3 * j]?.getD 0#32).toNat
    let w0 := del[3 * j + 1]?.getD 0#32
    let cref := del[3 * j + 2]?.getD 0#32
    repl < 2 * cur_vars ∧ repl ≠ skip_lit ∧
    (w0 &&& pwBinFlag) = 0#32 ∧ cref.toNat < 0x80000000 ∧
    cref.toNat ∈ arenaClauseRefs ar alen

/-- Pair-disjointness & watched-slot invariant for pending delayed entries
`del[3*idx ..< 3*dlen)`. -/
@[expose] public def DelayedWatchesPairsOk (cur_vars _alen : Nat)
    (ar wvec wstk del : List (BitVec 32)) (idx dlen skip_lit : Nat) : Prop :=
  ((List.range (dlen - idx)).map fun m => (del[3 * (idx + m) + 2]?.getD 0#32).toNat).Nodup ∧
  ∀ j, idx ≤ j → j < dlen →
    let repl := (del[3 * j]?.getD 0#32).toNat
    let w0 := (del[3 * j + 1]?.getD 0#32).toNat
    let cref := (del[3 * j + 2]?.getD 0#32).toNat
    w0 < 2 * cur_vars ∧ repl ≠ skip_lit ∧
    cref ∉ (arenaWatchLargePairs wstk (watchOff wvec repl) (watchSize wvec repl)).map
      (·.2.toNat) ∧
    (arenaClauseGarb ar cref = false →
      (ar[cref + 3]?.getD 0#32).toNat = repl ∨
      (ar[cref + 4]?.getD 0#32).toNat = repl)

/-- Shared postcondition package for `kissat_flush_delayed_slow` and
`kissat_flush_delayed_watches`. -/
public structure FlushWatchesPost (F_cur : List (List Nat)) (h h' : FullHdr)
    (vs vs' : ArrVals) (idx dlen skip_lit : Nat) : Prop where
  bounds : PropSearchHdrBounds h'
  lens : ArrLensOk h' delayedFlushArrs vs'
  layout : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk
  watches_pres :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk →
    WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk
  split_pres : skip_lit < 2 * h.cur_vars.toNat →
    ∀ off q p end_v,
      SplitWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk skip_lit off q p end_v →
      let off' := watchOff vs'.watch_vec skip_lit
      SplitWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        vs'.arena vs'.watch_vec vs'.watch_stk skip_lit off'
        (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))
  pairs_pres :
    DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_vec
      vs.watch_stk vs.delayed idx dlen skip_lit →
    (∀ l < 2 * h.cur_vars.toNat, l ≠ skip_lit →
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        l (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)) →
    (∀ l < 2 * h.cur_vars.toNat, l ≠ skip_lit →
      arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
        h.cur_vars.toNat l
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
          (watchSize vs.watch_vec l))) →
    ∀ l < 2 * h'.cur_vars.toNat, l ≠ skip_lit →
      arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena 0#64
        h'.cur_vars.toNat l
        (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
          (watchSize vs'.watch_vec l))
  skip_pres : skip_lit < 2 * h.cur_vars.toNat →
    watchSize vs'.watch_vec skip_lit = watchSize vs.watch_vec skip_lit ∧
    ∀ k < watchSize vs.watch_vec skip_lit,
      vs'.watch_stk[watchOff vs'.watch_vec skip_lit + k]? =
        vs.watch_stk[watchOff vs.watch_vec skip_lit + k]?

/-- Binary or large falsified conflict clause witness produced by sparse propagation. -/
public structure PropConflictOkW (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) : Prop where
  type_ok : h.confl_type = 1#64 ∨ h.confl_type = 2#64
  bin : h.confl_type = 1#64 →
    let l0 := h.confl_lit0.toNat
    let l1 := h.confl_lit1.toNat
    l0 < 2 * h.cur_vars.toNat ∧ l1 < 2 * h.cur_vars.toNat ∧
    vs.values[l0]?.getD 0#8 = 0xFF#8 ∧ vs.values[l1]?.getD 0#8 = 0xFF#8 ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l0, l1])
  large : h.confl_type = 2#64 →
    let cref := h.confl_ref.toNat
    cref < 0x80000000 ∧
    cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    arenaClauseGarb vs.arena cref = false ∧
    2 ≤ arenaClauseSize vs.arena cref ∧
    (∀ l ∈ arenaClauseLits vs.arena cref, vs.values[l]?.getD 0#8 = 0xFF#8)

/-- Monotone trail extension and preservation of prior assignments, levels, and trail positions. -/
public structure PropTrailExt (h h' : FullHdr) (vs vs' : ArrVals) : Prop where
  trail_end_ge : h.trail_end.toNat ≤ h'.trail_end.toNat
  trail_pres : ∀ i < h.trail_end.toNat, vs'.trail[i]? = vs.trail[i]?
  values_pres : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?
  level_pres : ∀ i < h.trail_end.toNat,
    let v := (vs.trail[i]?.getD 0#32).toNat / 2
    vs'.level[v]? = vs.level[v]?
  trail_pos_pres : ∀ i < h.trail_end.toNat,
    let v := (vs.trail[i]?.getD 0#32).toNat / 2
    vs'.trail_pos[v]? = vs.trail_pos[v]?

/-- Preservation of reason pointers for all previously propagated/assigned variables. -/
@[expose] public def PropTrailRsnsPres (h : FullHdr) (vs vs' : ArrVals) : Prop :=
  ∀ i < h.trail_end.toNat,
    let v := (vs.trail[i]?.getD 0#32).toNat / 2
    vs'.reason[v]? = vs.reason[v]?

/-- Unified postcondition package of `kissat_propagate_ignore_hot`, `kissat_propagate_ignore`,
`kissat_search_propagate`, and `kissat_propagate_beyond_conflicts`. `canFlush = true` only for
`kissat_search_propagate`, which flushes the root trail when returning `0` at
`cur_level = 0 ∧ probing = 0` after assigning/having unflushed level-`0` units. -/
public structure SearchPropPost (canFlush isBeyond : Bool) (ignore_ref : BitVec 64)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext ext' : List (BitVec 64))
    (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  m6 : M6Geom hp ext'
  ext_step : M6ExtStep h ext ext'
  hdr : PropSearchHdrPres h h'
  bounds : PropSearchHdrBounds h'
  lens : ArrLensOk h' propSearchArrs vs'
  unowned : ∀ a, a ∉ propSearchArrs → vs' a = vs a
  glue_used_23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  core : CoreWitnessInv F0 F_cur h' vs'
  watch_ok : DenseWatchLargeOk h' vs'
  nodup : ArenaVarsNodup h'.arena_len.toNat vs'.arena
  arena_perm : ArenaPermEq h.arena_len.toNat vs.arena vs'.arena
  values_pres : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?
  level_pres_vals : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.level[l / 2]? = vs.level[l / 2]?
  trail_ext : (canFlush = false ∨ h.cur_level ≠ 0#64 ∨ h.probing ≠ 0#64) → PropTrailExt h h' vs vs'
  rsns_pres : (canFlush = false ∨ h.cur_level ≠ 0#64 ∨ h.probing ≠ 0#64) →
    PropTrailRsnsPres h vs vs'
  delayed_zero : h.delayed_cap = 0#64 → vs'.delayed = vs.delayed
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  ret_cases : if isBeyond then r = 0#64 ∨ r = 2#64 else r = 0#64 ∨ r = 1#64 ∨ r = 2#64
  confl_beyond : isBeyond = true →
    h'.confl_type = h.confl_type ∧ h'.confl_ref = h.confl_ref ∧
    h'.confl_lit0 = h.confl_lit0 ∧ h'.confl_lit1 = h.confl_lit1
  on_0 : r = 0#64 →
    h'.propagated = h'.trail_end ∧
    (isBeyond = false →
      ((canFlush = true ∧ h.cur_level = 0#64 ∧ h.probing = 0#64) →
        h'.unflushed = 0#64 ∧
        ((h'.trail_end = 0#64 ∧ h'.propagated = 0#64 ∧ h'.confl_ref = 0xFFFFFFFF#64 ∧
          h'.confl_type = 0#64) ∨
         (h'.confl_type = h.confl_type ∧ PropTrailExt h h' vs vs' ∧
           PropTrailRsnsPres h vs vs'))) ∧
      (¬ (canFlush = true ∧ h.cur_level = 0#64 ∧ h.probing = 0#64) →
        h'.confl_type = h.confl_type)) ∧
    (h.oom = 0#64 → h'.oom = 0#64) ∧
    (h.propagated.toNat < h.trail_end.toNat → h'.fuel.toNat < h.fuel.toNat)
  on_1 : isBeyond = false → r = 1#64 →
    h'.fuel.toNat < h.fuel.toNat ∧ h'.oom = 0#64 ∧
    PropConflictOkW F_cur h' vs' ∧
    (h'.confl_type = 2#64 → h'.confl_ref ≠ ignore_ref) ∧
    PropTrailExt h h' vs vs' ∧ PropTrailRsnsPres h vs vs'
  on_2 : r = 2#64 → h'.oom ≠ 0#64 ∨ h'.fuel = 0#64
  noop : h.propagated = h.trail_end →
    (canFlush = false ∨ h.cur_level ≠ 0#64 ∨ h.unflushed = 0#64 ∨ h.probing ≠ 0#64) →
    r = 0#64 ∧ ext' = ext ∧ h' = h ∧ vs' = vs
  noop_flush : canFlush = true → h.cur_level = 0#64 → h.probing = 0#64 →
    h.propagated = h.trail_end → h.unflushed ≠ 0#64 →
    r = 0#64 ∧ ext' = ext ∧ vs' = vs ∧
    h' = ((((h.set_trail_end 0#64).set_propagated 0#64).set_unflushed 0#64).set_confl_ref
      0xFFFFFFFF#64).set_confl_type 0#64
  no_large_pres :
    (∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairs vs.watch_stk
        (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) →
    ∀ l < 2 * h'.cur_vars.toNat,
      arenaWatchLargePairs vs'.watch_stk
        (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []
  on_2_trail : r = 2#64 → PropTrailExt h h' vs vs' ∧ PropTrailRsnsPres h vs vs'

/-- Minimal OOM-exit postcondition of `kissat_search_propagate(h)` when `h.oom ≠ 0#64` (either
root-noop returning `0` or OOM-bail returning `2`, preserving `h'.oom ≠ 0#64`). -/
public structure SearchPropOomPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext ext' : List (BitVec 64))
    (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  m6 : M6Geom hp ext'
  ext_step : M6ExtStep h ext ext'
  hdr : PropSearchHdrPres h h'
  bounds : PropSearchHdrBounds h'
  lens : ArrLensOk h' propSearchArrs vs'
  unowned : ∀ a, a ∉ propSearchArrs → vs' a = vs a
  glue_used_23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  core : CoreWitnessInv F0 F_cur h' vs'
  nodup : ArenaVarsNodup h'.arena_len.toNat vs'.arena
  arena_perm : ArenaPermEq h.arena_len.toNat vs.arena vs'.arena
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 2#64
  oom_nz : h'.oom ≠ 0#64
  r_ne_1 : r ≠ 1#64

end LeanQbe.T.Examples.Kissat.Spec.PropSearch
