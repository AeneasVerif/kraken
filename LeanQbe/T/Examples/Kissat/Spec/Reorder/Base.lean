/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Reorder Invariants & Small-Footprint Memory (`Spec.Reorder.Base`)

Defines the upward-only predicates and spatial footprints for the `3` functions in
`Src/Reorder.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`, `0` theorems):
- `WsortBounded`, `SiftOk`, `SiftMem` (`3` arrays for `kissat_reorder_sift`).
- `reorderReadArrs` (`5` read-only core arrays), `reorderMutArrs` (`9` scratch arrays),
  `reorderArrs` (`14` arrays total), `ReorderHdrPres`, `ReorderOk`, `ReorderArrsPres`,
  and `ReorderMem`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reorder

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena

/-- Boundedness of `wsort[0 ..< n)` variable indices strictly below `cv`. -/
@[expose] def WsortBounded (wsort : List (BitVec 32)) (n cv : Nat) : Prop :=
  ∀ i < n, (wsort[i]?.getD 0#32).toNat < cv

/-- Minimal spatial/index invariant for `kissat_reorder_sift(h, start, n)`. -/
structure SiftOk (h : FullHdr) (ws : List (BitVec 32)) (wl : List (BitVec 64))
    (qs : List (BitVec 32)) : Prop where
  cur_vars_lt : h.cur_vars.toNat < 2 ^ 30
  ws_len : h.cur_vars.toNat ≤ ws.length
  wl_len : h.cur_vars.toNat ≤ wl.length
  qs_len : h.cur_vars.toNat ≤ qs.length

/-- Small-footprint `3`-array memory for `kissat_reorder_sift`: header + `wsort`, `tarjan_mark`
(`u64[]` weight view), and `q_stamp`. -/
abbrev SiftMem (hp : BitVec 64) (h : FullHdr) (ws : List (BitVec 32))
    (wl : List (BitVec 64)) (qs : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.wsort ws ⋆
    array64 h.tarjan_mark wl ⋆ array (t := i32) h.q_stamp qs

/-- The `5` read-only core arrays inspected by `kissat_reorder_impl`. -/
@[expose] def reorderReadArrs : List ArrayFieldTag :=
  [.values, .flags, .arena, .watch_vec, .watch_stk]

/-- The `9` mutable scratch arrays updated by `kissat_reorder_impl`. -/
@[expose] def reorderMutArrs : List ArrayFieldTag :=
  [.wsort, .q_prev, .q_next, .q_stamp, .tarjan_mark, .tarjan_reach, .score, .heap, .pos]

/-- Exact `14`-array footprint of `kissat_reorder_impl` and `kissat_reorder`. -/
@[expose] def reorderArrs : List ArrayFieldTag :=
  reorderReadArrs ++ reorderMutArrs

/-- Exact header modification envelope of `kissat_reorder_impl`: only `scinc` and the `5` VMTF
queue header words (`q_first`, `q_last`, `q_search_idx`, `q_cur_stamp`, `q_search_stamp`) may
change; every other header field (including `cfg`, `cur_vars`, `cur_level`, `fuel`, `extend_len`,
and all core words) is preserved identically. -/
@[expose] def ReorderHdrPres (h h' : FullHdr) : Prop :=
  ∃ scinc' qf' ql' qsi' qcs' qss' : BitVec 64,
    h' = (((((h.set_scinc scinc').set_q_first qf').set_q_last ql').set_q_search_idx
      qsi').set_q_cur_stamp qcs').set_q_search_stamp qss'

/-- Minimal length and index bounds for `kissat_reorder_impl` and `kissat_reorder`. -/
structure ReorderOk (h : FullHdr) (vs : ArrVals) : Prop where
  cur_vars_lt : h.cur_vars.toNat < 2 ^ 29
  arena_len_lt : h.arena_len.toNat < 2 ^ 32
  wlen_lt : h.wlen.toNat < 2 ^ 32
  vals_len : 2 * h.cur_vars.toNat ≤ vs.values.length
  vals_lt : vs.values.length < 2 ^ 63
  flags_len : h.cur_vars.toNat ≤ vs.flags.length
  arena_ok : ArenaOk h vs.arena
  wvec_len : 4 * h.cur_vars.toNat ≤ vs.watch_vec.length
  wstk_len : h.wlen.toNat ≤ vs.watch_stk.length
  wsort_len : h.cur_vars.toNat ≤ vs.wsort.length
  q_prev_len : h.cur_vars.toNat ≤ vs.q_prev.length
  q_next_len : h.cur_vars.toNat ≤ vs.q_next.length
  q_stamp_len : h.cur_vars.toNat ≤ vs.q_stamp.length
  tmk_even : vs.tarjan_mark.length % 2 = 0
  tmk_len : 2 * h.cur_vars.toNat ≤ vs.tarjan_mark.length
  trc_even : vs.tarjan_reach.length % 2 = 0
  trc_len : 2 * h.cur_vars.toNat ≤ vs.tarjan_reach.length
  score_len : h.cur_vars.toNat ≤ vs.score.length
  heap_len : h.cur_vars.toNat ≤ vs.heap.length
  pos_len : h.cur_vars.toNat ≤ vs.pos.length

/-- Preservation of all `5` read-only arrays and exact lengths of all `9` mutable scratch arrays. -/
structure ReorderArrsPres (vs vs' : ArrVals) : Prop where
  values_eq : vs'.values = vs.values
  flags_eq : vs'.flags = vs.flags
  arena_eq : vs'.arena = vs.arena
  watch_vec_eq : vs'.watch_vec = vs.watch_vec
  watch_stk_eq : vs'.watch_stk = vs.watch_stk
  wsort_len : vs'.wsort.length = vs.wsort.length
  q_prev_len : vs'.q_prev.length = vs.q_prev.length
  q_next_len : vs'.q_next.length = vs.q_next.length
  q_stamp_len : vs'.q_stamp.length = vs.q_stamp.length
  tmk_len : vs'.tarjan_mark.length = vs.tarjan_mark.length
  trc_len : vs'.tarjan_reach.length = vs.tarjan_reach.length
  score_len : vs'.score.length = vs.score.length
  heap_len : vs'.heap.length = vs.heap.length
  pos_len : vs'.pos.length = vs.pos.length

/-- Small-footprint `14`-array memory for `kissat_reorder_impl` and `kissat_reorder`. -/
abbrev ReorderMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h reorderArrs vs

end LeanQbe.T.Examples.Kissat.Spec.Reorder
