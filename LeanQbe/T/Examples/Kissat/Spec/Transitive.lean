/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Transitive` (`Spec.Transitive`)

Coalesced specification module defining `Transitive` contracts and `specs` matching
`Src.Transitive.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Transitive

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open Std.Internal.Sat

/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `5`-array footprint of `kissat_transitive_sort_candidates` (`work_stk1` and `work_stk2`
mutable; `flags`, `score`, and `q_stamp` read-only). -/
@[expose] def transSortArrs : List ArrayFieldTag :=
  [.work_stk1, .work_stk2, .flags, .score, .q_stamp]

/-- Exact `18`-array transitive footprint of `kissat_transitive_reduce_literal`
(`values`, `flags`, `trail`, `watch_vec`, `watch_stk` + `Watch.remove_binary_watch` +
`Clause.assign_unit`; `arena`, `work_stk1`, `work_stk2`, `mark`, `lit_mark`, `last_learned`,
`wsort`, `delayed`, `scratch_buf` framed out). -/
@[expose] def transLitArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .watch_vec, .watch_stk, .phases, .phases_target, .phases_best,
   .heap, .pos, .q_prev, .q_next, .q_stamp, .score]

/-- Exact `25`-array transitive footprint of `kissat_transitive_reduction`
(`transLitArrs` + `arena`, `wsort`, `work_stk1`, `work_stk2`, `glue_used`,
`delayed`, `scratch_buf` via `PropSearch.search_propagate`, `PropSearch.flush_trail`, and
`Watch.defrag_vectors`; `mark`, `lit_mark`, `last_learned`, `frame_dec`, `extend_stk`, `red_refs`
framed out). -/
@[expose] def transReductionArrs : List ArrayFieldTag :=
  transLitArrs ++ [.arena, .wsort, .work_stk1, .work_stk2, .glue_used,
    .delayed, .scratch_buf]

/-! ## 2. Small-Footprint Candidate-Sort Bounds & Subset Preservation -/

/-- Every entry in `ws1'[0 ..< n)` comes from `ws1[0 ..< n)`. -/
@[expose] def TransCandsSubset (ws1 ws1' : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ i < n, ∃ j < n, ws1'[i]? = ws1[j]?

/-- Minimal `3`-array read-only bounds for `kissat_transitive_less(h, a, b)`. -/
structure TransLessOk (fl : List (BitVec 32)) (sc : List (BitVec 64))
    (qs : List (BitVec 32)) (a b : BitVec 32) : Prop where
  a_lt_fl : a.toNat < fl.length
  b_lt_fl : b.toNat < fl.length
  a_lt_sc : a.toNat < sc.length
  b_lt_sc : b.toNat < sc.length
  a_lt_qs : a.toNat < qs.length
  b_lt_qs : b.toNat < qs.length
  fl_lt : fl.length < 2 ^ 62
  sc_lt : sc.length < 2 ^ 61
  qs_lt : qs.length < 2 ^ 62

/-- Minimal `5`-array bounds for `kissat_transitive_sort_candidates(h, n)`
(quicksort + insertion sort over `work_stk1[0 ..< n)` using `work_stk2` scratch stack, keyed by
`kissat_transitive_less` over `flags`/`score`/`q_stamp`). -/
structure TransSortOk (ws1 ws2 fl : List (BitVec 32)) (sc : List (BitVec 64))
    (qs : List (BitVec 32)) (n : BitVec 64) : Prop where
  n_le : n.toNat ≤ ws1.length
  n_le_ws2 : n.toNat ≤ ws2.length
  n_lt_u32 : n.toNat < 2 ^ 32
  ws1_lt : ws1.length < 2 ^ 62
  ws2_lt : ws2.length < 2 ^ 62
  fl_lt : fl.length < 2 ^ 62
  sc_lt : sc.length < 2 ^ 61
  qs_lt : qs.length < 2 ^ 62
  cands_lt_fl : ∀ i < n.toNat, (ws1[i]?.getD 0#32).toNat < fl.length
  cands_lt_sc : ∀ i < n.toNat, (ws1[i]?.getD 0#32).toNat < sc.length
  cands_lt_qs : ∀ i < n.toNat, (ws1[i]?.getD 0#32).toNat < qs.length

/-! ## 3. Option D Header Frame Relations & `ArenaPermEq` Transport Helpers -/

/-- Header frame preserved by `kissat_transitive_reduce_literal`: Option D `DenseHdrFrame`
(`h'.cfg = h.cfg` plus untouched length/cursor/DIMACS words), `arena_len`, `wlen`, `fuel`,
`probing`, `oom`, `dense_mode = 0#64`, and `cur_level = 0#64`. -/
structure TransLitFrame (h h' : FullHdr) : Prop where
  hdr : DenseHdrFrame h h'
  arena_len : h'.arena_len = h.arena_len
  first_reducible : h'.first_reducible = h.first_reducible
  wlen : h'.wlen = h.wlen
  fuel : h'.fuel = h.fuel
  probing : h'.probing = h.probing
  oom : h'.oom = h.oom
  dense_mode : h'.dense_mode = 0#64
  cur_level_zero : h'.cur_level = 0#64

/-- Header frame preserved by `kissat_transitive_reduction`: Option D `DenseHdrFrame`
(`h'.cfg = h.cfg` plus untouched length/cursor/DIMACS words), `arena_len`, `probing`,
`dense_mode = 0#64`, `cur_level = 0#64`, and non-increasing `fuel`. -/
structure TransReductionFrame (h h' : FullHdr) : Prop where
  hdr : DenseHdrFrame h h'
  arena_len : h'.arena_len = h.arena_len
  first_reducible : h'.first_reducible = h.first_reducible
  probing : h'.probing = h.probing
  dense_mode : h'.dense_mode = 0#64
  cur_level_zero : h'.cur_level = 0#64
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat

/-- Small-footprint `ArrSet` (`16` arrays) specification of
`kissat_transitive_reduce_literal(h, src, stop_early)`: bounded level-0 binary-implication BFS
removing transitively redundant binary watches from `src` and assigning `src` as a unit on failed
literal detection, while framing `arena`, `work_stk1`, `mark`, `lit_mark`, `last_learned`,
`wsort`, `delayed`, and `scratch_buf`. -/
@[expose] def transitiveReduceLiteralSpec : Spec [i64, i32, .bool] [.bool] :=
  fun (hp, src, _stop_early, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ArrLensOk h transLitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      src.toNat < 2 * h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h transLitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        TransLitFrame h h' → vs'.arena = vs.arena →
        DenseHdrBounds h' → ArrLensOk h' transLitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' transLitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Pure comparison predicate computed by `kissat_transitive_less(h, a, b)`. -/
@[expose] def transLessBool (h : FullHdr) (fl : List (BitVec 32)) (sc : List (BitVec 64))
    (qs : List (BitVec 32)) (a b : BitVec 32) : Bool :=
  let i := a.toNat / 2
  let j := b.toNat / 2
  let p := (fl[i]?.getD 0#32 &&& 0x200#32) != 0#32
  let q := (fl[j]?.getD 0#32 &&& 0x200#32) != 0#32
  if !p && q then true
  else if p && !q then false
  else if h.stable != 0#64 then
    let sa := (sc[i]?.getD 0#64).toNat
    let sb := (sc[j]?.getD 0#64).toNat
    if sa < sb then true
    else if sb < sa then false
    else decide (i < j)
  else
    decide ((qs[i]?.getD 0#32).toNat < (qs[j]?.getD 0#32).toNat)

/-- Small-footprint `3`-array read-only specification of `kissat_transitive_less(h, a, b)`:
compares transitive candidate variables `a` and `b` using `flags` (`FL_TRANS`), `score` (when
`stable ≠ 0`), and `q_stamp`, modifying nothing. -/
@[expose] def transitiveLessSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (h : FullHdr) (fl : List (BitVec 32)) (sc : List (BitVec 64))
      (qs : List (BitVec 32)) (R : Mem 64 → Prop),
      TransLessOk fl sc qs a b ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆
        array (t := i32) h.q_stamp qs ⋆ R) m ∧
      ∀ res : Bool, res = transLessBool h fl sc qs a b → Q (res, ()) m

/-- Small-footprint `5`-array specification of `kissat_transitive_sort_candidates(h, n)`:
quicksort + insertion sort of `work_stk1[0 ..< n)` using `work_stk2` scratch stack, keyed by
`kissat_transitive_less` (`flags`/`score`/`q_stamp`), leaving `FullHdr`, `flags`, `score`, and
`q_stamp` unchanged. -/
@[expose] def transitiveSortCandidatesSpec : Spec [i64, i64] [] :=
  fun (hp, n, ()) m Q _ =>
    ∃ (h : FullHdr) (ws1 ws2 fl : List (BitVec 32)) (sc : List (BitVec 64))
      (qs : List (BitVec 32)) (R : Mem 64 → Prop),
      TransSortOk ws1 ws2 fl sc qs n ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
        array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆
        array (t := i32) h.q_stamp qs ⋆ R) m ∧
      ∀ (ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
        ws1'.length = ws1.length →
        ws2'.length = ws2.length →
        TransCandsSubset ws1 ws1' n.toNat →
        (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆ array (t := i32) h.work_stk2 ws2' ⋆
          array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆
          array (t := i32) h.q_stamp qs ⋆ R) m' →
        Q () m'

/-- Small-footprint M6 + `ArrSet` (`21` arrays) specification of
`kissat_transitive_reduction(h, tick_lim)`: root-level transitive binary implication reduction
returning `1#64` or `20#64` (`F0.Unsat`), preserving `M6ExtW2aRel`, `TransReductionFrame`,
`CoreWitnessInv`, and `ArenaPermEq`, while framing `mark`, `lit_mark`, `last_learned`, `frame_dec`,
`red_refs`, `extend_stk`, and all other non-`Transitive` arrays. -/
@[expose] def transitiveReductionSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h transReductionArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h transReductionArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        TransReductionFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' transReductionArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' transReductionArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `SpecEntry` table matching `Src.Transitive.fns` 1-to-1 (`4` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool],
      transitiveReduceLiteralSpec, true⟩
  , ⟨"kissat_transitive_less", [i64, i32, i32], [.bool], transitiveLessSpec, true⟩
  , ⟨"kissat_transitive_sort_candidates", [i64, i64], [],
      transitiveSortCandidatesSpec, true⟩
  , ⟨"kissat_transitive_reduction", [i64, i64], [i64],
      transitiveReductionSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Transitive
