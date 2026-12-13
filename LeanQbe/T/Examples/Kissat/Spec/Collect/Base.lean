/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Pure Definitions for `Spec.Collect` (`Spec.Collect.Base`)

Pure clause-chain predicates, reason-uniqueness/liveness predicates, and pure C-mirror transition
functions shared across `Spec/Collect/*.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, `0`
`Spec` function contracts).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. Arena Clause-Chain & Reason-Mapping Predicates -/

/-- Inductive specification of a contiguous valid non-garb/non-shrk clause range `[lo, hi)`
inside `arena`, together with the total word length `redWords` of redundant clauses. -/
inductive MoveRangeChain (ar : List (BitVec 32)) : Nat → Nat → Nat → Prop where
  | empty {p} : MoveRangeChain ar p p 0
  | step {p hi rw} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi →
      MoveRangeChain ar (p + 3 + (ar[p + 2]?.getD 0#32).toNat) hi rw →
      MoveRangeChain ar p hi
        ((if (ar[p]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 then
          3 + (ar[p + 2]?.getD 0#32).toNat else 0) + rw)

/-- Clause starts visited along a `MoveRangeChain`. -/
inductive RefInChain (ar : List (BitVec 32)) : Nat → Nat → Nat → Prop where
  | head {p hi} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi →
      RefInChain ar p hi p
  | tail {p hi r} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi →
      RefInChain ar (p + 3 + (ar[p + 2]?.getD 0#32).toNat) hi r →
      RefInChain ar p hi r

/-- Uniqueness of variables assigned with a reason inside `ar[lo ..< hi)`. -/
@[expose] def MoveRedRsnUnique (_ar : List (BitVec 32)) (vals : List (BitVec 8))
    (rsns : List (BitVec 32)) (cv lo hi : Nat) : Prop :=
  ∀ r, lo ≤ r → r < hi → ∀ v1 v2 : Nat, v1 < cv → v2 < cv →
    (vals[2 * v1]?.getD 0#8 = 1#8 ∨ vals[2 * v1 + 1]?.getD 0#8 = 1#8) →
    (vals[2 * v2]?.getD 0#8 = 1#8 ∨ vals[2 * v2 + 1]?.getD 0#8 = 1#8) →
    (rsns[v1]?.getD 0xFFFFFFFF#32).toNat = r →
    (rsns[v2]?.getD 0xFFFFFFFF#32).toNat = r → v1 = v2

/-- Predicate characterizing an active arena reason `r0` for `v` inside `ar[fr ..< dst)`. -/
@[expose] def MoveLiveRsn (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (rsns : List (BitVec 32)) (fr dst v : Nat) : Prop :=
  let r0 := rsns[v]?.getD 0xFFFFFFFF#32
  fr ≤ r0.toNat ∧ r0.toNat < dst ∧ RefInChain ar fr dst r0.toNat ∧
  (ar[r0.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
  ∃ j < (ar[r0.toNat + 2]?.getD 0#32).toNat,
    let lit := (ar[r0.toNat + 3 + j]?.getD 0#32).toNat
    lit / 2 = v ∧ vals[lit]?.getD 0#8 = 1#8

/-! ## 2. Pure C-Mirror Transition for `kissat_mark_reason_clauses_impl` -/

/-- Single trail-entry update of `kissat_mark_reason_clauses_impl`. -/
@[expose] def markReasonOne (set_flag : Bool) (cv alen : Nat)
    (lvl rsns ar : List (BitVec 32)) (trl_i : BitVec 32) : List (BitVec 32) :=
  let v := (trl_i >>> 1#32).toNat
  if v < cv && 0 < (lvl[v]?.getD 0#32).toNat then
    let r := rsns[v]?.getD 0xFFFFFFFF#32
    if r.toNat < 0x80000000 && r.toNat + 3 ≤ alen then
      let w := ar[r.toNat]?.getD 0#32
      ar.set r.toNat (if set_flag then w ||| 0x00200000#32 else w &&& ~~~0x00200000#32)
    else ar
  else ar

/-- Pure loop fold over `trl[i ..< i + n)` for `kissat_mark_reason_clauses_impl`. -/
@[expose] def markReasonsLoop (set_flag : Bool) (cv alen : Nat)
    (trl lvl rsns : List (BitVec 32)) :
    Nat → Nat → List (BitVec 32) → List (BitVec 32)
  | 0, _, ar => ar
  | n + 1, i, ar =>
    markReasonsLoop set_flag cv alen trl lvl rsns n (i + 1)
      (markReasonOne set_flag cv alen lvl rsns ar (trl[i]?.getD 0#32))

/-- Total pure transition of `arena` computed by `kissat_mark_reason_clauses_impl`. -/
@[expose] def markReasonsEff (set_flag : Bool) (h : FullHdr)
    (trl lvl rsns ftrl ar : List (BitVec 32)) : List (BitVec 32) :=
  if h.cur_level == 0#64 then ar
  else
    let i0 := (ftrl[1]?.getD 0#32).toNat
    let te := h.trail_end.toNat
    markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat trl lvl rsns (te - i0) i0 ar

/-! ## 3. Exact `ArrSet` Footprints & Option D Header Updaters -/

/-- `FL_ELIM_C` bit (`0x10u`) set on variables touched by binary watch deduplication. -/
@[expose] def flElimCBit : BitVec 32 := 0x00000010#32

/-- Exact `6`-array footprint of `kissat_flush_binary_watches_range`,
`kissat_flush_binary_watches_impl`, and `kissat_flush_binary_watches`. -/
@[expose] def collectFlushArrs : List ArrayFieldTag :=
  [.values, .level, .flags, .watch_vec, .watch_stk, .wsort]

/-- Exact `5`-array footprint of `kissat_flush_large_watches_dedup`. -/
@[expose] def collectFlushLargeDedupArrs : List ArrayFieldTag :=
  [.flags, .lit_mark, .watch_vec, .watch_stk, .wsort]

/-- Exact `3`-array footprint of `kissat_flush_elim_large_clauses`. -/
@[expose] def collectFlushElimArrs : List ArrayFieldTag :=
  [.arena, .values, .flags]

/-- Exact `2`-array footprint of `kissat_dense_collect`. -/
@[expose] def collectDenseArrs : List ArrayFieldTag :=
  [.arena, .last_learned]

/-- Exact `6`-array footprint of `kissat_rewatch_clauses_range`, `kissat_rewatch_arena_impl`,
and `kissat_rewatch_arena`. -/
@[expose] def collectRewatchArrs : List ArrayFieldTag :=
  [.arena, .values, .level, .watch_vec, .watch_stk, .wsort]

/-- Exact `20`-array transitive footprint of `kissat_sparse_sweep_clause`
(`assign_at_level(..., 0)` + `backtrack(0)` + watch/arena updates). -/
@[expose] def collectSweepClauseArrs : List ArrayFieldTag :=
  [.arena, .flags, .level, .values, .reason, .trail, .trail_pos, .phases,
   .phases_target, .phases_best, .q_prev, .q_next, .q_stamp, .frame_trail,
   .heap, .pos, .score, .watch_vec, .watch_stk, .wsort]

/-- Exact `22`-array transitive footprint of `kissat_sparse_collect_impl`,
`kissat_sparse_collect_reduce`, and `kissat_sparse_collect`. -/
@[expose] def sparseCollectArrs : List ArrayFieldTag :=
  collectSweepClauseArrs ++ [.last_learned, .scratch_buf]

/-- Exact `7`-array core footprint of `Spec.Backtrack.assignAtLevelSpec`. -/
@[expose] def collectAssignArrs : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos]

/-- Exact `13`-array deactivation footprint of `Spec.Backtrack.assignAtLevelSpec` (`alvl = 0`). -/
@[expose] def collectAssignLvl0Arrs : List ArrayFieldTag :=
  collectAssignArrs ++ [.q_prev, .q_next, .q_stamp, .heap, .pos, .score]

/-- Exact `13`-array footprint of `Spec.Backtrack.backtrackSpec`. -/
@[expose] def collectBacktrackArrs : List ArrayFieldTag :=
  [.values, .phases_target, .phases_best, .flags, .level, .reason, .trail, .trail_pos,
   .q_stamp, .frame_trail, .heap, .pos, .score]

/-- Exact `4`-array footprint of `moveEndSpec`. -/
@[expose] def collectMoveEndArrs : List ArrayFieldTag :=
  [.arena, .scratch_buf, .values, .reason]

/-- Header frame preserved by `kissat_sparse_sweep_clause`. -/
structure CollectSweepHdrFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  arena_len : h'.arena_len = h.arena_len
  arena_garbage : h'.arena_garbage = h.arena_garbage
  first_reducible : h'.first_reducible = h.first_reducible
  num_irred : h'.num_irred = h.num_irred
  num_redundant : h'.num_redundant = h.num_redundant
  dense_mode : h'.dense_mode = h.dense_mode
  inconsistent : h'.inconsistent = h.inconsistent
  fuel : h'.fuel = h.fuel
  tmp_len : h'.tmp_len = h.tmp_len
  probing : h'.probing = h.probing
  min_clr_len : h'.min_clr_len = h.min_clr_len
  extend_len : h'.extend_len = h.extend_len
  delayed_len : h'.delayed_len = h.delayed_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val

/-- Header frame preserved by `kissat_sparse_collect_impl` / `kissat_sparse_collect_reduce` /
`kissat_sparse_collect`. -/
structure SparseCollectHdrFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  dense_mode : h'.dense_mode = h.dense_mode
  inconsistent : h'.inconsistent = h.inconsistent
  fuel : h'.fuel = h.fuel
  tmp_len : h'.tmp_len = h.tmp_len
  probing : h'.probing = h.probing
  min_clr_len : h'.min_clr_len = h.min_clr_len
  extend_len : h'.extend_len = h.extend_len
  delayed_len : h'.delayed_len = h.delayed_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val

/-- Exact `FullHdr` update of `kissat_flush_binary_watches*`. -/
@[expose] noncomputable def collectFlushHdr (h : FullHdr) (wlen' wu' nb' : BitVec 64) :
    FullHdr :=
  ((h.set_wlen wlen').set_wusable wu').set_num_binary nb'

/-- Exact `FullHdr` update of `kissat_rewatch_*`. -/
@[expose] noncomputable def collectRewatchHdr (h : FullHdr) (wlen' wu' oom' : BitVec 64) :
    FullHdr :=
  ((h.set_wlen wlen').set_wusable wu').set_oom oom'

/-! ## 4. Small-Footprint Watch, Binary-Only & Reason-Marking Predicates -/

/-- Watch slice containing binary watches and only large-clause refs strictly below `keep`. -/
inductive WatchSliceLtOk (keep : Nat) (F_cur : List (List Nat)) (cur_vars alen : Nat)
    (ar wstk : List (BitVec 32)) (lit : Nat) : Nat → Nat → Prop where
  | empty {p} : WatchSliceLtOk keep F_cur cur_vars alen ar wstk lit p 0
  | bin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cur_vars →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      WatchSliceLtOk keep F_cur cur_vars alen ar wstk lit (p + 1) rem →
      WatchSliceLtOk keep F_cur cur_vars alen ar wstk lit p (rem + 1)
  | large {p rem w0 cref} :
      wstk[p]? = some w0 → wstk[p + 1]? = some cref →
      (w0 &&& 0x80000000#32) = 0#32 → cref.toNat < 0x80000000 → cref.toNat < keep →
      cref.toNat ∈ arenaClauseRefs ar alen →
      WatchSliceLtOk keep F_cur cur_vars alen ar wstk lit (p + 2) rem →
      WatchSliceLtOk keep F_cur cur_vars alen ar wstk lit p (rem + 2)

/-- Arena-independent binary-only watch slice (`0` large watches). -/
inductive BinOnlyWatchSliceOk (F_cur : List (List Nat)) (cur_vars : Nat)
    (wstk : List (BitVec 32)) (lit : Nat) : Nat → Nat → Prop where
  | empty {p} : BinOnlyWatchSliceOk F_cur cur_vars wstk lit p 0
  | bin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cur_vars →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      BinOnlyWatchSliceOk F_cur cur_vars wstk lit (p + 1) rem →
      BinOnlyWatchSliceOk F_cur cur_vars wstk lit p (rem + 1)

/-- All watch slices in `0 ..< 2 * cur_vars` contain only valid binary watches. -/
structure BinOnlyWatchesInv (F_cur : List (List Nat)) (cur_vars wlen : Nat)
    (wvec wstk : List (BitVec 32)) : Prop where
  layout : WatchStackLayout cur_vars wlen wvec wstk
  slices : ∀ l < 2 * cur_vars,
    BinOnlyWatchSliceOk F_cur cur_vars wstk l (watchOff wvec l) (watchSize wvec l)

/-- Every large arena reason referenced by a positive-level trail literal has `PH_RSN`
(`0x00200000#32`) set. -/
@[expose] def CollectReasonsMarked (h : FullHdr) (vs : ArrVals) : Prop :=
  ∀ idx < h.trail_end.toNat,
    let v := (vs.trail[idx]?.getD 0#32).toNat / 2
    let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
    0 < (vs.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
    (arenaHdr vs.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32

end LeanQbe.T.Examples.Kissat.Spec.Collect
