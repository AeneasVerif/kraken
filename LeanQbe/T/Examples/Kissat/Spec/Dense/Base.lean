/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Dense Watch Mode & Propagation Invariants (`Spec.Dense.Base`)

Pure domain definitions, array-footprint tag lists (`Spec.ArrSet`), Option D header frame
relations (`FullHdr.CfgEq`), arena/watch projections (reusing `Spec.Arena.arenaNextOff`),
level-0 / arbitrary-level core witness invariants, and M6 extension predicates shared by the
`10` per-function specifications under `Spec/Dense/*.lean`.

Zero `Spec` function contracts, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dense

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena

/-! ## 1. Exact Transitive Array Footprint Lists & Expected Lengths (`Spec.ArrSet`) -/

/-- Exact `16`-array transitive footprint of `kissat_dense_propagate_literal` and
`kissat_dense_propagate` (`Backtrack.assign_at_level` + dense watch/arena scans). -/
@[expose] def densePropArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .watch_vec, .arena, .watch_stk,
   .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

/-- Exact `19`-array transitive footprint of `kissat_dense_flush_units`
(`densePropArrs` + `Clause.assign_unit` / `Backtrack.backtrack`). -/
@[expose] def denseUnitArrs : List ArrayFieldTag :=
  densePropArrs ++ [.frame_trail, .phases_target, .phases_best]

/-- Exact `24`-array transitive footprint of `kissat_resume_sparse_nosort` and
`kissat_resume_sparse_mode` (`Collect` + `PropSearch` + `flush_trail`). -/
@[expose] def resumeSparseArrs : List ArrayFieldTag :=
  denseUnitArrs ++ [.wsort, .last_learned, .delayed, .scratch_buf, .glue_used]

/-- Exact `25`-array transitive footprint of `kissat_enter_dense_mode_opts`,
`kissat_enter_dense_mode_extended`, `kissat_enter_dense_mode_cong`, and
`kissat_enter_dense_mode`. -/
@[expose] def enterDenseArrs : List ArrayFieldTag :=
  denseUnitArrs ++
    [.wsort, .last_learned, .delayed, .scratch_buf, .lit_mark, .glue_used]

theorem densePropArrs_length : densePropArrs.length = 16 := by decide
theorem densePropArrs_nodup : densePropArrs.Nodup := by decide
theorem denseUnitArrs_length : denseUnitArrs.length = 19 := by decide
theorem denseUnitArrs_nodup : denseUnitArrs.Nodup := by decide
theorem resumeSparseArrs_length : resumeSparseArrs.length = 24 := by decide
theorem resumeSparseArrs_nodup : resumeSparseArrs.Nodup := by decide
theorem enterDenseArrs_length : enterDenseArrs.length = 25 := by decide
theorem enterDenseArrs_nodup : enterDenseArrs.Nodup := by decide

/-- Canonical expected element count of each `ArrayFieldTag` determined by `FullHdr.cfg`. -/
@[expose] def expectedArrLen (h : FullHdr) : ArrayFieldTag → Nat
  | .values | .lit_mark | .repr | .walk_vals | .wsort | .work_stk1 | .work_stk2
  | .tarjan_mark | .tarjan_reach => 2 * h.max_vars.toNat
  | .frame_trail | .frame_dec => h.max_vars.toNat + 1
  | .watch_vec => 4 * h.max_vars.toNat
  | .min_stk => 2 * h.min_depth.toNat
  | .arena => h.arena_cap.toNat
  | .watch_stk => h.wcap.toNat
  | .glue_used => 64
  | .last_learned => 16
  | .delayed => 3 * h.delayed_cap.toNat
  | .red_refs => h.red_cap.toNat
  | .extend_stk => h.extend_cap.toNat
  | .scratch_buf => h.scratch_cap.toNat
  | _ => h.max_vars.toNat

/-- Every array tag `a ∈ as` has its canonical length determined by `h.cfg`. -/
@[expose] def ArrLensOk (h : FullHdr) (as : List ArrayFieldTag) (vs : ArrVals) : Prop :=
  ∀ a ∈ as, (vs a).length = expectedArrLen h a

theorem expectedArrLen_congr_hdr {h h' : FullHdr} (hc : h.CfgEq h') (a : ArrayFieldTag) :
    expectedArrLen h' a = expectedArrLen h a := by
  cases a <;> first
    | rfl
    | exact congrArg (fun c : FullHdrCfg => c.max_vars.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => 2 * c.max_vars.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.max_vars.toNat + 1) hc
    | exact congrArg (fun c : FullHdrCfg => 4 * c.max_vars.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => 2 * c.min_depth.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.arena_cap.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.wcap.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => 3 * c.delayed_cap.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.red_cap.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.extend_cap.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.scratch_cap.toNat) hc

/-! ## 2. Pure Arena & Watch Projections (Reusing `Spec.Arena.arenaNextOff`) -/

/-- Clause header word at arena offset `cref`. -/
@[expose] def arenaHdr (ar : List (BitVec 32)) (cref : Nat) : BitVec 32 :=
  ar[cref]?.getD 0#32

/-- Clause literal count at arena offset `cref` (`ar[cref + 2]`). -/
@[expose] def arenaClauseSize (ar : List (BitVec 32)) (cref : Nat) : Nat :=
  (ar[cref + 2]?.getD 0#32).toNat

/-- True iff `PH_GARB` (`0x00080000`) is set in the clause header at `cref`. -/
@[expose] def arenaClauseGarb (ar : List (BitVec 32)) (cref : Nat) : Bool :=
  (arenaHdr ar cref &&& 0x00080000#32) != 0#32

/-- Decoded literal list of the arena clause at `cref`. -/
@[expose] def arenaClauseLits (ar : List (BitVec 32)) (cref : Nat) : List Nat :=
  ((ar.drop (cref + 3)).take (arenaClauseSize ar cref)).map BitVec.toNat

/-- Scan contiguous `PH_SHRK`-aware arena clause offsets from `pos` up to `alen`. -/
@[expose] def arenaScanRefs (ar : List (BitVec 32)) (alen pos : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    if pos + 3 ≤ alen then pos :: arenaScanRefs ar alen (arenaNextOff ar alen pos) fuel
    else []

/-- Canonical list of all clause block offsets in `ar[0 ..< alen)`. -/
@[expose] def arenaClauseRefs (ar : List (BitVec 32)) (alen : Nat) : List Nat :=
  arenaScanRefs ar alen 0 alen

/-- Start offset of literal `l`'s watch slice in `watch_stk` (`wvec[2 * l]`). -/
@[expose] def watchOff (wvec : List (BitVec 32)) (l : Nat) : Nat :=
  (wvec[2 * l]?.getD 0#32).toNat

/-- Word length of literal `l`'s watch slice in `watch_stk` (`wvec[2 * l + 1]`). -/
@[expose] def watchSize (wvec : List (BitVec 32)) (l : Nat) : Nat :=
  (wvec[2 * l + 1]?.getD 0#32).toNat

/-! ## 3. Pure Arena, Watch, Trail, Witness & M6 Invariants -/

/-- Minimal bounds required by `kissat_count_occurrences(h, lit, cap)`. -/
structure OccCountOk (wvec wstk : List (BitVec 32)) (lit : BitVec 32) : Prop where
  wvec_lt : wvec.length < 2 ^ 62
  wstk_lt : wstk.length < 2 ^ 62
  lit_in : 2 * lit.toNat + 1 < wvec.length
  slice_le : watchOff wvec lit.toNat + watchSize wvec lit.toNat ≤ wstk.length

/-- `PH_SHRK`-aware arena clause-database invariant over `ar[0 ..< alen)`. -/
structure ArenaClausesInv (F_cur : List (List Nat)) (cur_vars alen : Nat)
    (ar : List (BitVec 32)) : Prop where
  len_ok : alen = 0 ∨ 3 ≤ alen
  refs_wf : ∀ r ∈ arenaClauseRefs ar alen,
    r + 3 ≤ alen ∧ 3 ≤ arenaClauseSize ar r ∧
    r + 3 + arenaClauseSize ar r ≤ arenaNextOff ar alen r ∧
    arenaNextOff ar alen r ≤ alen ∧
    (arenaNextOff ar alen r = alen ∨ arenaNextOff ar alen r + 3 ≤ alen)
  shrk_term : ∀ r ∈ arenaClauseRefs ar alen,
    (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 →
    ∃ t, r + 3 + arenaClauseSize ar r ≤ t ∧ t < alen ∧ ar[t]? = some 0xFFFFFFFF#32
  lits_lt : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseGarb ar r = false →
    ∀ l ∈ arenaClauseLits ar r, l < 2 * cur_vars
  entails : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseGarb ar r = false →
    (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar r))

/-- Every non-garbage arena clause has pairwise distinct variables (`Nodup`). -/
@[expose] def ArenaVarsNodup (alen : Nat) (ar : List (BitVec 32)) : Prop :=
  ∀ r ∈ arenaClauseRefs ar alen, arenaClauseGarb ar r = false →
    ((arenaClauseLits ar r).map (· / 2)).Nodup

/-- Arena clause-ref, size, garbage-bit, and literal-permutation preservation. -/
@[expose] def ArenaPermEq (alen : Nat) (ar ar' : List (BitVec 32)) : Prop :=
  arenaClauseRefs ar' alen = arenaClauseRefs ar alen ∧
  ∀ r ∈ arenaClauseRefs ar alen,
    arenaClauseSize ar' r = arenaClauseSize ar r ∧
    arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
    (arenaClauseLits ar' r).Perm (arenaClauseLits ar r)

/-- Every active slot in `last_learned[0 ..< 8]` is `0xFFFFFFFF` or a valid arena ref. -/
@[expose] def LastLearnedWf (alen : Nat) (ar ll : List (BitVec 32)) : Prop :=
  ∀ i < 8,
    let cr := ll[i]?.getD 0xFFFFFFFF#32
    cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ arenaClauseRefs ar alen

/-- `first_reducible` is either sentinel `0xFFFFFFFF` or a valid arena clause ref. -/
@[expose] def FirstReducibleOk (alen : Nat) (fred : BitVec 64) (ar : List (BitVec 32)) : Prop :=
  fred = 0xFFFFFFFF#64 ∨ fred.toNat ∈ arenaClauseRefs ar alen

/-- Pure structural watch-stack layout invariant over `0 ..< 2 * cur_vars`. -/
structure WatchStackLayout (cur_vars wlen : Nat) (wvec wstk : List (BitVec 32)) : Prop where
  bounds : ∀ l < 2 * cur_vars, watchOff wvec l + watchSize wvec l ≤ wlen
  pos_off : ∀ l < 2 * cur_vars, 0 < watchSize wvec l → 1 ≤ watchOff wvec l
  disjoint : ∀ l1 l2, l1 < 2 * cur_vars → l2 < 2 * cur_vars → l1 ≠ l2 →
    0 < watchSize wvec l1 → 0 < watchSize wvec l2 →
    watchOff wvec l1 + watchSize wvec l1 ≤ watchOff wvec l2 ∨
    watchOff wvec l2 + watchSize wvec l2 ≤ watchOff wvec l1
  no_sentinel : ∀ l < 2 * cur_vars, ∀ idx < watchSize wvec l,
    wstk[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32

/-- Sparse 2WL watch-slice invariant (`dense_mode = 0`). -/
inductive WatchSliceOk (F_cur : List (List Nat)) (cur_vars alen : Nat)
    (ar wstk : List (BitVec 32)) (lit : Nat) : Nat → Nat → Prop where
  | empty {p} : WatchSliceOk F_cur cur_vars alen ar wstk lit p 0
  | bin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cur_vars →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      WatchSliceOk F_cur cur_vars alen ar wstk lit (p + 1) rem →
      WatchSliceOk F_cur cur_vars alen ar wstk lit p (rem + 1)
  | large {p rem w0 cref} :
      wstk[p]? = some w0 → wstk[p + 1]? = some cref →
      (w0 &&& 0x80000000#32) = 0#32 → cref.toNat < 0x80000000 →
      cref.toNat ∈ arenaClauseRefs ar alen →
      WatchSliceOk F_cur cur_vars alen ar wstk lit (p + 2) rem →
      WatchSliceOk F_cur cur_vars alen ar wstk lit p (rem + 2)

/-- Dense occurrence watch-slice invariant (`dense_mode ≠ 0`). -/
inductive DenseWatchSliceOk (F_cur : List (List Nat)) (cur_vars alen : Nat)
    (ar wstk : List (BitVec 32)) (lit : Nat) : Nat → Nat → Prop where
  | empty {p} : DenseWatchSliceOk F_cur cur_vars alen ar wstk lit p 0
  | bin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cur_vars →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      DenseWatchSliceOk F_cur cur_vars alen ar wstk lit (p + 1) rem →
      DenseWatchSliceOk F_cur cur_vars alen ar wstk lit p (rem + 1)
  | occ {p rem w0 cref} :
      wstk[p]? = some w0 → wstk[p + 1]? = some cref →
      (w0 &&& 0x80000000#32) = 0#32 → 3 ≤ w0.toNat → cref.toNat < 0x80000000 →
      cref.toNat ∈ arenaClauseRefs ar alen →
      DenseWatchSliceOk F_cur cur_vars alen ar wstk lit (p + 2) rem →
      DenseWatchSliceOk F_cur cur_vars alen ar wstk lit p (rem + 2)

/-- Sparse 2WL watch-table invariant (`dense_mode = 0`). -/
structure WatchesInv (F_cur : List (List Nat)) (cur_vars alen wlen : Nat)
    (ar wvec wstk : List (BitVec 32)) : Prop where
  layout : WatchStackLayout cur_vars wlen wvec wstk
  slices : ∀ l < 2 * cur_vars,
    WatchSliceOk F_cur cur_vars alen ar wstk l (watchOff wvec l) (watchSize wvec l)

/-- Dense occurrence watch-table invariant (`dense_mode ≠ 0`). -/
structure DenseWatchesInv (F_cur : List (List Nat)) (cur_vars alen wlen : Nat)
    (ar wvec wstk : List (BitVec 32)) : Prop where
  layout : WatchStackLayout cur_vars wlen wvec wstk
  slices : ∀ l < 2 * cur_vars,
    DenseWatchSliceOk F_cur cur_vars alen ar wstk l (watchOff wvec l) (watchSize wvec l)

/-- Mode-indexed watch invariant (`dense_mode = 0` sparse 2WL vs `dense_mode ≠ 0` dense occs). -/
@[expose] def ModeWatchesInv (F_cur : List (List Nat)) (cur_vars alen wlen : Nat)
    (dense_mode : BitVec 64) (ar wvec wstk : List (BitVec 32)) : Prop :=
  if dense_mode = 0#64 then WatchesInv F_cur cur_vars alen wlen ar wvec wstk
  else DenseWatchesInv F_cur cur_vars alen wlen ar wvec wstk

/-- Core header capacity and cursor bounds shared across `Dense` functions. -/
structure DenseHdrBounds (h : FullHdr) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat

/-- Additional capacity bounds for functions touching `delayed` and `scratch_buf`
(`enter_dense_mode*`, `resume_sparse_*`). -/
structure DenseM6CapBounds (h : FullHdr) : Prop where
  delayed_cap_lt : h.delayed_cap.toNat < dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound

/-- Small-footprint `6`-array bounds for `kissat_watch_large_clauses` (`dense_mode = 0`). -/
structure WatchLargeOk (h : FullHdr) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl wvec wstk wsort : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  ar_len : ar.length = h.arena_cap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  lvl_len : lvl.length = h.max_vars.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat
  wsort_len : wsort.length = 2 * h.max_vars.toNat
  dense_zero : h.dense_mode = 0#64

/-- Sparse 2WL watch-pair BCP invariant (`blocking` literal in-bounds, `l0`/`l1` active). -/
@[expose] def DenseWatchLargeOk (h : FullHdr) (vs : ArrVals) : Prop :=
  h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
    arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
      h.oom h.cur_vars.toNat l
      (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))

/-- Level-0 witnessed solver invariant over `FullHdr` and the `8` core arrays in `densePropArrs`
(`values`, `level`, `reason`, `trail`, `trail_pos`, `watch_vec`, `arena`, `watch_stk`). -/
structure Level0WitnessInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  cur_level_zero : h.cur_level = 0#64
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  inconsistent_sound : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  arena : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  watches : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    h.dense_mode vs.arena vs.watch_vec vs.watch_stk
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
  vals_lvl_zero : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 → (vs.level[l / 2]?.getD 0#32).toNat = 0
  vals_level0_sound : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l])
  trail_pos_inv : ∀ i < h.trail_end.toNat,
    (vs.trail_pos[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i
  vals_level0_rsn_none : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 → vs.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
  srch_ok : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena

theorem Level0WitnessInv.lvl_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 :=
  hw.vals_lvl_zero _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi)

theorem Level0WitnessInv.level0_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.trail[i]?.getD 0#32).toNat]) :=
  hw.vals_level0_sound _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi)

theorem Level0WitnessInv.level0_rsn_none {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
  hw.vals_level0_rsn_none _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi)

/-- Arbitrary-level witnessed core solver invariant over `FullHdr` and the `9` core arrays
(`values`, `level`, `reason`, `trail`, `trail_pos`, `frame_trail`, `watch_vec`, `arena`,
`watch_stk`, all in `denseUnitArrs` and `enterDenseArrs`). Omits `frame_dec` (untouched by
`Dense` and vacuous at `cur_level = 0`). -/
structure CoreWitnessInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  inconsistent_sound : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  arena : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  watches : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    h.dense_mode vs.arena vs.watch_vec vs.watch_stk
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
    ∃ i < h.trail_end.toNat, (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L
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
        ot < 2 * h.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vs.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
      else
        rsn.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        arenaClauseGarb vs.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
          q = p ∨
          ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vs.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat
  reason_lit_mem : ∀ idx < h.trail_end.toNat,
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      p ∈ arenaClauseLits vs.arena rsn.toNat
  srch_ok : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena

theorem CoreWitnessInv.lvl_le {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat :=
  hw.vals_lvl_le _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi)

theorem CoreWitnessInv.level0_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.trail[i]?.getD 0#32).toNat]) :=
  hw.vals_level0_sound _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi) hl0

theorem CoreWitnessInv.level0_rsn_none {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
  hw.vals_level0_rsn_none _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi) hl0

/-- Initialized `M6HdrExt` invariant: length `288` and word `0` equals `m6Magic`. -/
@[expose] def M6ExtInitOk (ext : List (BitVec 64)) : Prop :=
  ext.length = 288 ∧ ext[0]? = some m6Magic

/-- Decision-rate non-interference inside `M6HdrExt`: words `1..7` untouched. -/
@[expose] def M6ExtW2bPres (ext ext' : List (BitVec 64)) : Prop :=
  ∀ k, 1 ≤ k → k < 8 → ext'[k]? = ext[k]?

/-- Combined M6 W2a extension frame relation (`M6ExtInitOk` + words `1..7` preserved). -/
@[expose] def M6ExtW2aRel (ext ext' : List (BitVec 64)) : Prop :=
  M6ExtInitOk ext → M6ExtInitOk ext' ∧ M6ExtW2bPres ext ext'

/-! ## 4. Option D Header Frame Relations & Convenience Projections -/

/-- Common header frame preserved by all `10` `Dense` functions (Option D `h'.cfg = h.cfg`
plus untouched length/cursor/DIMACS words). -/
structure DenseHdrFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  tmp_len : h'.tmp_len = h.tmp_len
  min_clr_len : h'.min_clr_len = h.min_clr_len
  extend_len : h'.extend_len = h.extend_len
  delayed_len : h'.delayed_len = h.delayed_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val

namespace DenseHdrFrame

theorem refl (h : FullHdr) : DenseHdrFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : DenseHdrFrame h₁ h₂) (h₂₃ : DenseHdrFrame h₂ h₃) : DenseHdrFrame h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars, h₂₃.tmp_len.trans h₁₂.tmp_len,
   h₂₃.min_clr_len.trans h₁₂.min_clr_len, h₂₃.extend_len.trans h₁₂.extend_len,
   h₂₃.delayed_len.trans h₁₂.delayed_len, h₂₃.d_cur.trans h₁₂.d_cur, h₂₃.d_val.trans h₁₂.d_val⟩

end DenseHdrFrame

/-- Dense propagation frame (`dense_propagate_literal`, `dense_propagate`, `dense_propagate_unit`,
`dense_flush_units`): preserves `DenseHdrFrame`, `arena_len`, `wlen`, `fuel`, `dense_mode`,
`watch_vec`, `watch_stk`, and `arenaClauseRefs`. -/
structure DensePropFrame (h h' : FullHdr) (vs vs' : ArrVals) : Prop where
  hdr : DenseHdrFrame h h'
  arena_len : h'.arena_len = h.arena_len
  first_reducible : h'.first_reducible = h.first_reducible
  wlen : h'.wlen = h.wlen
  fuel : h'.fuel = h.fuel
  dense_mode : h'.dense_mode = h.dense_mode
  watch_vec : vs'.watch_vec = vs.watch_vec
  watch_stk : vs'.watch_stk = vs.watch_stk
  arena_refs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
    arenaClauseRefs vs.arena h.arena_len.toNat
  arena_tail : ∀ idx, h.arena_len.toNat ≤ idx → vs'.arena[idx]? = vs.arena[idx]?

namespace DensePropFrame

theorem refl (h : FullHdr) (vs : ArrVals) : DensePropFrame h h vs vs :=
  ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem trans {h₁ h₂ h₃ : FullHdr} {vs₁ vs₂ vs₃ : ArrVals}
    (h₁₂ : DensePropFrame h₁ h₂ vs₁ vs₂) (h₂₃ : DensePropFrame h₂ h₃ vs₂ vs₃) :
    DensePropFrame h₁ h₃ vs₁ vs₃ :=
  ⟨h₁₂.hdr.trans h₂₃.hdr, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.first_reducible.trans h₁₂.first_reducible, h₂₃.wlen.trans h₁₂.wlen,
   h₂₃.fuel.trans h₁₂.fuel, h₂₃.dense_mode.trans h₁₂.dense_mode,
   h₂₃.watch_vec.trans h₁₂.watch_vec, h₂₃.watch_stk.trans h₁₂.watch_stk,
   h₂₃.arena_refs.trans h₁₂.arena_refs,
   fun idx hi => (h₂₃.arena_tail idx (h₁₂.arena_len ▸ hi)).trans (h₁₂.arena_tail idx hi)⟩

end DensePropFrame

/-- Dense flush-units frame (`kissat_dense_flush_units`): preserves `DenseHdrFrame`, `arena_len`,
`wlen`, `fuel`, `dense_mode`, and `arenaClauseRefs` (allows `watch_vec` / `watch_stk` stripping). -/
structure DenseFlushFrame (h h' : FullHdr) (vs vs' : ArrVals) : Prop where
  hdr : DenseHdrFrame h h'
  arena_len : h'.arena_len = h.arena_len
  first_reducible : h'.first_reducible = h.first_reducible
  wlen : h'.wlen = h.wlen
  fuel : h'.fuel = h.fuel
  dense_mode : h'.dense_mode = h.dense_mode
  arena_refs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
    arenaClauseRefs vs.arena h.arena_len.toNat

theorem DensePropFrame.toFlush {h h' : FullHdr} {vs vs' : ArrVals}
    (hp : DensePropFrame h h' vs vs') : DenseFlushFrame h h' vs vs' :=
  ⟨hp.hdr, hp.arena_len, hp.first_reducible, hp.wlen, hp.fuel, hp.dense_mode, hp.arena_refs⟩

/-- Project `OccCountOk` directly from `DenseHdrBounds`, `ArrLensOk`, and `WatchStackLayout`. -/
theorem occCountOk_of_layout {h : FullHdr} {wvec wstk : List (BitVec 32)} {lit : BitVec 32}
    (hb : DenseHdrBounds h) (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hwv : wvec.length = 4 * h.max_vars.toNat) (hws : wstk.length = h.wcap.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk) :
    OccCountOk wvec wstk lit := by
  have hmx := hb.max_vars_lt
  have hwc := hb.wcap_lt
  unfold dimacsBound at hmx hwc
  have hcv := hb.cur_vars_le
  have hwl := hb.wlen_le
  have hbd := hlay.bounds lit.toNat hlit
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem xor1_lt_two_mul {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have hdiv : (l ^^^ 1) / 2 = l / 2 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
    simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
    have h1 : Nat.testBit 1 (1 + k) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]; rfl
    simp [h1]
  omega

/-- Project `Level0WitnessInv` from `CoreWitnessInv` when `h.cur_level = 0#64`. -/
theorem CoreWitnessInv.toLevel0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) : Level0WitnessInv F0 F_cur h vs := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  refine
    { cur_level_zero := hl0
      ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_lvl_zero := fun l hl h1 => Nat.le_zero.mp (hcl0 ▸ hw.vals_lvl_le l hl h1)
      vals_level0_sound := fun l hl h1 =>
        hw.vals_level0_sound l hl h1 (Nat.le_zero.mp (hcl0 ▸ hw.vals_lvl_le l hl h1))
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 =>
        hw.vals_level0_rsn_none l hl h1 (Nat.le_zero.mp (hcl0 ▸ hw.vals_lvl_le l hl h1))
      srch_ok := hw.srch_ok }

/-- Lift `Level0WitnessInv` to `CoreWitnessInv` given
`(vs.frame_trail[0]?.getD 0#32).toNat ≤ h.trail_end.toNat`. -/
theorem Level0WitnessInv.toCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (hft0 : (vs.frame_trail[0]?.getD 0#32).toNat ≤ h.trail_end.toNat) :
    CoreWitnessInv F0 F_cur h vs := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hw.cur_level_zero]; rfl
  refine
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      cur_level_le := by omega
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := fun l hl h1 hpos => by
        have := hw.vals_lvl_zero l hl h1; omega
      vals_lvl_le := fun l hl h1 => by rw [hw.vals_lvl_zero l hl h1]; omega
      dec_earliest := fun _ j _ hj _ hpos => by
        have := hw.lvl_zero j hj; omega
      levels_inhabited := fun L h1 hle => by omega
      vals_level0_sound := fun l hl h1 _ => hw.vals_level0_sound l hl h1
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 _ => hw.vals_level0_rsn_none l hl h1
      frame_trail_lt := fun L hL => by
        have hLz : L = 0 := by omega
        subst hLz; simp
      frame_trail_mono := fun L1 L2 h12 hL2 => by
        have h1 : L1 = 0 := by omega
        have h2 : L2 = 0 := by omega
        subst h1 h2; exact Nat.le_refl _
      frame_trail_before_lt := fun L h1 hL => by omega
      reason_inv := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      srch_ok := hw.srch_ok }

/-- Lift `Level0WitnessInv` to `CoreWitnessInv` (no `frame_trail[0]` side condition: the
`CoreWitnessInv.frame_trail_{lt,mono}` fields are guarded at level `0`). -/
theorem Level0WitnessInv.toCore0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h vs := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hw.cur_level_zero]; rfl
  refine
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      cur_level_le := by omega
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := fun l hl h1 hpos => by
        have := hw.vals_lvl_zero l hl h1; omega
      vals_lvl_le := fun l hl h1 => by rw [hw.vals_lvl_zero l hl h1]; omega
      dec_earliest := fun _ j _ hj _ hpos => by
        have := hw.lvl_zero j hj; omega
      levels_inhabited := fun L h1 hle => by omega
      vals_level0_sound := fun l hl h1 _ => hw.vals_level0_sound l hl h1
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 _ => hw.vals_level0_rsn_none l hl h1
      frame_trail_lt := fun L hL => by
        have hLz : L = 0 := by omega
        subst hLz; simp
      frame_trail_mono := fun L1 L2 h12 hL2 => by
        have h1 : L1 = 0 := by omega
        have h2 : L2 = 0 := by omega
        subst h1 h2; exact Nat.le_refl _
      frame_trail_before_lt := fun L h1 hL => by omega
      reason_inv := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      srch_ok := hw.srch_ok }

end LeanQbe.T.Examples.Kissat.Spec.Dense
