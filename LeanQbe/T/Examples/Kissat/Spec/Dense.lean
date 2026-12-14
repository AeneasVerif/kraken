/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Dense` (`Spec.Dense`)

Coalesced specification module defining `Dense` contracts and `specs` matching
`Src.Dense.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dense

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref

/-- Small-footprint M6 + `ArrSet` (`21` arrays) specification of
`kissat_enter_dense_mode_extended(h, connect_large)`. -/
@[expose] def enterDenseModeExtendedSpec : Spec [i64, .bool] [.bool] :=
  fun (hp, _connect_large, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) →
        (ok = false → h'.dense_mode = 0#64) →
        (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint M6 + `ArrSet` (`14` arrays) specification of `kissat_resume_sparse_nosort(h)`:
rebuilds sparse 2WL watches from level-0 dense occurrence lists and propagates to fixpoint. -/
@[expose] def resumeSparseNosortSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h resumeSparseArrs vs ∧
      (∃ F_cur, Level0WitnessInv F0 F_cur h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h resumeSparseArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' resumeSparseArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.dense_mode = 0#64 →
        (r ≠ 20#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' resumeSparseArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`10` arrays) specification of `kissat_dense_propagate(h)`:
drains pending level-0 trail assignments in dense mode while framing all scratch buffers. -/
@[expose] def densePropagateSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h densePropArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DensePropFrame h h' vs vs' → DenseHdrBounds h' →
        ArrLensOk h' densePropArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        (ok = true ↔ h'.inconsistent = 0#64) →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint read-only specification of `kissat_count_occurrences(h, lit, cap)`.
Footprint: `FullHdr` + `watch_vec` + `watch_stk` (`2` arrays). -/
@[expose] def countOccurrencesSpec : Spec [i64, i32, i64] [i64] :=
  fun (hp, lit, _cap, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      OccCountOk wvec wstk lit ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

/-- Small-footprint M6 + `ArrSet` (`25` arrays) specification of
`kissat_enter_dense_mode_opts(h, connect_large, flush_bins)`. -/
@[expose] def enterDenseModeOptsSpec : Spec [i64, .bool, .bool] [.bool] :=
  fun (hp, _connect_large, _flush_bins, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) →
        (ok = false → h'.dense_mode = 0#64) →
        (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint M6 + `ArrSet` (`25` arrays) specification of `kissat_enter_dense_mode_cong(h)`
(thin wrapper calling `kissat_enter_dense_mode_opts(h, false, true)`). -/
@[expose] def enterDenseModeCongSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) →
        (ok = false → h'.dense_mode = 0#64) →
        (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint M6 + `ArrSet` (`21` arrays) specification of `kissat_enter_dense_mode(h)`
(thin wrapper calling `kissat_enter_dense_mode_extended(h, true)`). -/
@[expose] def enterDenseModeSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) →
        (ok = false → h'.dense_mode = 0#64) →
        (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint M6 + `ArrSet` (`14` arrays) specification of `kissat_resume_sparse_mode(h)`:
rebuilds sparse 2WL watches and sorts binary watches on normal completion (`r = 1`). -/
@[expose] def resumeSparseModeSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h resumeSparseArrs vs ∧
      (∃ F_cur, Level0WitnessInv F0 F_cur h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h resumeSparseArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' resumeSparseArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.dense_mode = 0#64 →
        (r ≠ 20#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' resumeSparseArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`10` arrays) specification of
`kissat_dense_propagate_literal(h, lit)`: level-0 dense unit propagation for one literal. -/
@[expose] def densePropagateLiteralSpec : Spec [i64, i32] [.bool] :=
  fun (hp, _lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h densePropArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DensePropFrame h h' vs vs' → DenseHdrBounds h' →
        ArrLensOk h' densePropArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.propagated = h.propagated →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (ok = true → h'.inconsistent = h.inconsistent) →
        (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `ArrSet` (`17` arrays) specification of `kissat_dense_flush_units(h)`:
flushes all pending level-0 trail units in dense mode while framing BVE/forward scratch. -/
@[expose] def denseFlushUnitsSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h denseUnitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h denseUnitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseFlushFrame h h' vs vs' → DenseHdrBounds h' →
        ArrLensOk h' denseUnitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level = 0#64 →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `3`-array specification of `kissat_forward_mark_removed_clause(h, cref)`:
for a live irredundant clause at `cref`, sets `FL_ELIM_C` (`0x10`) on unassigned variable
flags in `flags` while leaving all other flag bits and all other arrays/header words
unchanged. -/
@[expose] def forwardMarkRemovedClauseSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (ar : List (BitVec 32)) (vals : List (BitVec 8)) (fl : List (BitVec 32))
      (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ar.length = h.arena_cap.toNat ∧
      vals.length = 2 * h.max_vars.toNat ∧
      fl.length = h.max_vars.toNat ∧
      cref.toNat + 2 < ar.length ∧
      ((ar[cref.toNat]?.getD 0#32 &&& 0x00480000#32) = 0#32 →
        cref.toNat + 3 + (ar[cref.toNat + 2]?.getD 0#32).toNat ≤ h.arena_len.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.flags fl ⋆ R) m ∧
      ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
        fl'.length = fl.length →
        (∀ v < h.max_vars.toNat,
          (fl'[v]?.getD 0#32 &&& ~~~0x00000010#32) = (fl[v]?.getD 0#32 &&& ~~~0x00000010#32)) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.flags fl' ⋆ R) m' →
        Q () m'

/-- Canonical `SpecEntry` table matching `Src.Dense.fns` 1-to-1 (`11` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_count_occurrences", [i64, i32, i64], [i64], countOccurrencesSpec, true⟩
  , ⟨"kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool],
      enterDenseModeOptsSpec, true⟩
  , ⟨"kissat_enter_dense_mode_extended", [i64, .bool], [.bool],
      enterDenseModeExtendedSpec, true⟩
  , ⟨"kissat_enter_dense_mode_cong", [i64], [.bool], enterDenseModeCongSpec, true⟩
  , ⟨"kissat_enter_dense_mode", [i64], [.bool], enterDenseModeSpec, true⟩
  , ⟨"kissat_resume_sparse_nosort", [i64], [i64], resumeSparseNosortSpec, true⟩
  , ⟨"kissat_resume_sparse_mode", [i64], [i64], resumeSparseModeSpec, true⟩
  , ⟨"kissat_dense_propagate_literal", [i64, i32], [.bool], densePropagateLiteralSpec, true⟩
  , ⟨"kissat_dense_propagate", [i64], [.bool], densePropagateSpec, true⟩
  , ⟨"kissat_dense_flush_units", [i64], [.bool], denseFlushUnitsSpec, true⟩
  , ⟨"kissat_forward_mark_removed_clause", [i64, i32], [],
      forwardMarkRemovedClauseSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Dense
