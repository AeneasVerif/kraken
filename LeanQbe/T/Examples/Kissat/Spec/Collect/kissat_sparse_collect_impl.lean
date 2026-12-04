/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_sparse_collect_impl` (`Spec.Collect.kissat_sparse_collect_impl`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `13`-array contract for `kissat_sparse_collect_impl(h)`. -/
@[expose] def sparseCollectImplSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h sparseCollectArrs vs ∧
      (∃ dm0 oom0 : BitVec 64, (0 < h.cur_level.toNat → dm0 = 0#64 ∧ oom0 = h.oom) ∧
        CoreWitnessInv F0 F_cur ((h.set_dense_mode dm0).set_oom oom0) vs) ∧
      (0 < h.cur_level.toNat → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (0 < h.cur_level.toNat → CollectReasonsMarked h vs) ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m ∧
      ∀ (r unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := sparseCollectHdr h unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom'
        DenseHdrBounds h' →
        ArrLensOk h' sparseCollectArrs vs' →
        (∀ a, a ∉ sparseCollectArrs → vs' a = vs a) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h.trail_end.toNat ≤ te'.toNat →
        (r = 0#64 ∨ r = 1#64 → oom' = 0#64) →
        (0 < h.cur_level.toNat →
          r ≠ 1#64 ∧ r ≠ 2#64 ∧ vs'.values = vs.values ∧ vs'.level = vs.level ∧
          vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧ te' = h.trail_end ∧
          unfl' = h.unflushed) →
        (r = 1#64 → h.cur_level = 0#64 ∧ h.trail_end.toNat < te'.toNat) →
        (r = 2#64 → h.cur_level = 0#64 ∧ F0.Unsat) →
        (r = 3#64 → oom' ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Collect
