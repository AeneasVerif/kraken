/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_commit` (`Spec.Factor.kissat_factor_commit`)

Small-footprint `25`-array contract for `kissat_factor_commit(h, best_k)` (`0` `Proof.*`
imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `25`-array (`factorCommitArrs`) contract for
`kissat_factor_commit(h, best_k)`: either aborts cleanly preserving solver soundness or introduces
a fresh BVA variable, emits new `[2*fv, f_i]` / `[2*fv+1, C \ {flit}]` clauses, compacts
rows `0..best_k`, deletes old binaries, unwatches old large clauses, and establishes
`FactorBvaCommittedOk`. -/
@[expose] def factorCommitSpec : Spec [i64, i32] [.bool] :=
  fun (hp, best_k, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (bump : Nat)
      (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorCommitArrs vs ∧
      FactorWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      MrkZero h vs ∧
      h.dense_mode ≠ 0#64 ∧
      1 ≤ best_k.toNat ∧ best_k.toNat < factorStepsCap h.scratch_cap.toNat ∧
      FactorBvaMatrixInv F_cur h vs (best_k.toNat + 1) bump ∧
      FactorBvaLayout h vs (best_k.toNat + 1) ∧
      h.res_sz = BitVec.ofNat 64 best_k.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool)
        (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
          rsz' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := factorCommitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl'
          qf' ql' inc' oom' bva' rsz'
        FactorHdrBounds h' →
        ArrLensOk h' factorCommitArrs vs' →
        (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        MrkZero h' vs' →
        h'.dense_mode ≠ 0#64 →
        h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (ok = true →
          h'.cur_vars.toNat = h.cur_vars.toNat + 1 ∧
          FactorBvaCommittedOk h' vs' best_k.toNat) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Factor
