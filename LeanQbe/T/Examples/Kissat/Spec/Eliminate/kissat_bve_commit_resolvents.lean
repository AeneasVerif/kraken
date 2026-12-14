/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_bve_commit_resolvents`
(`Spec.Eliminate.kissat_bve_commit_resolvents`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Small-footprint `ArrSet` (`23` arrays) specification of
`kissat_bve_commit_resolvents(h, r_off, r_end)`: commits serialized entailed resolvents in
`scratch_buf[r_off ..< r_end)` (filtering against level-0 `values` via `tmp_lits`) as empty
(`20`), unit, binary, or newly allocated arena clauses with dense watches and BVE heap updates,
returning `1#64` (ok), `2#64` (OOM), or `20#64` (`F0.Unsat`). -/
@[expose] def bveCommitResolventsSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, r_off, r_end, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ 1060 ≤ h.scratch_cap.toNat ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h bveCommitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      r_off.toNat ≤ r_end.toNat ∧ r_end.toNat ≤ h.scratch_cap.toNat ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      ResBufOk F_cur h.cur_vars.toNat vs.scratch_buf r_end.toNat r_off.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveCommitArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveCommitFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' bveCommitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        vs'.scratch_buf = vs.scratch_buf →
        (∀ cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' bveCommitArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem bveCommitResolventsSpec_xfree : Spec.XFree bveCommitResolventsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
