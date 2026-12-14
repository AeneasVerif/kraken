/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce.Base

/-!
# Specification of `kissat_on_the_fly_subsume` (`Spec.Deduce.kissat_on_the_fly_subsume`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Deduce

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-- Small-footprint `1`-array specification of
`kissat_on_the_fly_subsume(h, new_confl, old_ctype, old_cref, to_bin)`. -/
@[expose] def otfsSubsumeSpec : Spec [i64, i32, i64, i64, .bool] [] :=
  fun (hp, new_confl, old_ctype, old_cref, to_bin, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
      (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      OtfsSubsumeOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
      (old_ctype = 2#64 → old_cref ≠ 0xFFFFFFFF#64 →
        old_cref.toNat ∈ arenaClauseRefs h vs.arena ∧
        (to_bin = false → new_confl.toNat ∈ arenaClauseRefs h vs.arena) ∧
        ∀ idx < h.trail_end.toNat,
          let v := (vs.trail[idx]?.getD 0#32).toNat / 2
          let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
          (idx < cut ∨ (vs.level[v]?.getD 0#32).toNat < h.cur_level.toNat) →
          rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ old_cref.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h otfsSubsumeArrs vs ⋆ R) m ∧
      ∀ (arena' : List (BitVec 32)) (ag' ni' nr' : BitVec 64) (m' : Mem 64),
        let h' := otfsSubsumeHdr h ag' nr' ni'
        let vs' := { vs with arena := arena' }
        OtfsSubsumeOk h' vs' → DeduceCutCoreInvW F0 F_cur cut h' vs' →
        arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
        (∀ r ∈ arenaClauseRefs h vs.arena,
          arenaClauseLits arena' r = arenaClauseLits vs.arena r ∧
          ((old_ctype = 2#64 → r ≠ old_cref.toNat) →
            arenaClauseGarb arena' r = arenaClauseGarb vs.arena r)) →
        (Eq (h'.At hp) ⋆ ArrSet h' otfsSubsumeArrs vs' ⋆ R) m' → Q () m'

theorem otfsSubsumeSpec_xfree : Spec.XFree otfsSubsumeSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Deduce
