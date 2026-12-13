/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_subsumes_clause` (`Spec.Vivify.kissat_vivify_subsumes_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`4` arrays) read-only specification of
`kissat_vivify_subsumes_clause(h, rcr, skip_fixed)`: checks whether arena clause `rcr` is subsumed
by marked literals (`lit_mark`) and, when `skip_fixed = true`, level-0 falsified literals
(`values`, `level`). -/
@[expose] def vivSubsumesClSpec : Spec [i64, i32, .bool] [.bool] :=
  fun (hp, rcr, skip_fixed, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h vivSubsumesClArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      VivValsDomain h.cur_vars.toNat vs.values ∧
      rcr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena rcr.toNat = false ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSubsumesClArrs vs ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true → ∀ l ∈ arenaClauseLits vs.arena rcr.toNat,
          l < 2 * h.cur_vars.toNat ∧
          (vs.lit_mark[l]?.getD 0#8 ≠ 0#8 ∨
            (skip_fixed = true ∧ vs.values[l]?.getD 0#8 = 0xFF#8 ∧
              (vs.level[l / 2]?.getD 0#32).toNat = 0))) →
        Q (ok, ()) m

theorem vivSubsumesClSpec_xfree : Spec.XFree vivSubsumesClSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
