/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_match_large` (`Spec.Factor.kissat_factor_match_large`)

Small-footprint `2`-array read-only contract for `kissat_factor_match_large(h, cur_cr, next_lit,
d_ref)` (`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `2`-array (`lit_mark`, `arena`) read-only contract for
`kissat_factor_match_large(h, cur_cr, next_lit, d_ref)`. -/
@[expose] def factorMatchLargeSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, cur_cr, next_lit, d_ref, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (res : List Nat)
      (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h factorMatchLargeArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      cur_cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cur_cr.toNat = false ∧
      d_ref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      res.Nodup ∧ (∀ l ∈ res, l < 2 * h.cur_vars.toNat) ∧
      arenaClauseSize vs.arena cur_cr.toNat = res.length + 1 ∧
      (∀ l < 2 * h.cur_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) ≠ 0#8 → l ∈ res) ∧
      (Eq (h.At hp) ⋆ ArrSet h factorMatchLargeArrs vs ⋆ R) m ∧
      (∀ r : Bool,
        (r = true →
          arenaClauseGarb vs.arena d_ref.toNat = false ∧
          (vs.arena[d_ref.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32 ∧
          arenaClauseSize vs.arena d_ref.toNat = arenaClauseSize vs.arena cur_cr.toNat ∧
          next_lit.toNat ∈ arenaClauseLits vs.arena d_ref.toNat ∧
          (arenaClauseLits vs.arena d_ref.toNat).Perm (next_lit.toNat :: res) ∧
          res.Perm ((arenaClauseLits vs.arena d_ref.toNat).filter (· != next_lit.toNat)) ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause (next_lit.toNat :: res))) →
        Q (r, ()) m)

end LeanQbe.T.Examples.Kissat.Spec.Factor
