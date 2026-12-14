/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_down
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_connect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_scan_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_pick_candidate
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_commit
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_try_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_update_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Factor` (`Spec.Factor`)

Coalesced specification module defining `Factor` contracts and `specs` matching `Src.Factor.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Arena

/-- Canonical pure contract for `kissat_factor_clause_lines(n)`. -/
@[expose] def factorClauseLinesSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    Q (factorClauseLines n, ()) m

/-- Small-footprint `1`-array (`watch_vec`) read-only contract for
`kissat_factor_count_literal_degree(h, lit)`. -/
@[expose] def factorCountLitDegSpec : Spec [i64, i32] [i32] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      ArrLensOk h factorCountDegArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h factorCountDegArrs vs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (watchSize vs.watch_vec lit.toNat), ()) m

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

/-- Canonical `14`-function specification table for `Src.Factor.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_factor_steps_cap", [i64], [i32], factorStepsCapSpec, true⟩
  , ⟨"kissat_factor_clause_lines", [i64], [i64], factorClauseLinesSpec, true⟩
  , ⟨"kissat_factor_heap_up", [i64, i64, i64, i32], [], factorHeapUpSpec, true⟩
  , ⟨"kissat_factor_heap_down", [i64, i64, i64, i32, i32], [], factorHeapDownSpec, true⟩
  , ⟨"kissat_factor_count_literal_degree", [i64, i32], [i32], factorCountLitDegSpec, true⟩
  , ⟨"kissat_factor_connect_clauses", [i64], [], factorConnectClausesSpec, true⟩
  , ⟨"kissat_factor_match_large", [i64, i32, i32, i32], [.bool], factorMatchLargeSpec, true⟩
  , ⟨"kissat_factor_scan_candidates", [i64, i32, i32, i64], [i32],
      factorScanCandidatesSpec, true⟩
  , ⟨"kissat_factor_pick_candidate", [i64, i32, i32], [i32], factorPickCandidateSpec, true⟩
  , ⟨"kissat_factor_filter_row", [i64, i32, i32, i32, i32, i32], [i32],
      factorFilterRowSpec, true⟩
  , ⟨"kissat_factor_commit", [i64, i32], [.bool], factorCommitSpec, true⟩
  , ⟨"kissat_factor_try_literal", [i64, i32, i64], [.bool], factorTryLiteralSpec, true⟩
  , ⟨"kissat_factor_update_literal", [i64, i64, i64, i64, i64, i64], [i32],
      factorUpdateLiteralSpec, true⟩
  , ⟨"kissat_factor", [i64, i64], [i64], factorSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Factor
