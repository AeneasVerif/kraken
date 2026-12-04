/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpCore
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpXor0
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpXor1
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpBin0
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpBin1
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpExtractFid
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpExtractFidA
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpExtractFid1
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpMatch
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpMatch1
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpEnqVar
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpEvalGate
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpWorklist1
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpSubsume0
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpFwdSubsume
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sift
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sort
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_bsearch_u64
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpIte0b
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpIte1
import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpDense
import LeanQbe.T.Examples.Kissat.Proof.Congruence.Shim

/-! # Canonical Segment Certificate for `Kissat.Src.Congruence` (`32` C0 fns) -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Kissat.Proof.Congruence
open LeanQbe.T LeanQbe.T.Examples.Kissat.Src.Congruence
  LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
private theorem impl_le {Γ : Env} {nm : Sym} {as rs : List Ty} {b : Func as rs}
    {S S' : Spec as rs} (hle : S.Le S')
    (hwp : ∀ a m Q X, S' a m Q X → Func.wp Γ b a m Q X) :
    SpecEntry.Impl Γ ⟨nm, as, rs, b⟩ ⟨nm, as, rs, S, true⟩ :=
  SpecEntry.Impl.of fun a m Q X h => hwp a m Q X (hle a m Q X h)

public section

/-- Canonical segment certificate for `LeanQbe.T.Examples.Kissat.Src.Congruence` (`32` fns). -/
theorem cert : SegCert Spec.deps Src.Congruence.fns Spec.specs := by
  intro Γ hdeps hrows
  have hArena : Γ.Sat Arena.Spec.specs := hdeps.left.left.left.left
  have hClause : Γ.Sat Clause.Spec.specs := hdeps.left.left.left.right
  have hWatch : Γ.Sat Watch.Spec.specs := hdeps.left.right
  have hDenseProp := Dense.Spec.has_kissat_dense_propagate hdeps.right
  have hNext := Arena.Spec.has_kissat_arena_next hArena
  have hAddBin := Clause.Spec.has_kissat_new_binary_clause hClause
  have hAddUnit := Clause.Spec.has_kissat_assign_unit hClause
  have hSort : Γ.Has "kissat_sort_u32" Proof.Spec.fullSortU32Spec := Env.Sat.has
    hdeps.left.left.right (List.getElem_mem (l := Limits.Spec.specs) (n := 7) (by decide))
    Limits.Spec.fullSortU32Spec_xfree
  have hHasBin := Watch.Spec.has_kissat_has_binary hWatch
  have hWatchPush := Watch.Spec.has_kissat_push_watch hWatch
  have hFind := has_kissat_congruence_find hrows
  have hMerge := has_kissat_congruence_merge hrows
  have hMark := has_kissat_congruence_mark_trail hrows
  have hUnit := has_kissat_congruence_unit_fold hrows
  have hEquiv := has_kissat_congruence_equiv_fold hrows
  have hEmitXor := has_kissat_congruence_emit_xor hrows
  have hHasClK := has_kissat_congruence_has_clause_k hrows
  have hEmitXor4 := has_kissat_congruence_emit_xor4 hrows
  have hExtractXorK := has_kissat_congruence_extract_xor_k hrows
  have hTryXorIte := has_kissat_congruence_try_xor_ite hrows
  have hCountBins := has_kissat_congruence_count_binaries hrows
  have hEb := has_kissat_congruence_match_binary hrows
  have hBin := has_kissat_congruence_extract_binaries hrows
  have hUnits := has_kissat_congruence_find_units_equivs hrows
  have hExtAnd := has_kissat_congruence_extract_and_clause hrows
  have hFid := has_kissat_congruence_extract_gates hrows
  have hAndMatch := has_kissat_congruence_match_and hrows
  have hXorMatch := has_kissat_congruence_match_xor hrows
  have hEnq := has_kissat_congruence_enqueue_var hrows
  have hEval := has_kissat_congruence_eval_gate hrows
  have hWkl := has_kissat_congruence_worklist hrows
  have hSiftPairs := has_kissat_congruence_sift_pairs hrows
  have hSortPairs := has_kissat_congruence_sort_pairs hrows
  have hFwd := has_kissat_congruence_forward_subsume hrows
  have hU64Sift := has_kissat_congruence_u64_sift hrows
  have hU64Sort := has_kissat_congruence_u64_sort hrows
  have hBs := has_kissat_congruence_bsearch_u64 hrows
  have hCopy := has_kissat_congruence_copy_condbin hrows
  have hExtCe := has_kissat_congruence_extract_condeq hrows
  have hMergeCe := has_kissat_congruence_merge_condeq hrows
  have hIte := has_kissat_congruence_extract_ites hrows
  exact
    ⟨ SpecEntry.Impl.of (kissat_congruence_find_wp Γ)
    , SpecEntry.Impl.of (kissat_congruence_merge_wp Γ hFind hAddBin)
    , SpecEntry.Impl.of (kissat_congruence_mark_trail_wp Γ hFind)
    , SpecEntry.Impl.of (kissat_congruence_unit_fold_wp Γ hAddUnit hDenseProp hMark)
    , SpecEntry.Impl.of (kissat_congruence_equiv_fold_wp Γ hFind hMerge hUnit hAddUnit hMark)
    , SpecEntry.Impl.of (kissat_congruence_emit_xor_wp Γ)
    , SpecEntry.Impl.of (kissat_congruence_has_clause_k_wp Γ)
    , SpecEntry.Impl.of (kissat_congruence_emit_xor4_wp Γ)
    , SpecEntry.Impl.of (kissat_congruence_extract_xor_k_wp Γ hHasClK hEmitXor4 hSort)
    , SpecEntry.Impl.of (kissat_congruence_try_xor_ite_wp Γ hHasClK hEmitXor)
    , SpecEntry.Impl.of (kissat_congruence_count_binaries_wp Γ)
    , SpecEntry.Impl.of (kissat_congruence_match_binary_wp Γ hHasBin)
    , SpecEntry.Impl.of (kissat_congruence_extract_binaries_wp Γ hCountBins hNext hEb hHasBin
        hAddBin)
    , SpecEntry.Impl.of (kissat_congruence_find_units_equivs_wp Γ hAddUnit hUnit hEquiv)
    , SpecEntry.Impl.of (kissat_congruence_extract_and_clause_wp (Γ := Γ))
    , SpecEntry.Impl.of
        (kissat_congruence_extract_gates_wp hNext hCountBins hExtAnd hTryXorIte hExtractXorK)
    , SpecEntry.Impl.of (kissat_congruence_match_and_wp hFind)
    , SpecEntry.Impl.of (kissat_congruence_match_xor_wp hFind hSort)
    , SpecEntry.Impl.of (kissat_congruence_enqueue_var_wp Γ)
    , SpecEntry.Impl.of
        (kissat_congruence_eval_gate_wp Γ hSort hFind hUnit hEquiv hAndMatch hXorMatch hEnq hAddBin
          hDenseProp)
    , SpecEntry.Impl.of (kissat_congruence_worklist_wp Γ hFind hEval)
    , SpecEntry.Impl.of (kissat_congruence_sift_pairs_wp Γ)
    , SpecEntry.Impl.of (kissat_congruence_sort_pairs_wp Γ hSiftPairs)
    , SpecEntry.Impl.of (kissat_congruence_forward_subsume_wp Γ hNext hAddUnit hFind hSortPairs
        hWatchPush hDenseProp)
    , impl_le Shim.congU64Sift_legacy_le (Proofs.Congruence.kissat_congruence_u64_sift_wp Γ)
    , impl_le Shim.congU64Sort_legacy_le (Proofs.Congruence.kissat_congruence_u64_sort_wp Γ
        (hU64Sift.of_le Shim.congU64Sift_new_to_legacy))
    , impl_le Shim.congBsearchU64_legacy_le (Proofs.Congruence.kissat_congruence_bsearch_u64_wp Γ)
    , SpecEntry.Impl.of (kissat_congruence_copy_condbin_wp Γ hU64Sort)
    , SpecEntry.Impl.of (kissat_congruence_extract_condeq_wp Γ hBs hU64Sort)
    , SpecEntry.Impl.of (kissat_congruence_merge_condeq_wp Γ)
    , SpecEntry.Impl.of (kissat_congruence_extract_ites_wp Γ hCopy hExtCe hMergeCe hNext
        hWatchPush)
    , SpecEntry.Impl.of (kissat_congruence_wp Γ hBin hUnits hIte hFid hWkl hFwd hDenseProp
        hNext hWatchPush (Watch.Spec.has_kissat_defrag_vectors hWatch))
    , trivial
    ⟩

end
end LeanQbe.T.Examples.Kissat.Proof.Congruence
