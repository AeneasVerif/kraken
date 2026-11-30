/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Minimize.LegacySpec
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_sort_deduced_clause
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Shim for `kissat_sort_deduced_clause` (`Proof.Minimize.ShimSort`)

Proves `Proof.Minimize.Spec.sortTmpSpec.Le Spec.Minimize.kissatSortDeducedClauseSpec`,
establishing that the Wave 4A small-footprint `FrameCalc` specification
`kissatSortDeducedClauseSpec` is strictly at least as strong as the legacy `FullMem`
contract `Proof.Minimize.Spec.sortTmpSpec`.
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proof.Minimize

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open Kraken.Bedrock2.Test

/-- `Spec.Minimize.kissatSortDeducedClauseSpec` refines `Proof.Minimize.Spec.sortTmpSpec`. -/
public theorem sort_deduced_clause_legacy_le :
    Proof.Minimize.Spec.sortTmpSpec.Le Spec.Minimize.kissatSortDeducedClauseSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, ⟨⟩, R, rfl, hlen, ⟨htl_le, hlits⟩, hm, hQ⟩
  have hmv_lt : c.max_vars < 2 ^ 32 := by
    have := c.hmaxv
    unfold dimacsBound at this
    omega
  have htl_lt : s.core.tmp_len < 2 ^ 64 := by omega
  let h : FullHdr := toFullHdr c s
  have hmv_eq : h.max_vars.toNat = c.max_vars := by
    dsimp [h, toFullHdr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htl_eq : h.tmp_len.toNat = s.core.tmp_len := by
    dsimp [h, toFullHdr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl_lt]
  have hpre : SortDeducedPre h s.core.tmp s.core.lvl s.scratch.wsort :=
    { mv_lt := by rw [hmv_eq]; exact hmv_lt
      tlen_le := by rw [htl_eq, hmv_eq]; exact htl_le
      tmp_len := by rw [hmv_eq]; exact Nat.le_of_eq hlen.core_ok.tmp_len_arr.symm
      lvl_len := by rw [hmv_eq]; exact Nat.le_of_eq hlen.core_ok.lvl_len.symm
      wsort_len := by rw [hmv_eq]; exact Nat.le_of_eq hlen.scratch_ok.wsort_len.symm
      lits_lt := fun k hk1 hk2 => by
        rw [htl_eq] at hk2
        rw [hmv_eq]
        exact hlits k hk1 hk2 }
  legacy_open [.tmp, .lvl, .wsort] at hm
  refine ⟨h, s.core.tmp, s.core.lvl, s.scratch.wsort, (hole c s [.tmp, .lvl, .wsort] ⋆ R),
    hpre, ?_, ?_⟩
  · dsimp only [h, toFullHdr]; framecalc
  · intro tmp' wsort' m' hpost hm'
    let s' : FullState := ArrayField.tmp.set (ArrayField.wsort.set s wsort') tmp'
    have hs'_tmp : s'.core.tmp = tmp' := rfl
    have hs'_wsort : s'.scratch.wsort = wsort' := rfl
    have hs'_lvl : s'.core.lvl = s.core.lvl := rfl
    have hs'_tlen : s'.core.tmp_len = s.core.tmp_len := rfl
    have hlen' : s'.LengthsOk c :=
      LengthsOk.of_set hlen (fun a => by
        cases a <;>
          first
          | exact (hpost.tmp_len.trans hlen.core_ok.tmp_len_arr).trans
              hlen.core_ok.tmp_len_arr.symm
          | exact (hpost.wsort_len.trans hlen.scratch_ok.wsort_len).trans
              hlen.scratch_ok.wsort_len.symm
          | rfl)
    have hs'_post : Spec.SortTmpPost s s' :=
      { frame := rfl
        small_wsort_pres := fun hle => by
          rw [← htl_eq] at hle
          exact hs'_wsort.symm ▸ hpost.small_wsort_pres hle
        perm := by
          rw [hs'_tmp, ← htl_eq]; exact hpost.perm
        head_pres := fun hpos => by
          rw [← htl_eq] at hpos
          rw [hs'_tmp]; exact hpost.head_pres hpos
        fwd_mem := fun j hj1 hj2 => by
          rw [← htl_eq] at hj2
          simpa [hs'_tmp, htl_eq] using hpost.fwd_mem j hj1 hj2
        bwd_mem := fun i hi1 hi2 => by
          rw [← htl_eq] at hi2
          simpa [hs'_tmp, htl_eq] using hpost.bwd_mem i hi1 hi2
        levels_sorted := fun i j hi1 hij hj => by
          rw [← htl_eq] at hj
          rw [hs'_tmp]; exact hpost.levels_sorted i j hi1 hij hj }
    have hhole : hole c s' [.tmp, .lvl, .wsort] = hole c s [.tmp, .lvl, .wsort] := by
      dsimp only [s']
      rw [hole_set (as := [.tmp, .lvl, .wsort]) (a := .tmp) (by decide) tmp',
          hole_set (as := [.tmp, .lvl, .wsort]) (a := .wsort) (by decide) wsort']
    refine hQ () s' m' hlen' hs'_post ?_
    have hm'_norm : (Eq ((toFullHdr c s').At c.hdr) ⋆ array (t := i32) c.pTmp s'.core.tmp ⋆
        (array (t := i32) c.pLevel s'.core.lvl ⋆
        (array (t := i32) c.pWsort s'.scratch.wsort ⋆
          (hole c s' [.tmp, .lvl, .wsort] ⋆ R)))) m' := by
      have hhdr' : toFullHdr c s' = h := rfl
      rw [hhole, hs'_tmp, hs'_wsort, hs'_lvl, hhdr']
      dsimp only [h, toFullHdr] at hm' ⊢
      framecalc
    legacy_close [.tmp, .lvl, .wsort] (s := s') at hm'_norm

end LeanQbe.T.Examples.Kissat.Proof.Minimize
