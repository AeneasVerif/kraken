/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_merge
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_mark_trail
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_emit_xor
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_has_clause_k
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_emit_xor4
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_xor_k
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_try_xor_ite
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_count_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_binary
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sift_lex_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sort_lex_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find_units_equivs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_and_clause
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_and
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_xor
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_ht_remove
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_extract
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_merge
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sift_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sort_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sift
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sort
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_bsearch_u64
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_copy_condbin
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_condeq
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_merge_condeq
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_ites
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_cong_save_clear_bins
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_cong_restore_bins
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_sort_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Spec.Congruence` `XFree` Witnesses & Callee Transport Helpers (`Proofs.Congruence.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. All `39` `Spec.XFree` Witnesses -/

public theorem congFindSpec_xfree : Spec.XFree congFindSpec := by xfree
public theorem congMergeSpec_xfree : Spec.XFree congMergeSpec := by xfree
public theorem congMarkTrailSpec_xfree : Spec.XFree congMarkTrailSpec := by xfree
public theorem congUnitFoldSpec_xfree : Spec.XFree congUnitFoldSpec := by xfree
public theorem congEnqVarSpec_xfree : Spec.XFree congEnqVarSpec := by xfree
public theorem congEquivFoldSpec_xfree : Spec.XFree congEquivFoldSpec := by xfree
public theorem congEvalEquivSpec_xfree : Spec.XFree congEvalEquivSpec := by xfree
public theorem congEmitXorSpec_xfree : Spec.XFree congEmitXorSpec := by xfree
public theorem congHasClauseKSpec_xfree : Spec.XFree congHasClauseKSpec := by xfree
public theorem congEmitXor4Spec_xfree : Spec.XFree congEmitXor4Spec := by xfree
public theorem congExtractXorKSpec_xfree : Spec.XFree congExtractXorKSpec := by xfree
public theorem congTryXorIteSpec_xfree : Spec.XFree congTryXorIteSpec := by xfree
public theorem congCountBinsSpec_xfree : Spec.XFree congCountBinsSpec := by xfree
public theorem congMatchBinarySpec_xfree : Spec.XFree congMatchBinarySpec := by xfree
public theorem congSiftLexPairsSpec_xfree : Spec.XFree congSiftLexPairsSpec := by xfree
public theorem congSortLexPairsSpec_xfree : Spec.XFree congSortLexPairsSpec := by xfree
public theorem congExtractBinariesSpec_xfree : Spec.XFree congExtractBinariesSpec := by xfree
public theorem congFindUnitsEquivsSpec_xfree : Spec.XFree congFindUnitsEquivsSpec := by xfree
public theorem congExtractAndClauseSpec_xfree : Spec.XFree congExtractAndClauseSpec := by xfree
public theorem congExtractGatesSpec_xfree : Spec.XFree congExtractGatesSpec := by xfree
public theorem congMatchAndSpec_xfree : Spec.XFree congMatchAndSpec := by xfree
public theorem congMatchXorSpec_xfree : Spec.XFree congMatchXorSpec := by xfree
public theorem congHtRemoveSpec_xfree : Spec.XFree congHtRemoveSpec := by xfree
public theorem congEvalGateSpec_xfree : Spec.XFree congEvalGateSpec := by xfree
public theorem congWorklistExtractSpec_xfree : Spec.XFree congWorklistExtractSpec := by xfree
public theorem congWorklistMergeSpec_xfree : Spec.XFree congWorklistMergeSpec := by xfree
public theorem congSiftPairsSpec_xfree : Spec.XFree congSiftPairsSpec := by xfree
public theorem congSortPairsSpec_xfree : Spec.XFree congSortPairsSpec := by xfree
public theorem congFwdSubsumeSpec_xfree : Spec.XFree congFwdSubsumeSpec := by xfree
public theorem congU64SiftSpec_xfree : Spec.XFree congU64SiftSpec := by xfree
public theorem congU64SortSpec_xfree : Spec.XFree congU64SortSpec := by xfree
public theorem congBsearchU64Spec_xfree : Spec.XFree congBsearchU64Spec := by xfree
public theorem congCopyCondbinSpec_xfree : Spec.XFree congCopyCondbinSpec := by xfree
public theorem congExtractCondeqSpec_xfree : Spec.XFree congExtractCondeqSpec := by xfree
public theorem congMergeCondeqSpec_xfree : Spec.XFree congMergeCondeqSpec := by xfree
public theorem congExtractItesSpec_xfree : Spec.XFree congExtractItesSpec := by xfree
public theorem congSaveClearBinsSpec_xfree : Spec.XFree congSaveClearBinsSpec := by xfree
public theorem congRestoreBinsSpec_xfree : Spec.XFree congRestoreBinsSpec := by xfree
public theorem congDenseSpec_xfree : Spec.XFree congDenseSpec := by xfree

/-! ## 2. Callee Invariant & Postcondition Bridges (`AddBin`, `AssignUnit`, `DenseProp`, `Watch`) -/

public theorem cg_watchHdrBounds_of_denseHdr {h : FullHdr} (hb : DenseHdrBounds h) :
    WatchHdrBounds h :=
  { max_vars_lt := hb.max_vars_lt
    wcap_lt := hb.wcap_lt
    cur_vars_le := hb.cur_vars_le
    wlen_le := hb.wlen_le }

public theorem cg_addBinOk_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h) (hl : ArrLensOk h addBinArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64) :
    AddBinOk F0 F_cur h vs := by
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hwt := hw.watches
    unfold ModeWatchesInv at hwt; split at hwt <;> exact hwt.layout
  exact
    { max_vars_lt := hb.max_vars_lt
      wcap_lt := hb.wcap_lt
      cur_vars_le := hb.cur_vars_le
      wlen_le := hb.wlen_le
      trail_end_le := hb.trail_end_le
      propagated_le := hb.propagated_le
      cur_level_zero := hl0
      arr_lens := hl
      trail_ok := coreWitnessInv_to_clauseTrailOk hw
      layout := hlay }

public theorem cg_assignUnitOk_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h) (hl : ArrLensOk h assignUnitArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) : AssignUnitOk F0 F_cur h vs :=
  { max_vars_lt := hb.max_vars_lt
    cur_vars_le := hb.cur_vars_le
    trail_end_le := hb.trail_end_le
    propagated_le := hb.propagated_le
    cur_level_lt := h.cur_level.isLt
    arr_lens := hl
    trail_ok := coreWitnessInv_to_clauseTrailOk hw }

public theorem cg_modeWatchesInv_of_watchBinExtend {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hdm : h'.dense_mode = h.dense_mode) (har' : vs'.arena = vs.arena)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk)
    (hext : WatchBinExtendOk F_cur h vs vs') :
    ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      vs'.arena vs'.watch_vec vs'.watch_stk := by
  rw [hcv, hal, hdm, har']
  exact modeWatchesInv_of_bin_extend hwt (hcv ▸ hlay') hext

public theorem cg_coreWitnessInv_of_denseProp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw0 : CoreWitnessInv F0 F_cur h vs) (_hfr : DensePropFrame h h' vs vs')
    (hw' : Level0WitnessInv F0 F_cur h' vs') (hft' : vs'.frame_trail = vs.frame_trail)
    (hte : h.trail_end.toNat ≤ h'.trail_end.toNat) :
    CoreWitnessInv F0 F_cur h' vs' := by
  have hft0 : (vs'.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat := by
    rw [hft']
    have := hw0.frame_trail_lt 0 (Nat.zero_le _)
    omega
  exact Level0WitnessInv.toCore hw' hft0

public theorem cg_congDenseCore_of_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hd : CongDenseCore F0 F_cur h vs)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hpr : h'.propagated ≤ h'.trail_end) (hte : h'.trail_end ≤ h'.cur_vars)
    (har' : vs'.arena = vs.arena) (hwv' : vs'.watch_vec = vs.watch_vec)
    (hws' : vs'.watch_stk = vs.watch_stk)
    (htr : ClauseTrailOk F0 F_cur h' vs') (hcl0 : h'.cur_level = 0#64) :
    CongDenseCore F0 F_cur h' vs' := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hb' : DenseHdrBounds h' :=
    { max_vars_lt := hmv ▸ hd.bounds.max_vars_lt
      arena_cap_lt := hac ▸ hd.bounds.arena_cap_lt
      wcap_lt := hwc ▸ hd.bounds.wcap_lt
      cur_vars_le := by rw [hcv, hmv]; exact hd.bounds.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hd.bounds.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hd.bounds.wlen_le
      trail_end_le := hte
      propagated_le := hpr }
  have har_inv : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena := by
    rw [hcv, hal, har']; exact hd.witness.arena
  have hwat_inv : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [hcv, hal, hwl, hdm, har', hwv', hws']; exact hd.witness.watches
  exact
    { bounds := hb'
      caps := cg_congCapBounds_of_cfgEq hd.caps hcfg
      witness := coreWitnessInv_of_clauseTrailOk_lvl0 htr hcl0 har_inv hwat_inv
        (by rw [hal, har']; exact hd.witness.srch_ok)
      nodup := by rw [hal, har']; exact hd.nodup
      cur_level_zero := hcl0
      dense_nonzero := hdm ▸ hd.dense_nonzero }

public theorem cg_congDenseCore_of_denseProp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hd : CongDenseCore F0 F_cur h vs)
    (hfr : DensePropFrame h h' vs vs') (hb' : DenseHdrBounds h')
    (hw' : Level0WitnessInv F0 F_cur h' vs') (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hft' : vs'.frame_trail = vs.frame_trail) (hte : h.trail_end.toNat ≤ h'.trail_end.toNat) :
    CongDenseCore F0 F_cur h' vs' :=
  { bounds := hb'
    caps := cg_congCapBounds_of_cfgEq hd.caps hfr.hdr.cfg
    witness := cg_coreWitnessInv_of_denseProp hd.witness hfr hw' hft' hte
    nodup := hnd'
    cur_level_zero := hw'.cur_level_zero
    dense_nonzero := hfr.dense_mode ▸ hd.dense_nonzero }

public theorem cg_modeWatchesInv_of_pushWatch {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals} {ar : List (BitVec 32)} {lit w0 w1 cnt : BitVec 32} {ok : Bool}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hdm : h'.dense_mode = h.dense_mode)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk)
    (hoth : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? =
          vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hok : ok = true →
      lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
      watchSize vs'.watch_vec lit.toNat = watchSize vs.watch_vec lit.toNat + cnt.toNat ∧
      (∀ k < watchSize vs.watch_vec lit.toNat,
        vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + k]? =
          vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
      vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat]? =
        some w0 ∧
      (cnt.toNat = 2 →
        vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? =
          some w1))
    (hno : ok = false →
      lit.toNat < 2 * h.cur_vars.toNat →
        watchSize vs'.watch_vec lit.toNat = watchSize vs.watch_vec lit.toNat ∧
        ∀ k < watchSize vs.watch_vec lit.toNat,
          vs'.watch_stk[watchOff vs'.watch_vec lit.toNat + k]? =
            vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)
    (hbin : ok = true → cnt.toNat = 1 →
      (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hocc : ok = true → cnt.toNat = 2 →
      (w0 &&& 0x80000000#32) = 0#32 ∧ w1.toNat < 0x80000000 ∧
      w1.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      (h.dense_mode ≠ 0#64 → 3 ≤ w0.toNat)) :
    ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      ar vs'.watch_vec vs'.watch_stk := by
  have hpref : ∀ l < 2 * h.cur_vars.toNat,
      watchSize vs.watch_vec l ≤ watchSize vs'.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? =
          vs.watch_stk[watchOff vs.watch_vec l + k]? := by
    intro l hl
    by_cases hll : l = lit.toNat
    · subst hll
      cases ok
      · have := hno rfl hl; exact ⟨by omega, this.2⟩
      · have := hok rfl; exact ⟨by omega, this.2.2.2.1⟩
    · have := hoth l hl hll; exact ⟨by omega, this.2⟩
  have hlay0 : WatchStackLayout h.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk :=
    hcv ▸ hlay'
  cases ok
  · rw [hcv, hal, hdm]
    exact modeWatchesInv_of_defrag hwt hlay0 fun l hl => by
      by_cases hll : l = lit.toNat
      · subst hll; exact hno rfl hl
      · exact hoth l hl hll
  · obtain ⟨hlit, hcnt, hsz', hcpy, hw0, hw1⟩ := hok rfl
    rcases hcnt with hc1 | hc2
    · obtain ⟨hf, hne, hlt, hent⟩ := hbin rfl hc1
      rw [hc1] at hsz'
      rw [hcv, hal, hdm]
      exact modeWatchesInv_of_push_bin (ok := true) hwt hlay0 hoth
        (fun _ => ⟨hlit, hsz', hcpy, hw0⟩) (fun hf' => absurd hf' (by decide)) hf hne hlt hent
    · obtain ⟨hf, hw1lt, href, h3⟩ := hocc rfl hc2
      rw [hc2] at hsz' hw1
      rw [hcv, hal, hdm]
      by_cases hd0 : h.dense_mode = 0#64
      · simp only [ModeWatchesInv, hd0, ↓reduceIte] at hwt ⊢
        refine ⟨hlay0, fun l hl => ?_⟩
        by_cases hll : l = lit.toNat
        · subst hll; rw [hsz']
          exact watchSliceOk_append_large hcpy (hwt.slices _ hl) hw0 (hw1 rfl) hf hw1lt href
        · obtain ⟨hsz, hc⟩ := hoth l hl hll
          rw [hsz]; exact watchSliceOk_relocate hc (hwt.slices l hl)
      · simp only [ModeWatchesInv, hd0, ↓reduceIte] at hwt ⊢
        exact denseWatchesInv_of_push_occ (ok := true) hwt hlay0 hoth
          (fun _ => ⟨hlit, hsz', hcpy, hw0, hw1 rfl⟩) (fun hf' => absurd hf' (by decide))
          hf (h3 hd0) hw1lt href

public theorem cg_modeWatchesInv_of_defrag {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals} {ar : List (BitVec 32)}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hdm : h'.dense_mode = h.dense_mode)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk)
    (hall : ∀ l < 2 * h.cur_vars.toNat,
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? =
          vs.watch_stk[watchOff vs.watch_vec l + k]?) :
    ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      ar vs'.watch_vec vs'.watch_stk := by
  rw [hcv, hal, hdm]
  exact modeWatchesInv_of_defrag hwt (hcv ▸ hlay') hall

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
