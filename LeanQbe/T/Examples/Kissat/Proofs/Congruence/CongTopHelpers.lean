/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_ites
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find_units_equivs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_extract
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_merge
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_cong_save_clear_bins
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_cong_restore_bins
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Congruence Top-Level Helpers (`Proofs.Congruence.CongTopHelpers`)

`ArrSet` carving helpers for `congAllArrs`, `CongCoreState` transition lemmas across all
top-level sub-calls and direct array mutations, and pure hash/queue layout arithmetic lemmas for
`kissat_congruence`. Zero `FullMem`, zero `public section`, zero `Proof.*`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Clause

/-! ## 1. `ArrSet` Carving Helpers for `congAllArrs` -/

public theorem cg_carve_extractBins (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congExtractBinsArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congExtractBinsArrs)) vs) :=
  ArrSet.carve congExtractBinsArrs congExtractBinsArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_extractGates (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congExtractGatesArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congExtractGatesArrs)) vs) :=
  ArrSet.carve congExtractGatesArrs congExtractGatesArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_extractItes (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congExtractItesArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congExtractItesArrs)) vs) :=
  ArrSet.carve congExtractItesArrs congExtractItesArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_denseProp (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h densePropArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ densePropArrs)) vs) :=
  ArrSet.carve densePropArrs densePropArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_findUnits (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congFindUnitsArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congFindUnitsArrs)) vs) :=
  ArrSet.carve congFindUnitsArrs congFindUnitsArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_worklist (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congEvalGateArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congEvalGateArrs)) vs) :=
  ArrSet.carve congEvalGateArrs congEvalGateArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_fwdSubsume (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h congFwdSubsumeArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congFwdSubsumeArrs)) vs) :=
  ArrSet.carve congFwdSubsumeArrs congFwdSubsumeArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_watchPush (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h watchPushArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ watchPushArrs)) vs) :=
  ArrSet.carve watchPushArrs watchPushArrs_sub_all congAllArrs_nodup (by decide)

public theorem cg_carve_arena (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.arena])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.arena]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem cg_carve_repr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.repr vs.repr ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.repr])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.repr]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem cg_carve_tmk (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.tarjan_mark])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.tarjan_mark]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem cg_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.scratch_buf])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.scratch_buf]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem cg_carve_attach (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.arena, .values])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.arena, .values]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem cg_carve_flush (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.watch_vec, .watch_stk]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem cg_carve_vals_repr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i8) h.values vs.values ⋆
        array (t := i32) h.repr vs.repr ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.values, .repr])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.values, .repr]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem cg_carve_flushBins (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (ArrSet h collectFlushArrs vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ collectFlushArrs)) vs) :=
  ArrSet.carve collectFlushArrs (by decide) congAllArrs_nodup (by decide)

public theorem cg_carve_saveBins_with (h : FullHdr) (vs : ArrVals) (b : ArrayFieldTag)
    (hb : b ∈ ([.arena, .red_refs, .work_stk1] : List ArrayFieldTag)) :
    ArrSet h congAllArrs vs =
      (ArrSet h congSaveClearBinsArrs vs ⋆ arrAtom h b vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ congSaveClearBinsArrs ++ [b])) vs) := by
  rcases List.mem_cons.mp hb with rfl | hb
  · have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs)
      (congSaveClearBinsArrs ++ [.arena]) (by decide) congAllArrs_nodup (by decide)
    simpa only [ArrSet.append, ArrSet.cons, ArrSet.nil, sep_emp, sep_assoc] using h1
  · rcases List.mem_cons.mp hb with rfl | hb
    · have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs)
        (congSaveClearBinsArrs ++ [.red_refs]) (by decide) congAllArrs_nodup (by decide)
      simpa only [ArrSet.append, ArrSet.cons, ArrSet.nil, sep_emp, sep_assoc] using h1
    · rcases List.mem_cons.mp hb with rfl | hb
      · have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs)
          (congSaveClearBinsArrs ++ [.work_stk1]) (by decide) congAllArrs_nodup (by decide)
        simpa only [ArrSet.append, ArrSet.cons, ArrSet.nil, sep_emp, sep_assoc] using h1
      · cases hb

public theorem cg_carve_restoreBins_with (h : FullHdr) (vs : ArrVals) (b : ArrayFieldTag)
    (hb : b ∈ ([.arena, .red_refs, .work_stk1] : List ArrayFieldTag)) :
    ArrSet h congAllArrs vs =
      (ArrSet h (congRestoreBinsArrs ++ [.wsort]) vs ⋆ arrAtom h b vs ⋆
        ArrSet h (congAllArrs.filter (· ∉ (congRestoreBinsArrs ++ [.wsort]) ++ [b])) vs) := by
  rcases List.mem_cons.mp hb with rfl | hb
  · have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs)
      ((congRestoreBinsArrs ++ [.wsort]) ++ [.arena]) (by decide) congAllArrs_nodup (by decide)
    simpa only [ArrSet.append, ArrSet.cons, ArrSet.nil, sep_emp, sep_assoc] using h1
  · rcases List.mem_cons.mp hb with rfl | hb
    · have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs)
        ((congRestoreBinsArrs ++ [.wsort]) ++ [.red_refs]) (by decide) congAllArrs_nodup (by decide)
      simpa only [ArrSet.append, ArrSet.cons, ArrSet.nil, sep_emp, sep_assoc] using h1
    · rcases List.mem_cons.mp hb with rfl | hb
      · have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs)
          ((congRestoreBinsArrs ++ [.wsort]) ++ [.work_stk1]) (by decide) congAllArrs_nodup
          (by decide)
        simpa only [ArrSet.append, ArrSet.cons, ArrSet.nil, sep_emp, sep_assoc] using h1
      · cases hb

/-! ## 2. `CongCoreState` Transition Lemmas on `congAllArrs` -/

public theorem cg_core_congr_set_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals}
    (hdc : CongDenseCore F0 F_cur h vs) (hhdr : UnitHdrFrame h h')
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hpr : h'.propagated = h.propagated) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent = h.inconsistent) (hcl : h'.cur_level = h.cur_level)
    (hfr : h'.first_reducible = h.first_reducible) :
    CongDenseCore F0 F_cur h' vs := by
  have hinc_s : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat := by
    rw [hinc]; exact hdc.witness.inconsistent_sound
  exact cg_congDenseCore_congr hdc hhdr.cfg hhdr.cur_vars hhdr.arena_len hfr hwl hdm
    (hcl ▸ hdc.cur_level_zero) hte hpr hinc_s
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

public theorem cg_coreState_with_ant_res {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs) (ant' res' : BitVec 64) :
    let h' := (h.set_ant_sz ant').set_res_sz res'
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs := by
  intro h'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' : ArrLensOk h' congAllArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]; exact hst.arr_lens a ha
  have hcore' := cg_core_congr_set_hdr hst.core hhdr rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩

public theorem cg_coreState_with_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs) (oom' : BitVec 64) :
    CongCoreState F0 F_cur congAllArrs h0 (h.set_oom oom') vs0 vs := by
  let h' := h.set_oom oom'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' : ArrLensOk h' congAllArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]; exact hst.arr_lens a ha
  have hcore' := cg_core_congr_set_hdr hst.core hhdr rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩

private theorem cg_coreState_with_num_red {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs) (nr' : BitVec 64) :
    CongCoreState F0 F_cur congAllArrs h0 (h.set_num_redundant nr') vs0 vs := by
  let h' := h.set_num_redundant nr'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' : ArrLensOk h' congAllArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]; exact hst.arr_lens a ha
  have hcore' := cg_core_congr_set_hdr hst.core hhdr rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩

public theorem cg_coreState_with_num_irred {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs) (ni' : BitVec 64) :
    CongCoreState F0 F_cur congAllArrs h0 (h.set_num_irred ni') vs0 vs := by
  let h' := h.set_num_irred ni'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' : ArrLensOk h' congAllArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]; exact hst.arr_lens a ha
  have hcore' := cg_core_congr_set_hdr hst.core hhdr rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩

private theorem cg_coreState_with_cong_cnt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs) (cc' : BitVec 64) :
    CongCoreState F0 F_cur congAllArrs h0 (h.set_cong_cnt cc') vs0 vs := by
  let h' := h.set_cong_cnt cc'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' : ArrLensOk h' congAllArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]; exact hst.arr_lens a ha
  have hcore' := cg_core_congr_set_hdr hst.core hhdr rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩

public theorem cg_coreState_rebase {F0 : CNF Nat} {F_cur : List (List Nat)}
    {big : List ArrayFieldTag} {h0 ha hb : FullHdr} {vs0 vsa vsb : ArrVals}
    (ha_st : CongCoreState F0 F_cur big h0 ha vs0 vsa)
    (hb_st : CongCoreState F0 F_cur big ha hb vsa vsb) :
    CongCoreState F0 F_cur big h0 hb vs0 vsb :=
  ⟨hb_st.arr_lens, hb_st.core, ha_st.hdr.trans hb_st.hdr,
    hb_st.arena_refs.trans ha_st.arena_refs, hb_st.repr_inv,
    hb_st.glue_used23_eq.trans ha_st.glue_used23_eq⟩

public theorem cg_coreState_set_arr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hna : a ∈ ([.tarjan_mark, .scratch_buf] : List ArrayFieldTag))
    (hlen : xs.length = expectedArrLen h a) :
    CongCoreState F0 F_cur congAllArrs h0 h vs0 (vs.set a xs) := by
  let vs' := vs.set a xs
  have hun : ∀ b, b ≠ a → vs'.get b = vs.get b := fun b hb => ArrVals.get_set_ne vs hb xs
  have hlen' : ArrLensOk h congAllArrs vs' := cg_arrLensOk_set hst.arr_lens hlen
  have hne : ∀ b ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .arena, .watch_vec, .watch_stk, .repr, .glue_used] : List ArrayFieldTag), b ≠ a := by
    intro b hb he; subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hna
    rcases hna with rfl | rfl <;> revert hb <;> decide
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (hne .values (by decide))) (hun .level (hne .level (by decide)))
    (hun .reason (hne .reason (by decide))) (hun .trail (hne .trail (by decide)))
    (hun .trail_pos (hne .trail_pos (by decide)))
    (hun .frame_trail (hne .frame_trail (by decide)))
    (hun .arena (hne .arena (by decide))) (hun .watch_vec (hne .watch_vec (by decide)))
    (hun .watch_stk (hne .watch_stk (by decide)))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    change arenaClauseRefs (vs'.get .arena) h.arena_len.toNat = _
    rw [hun .arena (hne .arena (by decide))]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
    change CongReprInv F_cur (2 * h.cur_vars.toNat) (vs'.get .repr)
    rw [hun .repr (hne .repr (by decide))]; exact hst.repr_inv
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    change (vs'.get .glue_used)[23]? = _
    rw [hun .glue_used (hne .glue_used (by decide))]; exact hst.glue_used23_eq
  exact ⟨hlen', hcore', hst.hdr, hrefs', hrepr', hgu'⟩

public theorem cg_coreState_of_extractGates {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (rsz' : BitVec 64) (hlen_eg : ArrLensOk (h.set_res_sz rsz') congExtractGatesArrs vs')
    (har : vs'.arena = vs.arena) (hval : vs'.values = vs.values)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk) :
    let h' := h.set_res_sz rsz'
    let vs_m := cgOverlay congExtractGatesArrs vs' vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs_m := by
  intro h' vs_m
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' := cgOverlay_arrLensOk hhdr.cfg hlen_eg hst.arr_lens
  have heq : ∀ a ∈ congExtractGatesArrs, vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have hne : ∀ a ∉ congExtractGatesArrs, vs_m a = vs a := fun a ha => cgOverlay_not_mem ha
  have hva_m : vs_m.values = vs.values := (heq .values (by decide)).trans hval
  have har_m : vs_m.arena = vs.arena := (heq .arena (by decide)).trans har
  have hwv_m : vs_m.watch_vec = vs.watch_vec := (heq .watch_vec (by decide)).trans hwv
  have hws_m : vs_m.watch_stk = vs.watch_stk := (heq .watch_stk (by decide)).trans hws
  have hrp_m : vs_m.repr = vs.repr := hne .repr (by decide)
  have hcore' := cg_congDenseCore_congr hst.core hhdr.cfg rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl hst.core.witness.inconsistent_sound
    hva_m (hne .level (by decide)) (hne .reason (by decide))
    (hne .trail (by decide)) (hne .trail_pos (by decide))
    (hne .frame_trail (by decide)) har_m hwv_m hws_m
  have hrefs' : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har_m]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [hrp_m]; exact hst.repr_inv
  have hgu_m : vs_m.glue_used = vs.glue_used := hne .glue_used (by decide)
  have hgu' : vs_m.glue_used[23]? = vs0.glue_used[23]? := by
    rw [hgu_m]; exact hst.glue_used23_eq
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr', hgu'⟩

public theorem cg_coreState_of_extractItes {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs vs' : ArrVals}
    {wlen' wu' oom' : BitVec 64}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hdb' : DenseHdrBounds (((h.set_wlen wlen').set_wusable wu').set_oom oom'))
    (hlen_ei : ArrLensOk (((h.set_wlen wlen').set_wusable wu').set_oom oom')
      congExtractItesArrs vs')
    (hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      h.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk)
    (hval : vs'.values = vs.values) (har : vs'.arena = vs.arena) :
    let h' := ((h.set_wlen wlen').set_wusable wu').set_oom oom'
    let vs_m := cgOverlay congExtractItesArrs vs' vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs_m := by
  intro h' vs_m
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' := cgOverlay_arrLensOk hhdr.cfg hlen_ei hst.arr_lens
  have heq : ∀ a ∈ congExtractItesArrs, vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have hne : ∀ a ∉ congExtractItesArrs, vs_m a = vs a := fun a ha => cgOverlay_not_mem ha
  have hlv : vs_m.level = vs.level := hne .level (by decide)
  have hrs : vs_m.reason = vs.reason := hne .reason (by decide)
  have htr : vs_m.trail = vs.trail := hne .trail (by decide)
  have htp_e : vs_m.trail_pos = vs.trail_pos := hne .trail_pos (by decide)
  have hft_e : vs_m.frame_trail = vs.frame_trail := hne .frame_trail (by decide)
  have hva : vs_m.values = vs.values := (heq .values (by decide)).trans hval
  have har_m : vs_m.arena = vs.arena := (heq .arena (by decide)).trans har
  have hwv_m : vs_m.watch_vec = vs'.watch_vec := heq .watch_vec (by decide)
  have hws_m : vs_m.watch_stk = vs'.watch_stk := heq .watch_stk (by decide)
  have hrp_m : vs_m.repr = vs.repr := hne .repr (by decide)
  have hwt_m : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs_m.arena vs_m.watch_vec vs_m.watch_stk := by
    change ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      h.dense_mode vs_m.arena vs_m.watch_vec vs_m.watch_stk
    rw [har_m, hwv_m, hws_m, ← har]; exact hmw'
  have hw' : CoreWitnessInv F0 F_cur h' vs_m :=
    { ext_sound := hst.core.witness.ext_sound
      inconsistent_sound := hst.core.witness.inconsistent_sound
      arena := by rw [har_m]; exact hst.core.witness.arena
      watches := hwt_m
      cur_level_le := hst.core.witness.cur_level_le
      trail_lits_lt := by rw [htr]; exact hst.core.witness.trail_lits_lt
      trail_vars_nodup := by rw [htr]; exact hst.core.witness.trail_vars_nodup
      vals_domain := by rw [hva]; exact hst.core.witness.vals_domain
      vals_neg_iff := by rw [hva]; exact hst.core.witness.vals_neg_iff
      trail_vals_true := by rw [hva, htr]; exact hst.core.witness.trail_vals_true
      vals_pos_on_trail := by rw [hva, hlv, htr]; exact hst.core.witness.vals_pos_on_trail
      vals_lvl_le := by rw [hva, hlv]; exact hst.core.witness.vals_lvl_le
      dec_earliest := by rw [hlv, htr, hrs]; exact hst.core.witness.dec_earliest
      levels_inhabited := by rw [hlv, htr]; exact hst.core.witness.levels_inhabited
      vals_level0_sound := by rw [hva, hlv]; exact hst.core.witness.vals_level0_sound
      trail_pos_inv := by rw [htp_e, htr]; exact hst.core.witness.trail_pos_inv
      vals_level0_rsn_none := by rw [hva, hlv, hrs]; exact hst.core.witness.vals_level0_rsn_none
      frame_trail_lt := by rw [hft_e]; exact hst.core.witness.frame_trail_lt
      frame_trail_mono := by rw [hft_e]; exact hst.core.witness.frame_trail_mono
      frame_trail_before_lt := by
        rw [hft_e, hlv, htr]; exact hst.core.witness.frame_trail_before_lt
      reason_inv := by rw [htr, hrs, hlv, hva, har_m]; exact hst.core.witness.reason_inv
      reason_lit_mem := by rw [htr, hrs, har_m]; exact hst.core.witness.reason_lit_mem
      srch_ok := by rw [har_m]; exact hst.core.witness.srch_ok }
  have hcore' : CongDenseCore F0 F_cur h' vs_m :=
    { bounds := hdb'
      caps := cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg
      witness := hw'
      nodup := by rw [har_m]; exact hst.core.nodup
      first_red_ok := by rw [har_m]; exact hst.core.first_red_ok
      cur_level_zero := hst.core.cur_level_zero
      dense_nonzero := hst.core.dense_nonzero }
  have hrefs' : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har_m]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [hrp_m]; exact hst.repr_inv
  have hgu_m : vs_m.glue_used = vs.glue_used := hne .glue_used (by decide)
  have hgu' : vs_m.glue_used[23]? = vs0.glue_used[23]? := by
    rw [hgu_m]; exact hst.glue_used23_eq
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr', hgu'⟩

public theorem cg_coreState_of_sub_cong {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sub : List ArrayFieldTag} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h') (hlen_sub : ArrLensOk h' sub vs')
    (hcore' : CongDenseCore F0 F_cur h' vs')
    (hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr)
    (hgu' : .glue_used ∈ sub → vs'.glue_used[23]? = vs.glue_used[23]?)
    (h_vals : .values ∈ sub) (h_lvl : .level ∈ sub) (h_rsn : .reason ∈ sub)
    (h_trl : .trail ∈ sub) (h_tp : .trail_pos ∈ sub) (h_ar : .arena ∈ sub)
    (h_wv : .watch_vec ∈ sub) (h_ws : .watch_stk ∈ sub) (h_rp : .repr ∈ sub)
    (h_ft : .frame_trail ∈ sub) :
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 (cgOverlay sub vs' vs) := by
  let vs_m := cgOverlay sub vs' vs
  have heq : ∀ a ∈ sub, vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have har_m : vs_m.arena = vs'.arena := heq .arena h_ar
  have hrp_m : vs_m.repr = vs'.repr := heq .repr h_rp
  have hcore_m := cg_congDenseCore_congr hcore' rfl rfl rfl rfl rfl rfl hcore'.cur_level_zero
    rfl rfl hcore'.witness.inconsistent_sound
    (heq .values h_vals) (heq .level h_lvl) (heq .reason h_rsn)
    (heq .trail h_trl) (heq .trail_pos h_tp) (heq .frame_trail h_ft)
    har_m (heq .watch_vec h_wv) (heq .watch_stk h_ws)
  have hlen_m := cgOverlay_arrLensOk hhdr.cfg hlen_sub hst.arr_lens
  have hrefs_m : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har_m, hrefs']; exact hst.arena_refs
  have hrepr_m : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [hrp_m]; exact hrepr'
  have hgu_m : vs_m.glue_used[23]? = vs0.glue_used[23]? := by
    by_cases hmem : .glue_used ∈ sub
    · have h1 : vs_m.glue_used = vs'.glue_used := heq .glue_used hmem
      rw [h1, hgu' hmem]; exact hst.glue_used23_eq
    · have h1 : vs_m.glue_used = vs.glue_used :=
        cgOverlay_not_mem (sub := sub) (a := .glue_used) hmem
      rw [h1]; exact hst.glue_used23_eq
  exact ⟨hlen_m, hcore_m, hst.hdr.trans hhdr, hrefs_m, hrepr_m, hgu_m⟩

public theorem cg_coreState_markGarb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr_len : cref < vs.arena.length) (ag' : BitVec 64) :
    let h' := h.set_arena_garbage ag'
    let vs' := vs.set .arena (vs.arena.set cref ((vs.arena[cref]'hcr_len) ||| 0x00080000#32))
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro h' vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  obtain ⟨hrefs_mg, har_inv', hnd_fn, _, _⟩ :=
    arenaClausesInv_markGarb (by have := hst.core.bounds.arena_len_le; omega)
      hst.core.witness.arena href
  have hhdr_eq : arenaHdr vs.arena cref = vs.arena[cref]'hcr_len := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_len, Option.getD_some]
  have har'_eq : vs'.arena = vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32) := by
    dsimp only [vs']; rw [hhdr_eq]; rfl
  have hrefs_eq : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := by
    rw [show h'.arena_len = h.arena_len from rfl, har'_eq]; exact hrefs_mg
  have har_inv'' : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena := by
    rw [show h'.cur_vars = h.cur_vars from rfl, show h'.arena_len = h.arena_len from rfl, har'_eq]
    exact har_inv'
  have hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena := by
    rw [show h'.arena_len = h.arena_len from rfl, har'_eq]
    exact hnd_fn hst.core.nodup
  have hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [show h'.cur_vars = h.cur_vars from rfl, show h'.arena_len = h.arena_len from rfl,
      show h'.wlen = h.wlen from rfl, show h'.dense_mode = h.dense_mode from rfl,
      show vs'.watch_vec = vs.watch_vec from rfl, show vs'.watch_stk = vs.watch_stk from rfl,
      har'_eq]
    exact modeWatchesInv_with_refs hst.core.witness.watches (fun r hr => hrefs_mg ▸ hr)
  have hlen' : ArrLensOk h' congAllArrs vs' := by
    have hxs_len : (vs.arena.set cref ((vs.arena[cref]'hcr_len) ||| 0x00080000#32)).length =
        expectedArrLen h .arena := by
      dsimp only [expectedArrLen]; rw [List.length_set]; exact har_len
    have h1 := cg_arrLensOk_set hst.arr_lens (a := .arena) hxs_len
    intro a ha; rw [expectedArrLen_congr_hdr hhdr.cfg a]; exact h1 a ha
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hst.core.witness.lvl_le i hi
    rw [hst.core.cur_level_zero] at this; exact Nat.le_zero.mp this
  have hw' : CoreWitnessInv F0 F_cur h' vs' := by
    have hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena := by
      rw [show h'.arena_len = h.arena_len from rfl, har'_eq]
      exact arenaLargeSrchOk_markGarb (by have := hst.core.bounds.arena_len_le; omega)
        hst.core.witness.arena href hst.core.witness.srch_ok
    refine { hst.core.witness with
      arena := har_inv''
      watches := hwt'
      reason_inv := fun idx hi => by
        dsimp only; intro hne
        have hnr := hst.core.witness.vals_level0_rsn_none _
          (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
          (hzero idx hi)
        exact absurd hnr hne
      reason_lit_mem := fun idx hi => by
        dsimp only; intro hne _
        have hnr := hst.core.witness.vals_level0_rsn_none _
          (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
          (hzero idx hi)
        exact absurd hnr hne
      srch_ok := hsrch' }
  have hb' := cg_denseHdrBounds_of_same hst.core.bounds hhdr.cfg rfl rfl rfl rfl rfl
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨hb', cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw', hnd',
      by
        unfold FirstReducibleOk
        rw [show h'.first_reducible = h.first_reducible from rfl, hrefs_eq]
        exact hst.core.first_red_ok,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := hst.repr_inv
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs_eq.trans hst.arena_refs, hrepr',
    hst.glue_used23_eq⟩

public theorem cg_coreState_of_pushWatch {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {lit w0 w1 : BitVec 32} {ok : Bool}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hwb' : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hlen_wp : ArrLensOk (pushWatchHdr h wlen' wu') watchPushArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay' : WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk')
    (hoth : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hok : ok = true →
      lit.toNat < 2 * h.cur_vars.toNat ∧
      watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + 2 ∧
      (∀ k < watchSize vs.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? =
          vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some w0 ∧
      wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? = some w1)
    (hno : ok = false → lit.toNat < 2 * h.cur_vars.toNat →
      watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
      ∀ k < watchSize vs.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)
    (hocc : (w0 &&& 0x80000000#32) = 0#32 ∧ w1.toNat < 0x80000000 ∧
      w1.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧ 3 ≤ w0.toNat) :
    let h' := pushWatchHdr h wlen' wu'
    let vs_wp := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    let vs' := cgOverlay watchPushArrs vs_wp vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro h' vs_wp vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' := cgOverlay_arrLensOk hhdr.cfg hlen_wp hst.arr_lens
  have heq_wp : ∀ a ∈ watchPushArrs, vs' a = vs_wp a := fun a ha => cgOverlay_mem ha
  have hne_wp : ∀ a ∉ watchPushArrs, vs' a = vs a := fun a ha => cgOverlay_not_mem ha
  have hwv' : vs'.watch_vec = wvec' := heq_wp .watch_vec (by decide)
  have hws' : vs'.watch_stk = wstk' := heq_wp .watch_stk (by decide)
  have har' : vs'.arena = vs.arena := hne_wp .arena (by decide)
  have hmw' := cg_modeWatchesInv_of_pushWatch (h := h) (h' := h') (vs := vs) (vs' := vs')
    (ar := vs.arena) (lit := lit) (w0 := w0) (w1 := w1) (cnt := 2#32) (ok := ok)
    rfl rfl rfl hst.core.witness.watches (by rw [hwv', hws']; exact hlay')
    (by rw [hwv', hws']; exact hoth)
    (fun ht => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hok ht
      rw [hwv', hws']
      exact ⟨h1, Or.inr rfl, h2, h3, h4, fun _ => h5⟩)
    (fun hf hl => by rw [hwv', hws']; exact hno hf hl)
    (fun _ h1 => by cases h1) (fun _ _ => ⟨hocc.1, hocc.2.1, hocc.2.2.1, fun _ => hocc.2.2.2⟩)
  have htr : vs'.trail = vs.trail := hne_wp .trail (by decide)
  have hva : vs'.values = vs.values := hne_wp .values (by decide)
  have hlv : vs'.level = vs.level := hne_wp .level (by decide)
  have hrs : vs'.reason = vs.reason := hne_wp .reason (by decide)
  have htp_e : vs'.trail_pos = vs.trail_pos := hne_wp .trail_pos (by decide)
  have hft_e : vs'.frame_trail = vs.frame_trail := hne_wp .frame_trail (by decide)
  have hrp_e : vs'.repr = vs.repr := hne_wp .repr (by decide)
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hst.core.witness.ext_sound
      inconsistent_sound := hst.core.witness.inconsistent_sound
      arena := by rw [har']; exact hst.core.witness.arena
      watches := by rw [← har'] at hmw'; exact hmw'
      cur_level_le := hst.core.witness.cur_level_le
      trail_lits_lt := by rw [htr]; exact hst.core.witness.trail_lits_lt
      trail_vars_nodup := by rw [htr]; exact hst.core.witness.trail_vars_nodup
      vals_domain := by rw [hva]; exact hst.core.witness.vals_domain
      vals_neg_iff := by rw [hva]; exact hst.core.witness.vals_neg_iff
      trail_vals_true := by rw [hva, htr]; exact hst.core.witness.trail_vals_true
      vals_pos_on_trail := by rw [hva, hlv, htr]; exact hst.core.witness.vals_pos_on_trail
      vals_lvl_le := by rw [hva, hlv]; exact hst.core.witness.vals_lvl_le
      dec_earliest := by rw [hlv, htr, hrs]; exact hst.core.witness.dec_earliest
      levels_inhabited := by rw [hlv, htr]; exact hst.core.witness.levels_inhabited
      vals_level0_sound := by rw [hva, hlv]; exact hst.core.witness.vals_level0_sound
      trail_pos_inv := by rw [htp_e, htr]; exact hst.core.witness.trail_pos_inv
      vals_level0_rsn_none := by rw [hva, hlv, hrs]; exact hst.core.witness.vals_level0_rsn_none
      frame_trail_lt := by rw [hft_e]; exact hst.core.witness.frame_trail_lt
      frame_trail_mono := by rw [hft_e]; exact hst.core.witness.frame_trail_mono
      frame_trail_before_lt := by
        rw [hft_e, hlv, htr]; exact hst.core.witness.frame_trail_before_lt
      reason_inv := by rw [htr, hrs, hlv, hva, har']; exact hst.core.witness.reason_inv
      reason_lit_mem := by rw [htr, hrs, har']; exact hst.core.witness.reason_lit_mem
      srch_ok := by rw [har']; exact hst.core.witness.srch_ok }
  have hcore'' : CongDenseCore F0 F_cur h' vs' :=
    { bounds :=
        { max_vars_lt := hwb'.max_vars_lt
          arena_cap_lt := hst.core.bounds.arena_cap_lt
          wcap_lt := hwb'.wcap_lt
          cur_vars_le := hwb'.cur_vars_le
          arena_len_le := hst.core.bounds.arena_len_le
          wlen_le := hwb'.wlen_le
          trail_end_le := hst.core.bounds.trail_end_le
          propagated_le := hst.core.bounds.propagated_le }
      caps := cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg
      witness := hw'
      nodup := by rw [har']; exact hst.core.nodup
      first_red_ok := by rw [har']; exact hst.core.first_red_ok
      cur_level_zero := hst.core.cur_level_zero
      dense_nonzero := hst.core.dense_nonzero }
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har']; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrp_e]; exact hst.repr_inv
  have hgu_e : vs'.glue_used = vs.glue_used := hne_wp .glue_used (by decide)
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [hgu_e]; exact hst.glue_used23_eq
  exact ⟨hlen', hcore'', hst.hdr.trans hhdr, hrefs', hrepr', hgu'⟩

public theorem cg_coreState_shrink_slice {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {lit new_sz : Nat} (hlit : lit < 2 * h.cur_vars.toNat)
    (hle : new_sz ≤ watchSize vs.watch_vec lit)
    {wstk' : List (BitVec 32)} (hwl' : wstk'.length = h.wcap.toNat) (wu' : BitVec 64)
    (hout : ∀ idx, idx < watchOff vs.watch_vec lit ∨
      watchOff vs.watch_vec lit + watchSize vs.watch_vec lit ≤ idx →
      wstk'[idx]? = vs.watch_stk[idx]?)
    (hslice : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk' lit
      (watchOff vs.watch_vec lit) new_sz) :
    let h' := h.set_wusable wu'
    let vs' := (vs.set .watch_vec (vs.watch_vec.set (2 * lit + 1) (BitVec.ofNat 32 new_sz))).set
      .watch_stk wstk'
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro h' vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hst.arr_lens .watch_vec (by decide)
  have hcv_le := hst.core.bounds.cur_vars_le
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hwv1 : 2 * lit + 1 < vs.watch_vec.length := by rw [hwv_len]; omega
  have hsz_lt : new_sz < 2 ^ 32 := by
    have := (vs.watch_vec[2 * lit + 1]?.getD 0#32).isLt
    change (vs.watch_vec[2 * lit + 1]?.getD 0#32).toNat < 2 ^ 32 at this
    change new_sz ≤ (vs.watch_vec[2 * lit + 1]?.getD 0#32).toNat at hle; omega
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hw := hst.core.witness.watches
    unfold ModeWatchesInv at hw; simpa [hst.core.dense_nonzero] using hw
  have hlay := hdw.layout
  let wvec' := vs.watch_vec.set (2 * lit + 1) (BitVec.ofNat 32 new_sz)
  have hoff_eq : ∀ l, watchOff wvec' l = watchOff vs.watch_vec l := fun l => by
    unfold watchOff wvec'; rw [List.getElem?_set_ne (by omega)]
  have hsz_self : watchSize wvec' lit = new_sz := by
    unfold watchSize wvec'
    rw [List.getElem?_set_self hwv1, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
  have hsz_ne : ∀ l, l ≠ lit → watchSize wvec' l = watchSize vs.watch_vec l := fun l hne => by
    unfold watchSize wvec'; rw [List.getElem?_set_ne (by omega)]
  have hlay' : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl; by_cases e : l = lit
      · subst l; rw [hoff_eq, hsz_self]; have := hlay.bounds lit hlit; omega
      · rw [hoff_eq, hsz_ne l e]; exact hlay.bounds l hl
    · intro l hl hpos; by_cases e : l = lit
      · subst l; rw [hoff_eq]; rw [hsz_self] at hpos; exact hlay.pos_off lit hlit (by omega)
      · rw [hoff_eq]; rw [hsz_ne l e] at hpos; exact hlay.pos_off l hl hpos
    · intro l1 l2 h1 h2 hne hp1 hp2; rw [hoff_eq, hoff_eq]
      by_cases e1 : l1 = lit
      · subst l1; rw [hsz_self] at hp1 ⊢; rw [hsz_ne l2 (Ne.symm hne)] at hp2 ⊢
        rcases hlay.disjoint lit l2 h1 h2 hne (by omega) hp2 with ha | hb
        · exact Or.inl (by omega)
        · exact Or.inr hb
      · rw [hsz_ne l1 e1] at hp1 ⊢
        by_cases e2 : l2 = lit
        · subst l2; rw [hsz_self] at hp2 ⊢
          rcases hlay.disjoint l1 lit h1 h2 hne hp1 (by omega) with ha | hb
          · exact Or.inl ha
          · exact Or.inr (by omega)
        · rw [hsz_ne l2 e2] at hp2 ⊢; exact hlay.disjoint l1 l2 h1 h2 hne hp1 hp2
    · intro l hl idx hidx; rw [hoff_eq]
      by_cases e : l = lit
      · subst l; rw [hsz_self] at hidx
        have hns : ∀ {p rem}, DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
            vs.arena wstk' lit p rem → ∀ {j}, j < rem → wstk'[p + j]? ≠ some 0xFFFFFFFF#32 := by
          intro p rem hs; induction hs with
          | empty => intro j hj; omega
          | bin hp _ hne _ _ _ ih =>
            intro j hj; cases j with
            | zero =>
              intro hs; simp only [Nat.add_zero] at hs
              rw [hp] at hs; cases hs; exact hne rfl
            | succ k => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (by omega)
          | occ hp1 hp2 hf _ hlt _ _ ih =>
            intro j hj; cases j with
            | zero =>
              intro hs; simp only [Nat.add_zero] at hs; rw [hp1] at hs; cases hs
              revert hf; decide
            | succ k =>
              cases k with
              | zero =>
                intro hs; rw [hp2] at hs; cases hs
                revert hlt; decide
              | succ m =>
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (by omega)
        exact hns hslice hidx
      · rw [hsz_ne l e] at hidx
        have hkeep_l : wstk'[watchOff vs.watch_vec l + idx]? =
            vs.watch_stk[watchOff vs.watch_vec l + idx]? := by
          by_cases hsz0 : watchSize vs.watch_vec lit = 0
          · exact hout _ (by omega)
          · rcases hlay.disjoint l lit hl hlit e (by omega) (by omega) with ha | hb
            · exact hout _ (Or.inl (by omega))
            · exact hout _ (Or.inr (by omega))
        rw [hkeep_l]; exact hlay.no_sentinel l hl idx hidx
  have hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena wvec' wstk' := by
    refine ⟨hlay', fun l hl => ?_⟩
    by_cases e : l = lit
    · subst l; rw [hoff_eq, hsz_self]; exact hslice
    · rw [hoff_eq, hsz_ne l e]
      exact Dense.denseWatchSliceOk_relocate (fun idx hidx => by
        by_cases hsz0 : watchSize vs.watch_vec lit = 0
        · exact hout _ (by omega)
        · rcases hlay.disjoint l lit hl hlit e (by omega) (by omega) with ha | hb
          · exact hout _ (Or.inl (by omega))
          · exact hout _ (Or.inr (by omega))) (hdw.slices l hl)
  have hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    change ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena wvec' wstk'
    unfold ModeWatchesInv; simpa [hst.core.dense_nonzero] using hdw'
  have hlen' : ArrLensOk h' congAllArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]
    by_cases hwv : a = .watch_vec
    · subst hwv
      change (vs'.watch_vec).length = 4 * h.max_vars.toNat
      have hweq : vs'.watch_vec = vs.watch_vec.set (2 * lit + 1) (BitVec.ofNat 32 new_sz) := rfl
      rw [hweq, List.length_set]; exact hwv_len
    · by_cases hws : a = .watch_stk
      · subst hws
        change (vs'.watch_stk).length = h.wcap.toNat
        have hseq : vs'.watch_stk = wstk' := rfl
        rw [hseq]; exact hwl'
      · change (vs' a).length = expectedArrLen h a
        rw [ArrVals.get_set_ne _ hws wstk', ArrVals.get_set_ne _ hwv wvec']
        exact hst.arr_lens a ha
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { hst.core.witness with watches := hwt' }
  have hb' := cg_denseHdrBounds_of_same hst.core.bounds hhdr.cfg rfl rfl rfl rfl rfl
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨hb', cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw', hst.core.nodup,
      hst.core.first_red_ok, hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩

public theorem cg_coreState_of_defrag {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    (hwb' : WatchHdrBounds (defragHdr h wlen'))
    (hlen_df : ArrLensOk (defragHdr h wlen') watchPushArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay' : WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk')
    (hall : ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) :
    let h' := defragHdr h wlen'
    let vs_df := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    let vs' := cgOverlay watchPushArrs vs_df vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro h' vs_df vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' := cgOverlay_arrLensOk hhdr.cfg hlen_df hst.arr_lens
  have heq_df : ∀ a ∈ watchPushArrs, vs' a = vs_df a := fun a ha => cgOverlay_mem ha
  have hne_df : ∀ a ∉ watchPushArrs, vs' a = vs a := fun a ha => cgOverlay_not_mem ha
  have hwv' : vs'.watch_vec = wvec' := heq_df .watch_vec (by decide)
  have hws' : vs'.watch_stk = wstk' := heq_df .watch_stk (by decide)
  have har' : vs'.arena = vs.arena := hne_df .arena (by decide)
  have hmw' := cg_modeWatchesInv_of_defrag (h := h) (h' := h') (vs := vs) (vs' := vs')
    (ar := vs.arena) rfl rfl rfl hst.core.witness.watches (by rw [hwv', hws']; exact hlay')
    (by rw [hwv', hws']; exact hall)
  have htr : vs'.trail = vs.trail := hne_df .trail (by decide)
  have hva : vs'.values = vs.values := hne_df .values (by decide)
  have hlv : vs'.level = vs.level := hne_df .level (by decide)
  have hrs : vs'.reason = vs.reason := hne_df .reason (by decide)
  have htp_e : vs'.trail_pos = vs.trail_pos := hne_df .trail_pos (by decide)
  have hft_e : vs'.frame_trail = vs.frame_trail := hne_df .frame_trail (by decide)
  have hrp_e : vs'.repr = vs.repr := hne_df .repr (by decide)
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hst.core.witness.ext_sound
      inconsistent_sound := hst.core.witness.inconsistent_sound
      arena := by rw [har']; exact hst.core.witness.arena
      watches := by rw [← har'] at hmw'; exact hmw'
      cur_level_le := hst.core.witness.cur_level_le
      trail_lits_lt := by rw [htr]; exact hst.core.witness.trail_lits_lt
      trail_vars_nodup := by rw [htr]; exact hst.core.witness.trail_vars_nodup
      vals_domain := by rw [hva]; exact hst.core.witness.vals_domain
      vals_neg_iff := by rw [hva]; exact hst.core.witness.vals_neg_iff
      trail_vals_true := by rw [hva, htr]; exact hst.core.witness.trail_vals_true
      vals_pos_on_trail := by rw [hva, hlv, htr]; exact hst.core.witness.vals_pos_on_trail
      vals_lvl_le := by rw [hva, hlv]; exact hst.core.witness.vals_lvl_le
      dec_earliest := by rw [hlv, htr, hrs]; exact hst.core.witness.dec_earliest
      levels_inhabited := by rw [hlv, htr]; exact hst.core.witness.levels_inhabited
      vals_level0_sound := by rw [hva, hlv]; exact hst.core.witness.vals_level0_sound
      trail_pos_inv := by rw [htp_e, htr]; exact hst.core.witness.trail_pos_inv
      vals_level0_rsn_none := by rw [hva, hlv, hrs]; exact hst.core.witness.vals_level0_rsn_none
      frame_trail_lt := by rw [hft_e]; exact hst.core.witness.frame_trail_lt
      frame_trail_mono := by rw [hft_e]; exact hst.core.witness.frame_trail_mono
      frame_trail_before_lt := by
        rw [hft_e, hlv, htr]; exact hst.core.witness.frame_trail_before_lt
      reason_inv := by rw [htr, hrs, hlv, hva, har']; exact hst.core.witness.reason_inv
      reason_lit_mem := by rw [htr, hrs, har']; exact hst.core.witness.reason_lit_mem
      srch_ok := by rw [har']; exact hst.core.witness.srch_ok }
  have hcore'' : CongDenseCore F0 F_cur h' vs' :=
    { bounds :=
        { max_vars_lt := hwb'.max_vars_lt
          arena_cap_lt := hst.core.bounds.arena_cap_lt
          wcap_lt := hwb'.wcap_lt
          cur_vars_le := hwb'.cur_vars_le
          arena_len_le := hst.core.bounds.arena_len_le
          wlen_le := hwb'.wlen_le
          trail_end_le := hst.core.bounds.trail_end_le
          propagated_le := hst.core.bounds.propagated_le }
      caps := cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg
      witness := hw'
      nodup := by rw [har']; exact hst.core.nodup
      first_red_ok := by rw [har']; exact hst.core.first_red_ok
      cur_level_zero := hst.core.cur_level_zero
      dense_nonzero := hst.core.dense_nonzero }
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har']; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrp_e]; exact hst.repr_inv
  have hgu_e : vs'.glue_used = vs.glue_used := hne_df .glue_used (by decide)
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [hgu_e]; exact hst.glue_used23_eq
  exact ⟨hlen', hcore'', hst.hdr.trans hhdr, hrefs', hrepr', hgu'⟩

/-! ## 2b. V2 Bin-Rebuild, Flush-Binary-Watches & Worklist Preservation Helpers -/

private theorem cg_arenaSkipShrk_prefix {ar ar' : List (BitVec 32)} {alen p fuel : Nat}
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    arenaSkipShrk ar' alen p fuel = arenaSkipShrk ar alen p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ f ih =>
    unfold arenaSkipShrk
    by_cases hp : p < alen
    · simp only [hp, ↓reduceIte, hpre p hp]
      split
      · exact ih
      · rfl
    · simp only [hp, ↓reduceIte]

private theorem cg_arenaNextOff_prefix {ar ar' : List (BitVec 32)} {alen cref : Nat}
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    arenaNextOff ar' alen cref = arenaNextOff ar alen cref := by
  unfold arenaNextOff
  by_cases h3 : cref + 3 > alen
  · simp only [h3, ↓reduceIte]
  · simp only [h3, ↓reduceIte, hpre cref (by omega), hpre (cref + 2) (by omega)]
    split
    · rfl
    · split
      · exact cg_arenaSkipShrk_prefix hpre
      · rfl

private theorem cg_arenaScanRefs_prefix {ar ar' : List (BitVec 32)} {alen pos fuel : Nat}
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    arenaScanRefs ar' alen pos fuel = arenaScanRefs ar alen pos fuel := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ f ih =>
    unfold arenaScanRefs
    by_cases h3 : pos + 3 ≤ alen
    · simp only [h3, ↓reduceIte, cg_arenaNextOff_prefix hpre]
      exact congrArg (pos :: ·) ih
    · simp only [h3, ↓reduceIte]

private theorem cg_arenaClauseRefs_prefix {ar ar' : List (BitVec 32)} {alen : Nat}
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    arenaClauseRefs ar' alen = arenaClauseRefs ar alen :=
  cg_arenaScanRefs_prefix hpre

private theorem cg_arenaClauseLits_prefix {ar ar' : List (BitVec 32)} {alen r : Nat}
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?)
    (hfit : r + 3 + arenaClauseSize ar r ≤ alen) :
    arenaClauseLits ar' r = arenaClauseLits ar r := by
  have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
    unfold arenaClauseSize; rw [hpre (r + 2) (by omega)]
  unfold arenaClauseLits
  rw [hsz]
  congr 1
  apply List.ext_getElem?
  intro k
  by_cases hk : k < arenaClauseSize ar r
  · simp only [List.getElem?_take_of_lt hk, List.getElem?_drop]
    exact hpre (r + 3 + k) (by omega)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem cg_arenaClausesInv_prefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar ar' : List (BitVec 32)} (hinv : ArenaClausesInv F_cur cv alen ar)
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    ArenaClausesInv F_cur cv alen ar' := by
  have hrefs := cg_arenaClauseRefs_prefix hpre
  refine ⟨hinv.len_ok, ?_, ?_, ?_, ?_⟩
  · intro r hr; rw [hrefs] at hr
    have hw := hinv.refs_wf r hr
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hpre (r + 2) (by omega)]
    rw [hsz, cg_arenaNextOff_prefix hpre]; exact hw
  · intro r hr hsh; rw [hrefs] at hr
    have hw := hinv.refs_wf r hr
    have hhd : arenaHdr ar' r = arenaHdr ar r := by unfold arenaHdr; rw [hpre r (by omega)]
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hpre (r + 2) (by omega)]
    rw [hhd] at hsh
    obtain ⟨t, ht1, ht2, ht3⟩ := hinv.shrk_term r hr hsh
    exact ⟨t, hsz ▸ ht1, ht2, (hpre t ht2).trans ht3⟩
  · intro r hr hng; rw [hrefs] at hr
    have hw := hinv.refs_wf r hr
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; rw [hpre r (by omega)]
    rw [hgb] at hng
    rw [cg_arenaClauseLits_prefix hpre (by omega)]
    exact hinv.lits_lt r hr hng
  · intro r hr hng; rw [hrefs] at hr
    have hw := hinv.refs_wf r hr
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; rw [hpre r (by omega)]
    rw [hgb] at hng
    rw [cg_arenaClauseLits_prefix hpre (by omega)]
    exact hinv.entails r hr hng

private theorem cg_arenaVarsNodup_prefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar ar' : List (BitVec 32)} (hinv : ArenaClausesInv F_cur cv alen ar)
    (hnd : ArenaVarsNodup alen ar) (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    ArenaVarsNodup alen ar' := by
  intro r hr hng
  rw [cg_arenaClauseRefs_prefix hpre] at hr
  have hw := hinv.refs_wf r hr
  have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
    unfold arenaClauseGarb arenaHdr; rw [hpre r (by omega)]
  rw [hgb] at hng
  rw [cg_arenaClauseLits_prefix hpre (by omega)]
  exact hnd r hr hng

private theorem cg_arenaLargeSrchOk_prefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar ar' : List (BitVec 32)} (hinv : ArenaClausesInv F_cur cv alen ar)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hpre : ∀ idx < alen, ar'[idx]? = ar[idx]?) :
    arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := by
  intro r hr hng
  rw [cg_arenaClauseRefs_prefix hpre] at hr
  have hw := hinv.refs_wf r hr
  rw [hpre r (by omega)] at hng
  rw [hpre (r + 1) (by omega), hpre (r + 2) (by omega)]
  exact hsrch r hr hng

public theorem cg_coreState_of_saveBins {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {nb_bin' oom' : BitVec 64} {wv' : List (BitVec 32)} {lm' : List (BitVec 8)}
    {b : ArrayFieldTag} {bs : List (BitVec 32)}
    (hb_mem : b ∈ ([.arena, .red_refs, .work_stk1] : List ArrayFieldTag))
    (hb_ty : Val b.elemTy = BitVec 32)
    (hb_len : bs.length = expectedArrLen h b)
    (har_pre : b = .arena → ∀ idx < h.arena_len.toNat, bs[idx]? = vs.arena[idx]?)
    (hlen_scb : ArrLensOk
      ((((h.set_wlen (if 0 < h.wcap.toNat then 1#64 else 0#64)).set_wusable 0#64).set_num_binary
        nb_bin').set_oom oom') congSaveClearBinsArrs ((vs.set .watch_vec wv').set .lit_mark lm'))
    (hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat
      (if 0 < h.wcap.toNat then 1#64 else 0#64).toNat h.dense_mode vs.arena wv' vs.watch_stk) :
    let wlen' : BitVec 64 := if 0 < h.wcap.toNat then 1#64 else 0#64
    let h' := (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb_bin').set_oom oom'
    let vs1 := (vs.set .watch_vec wv').set .lit_mark lm'
    let vs' := vs1.set b (hb_ty ▸ bs)
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro wlen' h' vs1 vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwlen_le : wlen'.toNat ≤ h.wcap.toNat := by
    dsimp only [wlen']; split <;> simp <;> omega
  have hlen1 : ArrLensOk h' congAllArrs vs1 := by
    intro a ha
    rw [expectedArrLen_congr_hdr hhdr.cfg a]
    by_cases hlm : a = .lit_mark
    · subst hlm; exact hlen_scb .lit_mark (by decide)
    · by_cases hwv : a = .watch_vec
      · subst hwv; exact hlen_scb .watch_vec (by decide)
      · have h1 : vs1.get a = vs.get a :=
          (ArrVals.get_set_ne (vs.set .watch_vec wv') hlm lm').trans
            (ArrVals.get_set_ne vs hwv wv')
        change (vs1.get a).length = expectedArrLen h a
        rw [h1]; exact hst.arr_lens a ha
  have hlen' : ArrLensOk h' congAllArrs vs' := by
    have hxs_len : (hb_ty ▸ bs : List (Val b.elemTy)).length = expectedArrLen h' b := by
      have hlen_cast : ∀ {α β : Type} (heq : α = β) (l : List β),
          (heq ▸ l : List α).length = l.length := by
        intro _ _ heq l; cases heq; rfl
      rw [hlen_cast hb_ty bs, expectedArrLen_congr_hdr hhdr.cfg b]; exact hb_len
    exact cg_arrLensOk_set hlen1 (a := b) hxs_len
  have hne_core : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .watch_vec, .watch_stk, .repr, .glue_used] : List ArrayFieldTag), a ≠ b := by
    intro a ha he; subst he
    rcases List.mem_cons.mp hb_mem with rfl | hb2
    · revert ha; decide
    · rcases List.mem_cons.mp hb2 with rfl | hb3
      · revert ha; decide
      · rcases List.mem_cons.mp hb3 with rfl | hb4
        · revert ha; decide
        · cases hb4
  have hget_ne : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .watch_stk, .repr, .glue_used] : List ArrayFieldTag), vs' a = vs a := by
    intro a ha
    have h1 : a ≠ b := hne_core a (by revert ha; cases a <;> decide)
    have h2 : a ≠ .lit_mark := by revert ha; cases a <;> decide
    have h3 : a ≠ .watch_vec := by revert ha; cases a <;> decide
    exact (ArrVals.get_set_ne _ h1 _).trans
      ((ArrVals.get_set_ne _ h2 _).trans (ArrVals.get_set_ne _ h3 _))
  have hwv_eq : vs'.watch_vec = wv' := by
    have h1 : vs'.get .watch_vec = vs1.get .watch_vec :=
      ArrVals.get_set_ne vs1 (hne_core .watch_vec (by decide)) (hb_ty ▸ bs)
    have h2 : vs1.get .watch_vec = (vs.set .watch_vec wv').get .watch_vec :=
      ArrVals.get_set_ne (a := .lit_mark) (b := .watch_vec)
        (vs.set .watch_vec wv') (by decide) lm'
    have h3 : (vs.set .watch_vec wv').get .watch_vec = wv' :=
      ArrVals.get_set_self vs .watch_vec wv'
    exact h1.trans (h2.trans h3)
  have hws_eq : vs'.watch_stk = vs.watch_stk := hget_ne .watch_stk (by decide)
  have har_pre' : ∀ idx < h.arena_len.toNat, vs'.arena[idx]? = vs.arena[idx]? := by
    by_cases hba : b = .arena
    · subst hba
      have hty : hb_ty = rfl := Subsingleton.elim _ _
      subst hty
      have : vs'.arena = bs := ArrVals.get_set_self vs1 .arena bs
      rw [this]; exact har_pre rfl
    · have : vs'.arena = vs.arena :=
        (ArrVals.get_set_ne _ (Ne.symm hba) _).trans
          ((ArrVals.get_set_ne _ (by decide : (.arena : ArrayFieldTag) ≠ .lit_mark) _).trans
            (ArrVals.get_set_ne _ (by decide : (.arena : ArrayFieldTag) ≠ .watch_vec) _))
      intro idx _; rw [this]
  have hrefs_eq : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := cg_arenaClauseRefs_prefix har_pre'
  have har_inv' := cg_arenaClausesInv_prefix hst.core.witness.arena har_pre'
  have hnd' := cg_arenaVarsNodup_prefix hst.core.witness.arena hst.core.nodup har_pre'
  have hsrch' := cg_arenaLargeSrchOk_prefix hst.core.witness.arena hst.core.witness.srch_ok har_pre'
  have hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [show h'.cur_vars = h.cur_vars from rfl, show h'.arena_len = h.arena_len from rfl,
      show h'.wlen = wlen' from rfl, show h'.dense_mode = h.dense_mode from rfl, hwv_eq, hws_eq]
    exact modeWatchesInv_with_refs hmw' (fun r hr => hrefs_eq ▸ hr)
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hst.core.witness.lvl_le i hi
    rw [hst.core.cur_level_zero] at this; exact Nat.le_zero.mp this
  have htr_e : vs'.trail = vs.trail := hget_ne .trail (by decide)
  have hva_e : vs'.values = vs.values := hget_ne .values (by decide)
  have hlv_e : vs'.level = vs.level := hget_ne .level (by decide)
  have hrs_e : vs'.reason = vs.reason := hget_ne .reason (by decide)
  have htp_e : vs'.trail_pos = vs.trail_pos := hget_ne .trail_pos (by decide)
  have hft_e : vs'.frame_trail = vs.frame_trail := hget_ne .frame_trail (by decide)
  have hrp_e : vs'.repr = vs.repr := hget_ne .repr (by decide)
  have hgu_e : vs'.glue_used = vs.glue_used := hget_ne .glue_used (by decide)
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hst.core.witness.ext_sound
      inconsistent_sound := hst.core.witness.inconsistent_sound
      arena := har_inv'
      watches := hwt'
      cur_level_le := hst.core.witness.cur_level_le
      trail_lits_lt := by rw [htr_e]; exact hst.core.witness.trail_lits_lt
      trail_vars_nodup := by rw [htr_e]; exact hst.core.witness.trail_vars_nodup
      vals_domain := by rw [hva_e]; exact hst.core.witness.vals_domain
      vals_neg_iff := by rw [hva_e]; exact hst.core.witness.vals_neg_iff
      trail_vals_true := by rw [hva_e, htr_e]; exact hst.core.witness.trail_vals_true
      vals_pos_on_trail := by rw [hva_e, hlv_e, htr_e]; exact hst.core.witness.vals_pos_on_trail
      vals_lvl_le := by rw [hva_e, hlv_e]; exact hst.core.witness.vals_lvl_le
      dec_earliest := by rw [hlv_e, htr_e, hrs_e]; exact hst.core.witness.dec_earliest
      levels_inhabited := by rw [hlv_e, htr_e]; exact hst.core.witness.levels_inhabited
      vals_level0_sound := by rw [hva_e, hlv_e]; exact hst.core.witness.vals_level0_sound
      trail_pos_inv := by rw [htp_e, htr_e]; exact hst.core.witness.trail_pos_inv
      vals_level0_rsn_none := by
        rw [hva_e, hlv_e, hrs_e]; exact hst.core.witness.vals_level0_rsn_none
      frame_trail_lt := by rw [hft_e]; exact hst.core.witness.frame_trail_lt
      frame_trail_mono := by rw [hft_e]; exact hst.core.witness.frame_trail_mono
      frame_trail_before_lt := by
        rw [hft_e, hlv_e, htr_e]; exact hst.core.witness.frame_trail_before_lt
      reason_inv := fun idx hi => by
        dsimp only; rw [htr_e, hrs_e]; intro hne
        have hnr := hst.core.witness.vals_level0_rsn_none _
          (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
          (hzero idx hi)
        exact absurd hnr hne
      reason_lit_mem := fun idx hi => by
        dsimp only; rw [htr_e, hrs_e]; intro hne _
        have hnr := hst.core.witness.vals_level0_rsn_none _
          (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
          (hzero idx hi)
        exact absurd hnr hne
      srch_ok := hsrch' }
  have hb' : DenseHdrBounds h' :=
    { hst.core.bounds with wlen_le := hwlen_le }
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨hb', cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw', hnd',
      by
        change FirstReducibleOk h.arena_len.toNat h.first_reducible vs'.arena
        unfold FirstReducibleOk; rw [hrefs_eq]; exact hst.core.first_red_ok,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs_eq.trans hst.arena_refs,
    by rw [hrp_e]; exact hst.repr_inv, by rw [hgu_e]; exact hst.glue_used23_eq⟩

public theorem cg_coreState_of_restoreBins {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h') (hdb' : DenseHdrBounds h')
    (hlen_rb : ArrLensOk h' (congRestoreBinsArrs ++ [.wsort]) vs')
    (hcl0' : h'.cur_level = 0#64) (hdm' : h'.dense_mode = h.dense_mode)
    (hfr' : h'.first_reducible = h.first_reducible)
    (htr' : ClauseTrailOk F0 F_cur h' vs')
    (hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      vs.arena vs'.watch_vec vs'.watch_stk) :
    let vs_m := cgOverlay (congRestoreBinsArrs ++ [.wsort]) vs' vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs_m := by
  intro vs_m
  have hlen_m := cgOverlay_arrLensOk hhdr.cfg hlen_rb hst.arr_lens
  have heq : ∀ a ∈ congRestoreBinsArrs ++ [.wsort], vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have hne : ∀ a ∉ congRestoreBinsArrs ++ [.wsort], vs_m a = vs a :=
    fun a ha => cgOverlay_not_mem ha
  have har_m : vs_m.arena = vs.arena := hne .arena (by decide)
  have hwv_m : vs_m.watch_vec = vs'.watch_vec := heq .watch_vec (by decide)
  have hws_m : vs_m.watch_stk = vs'.watch_stk := heq .watch_stk (by decide)
  have hrp_m : vs_m.repr = vs.repr := hne .repr (by decide)
  have hgu_m : vs_m.glue_used = vs.glue_used := hne .glue_used (by decide)
  have hval_m : vs_m.values = vs'.values := heq .values (by decide)
  have hlvl_m : vs_m.level = vs'.level := heq .level (by decide)
  have hrsn_m : vs_m.reason = vs'.reason := heq .reason (by decide)
  have htrl_m : vs_m.trail = vs'.trail := heq .trail (by decide)
  have htp_m : vs_m.trail_pos = vs'.trail_pos := heq .trail_pos (by decide)
  have hft_m : vs_m.frame_trail = vs'.frame_trail := heq .frame_trail (by decide)
  have htr_m : ClauseTrailOk F0 F_cur h' vs_m :=
    { ext_sound := htr'.ext_sound
      inconsistent_sound := htr'.inconsistent_sound
      cur_level_le := htr'.cur_level_le
      trail_lits_lt := by rw [htrl_m]; exact htr'.trail_lits_lt
      trail_vars_nodup := by rw [htrl_m]; exact htr'.trail_vars_nodup
      vals_domain := by rw [hval_m]; exact htr'.vals_domain
      vals_neg_iff := by rw [hval_m]; exact htr'.vals_neg_iff
      trail_vals_true := by rw [hval_m, htrl_m]; exact htr'.trail_vals_true
      vals_pos_on_trail := by rw [hval_m, hlvl_m, htrl_m]; exact htr'.vals_pos_on_trail
      vals_lvl_le := by rw [hval_m, hlvl_m]; exact htr'.vals_lvl_le
      dec_earliest := by rw [hlvl_m, htrl_m, hrsn_m]; exact htr'.dec_earliest
      levels_inhabited := by rw [hlvl_m, htrl_m]; exact htr'.levels_inhabited
      vals_level0_sound := by rw [hval_m, hlvl_m]; exact htr'.vals_level0_sound
      trail_pos_inv := by rw [htp_m, htrl_m]; exact htr'.trail_pos_inv
      vals_level0_rsn_none := by rw [hval_m, hlvl_m, hrsn_m]; exact htr'.vals_level0_rsn_none
      frame_trail_lt := by rw [hft_m]; exact htr'.frame_trail_lt
      frame_trail_mono := by rw [hft_m]; exact htr'.frame_trail_mono
      frame_trail_before_lt := by rw [hft_m, hlvl_m, htrl_m]; exact htr'.frame_trail_before_lt }
  have har_inv : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs_m.arena := by
    rw [hhdr.cur_vars, hhdr.arena_len, har_m]; exact hst.core.witness.arena
  have hwt_m : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs_m.arena vs_m.watch_vec vs_m.watch_stk := by
    rw [har_m, hwv_m, hws_m]; exact hmw'
  have hsrch_m : arenaLargeSrchOk (arenaClauseRefs vs_m.arena h'.arena_len.toNat) vs_m.arena := by
    rw [hhdr.arena_len, har_m]; exact hst.core.witness.srch_ok
  have hw_m : CoreWitnessInv F0 F_cur h' vs_m :=
    Proofs.Forward.coreWitnessInv_of_clauseTrailOk_lvl0 htr_m hcl0' har_inv hwt_m hsrch_m
  have hcore_m : CongDenseCore F0 F_cur h' vs_m :=
    { bounds := hdb'
      caps := cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg
      witness := hw_m
      nodup := by rw [hhdr.arena_len, har_m]; exact hst.core.nodup
      first_red_ok := by rw [hhdr.arena_len, hfr', har_m]; exact hst.core.first_red_ok
      cur_level_zero := hcl0'
      dense_nonzero := hdm' ▸ hst.core.dense_nonzero }
  have hrefs_m : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [hhdr.arena_len, har_m]; exact hst.arena_refs
  have hrepr_m : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [hhdr.cur_vars, hrp_m]; exact hst.repr_inv
  have hgu_eq : vs_m.glue_used[23]? = vs0.glue_used[23]? := by
    rw [hgu_m]; exact hst.glue_used23_eq
  exact ⟨hlen_m, hcore_m, hst.hdr.trans hhdr, hrefs_m, hrepr_m, hgu_eq⟩

private theorem cg_binOnlySlice_to_dense {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    DenseWatchSliceOk F_cur cv alen ar wstk lit p rem := by
  induction hs with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih

public theorem cg_coreState_of_flushBins {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    {fl' wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' nb' : BitVec 64}
    (hwb' : WatchHdrBounds (collectFlushHdr h wlen' wu' nb'))
    (hlen_fb : ArrLensOk (collectFlushHdr h wlen' wu' nb') collectFlushArrs
      ((((vs.set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hbo' : BinOnlyWatchesInv F_cur (collectFlushHdr h wlen' wu' nb').cur_vars.toNat
      (collectFlushHdr h wlen' wu' nb').wlen.toNat wvec' wstk') :
    let h' := collectFlushHdr h wlen' wu' nb'
    let vs_fb := (((vs.set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    let vs' := cgOverlay collectFlushArrs vs_fb vs
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' := by
  intro h' vs_fb vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' := cgOverlay_arrLensOk hhdr.cfg hlen_fb hst.arr_lens
  have heq : ∀ a ∈ collectFlushArrs, vs' a = vs_fb a := fun a ha => cgOverlay_mem ha
  have hne : ∀ a ∉ collectFlushArrs, vs' a = vs a := fun a ha => cgOverlay_not_mem ha
  have hwv' : vs'.watch_vec = wvec' := heq .watch_vec (by decide)
  have hws' : vs'.watch_stk = wstk' := heq .watch_stk (by decide)
  have hva' : vs'.values = vs.values := heq .values (by decide)
  have hlv' : vs'.level = vs.level := heq .level (by decide)
  have har' : vs'.arena = vs.arena := hne .arena (by decide)
  have htr' : vs'.trail = vs.trail := hne .trail (by decide)
  have hrs' : vs'.reason = vs.reason := hne .reason (by decide)
  have htp' : vs'.trail_pos = vs.trail_pos := hne .trail_pos (by decide)
  have hft' : vs'.frame_trail = vs.frame_trail := hne .frame_trail (by decide)
  have hrp' : vs'.repr = vs.repr := hne .repr (by decide)
  have hgu' : vs'.glue_used = vs.glue_used := hne .glue_used (by decide)
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [hwv', hws']
    unfold ModeWatchesInv
    simp only [show h'.dense_mode = h.dense_mode from rfl, hst.core.dense_nonzero, ↓reduceIte]
    exact ⟨hbo'.layout, fun l hl => cg_binOnlySlice_to_dense (hbo'.slices l hl)⟩
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hst.core.witness.ext_sound
      inconsistent_sound := hst.core.witness.inconsistent_sound
      arena := by rw [har']; exact hst.core.witness.arena
      watches := hmw'
      cur_level_le := hst.core.witness.cur_level_le
      trail_lits_lt := by rw [htr']; exact hst.core.witness.trail_lits_lt
      trail_vars_nodup := by rw [htr']; exact hst.core.witness.trail_vars_nodup
      vals_domain := by rw [hva']; exact hst.core.witness.vals_domain
      vals_neg_iff := by rw [hva']; exact hst.core.witness.vals_neg_iff
      trail_vals_true := by rw [hva', htr']; exact hst.core.witness.trail_vals_true
      vals_pos_on_trail := by rw [hva', hlv', htr']; exact hst.core.witness.vals_pos_on_trail
      vals_lvl_le := by rw [hva', hlv']; exact hst.core.witness.vals_lvl_le
      dec_earliest := by rw [hlv', htr', hrs']; exact hst.core.witness.dec_earliest
      levels_inhabited := by rw [hlv', htr']; exact hst.core.witness.levels_inhabited
      vals_level0_sound := by rw [hva', hlv']; exact hst.core.witness.vals_level0_sound
      trail_pos_inv := by rw [htp', htr']; exact hst.core.witness.trail_pos_inv
      vals_level0_rsn_none := by
        rw [hva', hlv', hrs']; exact hst.core.witness.vals_level0_rsn_none
      frame_trail_lt := by rw [hft']; exact hst.core.witness.frame_trail_lt
      frame_trail_mono := by rw [hft']; exact hst.core.witness.frame_trail_mono
      frame_trail_before_lt := by
        rw [hft', hlv', htr']; exact hst.core.witness.frame_trail_before_lt
      reason_inv := by rw [htr', hrs', hlv', hva', har']; exact hst.core.witness.reason_inv
      reason_lit_mem := by rw [htr', hrs', har']; exact hst.core.witness.reason_lit_mem
      srch_ok := by rw [har']; exact hst.core.witness.srch_ok }
  have hcore'' : CongDenseCore F0 F_cur h' vs' :=
    { bounds :=
        { max_vars_lt := hwb'.max_vars_lt
          arena_cap_lt := hst.core.bounds.arena_cap_lt
          wcap_lt := hwb'.wcap_lt
          cur_vars_le := hwb'.cur_vars_le
          arena_len_le := hst.core.bounds.arena_len_le
          wlen_le := hwb'.wlen_le
          trail_end_le := hst.core.bounds.trail_end_le
          propagated_le := hst.core.bounds.propagated_le }
      caps := cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg
      witness := hw'
      nodup := by rw [har']; exact hst.core.nodup
      first_red_ok := by rw [har']; exact hst.core.first_red_ok
      cur_level_zero := hst.core.cur_level_zero
      dense_nonzero := hst.core.dense_nonzero }
  exact ⟨hlen', hcore'', hst.hdr.trans hhdr, by rw [har']; exact hst.arena_refs,
    by rw [hrp']; exact hst.repr_inv, by rw [hgu']; exact hst.glue_used23_eq⟩

private theorem cg_occNext_frame {g_len occ_end : Nat} {scr scr' : List (BitVec 32)}
    (hpre : ∀ idx, g_len ≤ idx → idx < occ_end → scr'[idx]? = scr[idx]?) :
    ∀ {cur : BitVec 32} {cs : List Nat},
      (∀ u ∈ cs, CongOccNodeOff g_len occ_end u) →
      CongOccNext scr cur cs → CongOccNext scr' cur cs := by
  intro cur cs hnds hnx
  induction cs generalizing cur with
  | nil => exact hnx
  | cons u rest ih =>
    obtain ⟨heq, hrest⟩ := hnx
    have hu := hnds u (List.mem_cons_self ..)
    refine ⟨heq, ih (fun v hv => hnds v (List.mem_cons_of_mem u hv)) ?_⟩
    rw [hpre (u + 2) (by have := hu.1; omega) hu.2.1]; exact hrest

public theorem cg_wl_after_findUnits {F_cur : List (List Nat)} {h h' : FullHdr}
    {scr scr' : List (BitVec 32)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hcap : h.scratch_cap.toNat < dimacsBound)
    (hseq : CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat scr g_len 0)
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hht : CongHtInv congAndArityMax F_cur h.cur_vars.toNat scr scr g_len ht_off ht_sz)
    (hocc : ∃ occ_end, CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr)
    (hqctx' : CongQueueCtx h' scr' g_len ctrl_off ht_off ht_sz)
    (hkeep : ∀ idx, idx ≠ ctrl_off + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      scr'[idx]? = scr[idx]?) :
    CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat scr' g_len 0 ∧
      CongCtrlLayout h' scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
      CongHtInv congAndArityMax F_cur h'.cur_vars.toNat scr' scr' g_len ht_off ht_sz ∧
      ∃ occ_end, CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' := by
  obtain ⟨hpos, hlt, h12, hgl, hgmax, hc0, hc1, hc2, hc3, hc6, hc7, hc9, hop, hom, hop2, hhp,
    hcq, hqi, hit, htb, hbh, hhc, h4, h5, hq⟩ := hlay
  have hsc_e : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hsc32 : h.scratch_cap.toNat < 2 ^ 32 := by unfold dimacsBound at hcap; omega
  have hpre_gl : ∀ idx, idx < g_len → scr'[idx]? = scr[idx]? := fun idx hi =>
    hkeep idx (by omega) (by omega) (by omega)
  have hseq' : CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat scr' g_len 0 := by
    rw [hcv]
    exact congGateSeqOk_frame_slice (fun idx _ hi => hpre_gl idx hi) hseq
  have hlay' : CongCtrlLayout h' scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz := by
    rcases hqctx' with h0 | heq | ⟨ob', bo', to', io', qo', hl'⟩
    · omega
    · rw [hsc_e] at heq; omega
    · have ⟨_, _, _, _, _, h0', h1', h2', h3', _, _, h9', _, hom', _, _, _, hqi', hit',
        htb', hbh', hhc', _, _, _⟩ := hl'
      rw [hsc_e] at hhc'
      have hkeep_eq : ∀ {k a b : Nat}, k ≠ 5 → ctrl_off + k < q_off →
          a < 2 ^ 32 → b < 2 ^ 32 →
          scr[ctrl_off + k]?.getD 0#32 = BitVec.ofNat 32 a →
          scr'[ctrl_off + k]?.getD 0#32 = BitVec.ofNat 32 b → b = a := by
        intro k a b hk hkq ha hb hae hbe
        rw [hkeep (ctrl_off + k) (by omega) (by omega) (by omega), hae] at hbe
        have := congrArg BitVec.toNat hbe
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
        exact this.symm
      have heq_ob : ob' = occ_bkt := by
        have hlt1 : ob' < 2 ^ 32 := by unfold congOccBktMax at hom'; omega
        have hlt2 : occ_bkt < 2 ^ 32 := by unfold congOccBktMax at hom; omega
        exact hkeep_eq (k := 0) (by omega) (by omega) hlt2 hlt1 hc0 h0'
      have heq_bo : bo' = bkt_off :=
        hkeep_eq (k := 1) (by omega) (by omega) (by omega) (by omega) hc1 h1'
      have heq_io : io' = inq_off :=
        hkeep_eq (k := 2) (by omega) (by omega) (by omega) (by omega) hc2 h2'
      have heq_qo : qo' = q_off :=
        hkeep_eq (k := 3) (by omega) (by omega) (by omega) (by omega) hc3 h3'
      have heq_to : to' = tail_off :=
        hkeep_eq (k := 9) (by omega) (by omega) (by omega) (by omega) hc9 h9'
      subst heq_ob heq_bo heq_io heq_qo heq_to; exact hl'
  have hht' : CongHtInv congAndArityMax F_cur h'.cur_vars.toNat scr' scr' g_len ht_off ht_sz := by
    rw [hcv]
    intro k hk
    have hk_eq : scr'[ht_off + k]? = scr[ht_off + k]? :=
      hkeep (ht_off + k) (by omega) (by omega) (by omega)
    dsimp only; rw [hk_eq]
    rcases hht k hk with h1 | h2 | ⟨hg, hin⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨congGateAt_frame hpre_gl hg, congGateInSeq_frame hpre_gl hin⟩)
  obtain ⟨occ_end, hge_oe, hoe_le, hmod3, hnds, chains, hch, hdisj⟩ := hocc
  have hocc' : ∃ occ_end, CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' := by
    refine ⟨occ_end, hge_oe, hoe_le, hmod3, ?_, chains, ?_, hdisj⟩
    · intro nd hnd
      have hnd1 := hnd.1; have hnd2 := hnd.2.1
      have heq_nd : scr'[nd]? = scr[nd]? := hkeep nd (by omega) (by omega) (by omega)
      dsimp only; rw [heq_nd]
      exact ⟨(hnds nd hnd).1, congGateInSeq_frame hpre_gl (hnds nd hnd).2⟩
    · intro b hb
      obtain ⟨hbn, hbd, hnx, htl⟩ := hch b hb
      have hb_eq : scr'[bkt_off + b]? = scr[bkt_off + b]? :=
        hkeep (bkt_off + b) (by omega) (by omega) (by omega)
      have ht_eq : scr'[tail_off + b]? = scr[tail_off + b]? :=
        hkeep (tail_off + b) (by omega) (by omega) (by omega)
      refine ⟨hbn, hbd, ?_, by rw [ht_eq]; exact htl⟩
      rw [hb_eq]
      exact cg_occNext_frame (fun idx h1 h2 => hkeep idx (by omega) (by omega) (by omega)) hbn hnx
  exact ⟨hseq', hlay', hht', hocc'⟩

/-! ## 3. Pure Arithmetic, Hash-Table & Queue Layout Helpers -/

public theorem cg_congReprInv_of_id (F_cur : List (List Nat)) (nlits : Nat)
    (repr : List (BitVec 32)) (hlen : nlits ≤ repr.length)
    (hid : ∀ l, l < nlits → (repr[l]?.getD 0#32).toNat = l) :
    CongReprInv F_cur nlits repr :=
  ⟨⟨hlen, fun l hl => by rw [hid l hl]; exact Nat.le_refl _⟩,
    fun l hl => by rw [hid l hl]; exact LitEquiv.refl _ _⟩

public theorem cg_bv64_sext_one : BitVec.signExtend 64 1#32 = 1#64 := by decide

public theorem cg_bv64_shl1_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< 1#64).toNat = 2 * x.toNat := by
  change (x <<< 1).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  exact Nat.mul_comm _ _

public theorem cg_bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem cg_bv32_trunc_eq_ofNat (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem cg_pow2_le_8m {p : Nat} (hp : p ≤ 23) : 2 ^ p ≤ 8388608 :=
  Nat.le_trans (Nat.pow_le_pow_right (by omega) hp) (by decide)

public theorem cg_ht_bkt_bound {g_len scr_cap v547 : Nat}
    (hscr : 256 ≤ scr_cap) (hgl_le : g_len ≤ 3 * scr_cap / 8)
    (hv_ge : 64 ≤ v547) (hv_top : v547 = 64 ∨ 2 * v547 ≤ scr_cap - g_len) :
    v547 + 56 ≤ scr_cap - g_len := by
  rcases hv_top with rfl | _ <;> omega

private theorem cg_bkt_mul16_bound {v554 v552 : Nat}
    (hv_ge : 16 ≤ v554) (hmul : 16 * v554 ≤ v552) : 3 * v554 + 8 ≤ v552 := by
  omega

private theorem cg_ctrlLayout_mk {h : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz p : Nat}
    (hctrl_pos : 0 < ctrl_off)
    (hctrl_lt : ctrl_off < h.scratch_cap.toNat) (hctrl12 : ctrl_off + 12 ≤ q_off)
    (hgl_ctrl : g_len ≤ ctrl_off) (hgl_max : g_len ≤ 67108863)
    (h0 : scr[ctrl_off]? = some (BitVec.ofNat 32 occ_bkt))
    (h1 : scr[ctrl_off + 1]? = some (BitVec.ofNat 32 bkt_off))
    (h2 : scr[ctrl_off + 2]? = some (BitVec.ofNat 32 inq_off))
    (h3 : scr[ctrl_off + 3]? = some (BitVec.ofNat 32 q_off))
    (h4 : scr[ctrl_off + 4]? = some 0#32) (h5 : scr[ctrl_off + 5]? = some 0#32)
    (h6 : scr[ctrl_off + 6]? = some (BitVec.ofNat 32 ht_off))
    (h7 : scr[ctrl_off + 7]? = some (BitVec.ofNat 32 ht_sz))
    (h9 : scr[ctrl_off + 9]? = some (BitVec.ofNat 32 tail_off))
    (hp1 : 1 ≤ p) (hp22 : p ≤ 22) (hocc : occ_bkt = 2 ^ p)
    (hocc_max : occ_bkt ≤ congOccBktMax) (hht_pos : 0 < ht_sz)
    (hq_inq : q_off + occ_bkt ≤ inq_off)
    (hinq_tail : inq_off + congInqWords h.cur_vars.toNat ≤ tail_off)
    (htail_bkt : tail_off + occ_bkt ≤ bkt_off)
    (hbkt_ht : bkt_off + occ_bkt ≤ ht_off) (hht_cap : ht_off + ht_sz ≤ h.scratch_cap.toNat) :
    CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz := by
  have hocc_pos : 0 < occ_bkt := by rw [hocc]; exact Nat.pow_pos (by omega)
  refine ⟨hctrl_pos, hctrl_lt, by omega, hgl_ctrl, hgl_max, by simp [h0], by simp [h1],
    by simp [h2], by simp [h3], by simp [h6], by simp [h7], by simp [h9], hocc_pos, hocc_max,
    ⟨p, hp1, hp22, hocc⟩, hht_pos, hctrl12, hq_inq, hinq_tail, htail_bkt, hbkt_ht, hht_cap,
    by simp [h4]; exact hocc_pos, by simp [h5], fun k hk => by simp [h5] at hk⟩

private theorem cg_ctrl_setup_ok {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {cv g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz p : Nat}
    {scr0 scr : List (BitVec 32)}
    {w0 w1 w2 w3 w6 w7 w8 w9 : BitVec 32}
    (hlen : scr.length = h.scratch_cap.toNat)
    (hpref : ∀ idx, idx < g_len → scr[idx]? = scr0[idx]?)
    (hht_clr : ∀ k, k < ht_sz → scr[ht_off + k]? = some 4294967295#32)
    (hctrl_pos : 0 < ctrl_off)
    (hctrl_lt : ctrl_off < h.scratch_cap.toNat) (hctrl12 : ctrl_off + 12 ≤ q_off)
    (hgl_ctrl : g_len ≤ ctrl_off) (hgl_max : g_len ≤ 67108863)
    (hw0 : w0 = BitVec.ofNat 32 occ_bkt) (hw1 : w1 = BitVec.ofNat 32 bkt_off)
    (hw2 : w2 = BitVec.ofNat 32 inq_off) (hw3 : w3 = BitVec.ofNat 32 q_off)
    (hw6 : w6 = BitVec.ofNat 32 ht_off) (hw7 : w7 = BitVec.ofNat 32 ht_sz)
    (hw9 : w9 = BitVec.ofNat 32 tail_off)
    (hp1 : 1 ≤ p) (hp22 : p ≤ 22) (hocc : occ_bkt = 2 ^ p)
    (hocc_max : occ_bkt ≤ congOccBktMax) (hht_pos : 0 < ht_sz)
    (hq_inq : q_off + occ_bkt ≤ inq_off)
    (hinq_tail : inq_off + congInqWords h.cur_vars.toNat ≤ tail_off)
    (htail_bkt : tail_off + occ_bkt ≤ bkt_off)
    (hbkt_ht : bkt_off + occ_bkt ≤ ht_off) (hht_cap : ht_off + ht_sz ≤ h.scratch_cap.toNat) :
    let scr' :=
      (((((((((scr.set ctrl_off w0).set (ctrl_off + 1) w1).set (ctrl_off + 2) w2).set
        (ctrl_off + 3) w3).set (ctrl_off + 4) 0#32).set (ctrl_off + 5) 0#32).set
        (ctrl_off + 6) w6).set (ctrl_off + 7) w7).set (ctrl_off + 8) w8).set
        (ctrl_off + 9) w9
    scr'.length = h.scratch_cap.toNat ∧
      CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
      (∀ idx, idx < g_len → scr'[idx]? = scr0[idx]?) ∧
      CongHtInv maxA F_cur cv scr0 scr' g_len ht_off ht_sz := by
  intro scr'
  have hlen' : scr'.length = h.scratch_cap.toNat := by simp [scr', hlen]
  have hc12_lt : ctrl_off + 12 ≤ h.scratch_cap.toNat := by omega
  have hget : ∀ (k : Nat), k < 10 →
      scr'[ctrl_off + k]? =
        some (match k with
          | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
          | 4 => 0#32 | 5 => 0#32 | 6 => w6 | 7 => w7 | 8 => w8 | _ => w9) := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [scr', Nat.add_zero]
      repeat first
        | rw [List.getElem?_set_ne (by omega)]
        | rw [List.getElem?_set_self (by simp [hlen]; omega)]
  have hlay := cg_ctrlLayout_mk hctrl_pos hctrl_lt hctrl12 hgl_ctrl hgl_max
    (hw0 ▸ hget 0 (by omega)) (hw1 ▸ hget 1 (by omega)) (hw2 ▸ hget 2 (by omega))
    (hw3 ▸ hget 3 (by omega)) (hget 4 (by omega)) (hget 5 (by omega))
    (hw6 ▸ hget 6 (by omega)) (hw7 ▸ hget 7 (by omega)) (hw9 ▸ hget 9 (by omega))
    hp1 hp22 hocc hocc_max hht_pos hq_inq hinq_tail htail_bkt hbkt_ht hht_cap
  have hpref' : ∀ idx, idx < g_len → scr'[idx]? = scr0[idx]? := by
    intro idx hidx; simp only [scr']
    repeat rw [List.getElem?_set_ne (by omega)]
    exact hpref idx hidx
  have hht' : CongHtInv maxA F_cur cv scr0 scr' g_len ht_off ht_sz := by
    refine congHtInv_clear (fun k hk => ?_)
    simp only [scr']
    repeat rw [List.getElem?_set_ne (by omega)]
    exact hht_clr k hk
  exact ⟨hlen', hlay, hpref', hht'⟩

public theorem cg_ht_sz_step {v561 v547 : BitVec 64} {g_len : Nat}
    (hpos : 0 < v561.toNat) (_hlt : v561.toNat < g_len) (hv_le : v561.toNat ≤ v547.toNat)
    (hv547_le : v547.toNat ≤ 8388608)
    (hle2 : (v561 <<< BitVec.signExtend 64 1#32).toNat ≤ v547.toNat) :
    v547.toNat - (v561 <<< 1#64).toNat < v547.toNat - v561.toNat ∧
      0 < (v561 <<< 1#64).toNat ∧ (v561 <<< 1#64).toNat ≤ v547.toNat ∧
      (v561 <<< 1#64).toNat ≤ 8388608 := by
  have h2 : (v561 <<< BitVec.signExtend 64 1#32).toNat = 2 * v561.toNat := by
    rw [cg_bv64_sext_one]; exact cg_bv64_shl1_lt (by omega)
  have h2' : (v561 <<< 1#64).toNat = 2 * v561.toNat := cg_bv64_shl1_lt (by omega)
  omega

public theorem cg_occ_step {cap v g inq_w p : Nat} {v554 : BitVec 64}
    (hp4 : 4 ≤ p) (hp22 : p ≤ 22) (hvp : v554.toNat = 2 ^ p) (hv_ge : 16 ≤ v554.toNat)
    (hv_max : v554.toNat ≤ congOccBktMax) (_hcap : cap < 2 ^ 64)
    (_hv_3 : 3 * v554.toNat + inq_w + 12 ≤ cap - v - g)
    (hsh : (v554 <<< BitVec.signExtend 64 1#32).toNat ≤ 4194304)
    (hmul : (v554 <<< BitVec.signExtend 64 1#32).toNat * 19 + inq_w + 12 ≤ cap - v - g) :
    4194304 - (v554 <<< 1#64).toNat < 4194304 - v554.toNat ∧
      (∃ p', 4 ≤ p' ∧ p' ≤ 22 ∧ (v554 <<< 1#64).toNat = 2 ^ p') ∧
      16 ≤ (v554 <<< 1#64).toNat ∧ (v554 <<< 1#64).toNat ≤ congOccBktMax ∧
      3 * (v554 <<< 1#64).toNat + inq_w + 12 ≤ cap - v - g := by
  unfold congOccBktMax at hv_max ⊢
  have hsh1 : (v554 <<< BitVec.signExtend 64 1#32).toNat = 2 * v554.toNat := by
    rw [cg_bv64_sext_one]; exact cg_bv64_shl1_lt (by omega)
  have h2le : 2 * v554.toNat ≤ 4194304 := by omega
  have hsh' : (v554 <<< 1#64).toNat = 2 * v554.toNat := cg_bv64_shl1_lt (by omega)
  have h19le : 19 * (2 * v554.toNat) + inq_w + 12 ≤ cap - v - g := by rw [hsh1] at hmul; omega
  have hp1_le : p + 1 ≤ 22 := by
    rcases (by omega : p ≤ 21 ∨ p = 22) with _ | rfl
    · omega
    · rw [hvp, (by decide : 2 ^ 22 = 4194304)] at h2le; omega
  exact ⟨by omega, ⟨p + 1, by omega, hp1_le, by rw [hsh', hvp, Nat.pow_succ']⟩,
    by omega, by omega, by omega⟩

public theorem cg_ht_step {cap g p547 : Nat} {v547 : BitVec 64}
    (hp6 : 6 ≤ p547) (hp23 : p547 ≤ 23) (hvp : v547.toNat = 2 ^ p547)
    (hv_ge : 64 ≤ v547.toNat) (hv_le : v547.toNat ≤ 8388608) (_hcap : cap < 2 ^ 64)
    (_hg : g ≤ cap) (hlt : v547.toNat < 8388608)
    (hmul : 4 * v547.toNat ≤ cap - g) :
    8388608 - (v547 <<< 1#64).toNat < 8388608 - v547.toNat ∧
      (∃ p', 6 ≤ p' ∧ p' ≤ 23 ∧ (v547 <<< 1#64).toNat = 2 ^ p') ∧
      64 ≤ (v547 <<< 1#64).toNat ∧ (v547 <<< 1#64).toNat ≤ 8388608 ∧
      ((v547 <<< 1#64).toNat = 64 ∨ 2 * (v547 <<< 1#64).toNat ≤ cap - g) := by
  have hp1_le : p547 + 1 ≤ 23 := by
    rcases (by omega : p547 ≤ 22 ∨ p547 = 23) with _ | rfl
    · omega
    · rw [hvp, (by decide : 2 ^ 23 = 8388608)] at hlt; omega
  have hsh' : (v547 <<< 1#64).toNat = 2 * v547.toNat := cg_bv64_shl1_lt (by omega)
  have hpow : (v547 <<< 1#64).toNat = 2 ^ (p547 + 1) := by rw [hsh', hvp, Nat.pow_succ']
  refine ⟨by omega, ⟨p547 + 1, by omega, hp1_le, hpow⟩, by omega,
    by rw [hpow]; exact cg_pow2_le_8m hp1_le, Or.inr (by omega)⟩

public theorem cg_ctrl_bundle {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {cv p : Nat} {scr0 scr : List (BitVec 32)}
    {g_len v32 v547 v551 v554 bkt_off tail_off inq_off q_off ctrl_off v561 te_init k : BitVec 64}
    (hlen : scr.length = h.scratch_cap.toNat) (hscr_lt31 : h.scratch_cap.toNat < 2 ^ 31)
    (hpref : ∀ idx, idx < g_len.toNat → scr[idx]? = scr0[idx]?)
    (hht_k : ∀ t, t < k.toNat → scr[v551.toNat + t]? = some 4294967295#32)
    (hk_ge : ¬k.toNat < v561.toNat) (hgl_pos : 0 < g_len.toNat)
    (hgl_le : g_len.toNat ≤ v32.toNat) (hv32_cap : v32.toNat ≤ 67108863)
    (hp4 : 4 ≤ p) (hp22 : p ≤ 22) (hv554_p : v554.toNat = 2 ^ p)
    (hv554_max : v554.toNat ≤ congOccBktMax)
    (hv554_3 : 3 * v554.toNat + congInqWords h.cur_vars.toNat + 12 ≤
      h.scratch_cap.toNat - v547.toNat - g_len.toNat)
    (hpos561 : 0 < v561.toNat) (hle561 : v561.toNat ≤ v547.toNat)
    (hmax561 : v561.toNat ≤ 8388608)
    (hv551 : v551.toNat = h.scratch_cap.toNat - v547.toNat)
    (hbkt : bkt_off.toNat = h.scratch_cap.toNat - v547.toNat - v554.toNat)
    (htail : tail_off.toNat = h.scratch_cap.toNat - v547.toNat - 2 * v554.toNat)
    (hinq : inq_off.toNat =
      h.scratch_cap.toNat - v547.toNat - 2 * v554.toNat - congInqWords h.cur_vars.toNat)
    (hq : q_off.toNat =
      h.scratch_cap.toNat - v547.toNat - 3 * v554.toNat - congInqWords h.cur_vars.toNat)
    (hctrl : ctrl_off.toNat =
      h.scratch_cap.toNat - v547.toNat - 3 * v554.toNat - congInqWords h.cur_vars.toNat - 12) :
    let scr' :=
      (((((((((scr.set ctrl_off.toNat (BitVec.setWidth 32 v554)).set (ctrl_off.toNat + 1)
        (BitVec.setWidth 32 bkt_off)).set (ctrl_off.toNat + 2)
        (BitVec.setWidth 32 inq_off)).set (ctrl_off.toNat + 3)
        (BitVec.setWidth 32 q_off)).set (ctrl_off.toNat + 4) 0#32).set
        (ctrl_off.toNat + 5) 0#32).set (ctrl_off.toNat + 6)
        (BitVec.setWidth 32 v551)).set (ctrl_off.toNat + 7)
        (BitVec.setWidth 32 v561)).set (ctrl_off.toNat + 8)
        (BitVec.setWidth 32 te_init)).set (ctrl_off.toNat + 9)
        (BitVec.setWidth 32 tail_off)
    scr'.length = h.scratch_cap.toNat ∧
      CongCtrlLayout h scr' g_len.toNat ctrl_off.toNat v554.toNat bkt_off.toNat tail_off.toNat
        inq_off.toNat q_off.toNat v551.toNat v561.toNat ∧
      (∀ idx, idx < g_len.toNat → scr'[idx]? = scr0[idx]?) ∧
      CongHtInv maxA F_cur cv scr0 scr' g_len.toNat v551.toNat v561.toNat := by
  have h232 : 2 ^ 31 < 2 ^ 32 := by decide
  exact cg_ctrl_setup_ok hlen hpref (fun t ht => hht_k t (by omega))
    (by rw [hctrl]; omega) (by rw [hctrl]; omega) (by rw [hctrl, hq]; omega)
    (by rw [hctrl]; omega) (by omega)
    (cg_bv32_trunc_eq_ofNat v554 (by omega))
    (cg_bv32_trunc_eq_ofNat bkt_off (by rw [hbkt]; omega))
    (cg_bv32_trunc_eq_ofNat inq_off (by rw [hinq]; omega))
    (cg_bv32_trunc_eq_ofNat q_off (by rw [hq]; omega))
    (cg_bv32_trunc_eq_ofNat v551 (by rw [hv551]; omega))
    (cg_bv32_trunc_eq_ofNat v561 (by omega))
    (cg_bv32_trunc_eq_ofNat tail_off (by rw [htail]; omega))
    (by omega) hp22 hv554_p hv554_max hpos561
    (by rw [hq, hinq]; omega) (by rw [hinq, htail]; omega)
    (by rw [htail, hbkt]; omega) (by rw [hbkt, hv551]; omega) (by rw [hv551]; omega)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
