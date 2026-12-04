/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_ites
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find_units_equivs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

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
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem cg_carve_repr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.repr vs.repr ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.repr])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.repr]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem cg_carve_tmk (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.tarjan_mark])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.tarjan_mark]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem cg_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.scratch_buf])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.scratch_buf]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem cg_carve_attach (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.arena, .values])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.arena, .values]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

public theorem cg_carve_flush (h : FullHdr) (vs : ArrVals) :
    ArrSet h congAllArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        ArrSet h (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congAllArrs) (vs := vs) [.watch_vec, .watch_stk]
    (by decide) congAllArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

/-! ## 2. `CongCoreState` Transition Lemmas on `congAllArrs` -/

public theorem cg_core_congr_set_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals}
    (hdc : CongDenseCore F0 F_cur h vs) (hhdr : UnitHdrFrame h h')
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hpr : h'.propagated = h.propagated) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent = h.inconsistent) (hcl : h'.cur_level = h.cur_level) :
    CongDenseCore F0 F_cur h' vs := by
  have hinc_s : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat := by
    rw [hinc]; exact hdc.witness.inconsistent_sound
  exact cg_congDenseCore_congr hdc hhdr.cfg hhdr.cur_vars hhdr.arena_len hwl hdm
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
  have hcore' := cg_core_congr_set_hdr hst.core hhdr rfl rfl rfl rfl rfl rfl
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv⟩

public theorem cg_coreState_with_oom0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs) :
    CongCoreState F0 F_cur congAllArrs h0 (h.set_oom 0#64) vs0 vs := by
  let h' := h.set_oom 0#64
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' : ArrLensOk h' congAllArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]; exact hst.arr_lens a ha
  have hcore' := cg_core_congr_set_hdr hst.core hhdr rfl rfl rfl rfl rfl rfl
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv⟩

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
      .arena, .watch_vec, .watch_stk, .repr] : List ArrayFieldTag), b ≠ a := by
    intro b hb he; subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hna
    rcases hna with rfl | rfl <;> revert hb <;> decide
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero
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
  exact ⟨hlen', hcore', hst.hdr, hrefs', hrepr'⟩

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
  have hcore' := cg_congDenseCore_congr hst.core hhdr.cfg rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl hst.core.witness.inconsistent_sound
    hva_m (hne .level (by decide)) (hne .reason (by decide))
    (hne .trail (by decide)) (hne .trail_pos (by decide))
    (hne .frame_trail (by decide)) har_m hwv_m hws_m
  have hrefs' : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har_m]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [hrp_m]; exact hst.repr_inv
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr'⟩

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
  rcases hst.core.witness with ⟨hext, hinc, har_inv, _, hcl_le, htl, htn, hvd, hvt, hvf,
    hlv_le, hdec, hl_inh, hls, htp, hrsn, hft1, hft2, hft3, hr1, hr2, hsrch⟩
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hlv_le i hi; rw [hst.core.cur_level_zero] at this; exact Nat.le_zero.mp this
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
  have hw' : CoreWitnessInv F0 F_cur h' vs_m := by
    refine ⟨hext, hinc, by rw [har_m]; exact har_inv, hwt_m, hcl_le,
      by rw [htr]; exact htl, by rw [htr]; exact htn,
      by rw [hva]; exact hvd, by rw [hva, htr]; exact hvt, by rw [hva, htr]; exact hvf,
      by rw [hlv, htr]; exact hlv_le, by rw [hlv, htr, hrs]; exact hdec, hl_inh,
      by rw [hlv, htr]; exact hls, by rw [htp_e, htr]; exact htp,
      by rw [hrs, htr]; exact hrsn, by rw [hft_e]; exact hft1,
      by rw [hft_e]; exact hft2, by rw [hft_e]; exact hft3, ?_, ?_, ?_⟩
    · intro idx hi; dsimp only; rw [htr, hrs]; intro hne
      exact absurd (hrsn idx hi (hzero idx hi)) hne
    · intro idx hi; dsimp only; rw [htr, hrs]; intro hne _
      exact absurd (hrsn idx hi (hzero idx hi)) hne
    · rw [har_m]; exact hsrch
  have hcore' : CongDenseCore F0 F_cur h' vs_m :=
    { bounds := hdb'
      caps := cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg
      witness := hw'
      nodup := by rw [har_m]; exact hst.core.nodup
      cur_level_zero := hst.core.cur_level_zero
      dense_nonzero := hst.core.dense_nonzero }
  have hrefs' : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har_m]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [hrp_m]; exact hst.repr_inv
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr'⟩

public theorem cg_coreState_of_sub_cong {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sub : List ArrayFieldTag} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hst : CongCoreState F0 F_cur congAllArrs h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h') (hlen_sub : ArrLensOk h' sub vs')
    (hcore' : CongDenseCore F0 F_cur h' vs')
    (hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr)
    (h_vals : .values ∈ sub) (h_lvl : .level ∈ sub) (h_rsn : .reason ∈ sub)
    (h_trl : .trail ∈ sub) (h_tp : .trail_pos ∈ sub) (h_ar : .arena ∈ sub)
    (h_wv : .watch_vec ∈ sub) (h_ws : .watch_stk ∈ sub) (h_rp : .repr ∈ sub)
    (h_ft : .frame_trail ∈ sub) :
    CongCoreState F0 F_cur congAllArrs h0 h' vs0 (cgOverlay sub vs' vs) := by
  let vs_m := cgOverlay sub vs' vs
  have heq : ∀ a ∈ sub, vs_m a = vs' a := fun a ha => cgOverlay_mem ha
  have har_m : vs_m.arena = vs'.arena := heq .arena h_ar
  have hrp_m : vs_m.repr = vs'.repr := heq .repr h_rp
  have hcore_m := cg_congDenseCore_congr hcore' rfl rfl rfl rfl rfl hcore'.cur_level_zero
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
  exact ⟨hlen_m, hcore_m, hst.hdr.trans hhdr, hrefs_m, hrepr_m⟩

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
  rcases hst.core.witness with ⟨hext, hinc, _, _, hcl_le, htl, htn, hvd, hvt, hvf, hlv_le, hdec,
    hl_inh, hls, htp, hrsn, hft1, hft2, hft3, hr1, hr2⟩
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hlv_le i hi; rw [hst.core.cur_level_zero] at this; exact Nat.le_zero.mp this
  have hw' : CoreWitnessInv F0 F_cur h' vs' := by
    have hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena := by
      rw [show h'.arena_len = h.arena_len from rfl, har'_eq]
      exact arenaLargeSrchOk_markGarb (by have := hst.core.bounds.arena_len_le; omega)
        hst.core.witness.arena href hst.core.witness.srch_ok
    refine ⟨hext, hinc, har_inv'', hwt', hcl_le, htl, htn, hvd, hvt, hvf, hlv_le, hdec,
      hl_inh, hls, htp, hrsn, hft1, hft2, hft3, ?_, ?_, hsrch'⟩
    · intro idx hi; dsimp only; intro hne
      exact absurd (hrsn idx hi (hzero idx hi)) hne
    · intro idx hi; dsimp only; intro hne _
      exact absurd (hrsn idx hi (hzero idx hi)) hne
  have hb' := cg_denseHdrBounds_of_same hst.core.bounds hhdr.cfg rfl rfl rfl rfl rfl
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨hb', cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw', hnd', hst.core.cur_level_zero,
      hst.core.dense_nonzero⟩
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := hst.repr_inv
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs_eq.trans hst.arena_refs, hrepr'⟩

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
  rcases hst.core.witness with ⟨hext, hinc, har_inv, _, hcl_le, htl, htn, hvd, hvt, hvf,
    hlv_le, hdec, hl_inh, hls, htp, hrsn, hft1, hft2, hft3, hr1, hr2, hsrch⟩
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hlv_le i hi; rw [hst.core.cur_level_zero] at this; exact Nat.le_zero.mp this
  have htr : vs'.trail = vs.trail := hne_wp .trail (by decide)
  have hva : vs'.values = vs.values := hne_wp .values (by decide)
  have hlv : vs'.level = vs.level := hne_wp .level (by decide)
  have hrs : vs'.reason = vs.reason := hne_wp .reason (by decide)
  have htp_e : vs'.trail_pos = vs.trail_pos := hne_wp .trail_pos (by decide)
  have hft_e : vs'.frame_trail = vs.frame_trail := hne_wp .frame_trail (by decide)
  have hrp_e : vs'.repr = vs.repr := hne_wp .repr (by decide)
  have hw' : CoreWitnessInv F0 F_cur h' vs' := by
    refine ⟨hext, hinc, by rw [har']; exact har_inv,
      by rw [← har'] at hmw'; exact hmw', hcl_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, by rw [har']; exact hsrch⟩
    all_goals try simpa only [htr, hva, hlv, hrs, htp_e, hft_e]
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
      cur_level_zero := hst.core.cur_level_zero
      dense_nonzero := hst.core.dense_nonzero }
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har']; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrp_e]; exact hst.repr_inv
  exact ⟨hlen', hcore'', hst.hdr.trans hhdr, hrefs', hrepr'⟩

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
  rcases hst.core.witness with ⟨hext, hinc, har_inv, _, hcl_le, htl, htn, hvd, hvt, hvf, hlv_le,
    hdec, hl_inh, hls, htp, hrsn, hft1, hft2, hft3, hr1, hr2, hsrch⟩
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hlv_le i hi; rw [hst.core.cur_level_zero] at this; exact Nat.le_zero.mp this
  have hw' : CoreWitnessInv F0 F_cur h' vs' := by
    refine ⟨hext, hinc, har_inv, hwt', hcl_le, htl, htn, hvd, hvt, hvf, hlv_le, hdec, hl_inh, hls,
      htp, hrsn, hft1, hft2, hft3, ?_, ?_, hsrch⟩
    · intro idx hi; dsimp only; intro hne; exact absurd (hrsn idx hi (hzero idx hi)) hne
    · intro idx hi; dsimp only; intro hne _; exact absurd (hrsn idx hi (hzero idx hi)) hne
  have hb' := cg_denseHdrBounds_of_same hst.core.bounds hhdr.cfg rfl rfl rfl rfl rfl
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨hb', cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw', hst.core.nodup,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv⟩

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
  rcases hst.core.witness with ⟨hext, hinc, har_inv, _, hcl_le, htl, htn, hvd, hvt, hvf,
    hlv_le, hdec, hl_inh, hls, htp, hrsn, hft1, hft2, hft3, hr1, hr2, hsrch⟩
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hlv_le i hi; rw [hst.core.cur_level_zero] at this; exact Nat.le_zero.mp this
  have htr : vs'.trail = vs.trail := hne_df .trail (by decide)
  have hva : vs'.values = vs.values := hne_df .values (by decide)
  have hlv : vs'.level = vs.level := hne_df .level (by decide)
  have hrs : vs'.reason = vs.reason := hne_df .reason (by decide)
  have htp_e : vs'.trail_pos = vs.trail_pos := hne_df .trail_pos (by decide)
  have hft_e : vs'.frame_trail = vs.frame_trail := hne_df .frame_trail (by decide)
  have hrp_e : vs'.repr = vs.repr := hne_df .repr (by decide)
  have hw' : CoreWitnessInv F0 F_cur h' vs' := by
    refine ⟨hext, hinc, by rw [har']; exact har_inv,
      by rw [← har'] at hmw'; exact hmw', hcl_le,
      by rw [htr]; exact htl, by rw [htr]; exact htn,
      by rw [hva]; exact hvd, by rw [hva, htr]; exact hvt, by rw [hva, htr]; exact hvf,
      by rw [hlv, htr]; exact hlv_le, by rw [hlv, htr, hrs]; exact hdec, hl_inh,
      by rw [hlv, htr]; exact hls, by rw [htp_e, htr]; exact htp,
      by rw [hrs, htr]; exact hrsn, by rw [hft_e]; exact hft1,
      by rw [hft_e]; exact hft2, by rw [hft_e]; exact hft3, ?_, ?_, ?_⟩
    · intro idx hi; dsimp only; rw [htr, hrs]; intro hne
      exact absurd (hrsn idx hi (hzero idx hi)) hne
    · intro idx hi; dsimp only; rw [htr, hrs]; intro hne _
      exact absurd (hrsn idx hi (hzero idx hi)) hne
    · rw [har']; exact hsrch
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
      cur_level_zero := hst.core.cur_level_zero
      dense_nonzero := hst.core.dense_nonzero }
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har']; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrp_e]; exact hst.repr_inv
  exact ⟨hlen', hcore'', hst.hdr.trans hhdr, hrefs', hrepr'⟩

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

public theorem cg_bv32_trunc_eq_ofNat (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

public theorem cg_pow2_le_8m {p : Nat} (hp : p ≤ 23) : 2 ^ p ≤ 8388608 :=
  Nat.le_trans (Nat.pow_le_pow_right (by omega) hp) (by decide)

public theorem cg_ht_bkt_bound {g_len scr_cap v547 : Nat}
    (hscr : 256 ≤ scr_cap) (hgl_le : g_len ≤ 3 * scr_cap / 8)
    (hv_ge : 64 ≤ v547) (hv_top : v547 = 64 ∨ 2 * v547 ≤ scr_cap - g_len) :
    v547 + 56 ≤ scr_cap - g_len := by
  rcases hv_top with rfl | _ <;> omega

public theorem cg_bkt_mul16_bound {v554 v552 : Nat}
    (hv_ge : 16 ≤ v554) (hmul : 16 * v554 ≤ v552) : 3 * v554 + 8 ≤ v552 := by
  omega

public theorem cg_ctrlLayout_mk {h : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz p : Nat}
    (hctrl_lt : ctrl_off < h.scratch_cap.toNat) (hctrl8 : ctrl_off + 8 ≤ q_off)
    (hgl_ctrl : g_len ≤ ctrl_off) (hgl_max : g_len ≤ 67108863)
    (h0 : scr[ctrl_off]? = some (BitVec.ofNat 32 occ_bkt))
    (h1 : scr[ctrl_off + 1]? = some (BitVec.ofNat 32 bkt_off))
    (h2 : scr[ctrl_off + 2]? = some (BitVec.ofNat 32 inq_off))
    (h3 : scr[ctrl_off + 3]? = some (BitVec.ofNat 32 q_off))
    (h4 : scr[ctrl_off + 4]? = some 0#32) (h5 : scr[ctrl_off + 5]? = some 0#32)
    (h6 : scr[ctrl_off + 6]? = some (BitVec.ofNat 32 ht_off))
    (h7 : scr[ctrl_off + 7]? = some (BitVec.ofNat 32 ht_sz))
    (hp1 : 1 ≤ p) (hp21 : p ≤ 21) (hocc : occ_bkt = 2 ^ p)
    (hocc_max : occ_bkt ≤ congOccBktMax) (hht_pos : 0 < ht_sz)
    (hq_inq : q_off + occ_bkt ≤ inq_off) (hinq_bkt : inq_off + occ_bkt ≤ bkt_off)
    (hbkt_ht : bkt_off + occ_bkt ≤ ht_off) (hht_cap : ht_off + ht_sz ≤ h.scratch_cap.toNat) :
    CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz := by
  have hocc_pos : 0 < occ_bkt := by rw [hocc]; exact Nat.pow_pos (by omega)
  refine ⟨hctrl_lt, by omega, hgl_ctrl, hgl_max, by simp [h0], by simp [h1], by simp [h2],
    by simp [h3], by simp [h6], by simp [h7], hocc_pos, hocc_max, ⟨p, hp1, hp21, hocc⟩, hht_pos,
    hctrl8, hq_inq, hinq_bkt, hbkt_ht, hht_cap, by simp [h4]; exact hocc_pos,
    by simp [h5], fun k hk => by simp [h5] at hk⟩

public theorem cg_ctrl_setup_ok {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {cv g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz p : Nat}
    {scr0 scr : List (BitVec 32)}
    {w0 w1 w2 w3 w6 w7 : BitVec 32}
    (hlen : scr.length = h.scratch_cap.toNat)
    (hpref : ∀ idx, idx < g_len → scr[idx]? = scr0[idx]?)
    (hht_clr : ∀ k, k < ht_sz → scr[ht_off + k]? = some 4294967295#32)
    (hctrl_lt : ctrl_off < h.scratch_cap.toNat) (hctrl8 : ctrl_off + 8 ≤ q_off)
    (hgl_ctrl : g_len ≤ ctrl_off) (hgl_max : g_len ≤ 67108863)
    (hw0 : w0 = BitVec.ofNat 32 occ_bkt) (hw1 : w1 = BitVec.ofNat 32 bkt_off)
    (hw2 : w2 = BitVec.ofNat 32 inq_off) (hw3 : w3 = BitVec.ofNat 32 q_off)
    (hw6 : w6 = BitVec.ofNat 32 ht_off) (hw7 : w7 = BitVec.ofNat 32 ht_sz)
    (hp1 : 1 ≤ p) (hp21 : p ≤ 21) (hocc : occ_bkt = 2 ^ p)
    (hocc_max : occ_bkt ≤ congOccBktMax) (hht_pos : 0 < ht_sz)
    (hq_inq : q_off + occ_bkt ≤ inq_off) (hinq_bkt : inq_off + occ_bkt ≤ bkt_off)
    (hbkt_ht : bkt_off + occ_bkt ≤ ht_off) (hht_cap : ht_off + ht_sz ≤ h.scratch_cap.toNat) :
    let scr' :=
      (((((((scr.set ctrl_off w0).set (ctrl_off + 1) w1).set (ctrl_off + 2) w2).set
        (ctrl_off + 3) w3).set (ctrl_off + 4) 0#32).set (ctrl_off + 5) 0#32).set
        (ctrl_off + 6) w6).set (ctrl_off + 7) w7
    scr'.length = h.scratch_cap.toNat ∧
      CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz ∧
      (∀ idx, idx < g_len → scr'[idx]? = scr0[idx]?) ∧
      CongHtInv maxA F_cur cv scr0 scr' g_len ht_off ht_sz := by
  intro scr'
  have hlen' : scr'.length = h.scratch_cap.toNat := by simp [scr', hlen]
  have hc8_lt : ctrl_off + 8 ≤ h.scratch_cap.toNat := by omega
  have hget : ∀ (k : Nat), k < 8 →
      scr'[ctrl_off + k]? =
        some (match k with
          | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
          | 4 => 0#32 | 5 => 0#32 | 6 => w6 | _ => w7) := by
    intro k hk
    have hlt : ∀ m, m < 7 →
        ctrl_off + m < scr.length := fun m hm => by rw [hlen]; omega
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [scr', Nat.add_zero]
      repeat first
        | rw [List.getElem?_set_ne (by omega)]
        | rw [List.getElem?_set_self (by simp [hlen]; omega)]
  have hlay := cg_ctrlLayout_mk hctrl_lt hctrl8 hgl_ctrl hgl_max
    (hw0 ▸ hget 0 (by omega)) (hw1 ▸ hget 1 (by omega)) (hw2 ▸ hget 2 (by omega))
    (hw3 ▸ hget 3 (by omega)) (hget 4 (by omega)) (hget 5 (by omega))
    (hw6 ▸ hget 6 (by omega)) (hw7 ▸ hget 7 (by omega))
    hp1 hp21 hocc hocc_max hht_pos hq_inq hinq_bkt hbkt_ht hht_cap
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

public theorem cg_occ_step {cap v g p : Nat} {v554 : BitVec 64}
    (hp4 : 4 ≤ p) (hp21 : p ≤ 21) (hvp : v554.toNat = 2 ^ p) (hv_ge : 16 ≤ v554.toNat)
    (hv_max : v554.toNat ≤ congOccBktMax) (_hcap : cap < 2 ^ 64)
    (_hv_3 : 3 * v554.toNat + 8 ≤ cap - v - g)
    (hsh : (v554 <<< BitVec.signExtend 64 1#32).toNat ≤ 2097152)
    (hmul : (v554 <<< BitVec.signExtend 64 1#32).toNat * 16 ≤ cap - v - g) :
    2097152 - (v554 <<< 1#64).toNat < 2097152 - v554.toNat ∧
      (∃ p', 4 ≤ p' ∧ p' ≤ 21 ∧ (v554 <<< 1#64).toNat = 2 ^ p') ∧
      16 ≤ (v554 <<< 1#64).toNat ∧ (v554 <<< 1#64).toNat ≤ congOccBktMax ∧
      3 * (v554 <<< 1#64).toNat + 8 ≤ cap - v - g := by
  unfold congOccBktMax at hv_max ⊢
  have hsh1 : (v554 <<< BitVec.signExtend 64 1#32).toNat = 2 * v554.toNat := by
    rw [cg_bv64_sext_one]; exact cg_bv64_shl1_lt (by omega)
  have h2le : 2 * v554.toNat ≤ 2097152 := by omega
  have hsh' : (v554 <<< 1#64).toNat = 2 * v554.toNat := cg_bv64_shl1_lt (by omega)
  have h16le : 16 * (2 * v554.toNat) ≤ cap - v - g := by rw [hsh1] at hmul; omega
  have hp1_le : p + 1 ≤ 21 := by
    rcases (by omega : p ≤ 20 ∨ p = 21) with _ | rfl
    · omega
    · rw [hvp, (by decide : 2 ^ 21 = 2097152)] at h2le; omega
  exact ⟨by omega, ⟨p + 1, by omega, hp1_le, by rw [hsh', hvp, Nat.pow_succ']⟩,
    by omega, by omega, cg_bkt_mul16_bound (by omega) (by rw [hsh']; exact h16le)⟩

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

public theorem cg_hv551_init {cap : Nat} {v547 g_len : BitVec 64}
    (hcap : cap < 2 ^ 64) (h56 : v547.toNat + 56 ≤ cap - g_len.toNat) :
    (BitVec.ofNat 64 cap - v547).toNat = cap - v547.toNat ∧
      (BitVec.ofNat 64 cap - v547 - g_len).toNat = cap - v547.toNat - g_len.toNat ∧
      3 * (16#64 : BitVec 64).toNat + 8 ≤ cap - v547.toNat - g_len.toNat := by
  have h551 : (BitVec.ofNat 64 cap - v547).toNat = cap - v547.toNat := by
    rw [cg_bv64_sub_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  have h552 : (BitVec.ofNat 64 cap - v547 - g_len).toNat = cap - v547.toNat - g_len.toNat := by
    rw [cg_bv64_sub_toNat (by rw [h551]; omega), h551]
  exact ⟨h551, h552, by rw [show (16#64 : BitVec 64).toNat = 16 from rfl]; omega⟩

public theorem cg_sub_chain {cap : Nat} {v547 v554 g_len : BitVec 64}
    (hv551 : (BitVec.ofNat 64 cap - v547).toNat = cap - v547.toNat)
    (hv3 : 3 * v554.toNat + 8 ≤ cap - v547.toNat - g_len.toNat) :
    let v551 := BitVec.ofNat 64 cap - v547
    let v556 := v551 - v554
    let v557 := v556 - v554
    let v558 := v557 - v554
    let v559 := v558 - (8 : BitVec 64)
    v556.toNat = cap - v547.toNat - v554.toNat ∧
      v557.toNat = cap - v547.toNat - 2 * v554.toNat ∧
      v558.toNat = cap - v547.toNat - 3 * v554.toNat ∧
      v559.toNat = cap - v547.toNat - 3 * v554.toNat - 8 := by
  intro v551 v556 v557 v558 v559
  have h556 : v556.toNat = cap - v547.toNat - v554.toNat := by
    rw [cg_bv64_sub_toNat (by rw [hv551]; omega), hv551]
  have h557 : v557.toNat = cap - v547.toNat - 2 * v554.toNat := by
    rw [cg_bv64_sub_toNat (by rw [h556]; omega), h556]; omega
  have h558 : v558.toNat = cap - v547.toNat - 3 * v554.toNat := by
    rw [cg_bv64_sub_toNat (by rw [h557]; omega), h557]; omega
  have h559 : v559.toNat = cap - v547.toNat - 3 * v554.toNat - 8 := by
    rw [cg_bv64_sub_toNat (by rw [h558, show (8 : BitVec 64).toNat = 8 from rfl]; omega), h558]
    rfl
  exact ⟨h556, h557, h558, h559⟩

public theorem cg_ctrl_bundle {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {cv p : Nat} {scr0 scr : List (BitVec 32)}
    {g_len v32 v547 v551 v554 v556 v557 v558 v559 v561 k : BitVec 64}
    (hlen : scr.length = h.scratch_cap.toNat) (hscr_lt31 : h.scratch_cap.toNat < 2 ^ 31)
    (hpref : ∀ idx, idx < g_len.toNat → scr[idx]? = scr0[idx]?)
    (hht_k : ∀ t, t < k.toNat → scr[v551.toNat + t]? = some 4294967295#32)
    (hk_ge : ¬k.toNat < v561.toNat) (hgl_le : g_len.toNat ≤ v32.toNat)
    (hv32_cap : v32.toNat ≤ 67108863)
    (hp4 : 4 ≤ p) (hp21 : p ≤ 21) (hv554_p : v554.toNat = 2 ^ p)
    (hv554_max : v554.toNat ≤ congOccBktMax)
    (hv554_3 : 3 * v554.toNat + 8 ≤ h.scratch_cap.toNat - v547.toNat - g_len.toNat)
    (hpos561 : 0 < v561.toNat) (hle561 : v561.toNat ≤ v547.toNat)
    (hmax561 : v561.toNat ≤ 8388608)
    (hv551 : v551.toNat = h.scratch_cap.toNat - v547.toNat)
    (hv556 : v556.toNat = h.scratch_cap.toNat - v547.toNat - v554.toNat)
    (hv557 : v557.toNat = h.scratch_cap.toNat - v547.toNat - 2 * v554.toNat)
    (hv558 : v558.toNat = h.scratch_cap.toNat - v547.toNat - 3 * v554.toNat)
    (hv559 : v559.toNat = h.scratch_cap.toNat - v547.toNat - 3 * v554.toNat - 8) :
    let scr' :=
      (((((((scr.set v559.toNat (BitVec.setWidth 32 v554)).set (v559.toNat + 1)
        (BitVec.setWidth 32 v556)).set (v559.toNat + 2)
        (BitVec.setWidth 32 v557)).set (v559.toNat + 3)
        (BitVec.setWidth 32 v558)).set (v559.toNat + 4) 0#32).set
        (v559.toNat + 5) 0#32).set (v559.toNat + 6)
        (BitVec.setWidth 32 v551)).set (v559.toNat + 7)
        (BitVec.setWidth 32 v561)
    scr'.length = h.scratch_cap.toNat ∧
      CongCtrlLayout h scr' g_len.toNat v559.toNat v554.toNat v556.toNat v557.toNat v558.toNat
        v551.toNat v561.toNat ∧
      (∀ idx, idx < g_len.toNat → scr'[idx]? = scr0[idx]?) ∧
      CongHtInv maxA F_cur cv scr0 scr' g_len.toNat v551.toNat v561.toNat := by
  have h232 : 2 ^ 31 < 2 ^ 32 := by decide
  exact cg_ctrl_setup_ok hlen hpref (fun t ht => hht_k t (by omega))
    (by rw [hv559]; omega) (by rw [hv559, hv558]; omega) (by rw [hv559]; omega) (by omega)
    (cg_bv32_trunc_eq_ofNat v554 (by omega))
    (cg_bv32_trunc_eq_ofNat v556 (by rw [hv556]; omega))
    (cg_bv32_trunc_eq_ofNat v557 (by rw [hv557]; omega))
    (cg_bv32_trunc_eq_ofNat v558 (by rw [hv558]; omega))
    (cg_bv32_trunc_eq_ofNat v551 (by rw [hv551]; omega))
    (cg_bv32_trunc_eq_ofNat v561 (by omega))
    (by omega) hp21 hv554_p hv554_max hpos561
    (by rw [hv558, hv557]; omega) (by rw [hv557, hv556]; omega)
    (by rw [hv556, hv551]; omega) (by rw [hv551]; omega)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
