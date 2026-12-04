/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Analyze.ShimAdapters
public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Analyze
import LeanQbe.T.Logic.MemLemmas

/-!
# Stage-2a Legacy Wrappers & `*_legacy_le` Adapters for `Analyze` (`Proof.Analyze.Shim`)

Provides:
1. All `5` `legacy_*_of_framed` wrappers used by `Proof.Analyze.Cert` to delegate directly to
   `Proofs.Analyze.*_wp_framed`.
2. All `5` `*_legacy_le` refinement theorems (`Proof.Analyze.Spec.<fn>.Le Spec.Analyze.<fn>`) plus
   the complete `5`-row `analyze_specRowsLe` (`SpecRowsLe Proof.Analyze.Spec.specs`
   `Spec.Analyze.specs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Analyze.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Analyze
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure Postcondition Helpers for `FailedLit` Legacy Reconstruction -/

private theorem fullOtfsInvW_of_failedLit_post {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 s' : FullState} {h h' : FullHdr} {vs' : ArrVals}
    (hc0 : FullCutInvW c F0 F_cur s0.core.trail_end s0 ∨
      ∃ cut, FullCutInvW c F0 F_cur cut s0)
    (hhdr0 : toFullHdr c s0 = h) (hhdr' : toFullHdr c s' = h') (hlen' : s'.LengthsOk c)
    (hin' : ∀ a ∈ failedLitArrays, (toArrVals s') a = vs' a)
    (hcv_eq : h'.cur_vars = h.cur_vars) (hal_eq : h'.arena_len = h.arena_len)
    (hwl_eq : h'.wlen = h.wlen) (hoom_eq : h'.oom = h.oom) (hel_eq : h'.extend_len = h.extend_len)
    (hcl' : s'.core.cur_level = h'.cur_level.toNat)
    (hel' : s'.scratch.extend_len = h'.extend_len.toNat)
    (har' : vs'.arena = s0.core.arena) (hfd' : vs'.frame_dec = s0.core.frame_dec)
    (hmz' : MrkZero h' vs'.mark) (hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat)
    (hwv : s'.core.wvec = s0.core.wvec) (hws : s'.core.wstk = s0.core.wstk)
    (hlm : s'.core.lit_mark = s0.core.lit_mark)
    (hll : s'.scratch.last_learned = s0.scratch.last_learned)
    (ho : FailedLitOtfsCoreInvW F0 F_cur h' vs') :
    FullOtfsInvW c F0 F_cur s' := by
  have hcut0 : ∃ cut, FullCutInvW c F0 F_cur cut s0 := by
    rcases hc0 with h1 | h2
    · exact ⟨_, h1⟩
    · exact h2
  obtain ⟨_, hlen0, hw0, hlm0, hnd0, ⟨hll0, hel0⟩, hdm0⟩ := hcut0
  obtain ⟨hmv0, _, _, _, _, _, hec0, _, _⟩ := hdr_cap_toNat_eqs c s0
  obtain ⟨hmv', _, _, _, _, _, hec', _, _⟩ := hdr_cap_toNat_eqs c s'
  have hcl_s0 := hdr_cur_level_toNat hlen0 hw0.cur_level_le
  have hcl_hdr' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by rw [hhdr', hcl']
  have har_s' : s'.core.arena = s0.core.arena := (hin' .arena (by decide)).trans har'
  have hfd_s' : s'.core.frame_dec = s0.core.frame_dec := (hin' .frame_dec (by decide)).trans hfd'
  have hmk_s' : s'.core.mrk = vs'.mark := hin' .mark (by decide)
  have hwt0 := sparseWatchesInv_of_legacy hlen0 hdm0 hw0.watches hw0.bcp_ok
  have hwt' : SparseWatchesInv F_cur (toFullHdr c s') s'.core.arena s'.core.wvec s'.core.wstk := by
    rw [har_s', hwv, hws, hhdr']
    exact sparseWatchesInv_congr_hdr hcv_eq hal_eq hwl_eq hoom_eq (hhdr0 ▸ hwt0)
  have hfd_ok' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := fun L h1 hL => by
    rw [hfd_s', hhdr', hcv_eq, ← hhdr0]
    obtain ⟨hcv0, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s0 hlen0
    rw [hcv0]
    exact hw0.frame_dec_lt L h1 (by rw [← hcl_s0, hhdr0]; exact Nat.le_trans (hhdr' ▸ hL) hcl_le)
  have ho_s' : FailedLitOtfsCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := by
    rw [hhdr']
    exact failedLitOtfsCoreInvW_congr_vals (hin' .values (by decide)) (hin' .level (by decide))
      (hin' .reason (by decide)) (hin' .trail (by decide)) (hin' .trail_pos (by decide))
      (hin' .frame_trail (by decide)) (hin' .arena (by decide)) ho
  have hnd' : FullArenaVarsNodup s' := by
    refine arenaVarsNodup_to_legacy hlen' ?_
    rw [har_s', hhdr']
    exact arenaVarsNodup_congr_hdr hal_eq (hhdr0 ▸ arenaVarsNodup_of_legacy hlen0 hnd0)
  have hll' : FullLastLearnedWf s' := by
    refine lastLearnedWf_to_legacy hlen' ?_
    rw [har_s', hll, hhdr']
    exact lastLearnedWf_congr_hdr hal_eq (hhdr0 ▸ lastLearnedWf_of_legacy hlen0 hll0)
  have hel_le' : s'.scratch.extend_len ≤ c.extend_cap := by
    rw [hel', hel_eq, ← hhdr0, hdr_extend_len_toNat hel0]; exact hel0
  exact ⟨hlen', fullOtfsWitnessInv_of_failedLit hlen' hcl_hdr' hfd_ok' hwt' ho_s',
    ⟨fun v hv => by rw [hmk_s']; exact hmz' v (by rw [← hhdr', hmv']; exact hv),
     fun l hl => by rw [hlm]; exact hlm0.2 l hl⟩,
    hnd', ⟨hll', hel_le'⟩,
    by change (toFullHdr c s').dense_mode = 0#64; rw [hhdr']; exact ho.dense_zero⟩

private theorem fullSparseInvW_of_failedLit_post {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {cut : Nat} {s0 s' : FullState} {h h' : FullHdr} {vs' : ArrVals}
    (hc0 : FullCutInvW c F0 F_cur cut s0)
    (hhdr0 : toFullHdr c s0 = h) (hhdr' : toFullHdr c s' = h') (hlen' : s'.LengthsOk c)
    (hin' : ∀ a ∈ failedLitArrays, (toArrVals s') a = vs' a)
    (hcv_eq : h'.cur_vars = h.cur_vars) (hal_eq : h'.arena_len = h.arena_len)
    (hwl_eq : h'.wlen = h.wlen) (hoom_eq : h'.oom = h.oom) (hel_eq : h'.extend_len = h.extend_len)
    (hcl' : s'.core.cur_level = h'.cur_level.toNat)
    (hel' : s'.scratch.extend_len = h'.extend_len.toNat)
    (har' : vs'.arena = s0.core.arena) (hfd' : vs'.frame_dec = s0.core.frame_dec)
    (hmz' : MrkZero h' vs'.mark) (hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat)
    (hwv : s'.core.wvec = s0.core.wvec) (hws : s'.core.wstk = s0.core.wstk)
    (hlm : s'.core.lit_mark = s0.core.lit_mark)
    (hll : s'.scratch.last_learned = s0.scratch.last_learned)
    (hs : FailedLitSparseCoreInvW F0 F_cur h' vs') :
    FullSparseInvW c F0 F_cur s' := by
  have hotfs := fullOtfsInvW_of_failedLit_post (Or.inr ⟨cut, hc0⟩) hhdr0 hhdr' hlen' hin'
    hcv_eq hal_eq hwl_eq hoom_eq hel_eq hcl' hel' har' hfd' hmz' hcl_le hwv hws hlm hll
    hs.toFailedLitOtfsCoreInvW
  obtain ⟨hlen0, hw0, _, _, _, hdm0⟩ := hc0
  have hcl_s0 := hdr_cur_level_toNat hlen0 hw0.cur_level_le
  have hcl_hdr' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by rw [hhdr', hcl']
  have har_s' : s'.core.arena = s0.core.arena := (hin' .arena (by decide)).trans har'
  have hfd_s' : s'.core.frame_dec = s0.core.frame_dec := (hin' .frame_dec (by decide)).trans hfd'
  have hwt0 := sparseWatchesInv_of_legacy hlen0 hdm0 hw0.watches hw0.bcp_ok
  have hwt' : SparseWatchesInv F_cur (toFullHdr c s') s'.core.arena s'.core.wvec s'.core.wstk := by
    rw [har_s', hwv, hws, hhdr']
    exact sparseWatchesInv_congr_hdr hcv_eq hal_eq hwl_eq hoom_eq (hhdr0 ▸ hwt0)
  have hfd_ok' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := fun L h1 hL => by
    rw [hfd_s', hhdr', hcv_eq, ← hhdr0]
    obtain ⟨hcv0, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s0 hlen0
    rw [hcv0]
    exact hw0.frame_dec_lt L h1 (by rw [← hcl_s0, hhdr0]; exact Nat.le_trans (hhdr' ▸ hL) hcl_le)
  have hs_s' : FailedLitSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := by
    rw [hhdr']
    exact failedLitSparseCoreInvW_congr_vals (hin' .values (by decide)) (hin' .level (by decide))
      (hin' .reason (by decide)) (hin' .trail (by decide)) (hin' .trail_pos (by decide))
      (hin' .frame_trail (by decide)) (hin' .arena (by decide)) hs
  exact ⟨hlen', fullWitnessInv_of_failedLitSparse hlen' hcl_hdr' hfd_ok' hwt' hs_s', hotfs.2.2⟩

/-! ## 2. Top-Level Legacy Wrappers for `Proof.Analyze.Cert` (`5` Functions) -/

public theorem legacy_reasons_of_framed {Γ : Env}
    (hWp : ∀ (c : FullCfg) (s0 : FullState), ∀ a m Q X,
      reasonsCallSpecWith false (reasonsExtraFrame c s0) ExtFrame.w2aOnly.rel a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_reason_side_literals_body a m Q X) :
    ∀ a m Q X, Proof.Analyze.Spec.analyzeReasonsSpec a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_reason_side_literals_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨⟩, R, rfl, hcfg, hext, hlen, hmz, hm, hQ⟩
  obtain ⟨hmv, hac, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, _, _, _, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  have hpre : AnalyzeReasonsPre c.hdr (toFullHdr c s) ext s.core.mrk s.core.lvl s.core.rsns
      s.core.tmp s.core.arena s.scratch.work_stk1 :=
    { m6 := m6Geom_of_legacy hcfg hext, max_vars_lt := hmv.symm ▸ c.hmaxv
      arena_cap_lt := hac.symm ▸ c.harena
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      tmp_len_le := by rw [htl, hmv]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by rw [hmc, hmv]; exact hlen.core_ok.min_clr_len_le
      mrk_len := hmv.symm ▸ hlen.core_ok.mrk_len, lvl_len := hmv.symm ▸ hlen.core_ok.lvl_len
      rsns_len := hmv.symm ▸ hlen.core_ok.rsns_len
      tmp_len_arr := hmv.symm ▸ hlen.core_ok.tmp_len_arr
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      ws1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      mrk_zero := mrkZero_iff_legacy.mpr hmz }
  refine hWp c s (c.hdr, ()) m Q X ⟨toFullHdr c s, ext, s.core.mrk, s.core.lvl, s.core.rsns,
    s.core.tmp, s.core.arena, s.scratch.work_stk1, R, hpre,
    open_reasonsM6 (RestoreBumpHdrFrame.refl _) rfl hlen ⟨rfl, rfl⟩ rfl hm, ?_⟩
  intro h' mcl' ext' mrk' ws1' m' ⟨hfr', hmcl'⟩ hpst hm'
  have hmv' : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hfr'.cfg
  have hac' : h'.arena_cap = (toFullHdr c s).arena_cap := congrArg FullHdrCfg.arena_cap hfr'.cfg
  have hcv' : h'.cur_vars = (toFullHdr c s).cur_vars := congrArg CoreHdrExceptMcl.cur_vars hfr'.core
  have hal' : h'.arena_len = (toFullHdr c s).arena_len :=
    congrArg CoreHdrExceptMcl.arena_len hfr'.core
  have htl' : h'.tmp_len = (toFullHdr c s).tmp_len := congrArg CoreHdrExceptMcl.tmp_len hfr'.core
  have hb' : AnalyzeReasonsBounds c.hdr h' ext' mrk' s.core.lvl s.core.rsns s.core.tmp s.core.arena
      ws1' :=
    { m6 := hpst.m6, max_vars_lt := hmv'.symm ▸ hpre.max_vars_lt
      arena_cap_lt := hac'.symm ▸ hpre.arena_cap_lt
      cur_vars_le := by rw [hcv', hmv']; exact hpre.cur_vars_le
      arena_len_le := by rw [hal', hac']; exact hpre.arena_len_le
      tmp_len_le := by rw [htl', hmv']; exact hpre.tmp_len_le
      min_clr_len_le := by rw [hmcl', hmv']; exact hpst.mcl_le
      mrk_len := by rw [hpst.mrk_len, hmv']; exact hpre.mrk_len
      lvl_len := hmv'.symm ▸ hpre.lvl_len, rsns_len := hmv'.symm ▸ hpre.rsns_len
      tmp_len_arr := hmv'.symm ▸ hpre.tmp_len_arr, ar_len := hac'.symm ▸ hpre.ar_len
      ws1_len := by rw [hpst.ws1_len, hmv']; exact hpre.ws1_len }
  obtain ⟨s', _, _, hlen', hcore', hws1', hex', hw2', hm_out⟩ := reconstruct_reasonsM6 hb' hm'
  have hcore_eq :
      s'.core = { s.core with mrk := s'.core.mrk, min_clr_len := s'.core.min_clr_len } := by
    rw [hcore']
  have hmcl_s' : s'.core.min_clr_len = mcl'.toNat := by rw [hcore', hmcl']
  refine hQ () ext' s' m' (m6HdrExtOk_of_m6Geom hpst.m6) hpst.ext_w2a hlen'
    ⟨hcore_eq, fun v hv => by rw [hcore']; exact hpst.mrk_zero v (hmv.symm ▸ hv),
     fun h0 => by
       obtain ⟨h1, h2⟩ := hpst.probing_zero h0
       exact ⟨by rw [hmcl_s', ← hcv]; exact h1,
         fun k hk => by rw [hws1', ← hcv]; exact h2 k (hmcl_s' ▸ hk)⟩,
     fun hne => by rw [hmcl_s', hpst.probing_nz hne, hmc],
     hex', hw2'⟩ hm_out

public theorem legacy_restoreBump_of_framed {Γ : Env}
    (hWp : ∀ (c : FullCfg) (s0 : FullState), ∀ a m Q X,
      restoreBumpCallSpecWith (restoreBumpExtraFrame c s0) ExtFrame.w2aOnly.rel a m Q X →
      Func.wp Γ Src.Analyze.kissat_restore_bump_analyzed_mode_body a m Q X) :
    ∀ a m Q X, Proof.Analyze.Spec.restoreBumpAnaModeSpec a m Q X →
      Func.wp Γ Src.Analyze.kissat_restore_bump_analyzed_mode_body a m Q X := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨⟩, R, rfl, hcfg, hext, hlen, hmz, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨_, _, _, _, _, _, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  refine hWp c s (c.hdr, ar, ()) m Q X ⟨toFullHdr c s, ext, toArrVals s, R,
    ⟨m6Geom_of_legacy hcfg hext, restoreBumpLengthsOk_of_legacy hlen, mrkZero_iff_legacy.mpr hmz⟩,
    open_restoreBumpM6 (RestoreBumpHdrFrame.refl _) rfl hlen ⟨rfl, rfl⟩ rfl hm, ?_⟩
  intro h' ext' vs' m' hpst hm'
  obtain ⟨s', _, hhdr', hlen', hin', hcore', hex', hw2', hm_out⟩ :=
    reconstruct_restoreBumpM6 hpst.lengths hm'
  have hcore_eq : s'.core = { s.core with mrk := s'.core.mrk, min_clr_len := s'.core.min_clr_len,
                                          repr := s'.core.repr } := by
    rw [hcore', hpst.values_eq, hpst.flags_eq, hpst.level_eq, hpst.reason_eq, hpst.tmp_lits_eq,
      hpst.arena_eq]; rfl
  have hmv' : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hpst.hdr.cfg
  have hmz' : FullMrkZero c s' := fun v hv => by
    rw [hcore']
    exact hpst.mrk_zero v (by rw [hmv', hmv]; exact hv)
  refine hQ () ext' s' m' (m6HdrExtOk_of_m6Geom hpst.m6) hpst.ext_w2a hlen'
    ⟨hcore_eq, hmz',
     fun h0 => by rw [hcore', hpst.probing_zero h0]; rfl,
     fun hne => by rw [hcore', hpst.probing_nz hne, hmc],
     hex', hw2'⟩ hm_out

public theorem legacy_failedLit_of_framed {Γ : Env}
    (hWp : ∀ (c : FullCfg) (s0 : FullState), ∀ a m Q X,
      failedLitCallSpecWith (failedLitExtraFrame c s0)
        (fun F_cur h ar => SparseWatchesInv F_cur h ar s0.core.wvec s0.core.wstk)
        ExtFrame.w2aOnly.rel a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_failed_literal_body a m Q X) :
    ∀ a m Q X, Proof.Analyze.Spec.anaFailedLitSpec a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_failed_literal_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨F0, F_cur, cut⟩, R, rfl, hcfg, hext, hlen,
    ⟨hcut, hpos, hcf⟩, hm, hQ⟩
  obtain ⟨hcv_s, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hcut.2.1.cur_level_le
  refine hWp c s (c.hdr, ()) m Q X ⟨F0, F_cur, cut, toFullHdr c s, ext, toArrVals s, R,
    failedLitPre_of_legacy hcfg hext hcut hpos hcf,
    sparseWatchesInv_of_legacy hlen hcut.2.2.2.2.2 hcut.2.1.watches hcut.2.1.bcp_ok,
    open_failedLitM6 hlen rfl rfl rfl rfl rfl hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  obtain ⟨s', _, hhdr', hlen', hin', hcv', _, _, _, _, _, _, hcl', hel', hfl', _, hdm',
    hwv', hws', hlm', hll', hw2', hm_out⟩ := reconstruct_failedLitM6 hpst.lengths hm'
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hpst.m6) hpst.ext_w2a hlen'
    ⟨hpst.ret_cases, by rw [hcv', hpst.cur_vars_eq, hcv_s], hfl'.trans hpst.fuel_eq, hw2',
     fun h20 => let ⟨hu, ho⟩ := hpst.on_20 h20
       ⟨hu, fullOtfsInvW_of_failedLit_post (Or.inr ⟨cut, hcut⟩) rfl hhdr' hlen' hin'
          hpst.cur_vars_eq hpst.arena_len_eq hpst.wlen_eq hpst.oom_eq hpst.extend_len_eq hcl' hel'
          hpst.arena_eq hpst.frame_dec_eq hpst.mrk_zero hpst.cur_level_le hwv' hws' hlm' hll' ho,
        by rw [hcl', ← hcl_s]; exact hpst.cur_level_le, hdm'.trans hpst.dense_mode_eq⟩,
     fun h0 => fullOtfsInvW_of_failedLit_post (Or.inr ⟨cut, hcut⟩) rfl hhdr' hlen' hin'
       hpst.cur_vars_eq hpst.arena_len_eq hpst.wlen_eq hpst.oom_eq hpst.extend_len_eq hcl' hel'
       hpst.arena_eq hpst.frame_dec_eq hpst.mrk_zero hpst.cur_level_le hwv' hws' hlm' hll'
       (hpst.on_0 h0),
     fun h1 => let ⟨hs', hclt⟩ := hpst.on_1 h1
       ⟨fullSparseInvW_of_failedLit_post hcut rfl hhdr' hlen' hin'
          hpst.cur_vars_eq hpst.arena_len_eq hpst.wlen_eq hpst.oom_eq hpst.extend_len_eq hcl' hel'
          hpst.arena_eq hpst.frame_dec_eq hpst.mrk_zero hpst.cur_level_le hwv' hws' hlm' hll' hs',
        by rw [hcl', ← hcl_s]; exact hclt⟩⟩ hm_out

public theorem legacy_analyze_of_framed_body {Γ : Env} {body : Func [i64] [i64]}
    (hWp : ∀ c : FullCfg, ∀ a m Q X,
      analyzeCallSpecWith (analyzeExtraFrame c) a m Q X →
      Func.wp Γ body a m Q X) :
    ∀ a m Q X, Proof.Analyze.Spec.analyzeSpec a m Q X →
      Func.wp Γ body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨F0, F_cur⟩, R, rfl, hcfg, hext, hlen, ⟨hoom, hsp, hcf⟩, hm, hQ⟩
  obtain ⟨hcv_s, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hsp.2.1.cur_level_le
  refine hWp c (c.hdr, ()) m Q X ⟨F0, F_cur, toFullHdr c s, ext, toArrVals s, R,
    ⟨hoom, analyzeSparseInvW_of_legacy hcfg hext hsp, learnConflictOkW_of_legacy hlen hcf⟩,
    open_analyzeM6 hlen hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  have hotfs' := hpst.otfsInvW
  obtain ⟨s', _, hhdr', hlen', hin', hcv', _, _, _, _, _, _, hcl', hel', hfl', _, hdm', hm_out⟩ :=
    reconstruct_analyzeM6 hotfs'.lengths hm'
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hotfs'.m6) trivial hlen'
    ⟨hpst.ret_cases, by rw [hcv', hpst.cur_vars_eq, hcv_s],
     by rw [hfl']; exact hpst.fuel_le,
     (hin' .work_stk2 (by decide)).trans hpst.work_stk2_eq,
     fun h20 => let ⟨hu, ho, hcle, hdm⟩ := hpst.on_20 h20
       ⟨hu, fullOtfsInvW_of_analyze hhdr' hlen' hin' hcl' hel' ho,
        by rw [hcl', ← hcl_s]; exact hcle, hdm'.trans hdm⟩,
     fun h0 => fullOtfsInvW_of_analyze hhdr' hlen' hin' hcl' hel' (hpst.on_0 h0),
     fun h1 => let ⟨hs', hclt⟩ := hpst.on_1 h1
       ⟨fullSparseInvW_of_analyze hhdr' hlen' hin' hcl' hel' hs',
        by rw [hcl', ← hcl_s]; exact hclt⟩⟩ hm_out

public theorem legacy_analyzeCore_of_framed {Γ : Env}
    (hWp : ∀ c : FullCfg, ∀ a m Q X,
      analyzeCallSpecWith (analyzeExtraFrame c) a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_core_body a m Q X) :
    ∀ a m Q X, Proof.Analyze.Spec.analyzeSpec a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_core_body a m Q X :=
  legacy_analyze_of_framed_body hWp

public theorem legacy_analyze_of_framed {Γ : Env}
    (hWp : ∀ c : FullCfg, ∀ a m Q X,
      analyzeCallSpecWith (analyzeExtraFrame c) a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_body a m Q X) :
    ∀ a m Q X, Proof.Analyze.Spec.analyzeSpec a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_body a m Q X :=
  legacy_analyze_of_framed_body hWp

/-! ## 3. Complete `5`-Row Legacy-to-FrameCalc Refinement (`*_legacy_le` & `analyze_specRowsLe`) -/

public theorem failedLit_legacy_le :
    Proof.Analyze.Spec.anaFailedLitSpec.Le Spec.Analyze.anaFailedLitSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨F0, F_cur, cut⟩, R, rfl, hcfg, hext, hlen,
    ⟨hcut, hpos, hcf⟩, hm, hQ⟩
  obtain ⟨hcv_s, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hcut.2.1.cur_level_le
  refine ⟨F0, F_cur, cut, toFullHdr c s, ext, toArrVals s,
    failedLitExtraFrame c s c.hdr (toFullHdr c s) ⋆ R,
    failedLitPre_of_legacy hcfg hext hcut hpos hcf,
    by rw [← sep_assoc]; exact open_failedLitM6 hlen rfl rfl rfl rfl rfl hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  rw [failedLitExtraFrame_hdr c s c.hdr (toFullHdr c s) h' hpst.cfg_eq hpst.cur_vars_eq
    hpst.wlen_eq] at hm'
  obtain ⟨s', _, hhdr', hlen', hin', hcv', _, _, _, _, _, _, hcl', hel', hfl', _, hdm',
    hwv', hws', hlm', hll', hw2', hm_out⟩ :=
    reconstruct_failedLitM6 hpst.lengths (by rwa [sep_assoc])
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hpst.m6)
    (extFrame_w2aOnly_of_m6ExtW2aRel hpst.ext_w2a) hlen'
    ⟨hpst.ret_cases, by rw [hcv', hpst.cur_vars_eq, hcv_s], hfl'.trans hpst.fuel_eq, hw2',
     fun h20 => let ⟨hu, ho⟩ := hpst.on_20 h20
       ⟨hu, fullOtfsInvW_of_failedLit_post (Or.inr ⟨cut, hcut⟩) rfl hhdr' hlen' hin'
          hpst.cur_vars_eq hpst.arena_len_eq hpst.wlen_eq hpst.oom_eq hpst.extend_len_eq hcl' hel'
          hpst.arena_eq hpst.frame_dec_eq hpst.mrk_zero hpst.cur_level_le hwv' hws' hlm' hll' ho,
        by rw [hcl', ← hcl_s]; exact hpst.cur_level_le, hdm'.trans hpst.dense_mode_eq⟩,
     fun h0 => fullOtfsInvW_of_failedLit_post (Or.inr ⟨cut, hcut⟩) rfl hhdr' hlen' hin'
       hpst.cur_vars_eq hpst.arena_len_eq hpst.wlen_eq hpst.oom_eq hpst.extend_len_eq hcl' hel'
       hpst.arena_eq hpst.frame_dec_eq hpst.mrk_zero hpst.cur_level_le hwv' hws' hlm' hll'
       (hpst.on_0 h0),
     fun h1 => let ⟨hs', hclt⟩ := hpst.on_1 h1
       ⟨fullSparseInvW_of_failedLit_post hcut rfl hhdr' hlen' hin'
          hpst.cur_vars_eq hpst.arena_len_eq hpst.wlen_eq hpst.oom_eq hpst.extend_len_eq hcl' hel'
          hpst.arena_eq hpst.frame_dec_eq hpst.mrk_zero hpst.cur_level_le hwv' hws' hlm' hll' hs',
        by rw [hcl', ← hcl_s]; exact hclt⟩⟩ hm_out

public theorem restoreBump_legacy_le :
    Proof.Analyze.Spec.restoreBumpAnaModeSpec.Le Spec.Analyze.restoreBumpAnaModeSpec := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨⟩, R, rfl, hcfg, hext, hlen, hmz, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨_, _, _, _, _, _, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  refine ⟨toFullHdr c s, ext, toArrVals s,
    restoreBumpExtraFrame c s c.hdr (toFullHdr c s) ⋆ R,
    ⟨m6Geom_of_legacy hcfg hext, restoreBumpLengthsOk_of_legacy hlen, mrkZero_iff_legacy.mpr hmz⟩,
    by rw [← sep_assoc]
       exact open_restoreBumpM6 (RestoreBumpHdrFrame.refl _) rfl hlen ⟨rfl, rfl⟩ rfl hm, ?_⟩
  intro h' ext' vs' m' hpst hm'
  rw [restoreBumpExtraFrame_hdr c s c.hdr (toFullHdr c s) h' hpst.hdr] at hm'
  obtain ⟨s', _, _, hlen', _, hcore', hex', hw2', hm_out⟩ :=
    reconstruct_restoreBumpM6 hpst.lengths (by rwa [sep_assoc])
  have hcore_eq : s'.core = { s.core with mrk := s'.core.mrk, min_clr_len := s'.core.min_clr_len,
                                          repr := s'.core.repr } := by
    rw [hcore', hpst.values_eq, hpst.flags_eq, hpst.level_eq, hpst.reason_eq, hpst.tmp_lits_eq,
      hpst.arena_eq]; rfl
  have hmv' : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hpst.hdr.cfg
  have hmz' : FullMrkZero c s' := fun v hv => by
    rw [hcore']
    exact hpst.mrk_zero v (by rw [hmv', hmv]; exact hv)
  refine hQ () ext' s' m' (m6HdrExtOk_of_m6Geom hpst.m6)
    (extFrame_w2aOnly_of_m6ExtW2aRel hpst.ext_w2a) hlen'
    ⟨hcore_eq, hmz', fun h0 => by rw [hcore', hpst.probing_zero h0]; rfl,
     fun hne => by rw [hcore', hpst.probing_nz hne, hmc], hex', hw2'⟩ hm_out

public theorem analyzeReasons_legacy_le :
    Proof.Analyze.Spec.analyzeReasonsSpec.Le Spec.Analyze.analyzeReasonsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨⟩, R, rfl, hcfg, hext, hlen, hmz, hm, hQ⟩
  obtain ⟨hmv, hac, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, _, _, _, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  have hpre : AnalyzeReasonsPre c.hdr (toFullHdr c s) ext s.core.mrk s.core.lvl s.core.rsns
      s.core.tmp s.core.arena s.scratch.work_stk1 :=
    { m6 := m6Geom_of_legacy hcfg hext, max_vars_lt := hmv.symm ▸ c.hmaxv
      arena_cap_lt := hac.symm ▸ c.harena
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      tmp_len_le := by rw [htl, hmv]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by rw [hmc, hmv]; exact hlen.core_ok.min_clr_len_le
      mrk_len := hmv.symm ▸ hlen.core_ok.mrk_len, lvl_len := hmv.symm ▸ hlen.core_ok.lvl_len
      rsns_len := hmv.symm ▸ hlen.core_ok.rsns_len
      tmp_len_arr := hmv.symm ▸ hlen.core_ok.tmp_len_arr
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      ws1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      mrk_zero := mrkZero_iff_legacy.mpr hmz }
  refine ⟨toFullHdr c s, ext, s.core.mrk, s.core.lvl, s.core.rsns, s.core.tmp, s.core.arena,
    s.scratch.work_stk1, reasonsExtraFrame c s c.hdr (toFullHdr c s) ⋆ R, hpre,
    by rw [← sep_assoc]
       exact open_reasonsM6 (RestoreBumpHdrFrame.refl _) rfl hlen ⟨rfl, rfl⟩ rfl hm, ?_⟩
  intro mcl' ticks' ext' mrk' ws1' m'; dsimp only; intro hpst hm'
  let h' := analyzeReasonsHdr (toFullHdr c s) mcl' ticks'
  have hfr' : RestoreBumpHdrFrame (toFullHdr c s) h' := ⟨rfl, rfl, rfl⟩
  rw [reasonsExtraFrame_hdr c s c.hdr (toFullHdr c s) h' hfr'] at hm'
  have hb' : AnalyzeReasonsBounds c.hdr h' ext' mrk' s.core.lvl s.core.rsns s.core.tmp s.core.arena
      ws1' :=
    { m6 := hpst.m6, max_vars_lt := hpre.max_vars_lt, arena_cap_lt := hpre.arena_cap_lt
      cur_vars_le := hpre.cur_vars_le, arena_len_le := hpre.arena_len_le
      tmp_len_le := hpre.tmp_len_le, min_clr_len_le := hpst.mcl_le
      mrk_len := hpst.mrk_len.trans hpre.mrk_len, lvl_len := hpre.lvl_len
      rsns_len := hpre.rsns_len, tmp_len_arr := hpre.tmp_len_arr, ar_len := hpre.ar_len
      ws1_len := hpst.ws1_len.trans hpre.ws1_len }
  obtain ⟨s', _, _, hlen', hcore', hws1', hex', hw2', hm_out⟩ :=
    reconstruct_reasonsM6 hb' (by rwa [sep_assoc])
  have hcore_eq :
      s'.core = { s.core with mrk := s'.core.mrk, min_clr_len := s'.core.min_clr_len } := by
    rw [hcore']
  have hmcl_s' : s'.core.min_clr_len = mcl'.toNat := by rw [hcore']; rfl
  refine hQ () ext' s' m' (m6HdrExtOk_of_m6Geom hpst.m6)
    (extFrame_w2aOnly_of_m6ExtW2aRel hpst.ext_w2a) hlen'
    ⟨hcore_eq, fun v hv => by rw [hcore']; exact hpst.mrk_zero v (hmv.symm ▸ hv),
     fun h0 => by
       obtain ⟨h1, h2⟩ := hpst.probing_zero h0
       exact ⟨by rw [hmcl_s', ← hcv]; exact h1,
         fun k hk => by rw [hws1', ← hcv]; exact h2 k (hmcl_s' ▸ hk)⟩,
     fun hne => by rw [hmcl_s', hpst.probing_nz hne, hmc], hex', hw2'⟩ hm_out

public theorem analyzeCore_legacy_le :
    Proof.Analyze.Spec.analyzeSpec.Le Spec.Analyze.analyzeCoreSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨F0, F_cur⟩, R, rfl, hcfg, hext, hlen, ⟨hoom, hsp, hcf⟩, hm, hQ⟩
  obtain ⟨hcv_s, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hsp.2.1.cur_level_le
  refine ⟨F0, F_cur, toFullHdr c s, ext, toArrVals s,
    analyzeExtraFrame c c.hdr (toFullHdr c s) ⋆ R,
    ⟨hoom, analyzeSparseInvW_of_legacy hcfg hext hsp, learnConflictOkW_of_legacy hlen hcf⟩,
    by rw [← sep_assoc]; exact open_analyzeM6 hlen hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  have hotfs' := hpst.otfsInvW
  rw [analyzeExtraFrame_cfgEq c c.hdr (toFullHdr c s) h' hpst.cfg_eq hpst.cur_vars_eq] at hm'
  obtain ⟨s', _, hhdr', hlen', hin', hcv', _, _, _, _, _, _, hcl', hel', hfl', _, hdm', hm_out⟩ :=
    reconstruct_analyzeM6 hotfs'.lengths (by rwa [sep_assoc])
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hotfs'.m6) trivial hlen'
    ⟨hpst.ret_cases, by rw [hcv', hpst.cur_vars_eq, hcv_s], by rw [hfl']; exact hpst.fuel_le,
     (hin' .work_stk2 (by decide)).trans hpst.work_stk2_eq,
     fun h20 => let ⟨hu, ho, hcle, hdm⟩ := hpst.on_20 h20
       ⟨hu, fullOtfsInvW_of_analyze hhdr' hlen' hin' hcl' hel' ho,
        by rw [hcl', ← hcl_s]; exact hcle, hdm'.trans hdm⟩,
     fun h0 => fullOtfsInvW_of_analyze hhdr' hlen' hin' hcl' hel' (hpst.on_0 h0),
     fun h1 => let ⟨hs', hclt⟩ := hpst.on_1 h1
       ⟨fullSparseInvW_of_analyze hhdr' hlen' hin' hcl' hel' hs',
        by rw [hcl', ← hcl_s]; exact hclt⟩⟩ hm_out

public theorem analyze_legacy_le :
    Proof.Analyze.Spec.analyzeSpec.Le Spec.Analyze.analyzeSpec :=
  analyzeCore_legacy_le

/-- Complete `5`-row refinement across all rows of `Proof.Analyze.Spec.specs` vs
`Spec.Analyze.specs`. -/
public theorem analyze_specRowsLe :
    SpecRowsLe Proof.Analyze.Spec.specs Spec.Analyze.specs :=
  .cons (SpecEntryLe.of_same failedLit_legacy_le) <|
  .cons (SpecEntryLe.of_same restoreBump_legacy_le) <|
  .cons (SpecEntryLe.of_same analyzeReasons_legacy_le) <|
  .cons (SpecEntryLe.of_same analyzeCore_legacy_le) <|
  .cons (SpecEntryLe.of_same analyze_legacy_le) .nil

end LeanQbe.T.Examples.Kissat.Proof.Analyze.Shim
