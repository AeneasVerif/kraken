/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Analyze.ShimFrames
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Bump.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Deduce.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Learn.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed Legacy Callee Adapters for `Proof.Analyze.Cert` (`Proof.Analyze.ShimAdapters`)

Adapts every legacy upstream callee contract (`Backtrack`, `Bump`, `Deduce`, `Learn`, `Limits`,
`Tiers`, and intra-segment `Analyze`) to the `*With F` call contracts expected by
`Proofs.Analyze.*_wp_framed`. (`Minimize` already uses `Spec.Minimize` directly.)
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

/-! ## 1. Pure Helpers for `AgreesExcept` & Core-Preserving Calls -/

private theorem bumpCoreMask_to_hdrFrame {c : FullCfg} {s s' : FullState}
    (h : AgreesExcept Bump.Spec.bumpAnalyzedCoreMask s.core s'.core)
    (hext : ScratchModifies.extPres s s') :
    RestoreBumpHdrFrame (toFullHdr c s) (toFullHdr c s') ∧
    s'.core.vals = s.core.vals ∧ s'.core.flags = s.core.flags ∧
    s'.core.lvl = s.core.lvl ∧ s'.core.rsns = s.core.rsns ∧
    s'.core.tmp = s.core.tmp ∧ s'.core.arena = s.core.arena ∧
    restoreBumpCoreMask s'.core = restoreBumpCoreMask s.core := by
  unfold AgreesExcept Bump.Spec.bumpAnalyzedCoreMask at h
  rcases s with ⟨kc, sc⟩; rcases s' with ⟨kc', sc'⟩
  cases kc; cases kc'
  simp only [FullCoreState.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, _, h25, h26, h27, h28, h29, h30, _, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, _, h41, h42, h43⟩ := h
  refine ⟨⟨rfl, ?_, by dsimp only [toFullHdr]; rw [hext.2]⟩,
    by dsimp only; simp only [h29], by dsimp only; simp only [h31],
    by dsimp only; simp only [h32], by dsimp only; simp only [h33],
    by dsimp only; simp only [h36], by dsimp only; simp only [h42], ?_⟩
  · dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28]
  · dsimp only [restoreBumpCoreMask]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h30, h34, h35, h37, h38, h39, h40, h41, h43]

private theorem fullCutInvW_of_coreEq {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {s s' : FullState} (hc : FullCutInvW c F0 F_cur cut s)
    (hlen' : s'.LengthsOk c) (hco : s'.core = s.core) (hext : ScratchModifies.extPres s s') :
    FullCutInvW c F0 F_cur cut s' := by
  obtain ⟨_, hw, hlm, hnd, ⟨hll, hel⟩, hdm⟩ := hc
  refine ⟨hlen', hco.symm ▸ hw,
    ⟨fun v hv => by change s'.core.mrk[v]?.getD 0#8 = 0#8; rw [hco]; exact hlm.1 v hv,
     fun l hl => by change s'.core.lit_mark[l]?.getD 0#8 = 0#8; rw [hco]; exact hlm.2 l hl⟩,
    fun r hr hng => by
      change ((fullArenaClauseLitsCore s'.core r).map (· / 2)).Nodup
      change r ∈ fullArenaClauseRefsCore s'.core at hr
      change fullArenaClauseGarbCore s'.core r = false at hng
      rw [hco] at hr hng ⊢; exact hnd r hr hng,
    ⟨fun i hi => by
      change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
      rw [hext.1, hco]; exact hll i hi, by rw [hext.2]; exact hel⟩,
    by rw [hco]; exact hdm⟩

private theorem fullOtfsInvW_of_coreEq {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s s' : FullState} (ho : FullOtfsInvW c F0 F_cur s)
    (hlen' : s'.LengthsOk c) (hco : s'.core = s.core) (hext : ScratchModifies.extPres s s') :
    FullOtfsInvW c F0 F_cur s' := by
  obtain ⟨_, hw, hlm, hnd, ⟨hll, hel⟩, hdm⟩ := ho
  refine ⟨hlen', hco.symm ▸ hw,
    ⟨fun v hv => by change s'.core.mrk[v]?.getD 0#8 = 0#8; rw [hco]; exact hlm.1 v hv,
     fun l hl => by change s'.core.lit_mark[l]?.getD 0#8 = 0#8; rw [hco]; exact hlm.2 l hl⟩,
    fun r hr hng => by
      change ((fullArenaClauseLitsCore s'.core r).map (· / 2)).Nodup
      change r ∈ fullArenaClauseRefsCore s'.core at hr
      change fullArenaClauseGarbCore s'.core r = false at hng
      rw [hco] at hr hng ⊢; exact hnd r hr hng,
    ⟨fun i hi => by
      change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
      rw [hext.1, hco]; exact hll i hi, by rw [hext.2]; exact hel⟩,
    by rw [hco]; exact hdm⟩

private theorem fullCutInvW_of_mrkMclRepr {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {s s' : FullState} (hc : FullCutInvW c F0 F_cur cut s)
    (hlen' : s'.LengthsOk c)
    (hco : s'.core = { s.core with mrk := s'.core.mrk, min_clr_len := s'.core.min_clr_len,
                                   repr := s'.core.repr })
    (hmz : FullMrkZero c s') (hext : ScratchModifies.extPres s s') :
    FullCutInvW c F0 F_cur cut s' := by
  obtain ⟨_, hw, hlm, hnd, ⟨hll, hel⟩, hdm⟩ := hc
  have hhw : FullWitnessCutInv c F0 F_cur cut s'.core := by
    rw [hco]
    exact
      { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
        arena := ⟨hw.arena.len_ok, hw.arena.refs_wf, hw.arena.shrk_term,
          hw.arena.lits_lt, hw.arena.entails⟩
        watches := hw.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
        bcp_ok := hw.bcp_ok.with_eq rfl rfl rfl rfl rfl rfl
        cur_level_le := hw.cur_level_le
        trail_lits_lt := hw.trail_lits_lt, trail_vars_nodup := hw.trail_vars_nodup
        vals_domain := hw.vals_domain, vals_true_iff := hw.vals_true_iff
        vals_false_iff := hw.vals_false_iff, lvl_le := hw.lvl_le, dec_earliest := hw.dec_earliest
        levels_inhabited := hw.levels_inhabited, level0_sound := hw.level0_sound
        trail_pos_inv := hw.trail_pos_inv, level0_rsn_none := hw.level0_rsn_none
        frame_trail_lt := hw.frame_trail_lt, frame_trail_mono := hw.frame_trail_mono
        frame_trail_before_lt := hw.frame_trail_before_lt, frame_dec_lt := hw.frame_dec_lt
        reason_inv_below := hw.reason_inv_below, reason_lit_mem_below := hw.reason_lit_mem_below
        cut_le := hw.cut_le, reason_inv_cut := hw.reason_inv_cut
        reason_lit_mem_cut := hw.reason_lit_mem_cut }
  refine ⟨hlen', hhw,
    ⟨hmz, fun l hl => by change s'.core.lit_mark[l]?.getD 0#8 = 0#8; rw [hco]; exact hlm.2 l hl⟩,
    fun r hr hng => by
      change ((fullArenaClauseLitsCore s'.core r).map (· / 2)).Nodup
      change r ∈ fullArenaClauseRefsCore s'.core at hr
      change fullArenaClauseGarbCore s'.core r = false at hng
      rw [hco] at hr hng ⊢; exact hnd r hr hng,
    ⟨fun i hi => by
      change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
      rw [hext.1, hco]; exact hll i hi, by rw [hext.2]; exact hel⟩,
    by rw [hco]; exact hdm⟩

private theorem fullOtfsInvW_of_mrkMcl {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s s' : FullState} (ho : FullOtfsInvW c F0 F_cur s) (hlen' : s'.LengthsOk c)
    (hco : s'.core = { s.core with mrk := s'.core.mrk, min_clr_len := s'.core.min_clr_len })
    (hmz : FullMrkZero c s') (hext : ScratchModifies.extPres s s') :
    FullOtfsInvW c F0 F_cur s' := by
  obtain ⟨_, hw, hlm, hnd, ⟨hll, hel⟩, hdm⟩ := ho
  have hhw : FullOtfsWitnessInv c F0 F_cur s'.core := by
    rw [hco]
    exact
      { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
        arena := ⟨hw.arena.len_ok, hw.arena.refs_wf, hw.arena.shrk_term,
          hw.arena.lits_lt, hw.arena.entails⟩
        watches := hw.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
        bcp_ok := hw.bcp_ok.with_eq rfl rfl rfl rfl rfl rfl
        cur_level_le := hw.cur_level_le
        trail_lits_lt := hw.trail_lits_lt, trail_vars_nodup := hw.trail_vars_nodup
        vals_domain := hw.vals_domain, vals_true_iff := hw.vals_true_iff
        vals_false_iff := hw.vals_false_iff, lvl_le := hw.lvl_le, dec_earliest := hw.dec_earliest
        levels_inhabited := hw.levels_inhabited, level0_sound := hw.level0_sound
        trail_pos_inv := hw.trail_pos_inv, level0_rsn_none := hw.level0_rsn_none
        frame_trail_lt := hw.frame_trail_lt, frame_trail_mono := hw.frame_trail_mono
        frame_trail_before_lt := hw.frame_trail_before_lt, frame_dec_lt := hw.frame_dec_lt
        reason_inv_below := hw.reason_inv_below, reason_lit_mem_below := hw.reason_lit_mem_below }
  refine ⟨hlen', hhw,
    ⟨hmz, fun l hl => by change s'.core.lit_mark[l]?.getD 0#8 = 0#8; rw [hco]; exact hlm.2 l hl⟩,
    fun r hr hng => by
      change ((fullArenaClauseLitsCore s'.core r).map (· / 2)).Nodup
      change r ∈ fullArenaClauseRefsCore s'.core at hr
      change fullArenaClauseGarbCore s'.core r = false at hng
      rw [hco] at hr hng ⊢; exact hnd r hr hng,
    ⟨fun i hi => by
      change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
      rw [hext.1, hco]; exact hll i hi, by rw [hext.2]; exact hel⟩,
    by rw [hco]; exact hdm⟩

private theorem fullSparseInvW_of_bumpFalse {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s s' : FullState} (hs : FullSparseInvW c F0 F_cur s) (hlen' : s'.LengthsOk c)
    (hag : AgreesExcept Bump.Spec.bumpAnalyzedCoreMask s.core s'.core)
    (hmrk : s'.core.mrk = s.core.mrk) (hmcl : s'.core.min_clr_len = s.core.min_clr_len)
    (hext : ScratchModifies.extPres s s') :
    FullSparseInvW c F0 F_cur s' := by
  have hco : s'.core = { s.core with repr := s'.core.repr } := by
    unfold AgreesExcept Bump.Spec.bumpAnalyzedCoreMask at hag
    rcases s with ⟨kc, sc⟩; rcases s' with ⟨kc', sc'⟩
    cases kc; cases kc'
    simp only [FullCoreState.mk.injEq] at hag hmrk hmcl ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, _, h25, h26, h27, h28, h29, h30, _, h31, h32, h33, h34, h35, h36,
      h37, h38, h39, h40, _, h41, h42, h43⟩ := hag
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, hmcl, h25, h26, h27, h28, h29, h30, hmrk, h31, h32, h33, h34,
      h35, h36, h37, h38, h39, h40, h41, h42, h43, and_self]
  obtain ⟨_, hw, hlm, hnd, ⟨hll, hel⟩, hdm⟩ := hs
  have hhw : FullWitnessInv c F0 F_cur s'.core := by
    rw [hco]
    exact
      { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
        arena := ⟨hw.arena.len_ok, hw.arena.refs_wf, hw.arena.shrk_term,
          hw.arena.lits_lt, hw.arena.entails⟩
        watches := hw.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
        bcp_ok := hw.bcp_ok.with_eq rfl rfl rfl rfl rfl rfl
        cur_level_le := hw.cur_level_le
        trail_lits_lt := hw.trail_lits_lt, trail_vars_nodup := hw.trail_vars_nodup
        vals_domain := hw.vals_domain, vals_true_iff := hw.vals_true_iff
        vals_false_iff := hw.vals_false_iff, lvl_le := hw.lvl_le, dec_earliest := hw.dec_earliest
        levels_inhabited := hw.levels_inhabited, level0_sound := hw.level0_sound
        trail_pos_inv := hw.trail_pos_inv, level0_rsn_none := hw.level0_rsn_none
        frame_trail_lt := hw.frame_trail_lt, frame_trail_mono := hw.frame_trail_mono
        frame_trail_before_lt := hw.frame_trail_before_lt, frame_dec_lt := hw.frame_dec_lt
        reason_inv := hw.reason_inv, reason_lit_mem := hw.reason_lit_mem }
  refine ⟨hlen', hhw,
    ⟨fun v hv => by change s'.core.mrk[v]?.getD 0#8 = 0#8; rw [hco]; exact hlm.1 v hv,
     fun l hl => by change s'.core.lit_mark[l]?.getD 0#8 = 0#8; rw [hco]; exact hlm.2 l hl⟩,
    fun r hr hng => by
      change ((fullArenaClauseLitsCore s'.core r).map (· / 2)).Nodup
      change r ∈ fullArenaClauseRefsCore s'.core at hr
      change fullArenaClauseGarbCore s'.core r = false at hng
      rw [hco] at hr hng ⊢; exact hnd r hr hng,
    ⟨fun i hi => by
      change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
      rw [hext.1, hco]; exact hll i hi, by rw [hext.2]; exact hel⟩,
    by rw [hco]; exact hdm⟩

private theorem fullConflictOkCut_of_coreEq {F_cur : List (List Nat)} {cut : Nat}
    {s s' : FullState} (hcf : FullConflictOkCut F_cur cut s) (hco : s'.core = s.core) :
    FullConflictOkCut F_cur cut s' := by
  unfold FullConflictOkCut FullConflictOkW fullArenaClauseLits fullArenaClauseRefs
    fullArenaClauseGarb at hcf ⊢
  rw [hco]; exact hcf

private theorem fullConflictOkCut_of_mrkMclRepr {F_cur : List (List Nat)} {cut : Nat}
    {s s' : FullState} (hcf : FullConflictOkCut F_cur cut s)
    (hco : s'.core = { s.core with mrk := s'.core.mrk, min_clr_len := s'.core.min_clr_len,
                                   repr := s'.core.repr }) :
    FullConflictOkCut F_cur cut s' := by
  unfold FullConflictOkCut FullConflictOkW fullArenaClauseLits fullArenaClauseRefs
    fullArenaClauseGarb at hcf ⊢
  rw [hco]; exact hcf

/-! ## 2. Callee Adapters for `kissat_analyze_reason_side_literals` (`exactHdr := false`) -/

public theorem adapt_reasons_w2a {Γ : Env} {nm : Sym} {ea rs : List Ty}
    (c : FullCfg) (s0 : FullState) (hFn : Γ.Has nm (m6HdrW2aSpec ea rs)) :
    Γ.Has nm (reasonsM6CallSpecWith false (reasonsExtraFrame c s0) ea rs ExtFrame.w2aOnly.rel) := by
  intro args m Q X ⟨h, ext, mrk, lvl, rsns, tmp, ar, ws1, R, hb, hm, hQ⟩
  obtain ⟨s, hp_eq, hhdr, hlen, hcore, hws1, hex, hw2, hmf⟩ := reconstruct_reasonsM6 hb hm
  refine hFn args m Q X
    (m6HdrW2aSpec_of hp_eq (M6HdrCfgOk_of_le (by rw [← hp_eq]; exact hb.m6.cfg))
      hb.m6.len hlen hmf ?_)
  intro r ext' s' m' hco' hlen' hsp' hext' hw2a' hm'
  have hex' : ScratchModifies.extPres s0 s' :=
    ⟨hsp'.1.1.1.trans hex.1, hsp'.1.1.2.trans hex.2⟩
  have hw2' : s'.scratch.work_stk2 = s0.scratch.work_stk2 := hsp'.1.2.2.1.trans hw2
  have hfr_s : RestoreBumpHdrFrame (toFullHdr c s) (toFullHdr c s') :=
    ⟨rfl, by dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs]; rw [hco'],
     by dsimp only [toFullHdr]; rw [hsp'.1.1.2]⟩
  have hfr_0s : RestoreBumpHdrFrame (toFullHdr c s0) (toFullHdr c s) :=
    ⟨rfl, by dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs]; rw [hcore],
     by dsimp only [toFullHdr]; rw [hex.2]⟩
  have hfr_0 : RestoreBumpHdrFrame (toFullHdr c s0) (toFullHdr c s') := hfr_0s.trans hfr_s
  have hmask' : reasonsCoreMask s'.core = reasonsCoreMask s0.core := by
    rw [hco', hcore]; rfl
  have hm_out := open_reasonsM6 hfr_0 hmask' hlen' hex' hw2' hm'
  rw [hco', hcore, hsp'.1.2.1, hws1] at hm_out
  exact hQ r (toFullHdr c s') ext' m'
    ⟨hhdr ▸ hfr_s, by rw [← hhdr]; dsimp only [toFullHdr]; rw [hco']⟩
    ⟨hb.m6.cfg, hext'⟩ hw2a' (by rwa [hp_eq])

public theorem adapt_reasons_drAllow {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hFn : Γ.Has "kissat_decision_rate_allow" m6HdrDrAllowSpec) :
    Γ.Has "kissat_decision_rate_allow"
      (reasonsM6CallSpecWith false (reasonsExtraFrame c s0) [] [.bool] ExtFrame.w2aOnly.rel) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, mrk, lvl, rsns, tmp, ar, ws1, R, hb, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hcore, hws1, hex, hw2, hmf⟩ := reconstruct_reasonsM6 hb hm
  refine hFn (c.hdr, ()) m Q X (m6HdrDrAllowSpec_of hb.m6.cfg hb.m6.len hlen hmf ?_)
  intro r ext' m' hinit' hpres' hm'
  have hfr_0 : RestoreBumpHdrFrame (toFullHdr c s0) (toFullHdr c s) :=
    ⟨rfl, by dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs]; rw [hcore],
     by dsimp only [toFullHdr]; rw [hex.2]⟩
  have hmask : reasonsCoreMask s.core = reasonsCoreMask s0.core := by rw [hcore]; rfl
  have hm_out := open_reasonsM6 hfr_0 hmask hlen hex hw2 hm'
  rw [hhdr] at hm_out
  have h6 : s.core.mrk = mrk ∧ s.core.lvl = lvl ∧ s.core.rsns = rsns ∧
      s.core.tmp = tmp ∧ s.core.arena = ar := by rw [hcore]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2, hws1] at hm_out
  exact hQ (r, ()) h ext' m' ⟨RestoreBumpHdrFrame.refl h, rfl⟩
    ⟨hb.m6.cfg, hinit'.1⟩
    (fun hi => ⟨hinit', by rw [hpres' hi]; exact Proof.Spec.M6ExtW2bPres.refl _⟩) hm_out

/-! ## 3. Callee Adapters for `kissat_restore_bump_analyzed_mode` -/

public theorem adapt_restore_bump {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hBump : Γ.Has "kissat_bump_analyzed" Bump.Spec.bumpAnalyzedModeSpec) :
    Γ.Has "kissat_bump_analyzed"
      (bumpAnalyzedSpecWith (restoreBumpExtraFrame c s0) ExtFrame.w2aOnly.rel) := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hl, hbp, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, hcore, hex, hw2, hmf⟩ := reconstruct_restoreBumpM6 hl hm
  have hmk : s.core.mrk = vs.mark := hin .mark (by decide)
  have hws1 : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
  obtain ⟨hcv_s, _, _, _, _, _, hmc_s⟩ := hdr_cur_toNat_eqs c s hlen
  have hpre_s : Bump.Spec.FullBumpPre ar c s := by
    unfold Bump.Spec.FullBumpPre
    cases ar
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [BumpPre] at hbp
      rw [← hmc_s, ← hcv_s, hhdr, hws1]; exact hbp
    · simp only [↓reduceIte]; dsimp only [BumpPre] at hbp
      exact (anaMarksCov_iff_legacy hlen).mp (by rw [hhdr, hmk, hws1]; exact hbp)
  refine hBump (c.hdr, ar, ()) m Q X
    ⟨c, ext, s, (), R, rfl, hm6.cfg, hm6.len, hlen, hpre_s, hmf, ?_⟩
  rintro ⟨⟩ ext' s' m' hext' hw2a' hlen' ⟨hag, hcov', hnr1, hnr2, hex_ss', hw2_ss'⟩ hm'
  obtain ⟨hfr_ss', hva', hfl', hlv', hrs', htp', har', hmask_ss'⟩ :=
    bumpCoreMask_to_hdrFrame (c := c) hag hex_ss'
  have hfr_0s : RestoreBumpHdrFrame (toFullHdr c s0) (toFullHdr c s) :=
    ⟨rfl, by dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs]; rw [hcore],
     by dsimp only [toFullHdr]; rw [hex.2]⟩
  have hfr_0 : RestoreBumpHdrFrame (toFullHdr c s0) (toFullHdr c s') := hfr_0s.trans hfr_ss'
  have hmask_0 : restoreBumpCoreMask s'.core = restoreBumpCoreMask s0.core :=
    hmask_ss'.trans (by rw [hcore]; rfl)
  have hex_0 : ScratchModifies.extPres s0 s' := ⟨hex_ss'.1.trans hex.1, hex_ss'.2.trans hex.2⟩
  have hw2_0 : s'.scratch.work_stk2 = s0.scratch.work_stk2 := hw2_ss'.trans hw2
  obtain ⟨_, _, _, _, _, _, hmc_s'⟩ := hdr_cur_toNat_eqs c s' hlen'
  refine hQ (toFullHdr c s') ext' (toArrVals s') m'
    { hdr := hhdr ▸ hfr_ss', m6 := ⟨hm6.cfg, hext'⟩
      ext_w2a := hw2a'
      lengths := restoreBumpLengthsOk_of_legacy hlen'
      values_eq := hva'.trans (hin .values (by decide))
      flags_eq := hfl'.trans (hin .flags (by decide))
      level_eq := hlv'.trans (hin .level (by decide))
      reason_eq := hrs'.trans (hin .reason (by decide))
      tmp_lits_eq := htp'.trans (hin .tmp_lits (by decide))
      arena_eq := har'.trans (hin .arena (by decide))
      cov_pres := fun hcv_in => (anaMarksCov_iff_legacy hlen').mpr
        (hcov' ((anaMarksCov_iff_legacy hlen).mp (by rw [hhdr, hmk, hws1]; exact hcv_in)))
      no_reasons := fun hfalse => by
        obtain ⟨hm1, hm2, he3⟩ := hnr1 hfalse
        exact ⟨hm1.trans hmk, by rw [← hhdr]; dsimp only [toFullHdr]; rw [hm2], he3,
          fun k hk => by rw [← hhdr, hcv_s]; exact hnr2 hfalse k (hmc_s' ▸ hk)⟩ }
    (open_restoreBumpM6 hfr_0 hmask_0 hlen' hex_0 hw2_0 hm')

public theorem adapt_restore_reset {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hClr : Γ.Has "kissat_reset_analyzed" Deduce.Spec.fullClearAnaSpec) :
    Γ.Has "kissat_reset_analyzed" (restoreResetSpecWith (restoreBumpExtraFrame c s0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hl, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, hcore, hex, hw2, hmf⟩ := reconstruct_restoreBumpM6 hl hm
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hmk : s.core.mrk = vs.mark := hin .mark (by decide)
  have hws1 : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
  refine hClr (c.hdr, ()) m Q X ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen,
    fullM6_focus_fullMem hmf, ?_⟩
  intro mrk' m' hml' hpres' _ hall0' hm'
  let s' : FullState := { s with core := { s.core with mrk := mrk', min_clr_len := 0 } }
  have hhdr' : toFullHdr c s' = h.set_min_clr_len 0#64 := by rw [← hhdr]; rfl
  have hlen' : s'.LengthsOk c :=
    ⟨{ hlen.core_ok with mrk_len := hml', min_clr_len_le := Nat.zero_le _ }, hlen.scratch_ok⟩
  have hfr_0 : RestoreBumpHdrFrame (toFullHdr c s0) (toFullHdr c s') :=
    ⟨rfl, by dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs, s']; rw [hcore],
     by dsimp only [toFullHdr, s']; rw [hex.2]⟩
  have hmask_0 : restoreBumpCoreMask s'.core = restoreBumpCoreMask s0.core := by
    dsimp only [s']; rw [hcore]; rfl
  have hm_out := open_restoreBumpM6 hfr_0 hmask_0 hlen' hex hw2 (fullM6_unfocus_fullMem hm')
  rw [hhdr'] at hm_out
  have ha1 : ArrSet (h.set_min_clr_len 0#64) restoreBumpArrays (toArrVals s') =
      ArrSet (h.set_min_clr_len 0#64) restoreBumpArrays { vs with mark := mrk' } :=
    ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact hin _ ha | exact absurd ha (by decide)
  dsimp only [RestoreBumpMem] at hm_out; rw [ha1] at hm_out
  exact hQ mrk' m' (hml'.trans hmv_h.symm)
    (fun v hv hz => hpres' v (hmv_h ▸ hv) (by rw [hmk]; exact hz))
    (fun hcov v hv =>
      hall0' ((anaMarksCov_iff_legacy hlen).mp (by rw [hhdr, hmk, hws1]; exact hcov))
      v (hmv_h ▸ hv))
    hm_out

/-! ## 4. Callee Adapters for `kissat_analyze_failed_literal` -/

public theorem adapt_fl_reset {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hClr : Γ.Has "kissat_reset_analyzed" Deduce.Spec.fullClearAnaSpec) :
    Γ.Has "kissat_reset_analyzed" (flResetSpecWith (failedLitExtraFrame c s0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hl, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, _, _, _, _, _, _, _, _, _, _, _, _,
    hwv, hws, hlm, hll, hw2, hmf⟩ := reconstruct_failedLitM6 hl hm
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hmk : s.core.mrk = vs.mark := hin .mark (by decide)
  have hws1 : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
  refine hClr (c.hdr, ()) m Q X ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen,
    fullM6_focus_fullMem hmf, ?_⟩
  intro mrk' m' hml' hpres' _ hall0' hm'
  let s' : FullState := { s with core := { s.core with mrk := mrk', min_clr_len := 0 } }
  have hhdr' : toFullHdr c s' = h.set_min_clr_len 0#64 := by rw [← hhdr]; rfl
  have hlen' : s'.LengthsOk c :=
    ⟨{ hlen.core_ok with mrk_len := hml', min_clr_len_le := Nat.zero_le _ }, hlen.scratch_ok⟩
  have hm_out := open_failedLitM6 hlen' hwv hws hlm hll hw2 (fullM6_unfocus_fullMem hm')
  rw [hhdr'] at hm_out
  have ha1 : ArrSet (h.set_min_clr_len 0#64) failedLitArrays (toArrVals s') =
      ArrSet (h.set_min_clr_len 0#64) failedLitArrays { vs with mark := mrk' } :=
    ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact hin _ ha | exact absurd ha (by decide)
  dsimp only [FailedLitMem] at hm_out; rw [ha1] at hm_out
  exact hQ mrk' m' (hml'.trans hmv_h.symm)
    (fun v hv hz => hpres' v (hmv_h ▸ hv) (by rw [hmk]; exact hz))
    (fun hcov v hv =>
      hall0' ((anaMarksCov_iff_legacy hlen).mp (by rw [hhdr, hmk, hws1]; exact hcov))
      v (hmv_h ▸ hv))
    hm_out

public theorem adapt_fl_bump {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hBump : Γ.Has "kissat_bump_analyzed" Bump.Spec.bumpAnalyzedModeSpec) :
    Γ.Has "kissat_bump_analyzed"
      (flBumpSpecWith (failedLitExtraFrame c s0) ExtFrame.w2aOnly.rel) := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hl, hbp, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, _, _, _, _, _, _, _, _, _, _, _, _,
    hwv, hws, hlm, hll, hw2, hmf⟩ := reconstruct_failedLitM6 hl hm
  have hmk : s.core.mrk = vs.mark := hin .mark (by decide)
  have hws1 : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
  obtain ⟨hcv_s, _, _, _, _, _, hmc_s⟩ := hdr_cur_toNat_eqs c s hlen
  have hpre_s : Bump.Spec.FullBumpPre ar c s := by
    unfold Bump.Spec.FullBumpPre
    cases ar
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [BumpPre] at hbp
      rw [← hmc_s, ← hcv_s, hhdr, hws1]; exact hbp
    · simp only [↓reduceIte]; dsimp only [BumpPre] at hbp
      exact (anaMarksCov_iff_legacy hlen).mp (by rw [hhdr, hmk, hws1]; exact hbp)
  refine hBump (c.hdr, ar, ()) m Q X
    ⟨c, ext, s, (), R, rfl, hm6.cfg, hm6.len, hlen, hpre_s, hmf, ?_⟩
  rintro ⟨⟩ ext' s' m' hext' hw2a' hlen' ⟨hag, hcov', hnr1, hnr2, hex_ss', hw2_ss'⟩ hm'
  obtain ⟨hfr_ss', hva', hfl', hlv', hrs', htp', har', _⟩ :=
    bumpCoreMask_to_hdrFrame (c := c) hag hex_ss'
  have hco_same : s'.core.wvec = s.core.wvec ∧ s'.core.wstk = s.core.wstk ∧
      s'.core.lit_mark = s.core.lit_mark ∧ s'.core.trl = s.core.trl ∧
      s'.core.trail_pos = s.core.trail_pos ∧ s'.core.frame_trail = s.core.frame_trail ∧
      s'.core.frame_dec = s.core.frame_dec := by
    unfold AgreesExcept Bump.Spec.bumpAnalyzedCoreMask at hag
    rcases s with ⟨kc, _⟩; rcases s' with ⟨kc', _⟩; cases kc; cases kc'
    simp only [FullCoreState.mk.injEq] at hag
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, h30, _, _, _, _, h34, h35, _, _, h38, h39, h40, _, _, _, h43⟩ := hag
    dsimp only
    exact ⟨by simp only [h40], by simp only [h43], by simp only [h30], by simp only [h34],
      by simp only [h35], by simp only [h38], by simp only [h39]⟩
  obtain ⟨_, _, _, _, _, _, hmc_s'⟩ := hdr_cur_toNat_eqs c s' hlen'
  refine hQ (toFullHdr c s') ext' (toArrVals s') m'
    { hdr := hhdr ▸ hfr_ss', m6 := ⟨hm6.cfg, hext'⟩
      ext_w2a := hw2a'
      lengths := restoreBumpLengthsOk_of_legacy hlen'
      values_eq := hva'.trans (hin .values (by decide))
      flags_eq := hfl'.trans (hin .flags (by decide))
      level_eq := hlv'.trans (hin .level (by decide))
      reason_eq := hrs'.trans (hin .reason (by decide))
      tmp_lits_eq := htp'.trans (hin .tmp_lits (by decide))
      arena_eq := har'.trans (hin .arena (by decide))
      cov_pres := fun hcv_in => (anaMarksCov_iff_legacy hlen').mpr
        (hcov' ((anaMarksCov_iff_legacy hlen).mp (by rw [hhdr, hmk, hws1]; exact hcv_in)))
      no_reasons := fun hfalse => by
        obtain ⟨hm1, hm2, he3⟩ := hnr1 hfalse
        exact ⟨hm1.trans hmk, by rw [← hhdr]; dsimp only [toFullHdr]; rw [hm2], he3,
          fun k hk => by rw [← hhdr, hcv_s]; exact hnr2 hfalse k (hmc_s' ▸ hk)⟩ }
    (failedLitLengthsOk_of_legacy hlen')
    (hco_same.2.2.2.1.trans (hin .trail (by decide)))
    (hco_same.2.2.2.2.1.trans (hin .trail_pos (by decide)))
    (hco_same.2.2.2.2.2.1.trans (hin .frame_trail (by decide)))
    (hco_same.2.2.2.2.2.2.trans (hin .frame_dec (by decide)))
    (open_failedLitM6 hlen' (hco_same.1.trans hwv) (hco_same.2.1.trans hws)
      (hco_same.2.2.1.trans hlm) (hex_ss'.1.trans hll) (hw2_ss'.trans hw2) hm')

public theorem adapt_fl_bt0 {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hBt : Γ.Has "kissat_backtrack_after_conflict" fullBacktrackSpec) :
    Γ.Has "kissat_backtrack_after_conflict"
      (flBacktrack0SpecWith (failedLitExtraFrame c s0)
        (fun F_cur h ar => SparseWatchesInv F_cur h ar s0.core.wvec s0.core.wstk)) := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hl, hotfs, hfd, hpw, hpos, htl0, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, hcv, _, _, _, _, _, _, hcl, _, _, _, hdm,
    hwv, hws, hlm, hll, hw2, hmf⟩ := reconstruct_failedLitM6 hl hm
  have hcl_hdr : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl]
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    have h1 := hin .frame_dec (by decide); change s.core.frame_dec = vs.frame_dec at h1
    rw [hhdr, h1]; exact hfd
  have hpw_s : SparseWatchesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk := by
    have h1 := hin .arena (by decide); change s.core.arena = vs.arena at h1
    rw [hhdr, h1, hwv, hws]; exact hpw
  have hotfs_s : FailedLitOtfsCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact failedLitOtfsCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .arena (by decide)) hotfs
  have ho_leg := fullOtfsWitnessInv_of_failedLit hlen hcl_hdr hfd_s hpw_s hotfs_s
  have hcl_lt64 : s.core.cur_level < 2 ^ 64 := by rw [hcl]; exact h.cur_level.isLt
  have hmv_pos : 0 < c.max_vars := by
    have := ho_leg.cur_level_le; have := hlen.core_ok.trail_end_le
    have := hlen.core_ok.cur_vars_le; omega
  refine hBt (c.hdr, target_lvl, ()) m Q X ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen,
    hcl_lt64, fun _ => by rw [htl0]; exact hmv_pos, ho_leg.trail_lits_lt,
    fullM6_focus_fullMem hmf, ?_⟩
  dsimp only
  intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m' hlen' _ _ hcl_min hps hsc_eq _ _ _
    hot hm'
  let s' : FullState :=
    { s with
      core := { s.core with vals := vals', lvl := lvl', rsns := rsns', trl := trl',
                            trail_pos := tp', trail_end := te', propagated := prop',
                            cur_level := cl', unassigned := unass' }
      scratch := sc' }
  have hcl'_0 : cl' = 0 := by rw [hcl_min, htl0]; simp
  have hcl'_bv : (toFullHdr c s').cur_level = 0#64 := by
    dsimp only [toFullHdr, s']; rw [hcl'_0]
  have hsp_leg : FullWitnessInv c F0 F_cur s'.core :=
    hot F0 F_cur ho_leg (by rw [htl0, hcl]; exact hpos)
  obtain ⟨ta', ba', pt', pb', hp', ps', hl', qsi', qss', hsc_r⟩ := hsc_eq
  let vs' : ArrVals := patchArrVals backtrackArrays vs (toArrVals s')
  have hvs'_in := patchArrVals_in backtrackArrays vs (toArrVals s')
  have hvs'_out := patchArrVals_out backtrackArrays vs (toArrVals s')
  have hfl_eq : ∀ a ∈ failedLitArrays, (toArrVals s') a = vs' a := fun a ha => by
    by_cases hbt : a ∈ backtrackArrays
    · exact (hvs'_in a hbt).symm
    · rw [hvs'_out a hbt]
      cases a <;> first
        | exact absurd hbt (by decide)
        | exact absurd ha (by decide)
        | exact hin _ ha
        | (change sc'.q_prev = _; rw [hsc_r]; exact hin .q_prev (by decide))
        | (change sc'.q_next = _; rw [hsc_r]; exact hin .q_next (by decide))
        | (change sc'.wsort = _; rw [hsc_r]; exact hin .wsort (by decide))
        | (change sc'.work_stk1 = _; rw [hsc_r]; exact hin .work_stk1 (by decide))
        | (change sc'.scratch_buf = _; rw [hsc_r]; exact hin .scratch_buf (by decide))
        | (change sc'.phases = _; rw [hsc_r]; exact hin .phases (by decide))
  have hsp_raw := failedLitSparseCoreInvW_of_legacy hlen' (hdm.trans hotfs.dense_zero) hsp_leg
  have hsp_vs' : FailedLitSparseCoreInvW F0 F_cur (toFullHdr c s') vs' :=
    failedLitSparseCoreInvW_congr_vals (hfl_eq .values (by decide)).symm
      (hfl_eq .level (by decide)).symm (hfl_eq .reason (by decide)).symm
      (hfl_eq .trail (by decide)).symm (hfl_eq .trail_pos (by decide)).symm
      (hfl_eq .frame_trail (by decide)).symm (hfl_eq .arena (by decide)).symm hsp_raw
  have hlen_raw := failedLitLengthsOk_of_legacy hlen'
  have hlen_vs' : FailedLitLengthsOk (toFullHdr c s') vs' :=
    { max_vars_lt := hlen_raw.max_vars_lt, arena_cap_lt := hlen_raw.arena_cap_lt
      scratch_cap_lt := hlen_raw.scratch_cap_lt, cur_vars_le := hlen_raw.cur_vars_le
      arena_len_le := hlen_raw.arena_len_le, tmp_len_le := hlen_raw.tmp_len_le
      min_clr_len_le := hlen_raw.min_clr_len_le
      values_len := eq_len (hfl_eq .values (by decide)).symm hlen_raw.values_len
      mark_len := eq_len (hfl_eq .mark (by decide)).symm hlen_raw.mark_len
      flags_len := eq_len (hfl_eq .flags (by decide)).symm hlen_raw.flags_len
      level_len := eq_len (hfl_eq .level (by decide)).symm hlen_raw.level_len
      reason_len := eq_len (hfl_eq .reason (by decide)).symm hlen_raw.reason_len
      tmp_lits_len := eq_len (hfl_eq .tmp_lits (by decide)).symm hlen_raw.tmp_lits_len
      repr_len := eq_len (hfl_eq .repr (by decide)).symm hlen_raw.repr_len
      arena_len_arr := eq_len (hfl_eq .arena (by decide)).symm hlen_raw.arena_len_arr
      heap_len_arr := eq_len (hfl_eq .heap (by decide)).symm hlen_raw.heap_len_arr
      pos_len := eq_len (hfl_eq .pos (by decide)).symm hlen_raw.pos_len
      q_prev_len := eq_len (hfl_eq .q_prev (by decide)).symm hlen_raw.q_prev_len
      q_next_len := eq_len (hfl_eq .q_next (by decide)).symm hlen_raw.q_next_len
      q_stamp_len := eq_len (hfl_eq .q_stamp (by decide)).symm hlen_raw.q_stamp_len
      wsort_len := eq_len (hfl_eq .wsort (by decide)).symm hlen_raw.wsort_len
      work_stk1_len := eq_len (hfl_eq .work_stk1 (by decide)).symm hlen_raw.work_stk1_len
      score_len := eq_len (hfl_eq .score (by decide)).symm hlen_raw.score_len
      scratch_buf_len := eq_len (hfl_eq .scratch_buf (by decide)).symm hlen_raw.scratch_buf_len
      trail_end_le := hlen_raw.trail_end_le, propagated_le := hlen_raw.propagated_le
      trail_len := eq_len (hfl_eq .trail (by decide)).symm hlen_raw.trail_len
      trail_pos_len := eq_len (hfl_eq .trail_pos (by decide)).symm hlen_raw.trail_pos_len
      frame_trail_len := eq_len (hfl_eq .frame_trail (by decide)).symm hlen_raw.frame_trail_len
      frame_dec_len := eq_len (hfl_eq .frame_dec (by decide)).symm hlen_raw.frame_dec_len
      phases_len := eq_len (hfl_eq .phases (by decide)).symm hlen_raw.phases_len
      phases_target_len :=
        eq_len (hfl_eq .phases_target (by decide)).symm hlen_raw.phases_target_len
      phases_best_len :=
        eq_len (hfl_eq .phases_best (by decide)).symm hlen_raw.phases_best_len }
  have hm_out := open_failedLitM6 hlen' hwv hws hlm (hps.1.1.trans hll)
    (hps.2.2.1.trans hw2) (fullM6_unfocus_fullMem hm')
  have ha1 : ArrSet (toFullHdr c s') failedLitArrays (toArrVals s') =
      ArrSet (toFullHdr c s') failedLitArrays vs' := ArrSet.congr_vals hfl_eq
  dsimp only [FailedLitMem] at hm_out; rw [ha1] at hm_out
  exact hQ (toFullHdr c s') vs' m'
    { cfg_eq := hhdr ▸ toFullHdr_cfgEq c s s', lengths := hlen_vs'
      unowned_eq := hvs'_out, core := hsp_vs', cur_level_zero := hcl'_bv
      cur_vars_eq := by rw [← hhdr]; rfl, arena_len_eq := by rw [← hhdr]; rfl
      wlen_eq := by rw [← hhdr]; rfl, fuel_eq := by rw [← hhdr]; rfl
      probing_eq := by rw [← hhdr]; rfl, dense_mode_eq := by rw [← hhdr]; rfl
      oom_eq := by rw [← hhdr]; rfl
      extend_len_eq := by rw [← hhdr]; dsimp only [toFullHdr, s']; rw [hps.1.2]
      tmp_len_eq := by rw [← hhdr]; rfl, min_clr_len_eq := by rw [← hhdr]; rfl }
    hm_out

public theorem adapt_fl_assign0 {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hAsgn : Γ.Has "kissat_assign_at_level" fullAssignLvlSpec) :
    Γ.Has "kissat_assign_at_level" (flAssign0SpecWith (failedLitExtraFrame c s0)) := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X
    ⟨h, ext, vs, R, _, hl, hal0, hlit_lt, hte_lt, hval0, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, hcv, _, hwl, hte, _, _, _, _, _, _, _, _,
    hwv, hws, hlm, hll, hw2, hmf⟩ := reconstruct_failedLitM6 hl hm
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hvals_eq : s.core.vals = vs.values := hin .values (by decide)
  have hcond : ¬ (s.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
      s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) := by
    rw [hcv, hte, ← hmv_h, hvals_eq]; intro hc
    rcases hc with h1 | h2 | h3
    · omega
    · omega
    · exact h3 hval0
  refine hAsgn (c.hdr, lit, rsn, alvl, ()) m Q X ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen,
    fullM6_focus_fullMem hmf, ?_⟩
  simp only [hcond, ↓reduceIte, hal0]
  intro flags' unass' phases' m' hfll hphl hm'
  let s' : FullState :=
    { s with
      core :=
        { s.core with
          vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
          flags := flags', lvl := s.core.lvl.set (lit.toNat / 2) 0#32
          rsns := s.core.rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
          trl := s.core.trl.set s.core.trail_end lit
          trail_pos := s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
          trail_end := s.core.trail_end + 1
          unassigned := unass', unflushed := s.core.unflushed + 1#64 }
      scratch := { s.scratch with phases := phases' } }
  let h' : FullHdr :=
    { h with trail_end := h.trail_end + 1#64, unassigned := unass',
             unflushed := h.unflushed + 1#64 }
  let vs' : ArrVals :=
    { vs with
      values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      flags := flags', level := vs.level.set (lit.toNat / 2) 0#32
      reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
      trail := vs.trail.set h.trail_end.toNat lit
      trail_pos := vs.trail_pos.set (lit.toNat / 2) (h.trail_end.setWidth 32)
      phases := phases' }
  have hhdr' : toFullHdr c s' = h' := by
    have hte_bv : BitVec.ofNat 64 (s.core.trail_end + 1) =
        BitVec.ofNat 64 s.core.trail_end + 1#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    dsimp only [h', s']; rw [← hhdr]; dsimp only [toFullHdr]; simp only [hte_bv]
  have hin' : ∀ a ∈ failedLitArrays, (toArrVals s') a = vs' a := fun a ha => by
    have h1 := hin a ha
    cases a <;> first
      | exact h1
      | exact absurd ha (by decide)
      | (change ((s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8) = _
         change s.core.vals = vs.values at h1; rw [h1]; rfl)
      | rfl
      | (change s.core.lvl.set (lit.toNat / 2) 0#32 = _
         change s.core.lvl = vs.level at h1; rw [h1]; rfl)
      | (change s.core.rsns.set (lit.toNat / 2) 0xFFFFFFFF#32 = _
         change s.core.rsns = vs.reason at h1; rw [h1]; rfl)
      | (change s.core.trl.set s.core.trail_end lit = _
         change s.core.trl = vs.trail at h1; rw [h1, hte]; rfl)
      | (change s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end) = _
         change s.core.trail_pos = vs.trail_pos at h1
         rw [h1, hte, bv64_ofNat_32_eq_setWidth]; rfl)
  have hout' : ∀ a ∉ failedLitArrays, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hm_out : (FailedLitMem c.hdr h' ext vs' ⋆ failedLitExtraFrame c s0 c.hdr h' ⋆ R) m' := by
    have hm_m6 := fullM6_unfocus_fullMem hm'
    rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s' failedLitArrays failedLitArrays_nodup,
      hhdr'] at hm_m6
    have ha1 : ArrSet h' failedLitArrays (toArrVals s') = ArrSet h' failedLitArrays vs' :=
      ArrSet.congr_vals hin'
    have ha2 : ArrSet h' failedLitExtraTags (toArrVals s') =
        ArrSet h' failedLitExtraTags (toArrVals s) :=
      ArrSet.congr_vals fun a ha => hout' a (by
        simp only [failedLitExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
    rw [hsub, ha1] at hm_m6
    change ((Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      (ArrSet h' failedLitArrays vs' ⋆ ArrSet h' failedLitExtraTags (toArrVals s') ⋆ c.pad)) ⋆
      R) m' at hm_m6
    rw [ha2] at hm_m6
    have hm1 : (FailedLitMem c.hdr h' ext vs' ⋆
        (ArrSet h' failedLitExtraTags (toArrVals s) ⋆ c.pad) ⋆ R) m' := by
      simpa only [FailedLitMem, sep_assoc] using hm_m6
    exact sep_mono_mid (fun _ h2 =>
      ⟨s, rfl, hhdr' ▸ toFullHdr_cfgEq c s s',
       by change h.wlen.toNat ≤ c.wcap; rw [← hwl]; exact hlen.core_ok.wlen_le,
       hlen, hwv, hws, hlm, hll, hw2, h2⟩) hm1
  exact hQ flags' phases' unass' m' (hfll.trans hmv_h.symm) (hphl.trans hmv_h.symm) hm_out

public theorem adapt_fl_hdrVoid {Γ : Env} {nm : Sym} {ea : List Ty}
    (c : FullCfg) (s0 : FullState)
    (hFn : Γ.Has nm (SafetySlice.spec fullSafetySlice
      (fun c args _ => args.1 = c.hdr) (fun _ _ _ s s' => FullProbeScratchPres s s') :
      Spec (i64 :: ea) [])) :
    Γ.Has nm (flHdrVoidSpecWith (failedLitExtraFrame c s0) ea) := by
  intro args m Q X ⟨h, ext, vs, R, _, hl, hm, hQ⟩
  obtain ⟨s, hp_eq, hhdr, hlen, hin, _, _, _, _, _, _, _, _, _, _, _, _,
    hwv, hws, hlm, hll, hw2, hmf⟩ := reconstruct_failedLitM6 hl hm
  refine hFn args m Q X ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, hp_eq, hlen,
    fullM6_focus_fullMem hmf, ?_⟩
  rintro ⟨⟩ s' m' hco' hlen' hps' hm'
  change s'.core = s.core at hco'
  have hfr : RestoreBumpHdrFrame h (toFullHdr c s') := by
    rw [← hhdr]
    exact ⟨rfl, by dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs]; rw [hco'],
      by dsimp only [toFullHdr]; rw [hps'.1.2]⟩
  have hm_out := open_failedLitM6 hlen' (by rw [hco']; exact hwv) (by rw [hco']; exact hws)
    (by rw [hco']; exact hlm) (hps'.1.1.trans hll) (hps'.2.2.1.trans hw2)
    (fullM6_unfocus_fullMem hm')
  exact hQ (toFullHdr c s') (toArrVals s') m' hfr
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hco'])
    (failedLitLengthsOk_of_legacy hlen')
    (by change s'.core.vals = _; rw [hco']; exact hin .values (by decide))
    (by change s'.core.mrk = _; rw [hco']; exact hin .mark (by decide))
    (by change s'.core.lvl = _; rw [hco']; exact hin .level (by decide))
    (by change s'.core.rsns = _; rw [hco']; exact hin .reason (by decide))
    (by change s'.core.trl = _; rw [hco']; exact hin .trail (by decide))
    (by change s'.core.trail_pos = _; rw [hco']; exact hin .trail_pos (by decide))
    (by change s'.core.frame_trail = _; rw [hco']; exact hin .frame_trail (by decide))
    (by change s'.core.frame_dec = _; rw [hco']; exact hin .frame_dec (by decide))
    (by change s'.core.arena = _; rw [hco']; exact hin .arena (by decide))
    (by rwa [hp_eq])

/-! ## 5. Callee Adapters for `kissat_analyze_core` & `kissat_analyze` (`analyzeExtraFrame c`) -/

private theorem fullConflictOkCut_from_vs {c : FullCfg} {F_cur : List (List Nat)} {cut : Nat}
    {s : FullState} {h : FullHdr} {vs : ArrVals} (hhdr : toFullHdr c s = h)
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level = h.cur_level.toNat)
    (hin : ∀ a ∈ analyzeArrays, (toArrVals s) a = vs a)
    (hcf : LearnConflictOkCut F_cur cut h vs) :
    FullConflictOkCut F_cur cut s := by
  refine fullConflictOkCut_of_learn hlen (by rw [hhdr, hcl]) ?_
  rw [hhdr]
  have h1 := hin .values (by decide); change s.core.vals = vs.values at h1
  have h2 := hin .arena (by decide); change s.core.arena = vs.arena at h2
  have h3 := hin .level (by decide); change s.core.lvl = vs.level at h3
  have h4 := hin .trail (by decide); change s.core.trl = vs.trail at h4
  dsimp only [LearnConflictOkCut, LearnConflictOkW, toArrVals] at hcf ⊢
  rw [h1, h2, h3, h4]; exact hcf

public theorem adapt_ac_oneLit {Γ : Env} (c : FullCfg)
    (hFn : Γ.Has "kissat_one_literal_on_conflict_level" Learn.Spec.oneLitConflSpec) :
    Γ.Has "kissat_one_literal_on_conflict_level" (acOneLitSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hi, hlp, hcf, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, _, _, _, _, _, _, _, hcl, hel, hfl, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hi.lengths hm
  have hcut_s := fullCutInvW_of_analyze hhdr hlen hin hcl hel hi
  have hcf_s := fullConflictOkCut_from_vs hhdr hlen hcl hin hcf
  have hlp_s : SparseWatchLargePairs0 (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact SparseWatchLargePairs0.congr rfl rfl rfl (hin .arena (by decide))
      (hin .watch_vec (by decide)) (hin .watch_stk (by decide)) hlp
  refine hFn (c.hdr, ()) m Q X ⟨c, s, (F0, F_cur, cut), array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen,
    ⟨hcut_s, watchLargePairs0_of_sparse hlen hlp_s, hcf_s⟩, fullM6_focus_fullMem hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ s' m' hlen' hpst hm'
  refine hQ r (toFullHdr c s') (toArrVals s') m' (hhdr ▸ toFullHdr_cfgEq c s s') hpst.ret_cases
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hpst.cur_vars_eq])
    (by rw [← hfl]; exact hpst.fuel_eq)
    (hpst.work_stk2_eq.trans (hin .work_stk2 (by decide)))
    (fun h20 => let ⟨hu, ho, hcle, hdm⟩ := hpst.on_20 h20
      ⟨hu, analyzeOtfsInvW_of_legacy hi.m6.cfg hi.m6.len ho,
       by rw [hdr_cur_level_toNat hlen' ho.2.1.cur_level_le, ← hcl]; exact hcle,
       by rw [← hhdr]; exact hdm⟩)
    (fun h1 => let ⟨hs', hclt⟩ := hpst.on_1 h1
      ⟨analyzeSparseInvW_of_legacy hi.m6.cfg hi.m6.len hs',
       by rw [hdr_cur_level_toNat hlen' hs'.2.1.cur_level_le, ← hcl]; exact hclt⟩)
    (fun h2 => analyzeOtfsInvW_of_legacy hi.m6.cfg hi.m6.len (hpst.on_2 h2))
    (fun h0 => by
      obtain ⟨cut', hcle, hcut', hpos', hcl_le, hcf', hlp_pres⟩ := hpst.on_0 h0
      obtain ⟨_, _, _, hte', _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
      have hcl' := hdr_cur_level_toNat hlen' hcut'.2.1.cur_level_le
      exact ⟨cut', hte'.symm ▸ hcle, analyzeCutInvW_of_legacy hi.m6.cfg hi.m6.len hcut',
        hcl'.symm ▸ hpos', by rw [hcl', ← hcl]; exact hcl_le,
        learnConflictOkCut_of_legacy hlen' hcl' hcf',
        fun _ => sparseWatchLargePairs0_of_legacy hlen'
          (hlp_pres (watchLargePairs0_of_sparse hlen hlp_s))⟩)
    (open_analyzeM6 hlen' (fullM6_unfocus_fullMem hm'))

public theorem adapt_ac_failedLit {Γ : Env} (c : FullCfg)
    (hFn : Γ.Has "kissat_analyze_failed_literal" Proof.Analyze.Spec.anaFailedLitSpec) :
    Γ.Has "kissat_analyze_failed_literal" (acFailedLitSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hi, hpos, hcf, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, _, _, _, _, _, _, _, hcl, hel, hfl, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hi.lengths hm
  have hcut_s := fullCutInvW_of_analyze hhdr hlen hin hcl hel hi
  have hcf_s := fullConflictOkCut_from_vs hhdr hlen hcl hin hcf
  refine hFn (c.hdr, ()) m Q X ⟨c, ext, s, (F0, F_cur, cut), R, rfl, hi.m6.cfg, hi.m6.len, hlen,
    ⟨hcut_s, hcl.symm ▸ hpos, hcf_s⟩, hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ ext' s' m' hext' _ hlen' ⟨hret, hcv', hfl', hws2', h20, h0, h1⟩ hm'
  refine hQ r (toFullHdr c s') ext' (toArrVals s') m'
    { cfg_eq := hhdr ▸ toFullHdr_cfgEq c s s', ret_cases := hret
      cur_vars_eq := by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcv']
      fuel_le := by change s'.core.fuel.toNat ≤ _; rw [hfl', ← hfl]; exact Nat.le_refl _
      work_stk2_eq := hws2'.trans (hin .work_stk2 (by decide))
      on_20 := fun eq20 => let ⟨hu, ho, hcle, hdm⟩ := h20 eq20
        ⟨hu, analyzeOtfsInvW_of_legacy hi.m6.cfg hext' ho,
         by rw [hdr_cur_level_toNat hlen' ho.2.1.cur_level_le, ← hcl]; exact hcle,
         by rw [← hhdr]; exact hdm⟩
      on_0 := fun eq0 => analyzeOtfsInvW_of_legacy hi.m6.cfg hext' (h0 eq0)
      on_1 := fun eq1 => let ⟨hs', hclt⟩ := h1 eq1
        ⟨analyzeSparseInvW_of_legacy hi.m6.cfg hext' hs',
         by rw [hdr_cur_level_toNat hlen' hs'.2.1.cur_level_le, ← hcl]; exact hclt⟩ }
    (open_analyzeM6 hlen' hm')

public theorem adapt_ac_deduce1uip {Γ : Env} (c : FullCfg)
    (hFn : Γ.Has "kissat_deduce_first_uip_clause" Deduce.Spec.fullDeduce1uipM6HdrSpec) :
    Γ.Has "kissat_deduce_first_uip_clause" (deduce1uipSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hi, hlp, hpos, hcf, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, _, _, _, _, _, _, _, hcl, hel, hfl, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hi.lengths hm
  have hcut_s := fullCutInvW_of_analyze hhdr hlen hin hcl hel hi
  have hcf_s := fullConflictOkCut_from_vs hhdr hlen hcl hin hcf
  have hlp_s : SparseWatchLargePairs0 (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact SparseWatchLargePairs0.congr rfl rfl rfl (hin .arena (by decide))
      (hin .watch_vec (by decide)) (hin .watch_stk (by decide)) hlp
  refine hFn (c.hdr, ()) m Q X ⟨c, F0, F_cur, cut, ext, s, R, rfl, hi.m6.cfg, hi.m6.len,
    hcut_s, watchLargePairs0_of_sparse hlen hlp_s, hcl.symm ▸ hpos, hcf_s, hmf, ?_⟩
  intro r ext' s' m' hext' hlen' hret hcv' hfl' hws2' h20 h0 h1 h2 hm'
  have hm6' := m6Geom_of_legacy hi.m6.cfg hext'
  have hlen_a' : AnalyzeLengthsOk (toFullHdr c s') (toArrVals s') := by
    rcases hret with rfl | rfl | rfl | rfl
    · exact (analyzeOtfsInvW_of_legacy hi.m6.cfg hext' (h0 rfl)).lengths
    · exact (analyzeOtfsInvW_of_legacy hi.m6.cfg hext' (h1 rfl).1).lengths
    · obtain ⟨_, _, hcut', _, _, _⟩ := h2 rfl
      exact (analyzeCutInvW_of_legacy hi.m6.cfg hext' hcut').lengths
    · exact (analyzeOtfsInvW_of_legacy hi.m6.cfg hext' (h20 rfl).2.1).lengths
  refine hQ r (toFullHdr c s') ext' (toArrVals s') m'
    { cfg_eq := hhdr ▸ toFullHdr_cfgEq c s s', m6 := hm6', lengths := hlen_a', ret_cases := hret
      cur_vars_eq := by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcv']
      fuel_eq := by rw [← hfl]; exact hfl'
      work_stk2_eq := hws2'.trans (hin .work_stk2 (by decide))
      on_20 := fun eq20 => let ⟨hu, ho, hcle, hdm⟩ := h20 eq20
        ⟨hu, analyzeOtfsInvW_of_legacy hi.m6.cfg hext' ho,
         by rw [hdr_cur_level_toNat hlen' ho.2.1.cur_level_le, ← hcl]; exact hcle,
         by rw [← hhdr]; exact hdm⟩
      on_0 := fun eq0 => analyzeOtfsInvW_of_legacy hi.m6.cfg hext' (h0 eq0)
      on_1 := fun eq1 => by
        obtain ⟨ho, hcl_eq, h1_tl, htl_cv, hnd, hfals, htail, h0_cl, hent⟩ := h1 eq1
        obtain ⟨hcv_s', _, _, _, _, htl_s', _⟩ := hdr_cur_toNat_eqs c s' hlen'
        have hcl_s' := hdr_cur_level_toNat hlen' ho.2.1.cur_level_le
        refine ⟨analyzeOtfsInvW_of_legacy hi.m6.cfg hext' ho,
          by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcl_eq],
          by rw [htl_s']; exact h1_tl, by rw [htl_s', hcv_s']; exact htl_cv,
          by dsimp only [toArrVals]; rw [htl_s']; exact hnd,
          fun k hk => by dsimp only [toArrVals]; rw [hcv_s']; exact hfals k (htl_s' ▸ hk),
          fun k hk1 hk => by dsimp only [toArrVals]; rw [hcl_s']; exact htail k hk1 (htl_s' ▸ hk),
          by dsimp only [toArrVals]; rw [hcl_s']; exact h0_cl,
          by dsimp only [toArrVals]; rw [htl_s']; exact hent⟩
      on_2 := fun eq2 => by
        obtain ⟨cut', hcle, hcut', hwl', hcl_eq, hcf'⟩ := h2 eq2
        obtain ⟨_, _, _, hte_s', _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
        have hcl_s' := hdr_cur_level_toNat hlen' hcut'.2.1.cur_level_le
        exact ⟨cut', hte_s'.symm ▸ hcle, analyzeCutInvW_of_legacy hi.m6.cfg hext' hcut',
          sparseWatchLargePairs0_of_legacy hlen' hwl',
          by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcl_eq],
          learnConflictOkCut_of_legacy hlen' hcl_s' hcf'⟩ }
    (open_analyzeM6 hlen' hm')

public theorem adapt_ac_tierLimits {Γ : Env} (c : FullCfg)
    (hFn : Γ.Has "kissat_update_tier_limits" (m6HdrW2aSpec [] [])) :
    Γ.Has "kissat_update_tier_limits" (acTierLimitsSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hi, hcf, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, _, _, _, _, _, _, _, hcl, hel, _, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hi.lengths hm
  have hcut_s := fullCutInvW_of_analyze hhdr hlen hin hcl hel hi
  have hcf_s := fullConflictOkCut_from_vs hhdr hlen hcl hin hcf
  refine hFn (c.hdr, ()) m Q X (m6HdrW2aSpec_of rfl hi.m6.cfg hi.m6.len hlen hmf ?_)
  rintro ⟨⟩ ext' s' m' hco' hlen' hsp' hext' _ hm'
  have hcut_s' := fullCutInvW_of_coreEq hcut_s hlen' hco' hsp'.1.1
  have hcl' := hdr_cur_level_toNat hlen' hcut_s'.2.1.cur_level_le
  exact hQ (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hhdr ▸ toFullHdr_cfgEq c s s',
     by rw [← hhdr]; dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs]; rw [hco'],
     by rw [← hhdr]; dsimp only [toFullHdr]; rw [hsp'.1.1.2]⟩
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hco'])
    (hsp'.1.2.2.1.trans (hin .work_stk2 (by decide)))
    (by change s'.core.arena = _; rw [hco']; exact hin .arena (by decide))
    (by change s'.core.wvec = _; rw [hco']; exact hin .watch_vec (by decide))
    (by change s'.core.wstk = _; rw [hco']; exact hin .watch_stk (by decide))
    (analyzeCutInvW_of_legacy hi.m6.cfg hext' hcut_s')
    (learnConflictOkCut_of_legacy hlen' hcl' (fullConflictOkCut_of_coreEq hcf_s hco'))
    (open_analyzeM6 hlen' hm')

public theorem adapt_ac_restoreBump {Γ : Env} (c : FullCfg)
    (hFn : Γ.Has "kissat_restore_bump_analyzed_mode" Proof.Analyze.Spec.restoreBumpAnaModeSpec) :
    Γ.Has "kissat_restore_bump_analyzed_mode" (acRestoreBumpSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hi, hcf, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, _, _, _, _, _, _, _, hcl, hel, _, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hi.lengths hm
  have hcut_s := fullCutInvW_of_analyze hhdr hlen hin hcl hel hi
  have hcf_s := fullConflictOkCut_from_vs hhdr hlen hcl hin hcf
  refine hFn (c.hdr, ar, ()) m Q X ⟨c, ext, s, (), R, rfl, hi.m6.cfg, hi.m6.len, hlen,
    hcut_s.2.2.1.1, hmf, ?_⟩
  rintro ⟨⟩ ext' s' m' hext' _ hlen' ⟨hco', hmz', _, _, hex', hws2'⟩ hm'
  have hcut_s' := fullCutInvW_of_mrkMclRepr hcut_s hlen' hco' hmz' hex'
  have hcl' := hdr_cur_level_toNat hlen' hcut_s'.2.1.cur_level_le
  exact hQ (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hhdr ▸ toFullHdr_cfgEq c s s',
     by rw [← hhdr]; dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs]; rw [hco'],
     by rw [← hhdr]; dsimp only [toFullHdr]; rw [hex'.2]⟩
    (hws2'.trans (hin .work_stk2 (by decide)))
    (by change s'.core.arena = _; rw [hco']; exact hin .arena (by decide))
    (by change s'.core.wvec = _; rw [hco']; exact hin .watch_vec (by decide))
    (by change s'.core.wstk = _; rw [hco']; exact hin .watch_stk (by decide))
    (analyzeCutInvW_of_legacy hi.m6.cfg hext' hcut_s')
    (learnConflictOkCut_of_legacy hlen' hcl' (fullConflictOkCut_of_mrkMclRepr hcf_s hco'))
    (open_analyzeM6 hlen' hm')

public theorem adapt_ac_reasons {Γ : Env} (c : FullCfg)
    (hFn : Γ.Has "kissat_analyze_reason_side_literals" Proof.Analyze.Spec.analyzeReasonsSpec) :
    Γ.Has "kissat_analyze_reason_side_literals" (acReasonsSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hi, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, hcv, _, _, _, _, _, _, hcl, hel, _, hpb, _, hmf⟩ :=
    reconstruct_analyzeM6 hi.lengths hm
  have ho_s := fullOtfsInvW_of_analyze hhdr hlen hin hcl hel hi
  refine hFn (c.hdr, ()) m Q X ⟨c, ext, s, (), R, rfl, hi.m6.cfg, hi.m6.len, hlen,
    ho_s.2.2.1.1, hmf, ?_⟩
  rintro ⟨⟩ ext' s' m' hext' _ hlen' ⟨hco', hmz', hpr0', _, hex', hws2'⟩ hm'
  have ho_s' := fullOtfsInvW_of_mrkMcl ho_s hlen' hco' hmz' hex'
  obtain ⟨_, _, _, _, _, _, hmc_s'⟩ := hdr_cur_toNat_eqs c s' hlen'
  exact hQ (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hhdr ▸ toFullHdr_cfgEq c s s',
     by rw [← hhdr]; dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs]; rw [hco'],
     by rw [← hhdr]; dsimp only [toFullHdr]; rw [hex'.2]⟩
    (by change s'.core.vals = _; rw [hco']; exact hin .values (by decide))
    (by change s'.core.lvl = _; rw [hco']; exact hin .level (by decide))
    (by change s'.core.tmp = _; rw [hco']; exact hin .tmp_lits (by decide))
    (hws2'.trans (hin .work_stk2 (by decide)))
    (analyzeOtfsInvW_of_legacy hi.m6.cfg hext' ho_s')
    (fun h0 => by
      obtain ⟨h1, h2⟩ := hpr0' (hpb.trans h0)
      exact ⟨by rw [hmc_s', ← hcv]; exact h1,
        fun k hk => by rw [← hcv]; exact h2 k (hmc_s' ▸ hk)⟩)
    (open_analyzeM6 hlen' hm')

public theorem adapt_ac_hdrVoid {Γ : Env} {nm : Sym} {ea : List Ty} (c : FullCfg)
    (hFn : Γ.Has nm (SafetySlice.spec fullSafetySlice
      (fun c args _ => args.1 = c.hdr) (fun _ _ _ s s' => FullProbeScratchPres s s') :
      Spec (i64 :: ea) [])) :
    Γ.Has nm (acHdrVoidSpecWith (analyzeExtraFrame c) ea) := by
  intro args m Q X ⟨F0, F_cur, h, ext, vs, R, hi, hm, hQ⟩
  obtain ⟨s, hp_eq, hhdr, hlen, hin, _, _, _, _, _, _, _, hcl, hel, _, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hi.lengths hm
  have ho_s := fullOtfsInvW_of_analyze hhdr hlen hin hcl hel (hp_eq ▸ hi)
  refine hFn args m Q X ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, hp_eq, hlen,
    fullM6_focus_fullMem hmf, ?_⟩
  rintro ⟨⟩ s' m' hco' hlen' hps' hm'
  change s'.core = s.core at hco'
  have ho_s' := fullOtfsInvW_of_coreEq ho_s hlen' hco' hps'.1
  exact hQ (toFullHdr c s') (toArrVals s') m'
    ⟨hhdr ▸ toFullHdr_cfgEq c s s',
     by rw [← hhdr]; dsimp only [coreHdrExceptMcl, toFullHdr, toKissatDimacs]; rw [hco'],
     by rw [← hhdr]; dsimp only [toFullHdr]; rw [hps'.1.2]⟩
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hco'])
    (by change s'.core.vals = _; rw [hco']; exact hin .values (by decide))
    (by change s'.core.lvl = _; rw [hco']; exact hin .level (by decide))
    (by change s'.core.tmp = _; rw [hco']; exact hin .tmp_lits (by decide))
    (hps'.2.1.trans (hin .work_stk1 (by decide)))
    (hps'.2.2.1.trans (hin .work_stk2 (by decide)))
    (by rw [hp_eq]
        exact analyzeOtfsInvW_of_legacy (M6HdrCfgOk_of_le (by rw [← hp_eq]; exact hi.m6.cfg))
          hi.m6.len ho_s')
    (by rw [hp_eq]; exact open_analyzeM6 hlen' (fullM6_unfocus_fullMem hm'))

public theorem adapt_ac_learn {Γ : Env} (c : FullCfg)
    (hFn : Γ.Has "kissat_learn_clause" Learn.Spec.learnClauseSpec) :
    Γ.Has "kissat_learn_clause" (acLearnSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, glue, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hi, hpos, h1_tl, htl_cv, hnd, hfals, htail, hent, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, hcv, _, _, _, _, htl, _, hcl, hel, hfl, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hi.lengths hm
  have ho_s := fullOtfsInvW_of_analyze hhdr hlen hin hcl hel hi
  have htmp_eq : s.core.tmp = vs.tmp_lits := hin .tmp_lits (by decide)
  have hval_eq : s.core.vals = vs.values := hin .values (by decide)
  have hlvl_eq : s.core.lvl = vs.level := hin .level (by decide)
  have hpre_s : Learn.Spec.LearnClausePre c F0 F_cur s :=
    { otfs_inv := ho_s, level_pos := hcl.symm ▸ hpos
      tmp_len_bounds := ⟨htl.symm ▸ h1_tl, by rw [htl, hcv]; exact htl_cv⟩
      vars_nodup := by rw [htmp_eq, htl]; exact hnd
      lits_falsified := fun k hk => by
        rw [htmp_eq, hval_eq, hcv]; exact hfals k (htl ▸ hk)
      tail_levels := fun k hk1 hk => by
        rw [htmp_eq, hlvl_eq, hcl]; exact htail k hk1 (htl ▸ hk)
      entails := by rw [htmp_eq, htl]; exact hent }
  refine hFn (c.hdr, glue, ()) m Q X ⟨c, ext, s, (F0, F_cur), R, rfl, hi.m6.cfg, hi.m6.len, hlen,
    hpre_s, hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ ext' s' m' hext' _ hlen' hpst hm'
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m' (hhdr ▸ toFullHdr_cfgEq c s s') hpst.ret_cases
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hpst.cur_vars_eq])
    (by change s'.core.fuel.toNat ≤ _; rw [← hfl]; exact hpst.fuel_le)
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hpst.probing_eq])
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hpst.min_clr_len_eq])
    (hpst.work_stk1_eq.trans (hin .work_stk1 (by decide)))
    (hpst.work_stk2_eq.trans (hin .work_stk2 (by decide)))
    (fun h20 => let ⟨hu, hs', hclt⟩ := hpst.on_20 h20
      ⟨hu, analyzeSparseInvW_of_legacy hi.m6.cfg hext' hs',
       by rw [hdr_cur_level_toNat hlen' hs'.2.1.cur_level_le, ← hcl]; exact hclt⟩)
    (fun h0 => analyzeSparseInvW_of_legacy hi.m6.cfg hext' (hpst.on_0 h0))
    (fun h1 => let ⟨hs', hclt⟩ := hpst.on_1 h1
      ⟨analyzeSparseInvW_of_legacy hi.m6.cfg hext' hs',
       by rw [hdr_cur_level_toNat hlen' hs'.2.1.cur_level_le, ← hcl]; exact hclt⟩)
    (open_analyzeM6 hlen' hm')

public theorem adapt_ac_bumpFalse {Γ : Env} (c : FullCfg)
    (hFn : Γ.Has "kissat_bump_analyzed" Bump.Spec.bumpAnalyzedModeSpec) :
    Γ.Has "kissat_bump_analyzed" (acBumpFalseSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, rfl, hi, hmcl_cv, hws1_lt, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, hcv, _, _, _, _, _, hmc, hcl, hel, _, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hi.lengths hm
  have hsp_s := fullSparseInvW_of_analyze hhdr hlen hin hcl hel hi
  have hws1_eq : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
  have hpre_s : Bump.Spec.FullBumpPre false c s := by
    unfold Bump.Spec.FullBumpPre; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hmc, hcv]; exact hmcl_cv,
      fun k hk => by rw [hws1_eq, hcv]; exact hws1_lt k (hmc ▸ hk)⟩
  refine hFn (c.hdr, false, ()) m Q X ⟨c, ext, s, (), R, rfl, hi.m6.cfg, hi.m6.len, hlen,
    hpre_s, hmf, ?_⟩
  rintro ⟨⟩ ext' s' m' hext' _ hlen' ⟨hag, _, hnr1, _, hex', hws2'⟩ hm'
  obtain ⟨hmrk_eq, hmcl_eq, hext_eq⟩ := hnr1 rfl
  subst hext_eq
  obtain ⟨hfr_ss', _, _, _, _, _, _, _⟩ := bumpCoreMask_to_hdrFrame (c := c) hag hex'
  have hsp_s' := fullSparseInvW_of_bumpFalse hsp_s hlen' hag hmrk_eq hmcl_eq hex'
  exact hQ (toFullHdr c s') (toArrVals s') m' (hhdr ▸ hfr_ss')
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hmcl_eq])
    (hws2'.trans (hin .work_stk2 (by decide)))
    (analyzeSparseInvW_of_legacy hi.m6.cfg hext' hsp_s')
    (open_analyzeM6 hlen' hm')

public theorem adapt_ac_reset {Γ : Env} (c : FullCfg)
    (hClr : Γ.Has "kissat_reset_analyzed" Deduce.Spec.fullClearAnaSpec) :
    Γ.Has "kissat_reset_analyzed" (acResetSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hi, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, _, _, _, _, _, _, _, hcl, hel, _, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hi.lengths hm
  have hsp_s := fullSparseInvW_of_analyze hhdr hlen hin hcl hel hi
  refine hClr (c.hdr, ()) m Q X ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen,
    fullM6_focus_fullMem hmf, ?_⟩
  intro mrk' m' hml' hpres' _ _ hm'
  let s' : FullState := { s with core := { s.core with mrk := mrk', min_clr_len := 0 } }
  have hhdr' : toFullHdr c s' = h.set_min_clr_len 0#64 := by rw [← hhdr]; rfl
  have hlen' : s'.LengthsOk c :=
    ⟨{ hlen.core_ok with mrk_len := hml', min_clr_len_le := Nat.zero_le _ }, hlen.scratch_ok⟩
  have hmz' : MrkZero (h.set_min_clr_len 0#64) mrk' := fun v hv => by
    obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
    have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
    exact hpres' v (hmv_h ▸ hv) (hsp_s.2.2.1.1 v (hmv_h ▸ hv))
  have hm_out := open_analyzeM6 hlen' (fullM6_unfocus_fullMem hm')
  rw [hhdr'] at hm_out
  have ha1 : ArrSet (h.set_min_clr_len 0#64) analyzeArrays (toArrVals s') =
      ArrSet (h.set_min_clr_len 0#64) analyzeArrays { vs with mark := mrk' } :=
    ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact hin _ ha | exact absurd ha (by decide)
  dsimp only [AnalyzeMem] at hm_out; rw [ha1] at hm_out
  have hmv_h : h.max_vars.toNat = c.max_vars := by
    obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s; rw [← hhdr]; exact hmv_c
  exact hQ mrk' m'
    { m6 := hi.m6
      lengths := { hi.lengths with
        min_clr_len_le := by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _
        mark_len := hml'.trans hmv_h.symm }
      core :=
        { ext_sound := hi.core.ext_sound, inconsistent_sound := hi.core.inconsistent_sound
          dense_zero := hi.core.dense_zero
          arena := arenaClausesInv_congr_hdr (h := h) (h' := h.set_min_clr_len 0#64) rfl rfl
            hi.core.arena
          arena_nodup := arenaVarsNodup_congr_hdr (h := h) (h' := h.set_min_clr_len 0#64) rfl
            hi.core.arena_nodup
          watches := sparseWatchesInv_congr_hdr (h := h) (h' := h.set_min_clr_len 0#64)
            rfl rfl rfl rfl hi.core.watches
          last_learned := lastLearnedWf_congr_hdr (h := h) (h' := h.set_min_clr_len 0#64) rfl
            hi.core.last_learned
          cur_level_le := hi.core.cur_level_le, trail_lits_lt := hi.core.trail_lits_lt
          trail_vars_nodup := hi.core.trail_vars_nodup, vals_domain := hi.core.vals_domain
          vals_true_iff := hi.core.vals_true_iff, vals_false_iff := hi.core.vals_false_iff
          lvl_le := hi.core.lvl_le, dec_earliest := hi.core.dec_earliest
          levels_inhabited := hi.core.levels_inhabited, level0_sound := hi.core.level0_sound
          trail_pos_inv := hi.core.trail_pos_inv, level0_rsn_none := hi.core.level0_rsn_none
          frame_trail_lt := hi.core.frame_trail_lt, frame_trail_mono := hi.core.frame_trail_mono
          frame_trail_before_lt := hi.core.frame_trail_before_lt
          reason_inv := hi.core.reason_inv, reason_lit_mem := hi.core.reason_lit_mem }
      frame_dec_ok := hi.frame_dec_ok
      mrk_zero := hmz', lit_mark_zero := hi.lit_mark_zero }
    hm_out

public theorem adapt_ac_drUpdate {Γ : Env} (c : FullCfg)
    (hFn : Γ.Has "kissat_decision_rate_update" m6HdrDrMutSpec) :
    Γ.Has "kissat_decision_rate_update" (acDrUpdateSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hl, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, _, _, _, _, _, _, _, _, _, _, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hl hm
  refine hFn (c.hdr, ()) m Q X (m6HdrDrMutSpec_of hm6.cfg hm6.len hlen hmf ?_)
  intro ext' m' hinit' _ hm'
  have hm_out := open_analyzeM6 hlen hm'
  rw [hhdr] at hm_out
  have ha1 : ArrSet h analyzeArrays (toArrVals s) = ArrSet h analyzeArrays vs :=
    ArrSet.congr_vals hin
  dsimp only [AnalyzeMem] at hm_out; rw [ha1] at hm_out
  exact hQ ext' m' ⟨hm6.cfg, hinit'.1⟩ hm_out

public theorem adapt_ac_analyzeCore {Γ : Env} (c : FullCfg)
    (hFn : Γ.Has "kissat_analyze_core" Proof.Analyze.Spec.analyzeSpec) :
    Γ.Has "kissat_analyze_core" (analyzeCallSpecWith (analyzeExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hpre, hm, hQ⟩
  obtain ⟨s, rfl, hhdr, hlen, hin, _, _, _, _, _, _, _, hcl, hel, hfl, _, _, hmf⟩ :=
    reconstruct_analyzeM6 hpre.sparse_inv.lengths hm
  have hsp_s := fullSparseInvW_of_analyze hhdr hlen hin hcl hel hpre.sparse_inv
  have hcf_s : FullConflictOkW F_cur s := by
    refine fullConflictOkW_of_learn hlen ?_; rw [hhdr]
    have h1 := hin .values (by decide); change s.core.vals = vs.values at h1
    have h2 := hin .arena (by decide); change s.core.arena = vs.arena at h2
    dsimp only [LearnConflictOkW, toArrVals] at hpre ⊢
    rw [h1, h2]; exact hpre.conflict_ok
  refine hFn (c.hdr, ()) m Q X ⟨c, ext, s, (F0, F_cur), R, rfl, hpre.sparse_inv.m6.cfg,
    hpre.sparse_inv.m6.len, hlen,
    ⟨show s.core.oom = 0#64 from (congrArg FullHdr.oom hhdr).trans hpre.oom_zero, hsp_s, hcf_s⟩,
    hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ ext' s' m' hext' _ hlen' ⟨hret, hcv', hfl', hws2', h20, h0, h1⟩ hm'
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m'
    { cfg_eq := hhdr ▸ toFullHdr_cfgEq c s s', ret_cases := hret
      cur_vars_eq := by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcv']
      fuel_le := by change s'.core.fuel.toNat ≤ _; rw [← hfl]; exact hfl'
      work_stk2_eq := hws2'.trans (hin .work_stk2 (by decide))
      on_20 := fun eq20 => let ⟨hu, ho, hcle, hdm⟩ := h20 eq20
        ⟨hu, analyzeOtfsInvW_of_legacy hpre.sparse_inv.m6.cfg hext' ho,
         by rw [hdr_cur_level_toNat hlen' ho.2.1.cur_level_le, ← hcl]; exact hcle,
         by rw [← hhdr]; exact hdm⟩
      on_0 := fun eq0 => analyzeOtfsInvW_of_legacy hpre.sparse_inv.m6.cfg hext' (h0 eq0)
      on_1 := fun eq1 => let ⟨hs', hclt⟩ := h1 eq1
        ⟨analyzeSparseInvW_of_legacy hpre.sparse_inv.m6.cfg hext' hs',
         by rw [hdr_cur_level_toNat hlen' hs'.2.1.cur_level_le, ← hcl]; exact hclt⟩ }
    (open_analyzeM6 hlen' hm')

end LeanQbe.T.Examples.Kissat.Proof.Analyze.Shim
