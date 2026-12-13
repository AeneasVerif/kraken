/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_one_literal_on_conflict_level
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_learn_clause
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Pure-Spec Refinement Bridges for `kissat_analyze_core` (`Proofs.Analyze.CoreDeps`)

Refines each framed `ac*SpecWith F` contract in `Proofs.Analyze.Deps` from its pure small-footprint
`Spec.Learn` / `Spec.Analyze` / `Deps` contract by carving and patching the callee's `ArrSet`
sub-footprint inside `AnalyzeMem`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze

/-! ## 1. `ArrVals` Congruence Helpers for Core Invariants -/

private theorem learnOtfsCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk) (hc : LearnOtfsCoreInvW F0 F_cur h vs₁) :
    LearnOtfsCoreInvW F0 F_cur h vs₂ :=
  ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, har.symm ▸ hc.arena,
   har.symm ▸ hc.arena_nodup, har.symm ▸ hwv.symm ▸ hws.symm ▸ hc.watches,
   hc.cur_level_le, htr.symm ▸ hc.trail_lits_lt, htr.symm ▸ hc.trail_vars_nodup,
   hva.symm ▸ hc.vals_domain, hva.symm ▸ hc.vals_neg_iff, hva.symm ▸ htr.symm ▸ hc.trail_vals_true,
   hva.symm ▸ hlv.symm ▸ htr.symm ▸ hc.vals_pos_on_trail, hva.symm ▸ hlv.symm ▸ hc.vals_lvl_le,
   hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hc.dec_earliest, hlv.symm ▸ htr.symm ▸ hc.levels_inhabited,
   hva.symm ▸ hlv.symm ▸ hc.vals_level0_sound, htp.symm ▸ htr.symm ▸ hc.trail_pos_inv,
   hva.symm ▸ hlv.symm ▸ hrs.symm ▸ hc.vals_level0_rsn_none, hft.symm ▸ hc.frame_trail_lt,
   hft.symm ▸ hc.frame_trail_mono, hft.symm ▸ hlv.symm ▸ htr.symm ▸ hc.frame_trail_before_lt,
   hva.symm ▸ htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_inv_below,
   htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_lit_mem_below⟩

private theorem learnCutCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk) (hc : LearnCutCoreInvW F0 F_cur cut h vs₁) :
    LearnCutCoreInvW F0 F_cur cut h vs₂ :=
  ⟨learnOtfsCoreInvW_congr_vals hva hlv hrs htr htp hft hwv har hws hc.toLearnOtfsCoreInvW,
   hc.cut_le, hva.symm ▸ htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_inv_cut,
   htr.symm ▸ hrs.symm ▸ har.symm ▸ hc.reason_lit_mem_cut⟩

private theorem reduceSparseCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk) (hll : vs₂.last_learned = vs₁.last_learned)
    (hc : ReduceSparseCoreInvW F0 F_cur h vs₁) : ReduceSparseCoreInvW F0 F_cur h vs₂ :=
  let ho := learnOtfsCoreInvW_congr_vals hva hlv hrs htr htp hft hwv har hws
    (ReduceSparseCoreInvW.toLearnSparse hc).toLearnOtfsCoreInvW
  ⟨ho.ext_sound, ho.inconsistent_sound, ho.dense_zero, ho.arena, ho.arena_nodup, ho.watches,
   har.symm ▸ hll.symm ▸ hc.last_learned, ho.cur_level_le, ho.trail_lits_lt, ho.trail_vars_nodup,
   ho.vals_domain, ho.vals_neg_iff, ho.trail_vals_true, ho.vals_pos_on_trail, ho.vals_lvl_le,
   ho.dec_earliest, ho.levels_inhabited, ho.vals_level0_sound, ho.trail_pos_inv,
   ho.vals_level0_rsn_none, ho.frame_trail_lt, ho.frame_trail_mono, ho.frame_trail_before_lt,
   hva.symm ▸ htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hc.reason_inv,
   htr.symm ▸ hrs.symm ▸ har.symm ▸ hc.reason_lit_mem⟩

private theorem learnConflictOkCut_congr_vals {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (har : vs₂.arena = vs₁.arena)
    (hlv : vs₂.level = vs₁.level) (htr : vs₂.trail = vs₁.trail)
    (hc : LearnConflictOkCut F_cur cut h vs₁) : LearnConflictOkCut F_cur cut h vs₂ := by
  unfold LearnConflictOkCut LearnConflictOkW
  rw [hva, har, hlv, htr]
  exact hc

/-! ## 2. `oneLit`, `failedLit`, `tierLimits` & `restoreBump` Bridges -/

private theorem analyzeLengthsOk_patch_oneLit {h h' : FullHdr} {vs vs' : ArrVals}
    (hcfg : h.CfgEq h') (hl0 : AnalyzeLengthsOk h vs) (hl1 : OneLitLengthsOk h' vs')
    (htl : h'.tmp_len = h.tmp_len) (hmcl : h'.min_clr_len = h.min_clr_len)
    (hel : h'.extend_len = h.extend_len) :
    AnalyzeLengthsOk h' (patchArrVals oneLitArrays vs vs') := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hdmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hcfg
  have hbva : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hcfg
  have hin := patchArrVals_in oneLitArrays vs vs'
  have hout := patchArrVals_out oneLitArrays vs vs'
  exact
    ⟨⟨⟨⟨hl1.max_vars_lt, hl1.arena_cap_lt, hl1.wcap_lt, hdc.symm ▸ hl0.delayed_cap_lt,
        hsc.symm ▸ hl0.scratch_cap_lt, hl1.cur_vars_le, hl1.arena_len_le, hl1.wlen_le,
        hl1.trail_end_le, hl1.propagated_le,
        eq_len (hin .values (by decide)) hl1.values_len,
        eq_len (hin .flags (by decide)) hl1.flags_len,
        eq_len (hin .level (by decide)) hl1.level_len,
        eq_len (hin .reason (by decide)) hl1.reason_len,
        eq_len (hin .trail (by decide)) hl1.trail_len,
        eq_len (hin .trail_pos (by decide)) hl1.trail_pos_len,
        eq_len (hin .frame_trail (by decide)) hl1.frame_trail_len,
        eq_len (hin .watch_vec (by decide)) hl1.watch_vec_len,
        eq_len (hin .arena (by decide)) hl1.arena_len_arr,
        eq_len (hin .watch_stk (by decide)) hl1.watch_stk_len,
        eq_len (hin .phases (by decide)) hl1.phases_len,
        eq_len (hin .phases_target (by decide)) hl1.phases_target_len,
        eq_len (hin .phases_best (by decide)) hl1.phases_best_len,
        eq_len (hin .heap (by decide)) hl1.heap_len_arr,
        eq_len (hin .pos (by decide)) hl1.pos_len,
        eq_len (hin .q_prev (by decide)) hl1.q_prev_len,
        eq_len (hin .q_next (by decide)) hl1.q_next_len,
        eq_len (hin .q_stamp (by decide)) hl1.q_stamp_len,
        eq_len (hin .wsort (by decide)) hl1.wsort_len,
        eq_len (hin .score (by decide)) hl1.score_len,
        eq_len (hout .glue_used (by decide)) hl0.glue_used_len,
        eq_len (hout .last_learned (by decide)) hl0.last_learned_len,
        eq_len (hout .delayed (by decide)) (hdc.symm ▸ hl0.delayed_len_arr),
        eq_len (hout .scratch_buf (by decide)) (hsc.symm ▸ hl0.scratch_buf_len)⟩,
       hrc.symm ▸ hl0.red_cap_lt, hec.symm ▸ hl0.extend_cap_lt,
       hel.symm ▸ hec.symm ▸ hl0.extend_len_le, hdmv.symm ▸ hmv.symm ▸ hl0.mv_le_max,
       hbva.symm ▸ hmv.symm ▸ hdmv.symm ▸ hl0.bva_cap_eq,
       eq_len (hout .frame_dec (by decide)) (hmv.symm ▸ hl0.frame_dec_len),
       eq_len (hout .walk_best (by decide)) (hmv.symm ▸ hl0.walk_best_len),
       eq_len (hout .work_stk1 (by decide)) (hmv.symm ▸ hl0.work_stk1_len),
       eq_len (hout .work_stk2 (by decide)) (hmv.symm ▸ hl0.work_stk2_len),
       eq_len (hout .red_refs (by decide)) (hrc.symm ▸ hl0.red_refs_len),
       eq_len (hout .extend_stk (by decide)) (hec.symm ▸ hl0.extend_stk_len)⟩,
      htl.symm ▸ hmv.symm ▸ hl0.tmp_len_le,
      eq_len (hout .lit_mark (by decide)) (hmv.symm ▸ hl0.lit_mark_len),
      eq_len (hout .tmp_lits (by decide)) (hmv.symm ▸ hl0.tmp_lits_len)⟩,
     hmcl.symm ▸ hmv.symm ▸ hl0.min_clr_len_le,
     eq_len (hout .mark (by decide)) (hmv.symm ▸ hl0.mark_len),
     eq_len (hout .min_clr (by decide)) (hmv.symm ▸ hl0.min_clr_len_arr),
     eq_len (hout .repr (by decide)) (hmv.symm ▸ hl0.repr_len),
     eq_len (hout .shrink_stk (by decide)) (hmv.symm ▸ hl0.shrink_stk_len)⟩

public theorem acOneLitSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (acOneLitSpecWith F).Le Spec.Learn.oneLitConflSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hi, hlp, hcf, hm, hQ⟩
  rw [analyzeMem_carve_oneLit] at hm
  have hl1 : OneLitLengthsOk h vs :=
    ⟨hi.lengths.max_vars_lt, hi.lengths.arena_cap_lt, hi.lengths.wcap_lt, hi.lengths.cur_vars_le,
     hi.lengths.arena_len_le, hi.lengths.wlen_le, hi.lengths.trail_end_le,
     hi.lengths.propagated_le, hi.lengths.values_len, hi.lengths.flags_len, hi.lengths.level_len,
     hi.lengths.reason_len, hi.lengths.trail_len, hi.lengths.trail_pos_len,
     hi.lengths.frame_trail_len, hi.lengths.watch_vec_len, hi.lengths.arena_len_arr,
     hi.lengths.watch_stk_len, hi.lengths.phases_len, hi.lengths.phases_target_len,
     hi.lengths.phases_best_len, hi.lengths.heap_len_arr, hi.lengths.pos_len,
     hi.lengths.q_stamp_len, hi.lengths.wsort_len, hi.lengths.score_len,
     hi.lengths.q_prev_len, hi.lengths.q_next_len⟩
  refine ⟨F0, F_cur, cut, h, vs,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeOneLitRestTags vs) ⋆ F hp h ⋆ R,
    hl1, hi.core, hlp, hcf,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hpst hm'
  let vs'' := patchArrVals oneLitArrays vs vs'
  have hin := patchArrVals_in oneLitArrays vs vs'
  have hout := patchArrVals_out oneLitArrays vs vs'
  have hva : vs''.values = vs'.values := hin .values (by decide)
  have hlv : vs''.level = vs'.level := hin .level (by decide)
  have hrs : vs''.reason = vs'.reason := hin .reason (by decide)
  have htr : vs''.trail = vs'.trail := hin .trail (by decide)
  have htp : vs''.trail_pos = vs'.trail_pos := hin .trail_pos (by decide)
  have hft : vs''.frame_trail = vs'.frame_trail := hin .frame_trail (by decide)
  have hwv : vs''.watch_vec = vs'.watch_vec := hin .watch_vec (by decide)
  have har : vs''.arena = vs'.arena := hin .arena (by decide)
  have hws : vs''.watch_stk = vs'.watch_stk := hin .watch_stk (by decide)
  have hll_v : vs''.last_learned = vs.last_learned := hout .last_learned (by decide)
  have hfd_v : vs''.frame_dec = vs.frame_dec := hout .frame_dec (by decide)
  have hmk_v : vs''.mark = vs.mark := hout .mark (by decide)
  have hlm_v : vs''.lit_mark = vs.lit_mark := hout .lit_mark (by decide)
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hpst.cfg_eq
  have hl'' := analyzeLengthsOk_patch_oneLit hpst.cfg_eq hi.lengths hpst.lengths
    hpst.tmp_len_eq hpst.min_clr_len_eq hpst.extend_len_eq
  have hll'' : LastLearnedWf h' vs''.arena vs''.last_learned := fun i hi_lt => by
    rw [har, hll_v, hpst.arena_refs_eq]; exact hi.last_learned i hi_lt
  have hfrok'' : FirstReducibleOk h' vs''.arena := by
    unfold FirstReducibleOk
    rw [har, hpst.first_reducible_eq, hpst.arena_refs_eq]
    exact hi.first_red_ok
  have hfd'' : FrameDecOk h' vs''.frame_dec := fun L h1 hle => by
    rw [hfd_v, hpst.cur_vars_eq]
    exact hi.frame_dec_ok L h1 (Nat.le_trans hle hpst.cur_level_le)
  have hmk'' : MrkZero h' vs''.mark := fun v hv => by rw [hmk_v]; exact hi.mrk_zero v (hmv ▸ hv)
  have hlm'' : LitMarkZero h' vs''.lit_mark := fun l hl => by
    rw [hlm_v]; exact hi.lit_mark_zero l (hmv ▸ hl)
  have mkOtfs : LearnOtfsCoreInvW F0 F_cur h' vs' → AnalyzeOtfsInvW F0 F_cur hp h' ext vs'' :=
    fun ho => ⟨hi.m6, hl'',
      learnOtfsCoreInvW_congr_vals hva hlv hrs htr htp hft hwv har hws ho,
      hll'', hfrok'', hfd'', hmk'', hlm''⟩
  have hone_eq : ArrSet h' oneLitArrays vs'' = ArrSet h' oneLitArrays vs' :=
    ArrSet.congr_vals hin
  have hrest_eq : ArrSet h' analyzeOneLitRestTags vs'' = ArrSet h analyzeOneLitRestTags vs := by
    rw [ArrSet.congr_hdr hpst.cfg_eq.symm]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [analyzeOneLitRestTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  refine hQ r h' vs'' m' hpst.cfg_eq hpst.ret_cases hpst.cur_vars_eq hpst.fuel_eq
    (congrArg (fun x => x[23]?) (hout .glue_used (by decide)))
    (fun h20 => let ⟨hu, ho, hdm⟩ := hpst.on_20 h20; ⟨hu, mkOtfs ho, hpst.cur_level_le, hdm⟩)
    (fun h1 => by
      obtain ⟨hs, hcl⟩ := hpst.on_1 h1
      have hs'' : LearnSparseCoreInvW F0 F_cur h' vs'' :=
        ⟨learnOtfsCoreInvW_congr_vals hva hlv hrs htr htp hft hwv har hws hs.toLearnOtfsCoreInvW,
         hva.symm ▸ htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hs.reason_inv,
         htr.symm ▸ hrs.symm ▸ har.symm ▸ hs.reason_lit_mem⟩
      exact ⟨⟨hi.m6, hl'', hs''.toReduce hll'', hfrok'', hfd'', hmk'', hlm''⟩, hcl⟩)
    (fun h2 => mkOtfs (hpst.on_2 h2))
    (fun h0 => by
      obtain ⟨cut', hcle, hcut', hpos', hcf', hlp_pres⟩ := hpst.on_0 h0
      exact ⟨cut', hcle,
        ⟨hi.m6, hl'', learnCutCoreInvW_congr_vals hva hlv hrs htr htp hft hwv har hws hcut',
         hll'', hfrok'', hfd'', hmk'', hlm''⟩, hpos', hpst.cur_level_le,
        learnConflictOkCut_congr_vals hva har hlv htr hcf',
        fun hlp => SparseWatchLargePairs0.congr rfl rfl rfl har.symm hwv.symm hws.symm
          (hlp_pres hlp)⟩)
    ?_
  rw [analyzeMem_carve_oneLit, ← hF hp h h' hpst.cfg_eq hpst.cur_vars_eq]
  dsimp only [OneLitMem] at hm' ⊢
  rw [hone_eq, hrest_eq]
  simpa only [sep_assoc] using hm'

private theorem analyzeLengthsOk_patch_failedLit {h h' : FullHdr} {vs vs' : ArrVals}
    (hcfg : h.CfgEq h') (hl0 : AnalyzeLengthsOk h vs) (hl1 : FailedLitLengthsOk h' vs')
    (hwl : h'.wlen = h.wlen) (hel : h'.extend_len = h.extend_len) :
    AnalyzeLengthsOk h' (patchArrVals failedLitArrays vs vs') := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hdmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hcfg
  have hbva : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hcfg
  have hin := patchArrVals_in failedLitArrays vs vs'
  have hout := patchArrVals_out failedLitArrays vs vs'
  exact
    ⟨⟨⟨⟨hl1.max_vars_lt, hl1.arena_cap_lt, hwc.symm ▸ hl0.wcap_lt, hdc.symm ▸ hl0.delayed_cap_lt,
        hl1.scratch_cap_lt, hl1.cur_vars_le, hl1.arena_len_le, hwl.symm ▸ hwc.symm ▸ hl0.wlen_le,
        hl1.trail_end_le, hl1.propagated_le,
        eq_len (hin .values (by decide)) hl1.values_len,
        eq_len (hin .flags (by decide)) hl1.flags_len,
        eq_len (hin .level (by decide)) hl1.level_len,
        eq_len (hin .reason (by decide)) hl1.reason_len,
        eq_len (hin .trail (by decide)) hl1.trail_len,
        eq_len (hin .trail_pos (by decide)) hl1.trail_pos_len,
        eq_len (hin .frame_trail (by decide)) hl1.frame_trail_len,
        eq_len (hout .watch_vec (by decide)) (hmv.symm ▸ hl0.watch_vec_len),
        eq_len (hin .arena (by decide)) hl1.arena_len_arr,
        eq_len (hout .watch_stk (by decide)) (hwc.symm ▸ hl0.watch_stk_len),
        eq_len (hin .phases (by decide)) hl1.phases_len,
        eq_len (hin .phases_target (by decide)) hl1.phases_target_len,
        eq_len (hin .phases_best (by decide)) hl1.phases_best_len,
        eq_len (hin .heap (by decide)) hl1.heap_len_arr,
        eq_len (hin .pos (by decide)) hl1.pos_len,
        eq_len (hin .q_prev (by decide)) hl1.q_prev_len,
        eq_len (hin .q_next (by decide)) hl1.q_next_len,
        eq_len (hin .q_stamp (by decide)) hl1.q_stamp_len,
        eq_len (hin .wsort (by decide)) hl1.wsort_len,
        eq_len (hin .score (by decide)) hl1.score_len,
        eq_len (hout .glue_used (by decide)) hl0.glue_used_len,
        eq_len (hout .last_learned (by decide)) hl0.last_learned_len,
        eq_len (hout .delayed (by decide)) (hdc.symm ▸ hl0.delayed_len_arr),
        eq_len (hin .scratch_buf (by decide)) hl1.scratch_buf_len⟩,
       hrc.symm ▸ hl0.red_cap_lt, hec.symm ▸ hl0.extend_cap_lt,
       hel.symm ▸ hec.symm ▸ hl0.extend_len_le, hdmv.symm ▸ hmv.symm ▸ hl0.mv_le_max,
       hbva.symm ▸ hmv.symm ▸ hdmv.symm ▸ hl0.bva_cap_eq,
       eq_len (hin .frame_dec (by decide)) hl1.frame_dec_len,
       eq_len (hout .walk_best (by decide)) (hmv.symm ▸ hl0.walk_best_len),
       eq_len (hin .work_stk1 (by decide)) hl1.work_stk1_len,
       eq_len (hout .work_stk2 (by decide)) (hmv.symm ▸ hl0.work_stk2_len),
       eq_len (hout .red_refs (by decide)) (hrc.symm ▸ hl0.red_refs_len),
       eq_len (hout .extend_stk (by decide)) (hec.symm ▸ hl0.extend_stk_len)⟩,
      hl1.tmp_len_le, eq_len (hout .lit_mark (by decide)) (hmv.symm ▸ hl0.lit_mark_len),
      eq_len (hin .tmp_lits (by decide)) hl1.tmp_lits_len⟩,
     hl1.min_clr_len_le, eq_len (hin .mark (by decide)) hl1.mark_len,
     eq_len (hout .min_clr (by decide)) (hmv.symm ▸ hl0.min_clr_len_arr),
     eq_len (hin .repr (by decide)) hl1.repr_len,
     eq_len (hout .shrink_stk (by decide)) (hmv.symm ▸ hl0.shrink_stk_len)⟩

public theorem acFailedLitSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (acFailedLitSpecWith F).Le Spec.Analyze.anaFailedLitSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hi, hpos, hcf, hm, hQ⟩
  rw [analyzeMem_carve_failedLit] at hm
  refine ⟨F0, F_cur, cut, h, ext, vs, ArrSet h analyzeFailedLitRestTags vs ⋆ F hp h ⋆ R,
    hi.toFailedLitPre hpos hcf, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  let vs'' := patchArrVals failedLitArrays vs vs'
  have hin := patchArrVals_in failedLitArrays vs vs'
  have hout := patchArrVals_out failedLitArrays vs vs'
  have hva : vs''.values = vs'.values := hin .values (by decide)
  have hlv : vs''.level = vs'.level := hin .level (by decide)
  have hrs : vs''.reason = vs'.reason := hin .reason (by decide)
  have htr : vs''.trail = vs'.trail := hin .trail (by decide)
  have htp : vs''.trail_pos = vs'.trail_pos := hin .trail_pos (by decide)
  have hft : vs''.frame_trail = vs'.frame_trail := hin .frame_trail (by decide)
  have har : vs''.arena = vs'.arena := hin .arena (by decide)
  have hfd_v : vs''.frame_dec = vs'.frame_dec := hin .frame_dec (by decide)
  have hmk_v : vs''.mark = vs'.mark := hin .mark (by decide)
  have hwv_v : vs''.watch_vec = vs.watch_vec := hout .watch_vec (by decide)
  have hws_v : vs''.watch_stk = vs.watch_stk := hout .watch_stk (by decide)
  have hll_v : vs''.last_learned = vs.last_learned := hout .last_learned (by decide)
  have hlm_v : vs''.lit_mark = vs.lit_mark := hout .lit_mark (by decide)
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hpst.cfg_eq
  have hl'' := analyzeLengthsOk_patch_failedLit hpst.cfg_eq hi.lengths hpst.lengths
    hpst.wlen_eq hpst.extend_len_eq
  have har0 : vs'.arena = vs.arena := hpst.arena_eq
  have har'' : vs''.arena = vs.arena := har.trans har0
  have hnd' : ArenaVarsNodup h' vs'.arena :=
    har0.symm ▸ arenaVarsNodup_congr_hdr hpst.arena_len_eq hi.core.arena_nodup
  have hwt'' : SparseWatchesInv F_cur h' vs''.arena vs''.watch_vec vs''.watch_stk := by
    rw [har'', hwv_v, hws_v]
    exact sparseWatchesInv_congr_hdr hpst.cur_vars_eq hpst.arena_len_eq hpst.wlen_eq hpst.oom_eq
      hi.core.watches
  have hll'' : LastLearnedWf h' vs''.arena vs''.last_learned := by
    rw [har'', hll_v]; exact lastLearnedWf_congr_hdr hpst.arena_len_eq hi.last_learned
  have hfrok'' : FirstReducibleOk h' vs''.arena := by
    rw [har'']
    exact firstReducibleOk_congr_hdr hpst.arena_len_eq hpst.first_reducible_eq hi.first_red_ok
  have hfd'' : FrameDecOk h' vs''.frame_dec := fun L h1 hle => by
    rw [hfd_v, hpst.frame_dec_eq, hpst.cur_vars_eq]
    exact hi.frame_dec_ok L h1 (Nat.le_trans hle hpst.cur_level_le)
  have hmk'' : MrkZero h' vs''.mark := by rw [hmk_v]; exact hpst.mrk_zero
  have hlm'' : LitMarkZero h' vs''.lit_mark := fun l hl => by
    rw [hlm_v]; exact hi.lit_mark_zero l (hmv ▸ hl)
  have mkOtfs : FailedLitOtfsCoreInvW F0 F_cur h' vs' → AnalyzeOtfsInvW F0 F_cur hp h' ext' vs'' :=
    fun ho => by
      have hwt' : SparseWatchesInv F_cur h' vs'.arena vs''.watch_vec vs''.watch_stk := by
        rw [← har]; exact hwt''
      have hl0 : LearnOtfsCoreInvW F0 F_cur h' vs'' :=
        ⟨ho.ext_sound, ho.inconsistent_sound, ho.dense_zero, har.symm ▸ ho.arena,
         har.symm ▸ hnd', hwt'', ho.cur_level_le, htr.symm ▸ ho.trail_lits_lt,
         htr.symm ▸ ho.trail_vars_nodup, hva.symm ▸ ho.vals_domain,
         hva.symm ▸ ho.vals_neg_iff, hva.symm ▸ htr.symm ▸ ho.trail_vals_true,
         hva.symm ▸ hlv.symm ▸ htr.symm ▸ ho.vals_pos_on_trail,
         hva.symm ▸ hlv.symm ▸ ho.vals_lvl_le, hlv.symm ▸ hrs.symm ▸ htr.symm ▸ ho.dec_earliest,
         hlv.symm ▸ htr.symm ▸ ho.levels_inhabited, hva.symm ▸ hlv.symm ▸ ho.vals_level0_sound,
         htp.symm ▸ htr.symm ▸ ho.trail_pos_inv,
         hva.symm ▸ hlv.symm ▸ hrs.symm ▸ ho.vals_level0_rsn_none,
         hft.symm ▸ ho.frame_trail_lt, hft.symm ▸ ho.frame_trail_mono,
         hft.symm ▸ hlv.symm ▸ htr.symm ▸ ho.frame_trail_before_lt,
         hva.symm ▸ htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ ho.reason_inv_below,
         htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ ho.reason_lit_mem_below⟩
      exact ⟨hpst.m6, hl'', hl0, hll'', hfrok'', hfd'', hmk'', hlm''⟩
  have hfl_eq : ArrSet h' failedLitArrays vs'' = ArrSet h' failedLitArrays vs' :=
    ArrSet.congr_vals hin
  have hrest_eq : ArrSet h' analyzeFailedLitRestTags vs'' =
      ArrSet h analyzeFailedLitRestTags vs := by
    rw [ArrSet.congr_hdr hpst.cfg_eq.symm]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [analyzeFailedLitRestTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  refine hQ r h' ext' vs'' m'
    ⟨hpst.cfg_eq, hpst.ret_cases, hpst.cur_vars_eq, hpst.fuel_eq ▸ Nat.le_refl _,
     congrArg (fun x => x[23]?) (hout .glue_used (by decide)),
     fun h20 => let ⟨hu, ho⟩ := hpst.on_20 h20
       ⟨hu, mkOtfs ho, hpst.cur_level_le, hpst.dense_mode_eq⟩,
     fun h0 => mkOtfs (hpst.on_0 h0),
     fun h1 => by
       obtain ⟨hs, hcl⟩ := hpst.on_1 h1
       have ho'' := (mkOtfs hs.toFailedLitOtfsCoreInvW).core
       have hred : ReduceSparseCoreInvW F0 F_cur h' vs'' :=
         ⟨ho''.ext_sound, ho''.inconsistent_sound, ho''.dense_zero, ho''.arena, ho''.arena_nodup,
          ho''.watches, hll'', ho''.cur_level_le, ho''.trail_lits_lt, ho''.trail_vars_nodup,
          ho''.vals_domain, ho''.vals_neg_iff, ho''.trail_vals_true, ho''.vals_pos_on_trail,
          ho''.vals_lvl_le, ho''.dec_earliest, ho''.levels_inhabited, ho''.vals_level0_sound,
          ho''.trail_pos_inv, ho''.vals_level0_rsn_none, ho''.frame_trail_lt, ho''.frame_trail_mono,
          ho''.frame_trail_before_lt,
          hva.symm ▸ htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hs.reason_inv,
          htr.symm ▸ hrs.symm ▸ har.symm ▸ hs.reason_lit_mem⟩
       exact ⟨⟨hpst.m6, hl'', hred, hfrok'', hfd'', hmk'', hlm''⟩, hcl⟩⟩ ?_
  rw [analyzeMem_carve_failedLit, ← hF hp h h' hpst.cfg_eq hpst.cur_vars_eq]
  dsimp only [FailedLitMem] at hm' ⊢
  rw [hfl_eq, hrest_eq]
  simpa only [sep_assoc] using hm'

public theorem acTierLimitsSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (acTierLimitsSpecWith F).Le updateTierLimitsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hi, hcf, hm, hQ⟩
  dsimp only [AnalyzeMem] at hm
  refine ⟨h, ext, ArrSet h analyzeArrays vs ⋆ F hp h ⋆ R, hi.m6,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro h' ext' m' hf hmcl hm6' _ hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hf.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hf.core
  refine hQ h' ext' vs m' hf hmcl rfl rfl rfl rfl
    (analyzeCutInvW_congr_hdr hf (by rw [hmcl, hmv]; exact hi.lengths.min_clr_len_le) hm6' hi)
    (learnConflictOkCut_congr_hdr hf.core hcf) ?_
  dsimp only [AnalyzeMem]
  rw [ArrSet.congr_hdr hf.cfg.symm, ← hF hp h h' hf.cfg hcv]
  simpa only [sep_assoc] using hm'

private theorem analyzeLengthsOk_patch_restoreBump {h h' : FullHdr} {vs vs' : ArrVals}
    (hf : RestoreBumpHdrFrame h h') (hl0 : AnalyzeLengthsOk h vs)
    (hl1 : RestoreBumpLengthsOk h' vs') :
    AnalyzeLengthsOk h' (patchArrVals restoreBumpArrays vs vs') := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hf.cfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hf.cfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hf.cfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hf.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hf.cfg
  have hdmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hf.cfg
  have hbva : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hf.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hf.core
  have hwl : h'.wlen = h.wlen := congrArg CoreHdrExceptMcl.wlen hf.core
  have hte : h'.trail_end = h.trail_end := congrArg CoreHdrExceptMcl.trail_end hf.core
  have hpr : h'.propagated = h.propagated := congrArg CoreHdrExceptMcl.propagated hf.core
  have hin := patchArrVals_in restoreBumpArrays vs vs'
  have hout := patchArrVals_out restoreBumpArrays vs vs'
  exact
    ⟨⟨⟨⟨hl1.max_vars_lt, hl1.arena_cap_lt, hwc.symm ▸ hl0.wcap_lt, hdc.symm ▸ hl0.delayed_cap_lt,
        hl1.scratch_cap_lt, hl1.cur_vars_le, hl1.arena_len_le, hwl.symm ▸ hwc.symm ▸ hl0.wlen_le,
        hte.symm ▸ hcv.symm ▸ hl0.trail_end_le, hpr.symm ▸ hte.symm ▸ hl0.propagated_le,
        eq_len (hin .values (by decide)) hl1.values_len,
        eq_len (hin .flags (by decide)) hl1.flags_len,
        eq_len (hin .level (by decide)) hl1.level_len,
        eq_len (hin .reason (by decide)) hl1.reason_len,
        eq_len (hout .trail (by decide)) (hmv.symm ▸ hl0.trail_len),
        eq_len (hout .trail_pos (by decide)) (hmv.symm ▸ hl0.trail_pos_len),
        eq_len (hout .frame_trail (by decide)) (hmv.symm ▸ hl0.frame_trail_len),
        eq_len (hout .watch_vec (by decide)) (hmv.symm ▸ hl0.watch_vec_len),
        eq_len (hin .arena (by decide)) hl1.arena_len_arr,
        eq_len (hout .watch_stk (by decide)) (hwc.symm ▸ hl0.watch_stk_len),
        eq_len (hout .phases (by decide)) (hmv.symm ▸ hl0.phases_len),
        eq_len (hout .phases_target (by decide)) (hmv.symm ▸ hl0.phases_target_len),
        eq_len (hout .phases_best (by decide)) (hmv.symm ▸ hl0.phases_best_len),
        eq_len (hin .heap (by decide)) hl1.heap_len_arr,
        eq_len (hin .pos (by decide)) hl1.pos_len,
        eq_len (hin .q_prev (by decide)) hl1.q_prev_len,
        eq_len (hin .q_next (by decide)) hl1.q_next_len,
        eq_len (hin .q_stamp (by decide)) hl1.q_stamp_len,
        eq_len (hin .wsort (by decide)) hl1.wsort_len,
        eq_len (hin .score (by decide)) hl1.score_len,
        eq_len (hout .glue_used (by decide)) hl0.glue_used_len,
        eq_len (hout .last_learned (by decide)) hl0.last_learned_len,
        eq_len (hout .delayed (by decide)) (hdc.symm ▸ hl0.delayed_len_arr),
        eq_len (hin .scratch_buf (by decide)) hl1.scratch_buf_len⟩,
       hrc.symm ▸ hl0.red_cap_lt, hec.symm ▸ hl0.extend_cap_lt,
       hf.extend_len.symm ▸ hec.symm ▸ hl0.extend_len_le, hdmv.symm ▸ hmv.symm ▸ hl0.mv_le_max,
       hbva.symm ▸ hmv.symm ▸ hdmv.symm ▸ hl0.bva_cap_eq,
       eq_len (hout .frame_dec (by decide)) (hmv.symm ▸ hl0.frame_dec_len),
       eq_len (hout .walk_best (by decide)) (hmv.symm ▸ hl0.walk_best_len),
       eq_len (hin .work_stk1 (by decide)) hl1.work_stk1_len,
       eq_len (hout .work_stk2 (by decide)) (hmv.symm ▸ hl0.work_stk2_len),
       eq_len (hout .red_refs (by decide)) (hrc.symm ▸ hl0.red_refs_len),
       eq_len (hout .extend_stk (by decide)) (hec.symm ▸ hl0.extend_stk_len)⟩,
      hl1.tmp_len_le, eq_len (hout .lit_mark (by decide)) (hmv.symm ▸ hl0.lit_mark_len),
      eq_len (hin .tmp_lits (by decide)) hl1.tmp_lits_len⟩,
     hl1.min_clr_len_le, eq_len (hin .mark (by decide)) hl1.mark_len,
     eq_len (hout .min_clr (by decide)) (hmv.symm ▸ hl0.min_clr_len_arr),
     eq_len (hin .repr (by decide)) hl1.repr_len,
     eq_len (hout .shrink_stk (by decide)) (hmv.symm ▸ hl0.shrink_stk_len)⟩

public theorem acRestoreBumpSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (acRestoreBumpSpecWith F).Le Spec.Analyze.restoreBumpAnaModeSpec := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, ext, vs, R, hi, hcf, hm, hQ⟩
  rw [analyzeMem_carve_restoreBump] at hm
  refine ⟨h, ext, vs, ArrSet h analyzeRestoreBumpRestTags vs ⋆ F hp h ⋆ R,
    ⟨hi.m6, hi.lengths.toFailedLit.toRestoreBumpLengthsOk, hi.mrk_zero⟩,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro h' ext' vs' m' hpst hm'
  let vs'' := patchArrVals restoreBumpArrays vs vs'
  have hin := patchArrVals_in restoreBumpArrays vs vs'
  have hout := patchArrVals_out restoreBumpArrays vs vs'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hpst.hdr.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hpst.hdr.core
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hpst.hdr.core
  have hfr : h'.first_reducible = h.first_reducible :=
    congrArg CoreHdrExceptMcl.first_reducible hpst.hdr.core
  have hcl : h'.cur_level = h.cur_level := congrArg CoreHdrExceptMcl.cur_level hpst.hdr.core
  have hva : vs''.values = vs.values := (hin .values (by decide)).trans hpst.values_eq
  have hlv : vs''.level = vs.level := (hin .level (by decide)).trans hpst.level_eq
  have hrs : vs''.reason = vs.reason := (hin .reason (by decide)).trans hpst.reason_eq
  have har : vs''.arena = vs.arena := (hin .arena (by decide)).trans hpst.arena_eq
  have htr : vs''.trail = vs.trail := hout .trail (by decide)
  have htp : vs''.trail_pos = vs.trail_pos := hout .trail_pos (by decide)
  have hft : vs''.frame_trail = vs.frame_trail := hout .frame_trail (by decide)
  have hwv : vs''.watch_vec = vs.watch_vec := hout .watch_vec (by decide)
  have hws : vs''.watch_stk = vs.watch_stk := hout .watch_stk (by decide)
  have hll_v : vs''.last_learned = vs.last_learned := hout .last_learned (by decide)
  have hfd_v : vs''.frame_dec = vs.frame_dec := hout .frame_dec (by decide)
  have hmk_v : vs''.mark = vs'.mark := hin .mark (by decide)
  have hlm_v : vs''.lit_mark = vs.lit_mark := hout .lit_mark (by decide)
  have hrb_eq : ArrSet h' restoreBumpArrays vs'' = ArrSet h' restoreBumpArrays vs' :=
    ArrSet.congr_vals hin
  have hrest_eq : ArrSet h' analyzeRestoreBumpRestTags vs'' =
      ArrSet h analyzeRestoreBumpRestTags vs := by
    rw [ArrSet.congr_hdr hpst.hdr.cfg.symm]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [analyzeRestoreBumpRestTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  have hi' : AnalyzeCutInvW F0 F_cur cut hp h' ext' vs'' :=
    ⟨hpst.m6, analyzeLengthsOk_patch_restoreBump hpst.hdr hi.lengths hpst.lengths,
     learnCutCoreInvW_congr_vals hva hlv hrs htr htp hft hwv har hws
       (learnCutCoreInvW_congr_hdr hpst.hdr.core hi.core),
     by rw [har, hll_v]; exact lastLearnedWf_congr_hdr hal hi.last_learned,
     by rw [har]; exact firstReducibleOk_congr_hdr hal hfr hi.first_red_ok,
     fun L h1 hle => by rw [hfd_v, hcv]; exact hi.frame_dec_ok L h1 (hcl ▸ hle),
     by rw [hmk_v]; exact hpst.mrk_zero,
     fun l hl => by rw [hlm_v]; exact hi.lit_mark_zero l (hmv ▸ hl)⟩
  have hcf' : LearnConflictOkCut F_cur cut h' vs'' :=
    learnConflictOkCut_congr_vals hva har hlv htr (learnConflictOkCut_congr_hdr hpst.hdr.core hcf)
  refine hQ h' ext' vs'' m' hpst.hdr
    (congrArg (fun x => x[23]?) (hout .glue_used (by decide))) har hwv hws hi' hcf' ?_
  rw [analyzeMem_carve_restoreBump, ← hF hp h h' hpst.hdr.cfg hcv]
  dsimp only [RestoreBumpMem] at hm' ⊢
  rw [hrb_eq, hrest_eq]
  simpa only [sep_assoc] using hm'

/-! ## 3. `reasons`, `hdrVoid`, `learn`, `bumpFalse` & `reset` Bridges -/

public theorem acReasonsSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (acReasonsSpecWith F).Le Spec.Analyze.analyzeReasonsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hi, hm, hQ⟩
  rw [analyzeMem_carve_reasons] at hm
  have hl := hi.lengths
  refine ⟨h, ext, vs.mark, vs.level, vs.reason, vs.tmp_lits, vs.arena, vs.work_stk1,
    ArrSet h analyzeReasonsRestTags vs ⋆ F hp h ⋆ R,
    ⟨hi.m6, hl.max_vars_lt, hl.arena_cap_lt, hl.cur_vars_le, hl.arena_len_le, hl.tmp_len_le,
     hl.min_clr_len_le, hl.mark_len, hl.level_len, hl.reason_len, hl.tmp_lits_len,
     hl.arena_len_arr, hl.work_stk1_len, hi.mrk_zero⟩,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro mcl' ticks' ext' mrk' ws1' m'
  dsimp only
  intro hpst hm'
  let h' := analyzeReasonsHdr h mcl' ticks'
  let vs' : ArrVals := (vs.set .mark mrk').set .work_stk1 ws1'
  have hf : RestoreBumpHdrFrame h h' := ⟨rfl, rfl, rfl⟩
  have hrest_eq : ArrSet h' analyzeReasonsRestTags vs' = ArrSet h analyzeReasonsRestTags vs := by
    rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
    exact ArrSet.congr_vals fun _ ha =>
      have hn := of_decide_eq_true (List.mem_filter.mp ha).2
      (ArrVals.get_set_of_not_mem (a := .work_stk1) (by decide) hn).trans <|
        ArrVals.get_set_of_not_mem (a := .mark) (by decide) hn
  have hl0' := analyzeLengthsOk_congr_hdr (h' := h') hf hpst.mcl_le hi.lengths
  have hl' : AnalyzeLengthsOk h' vs' :=
    ⟨⟨⟨⟨hl0'.max_vars_lt, hl0'.arena_cap_lt, hl0'.wcap_lt, hl0'.delayed_cap_lt, hl0'.scratch_cap_lt,
        hl0'.cur_vars_le, hl0'.arena_len_le, hl0'.wlen_le, hl0'.trail_end_le, hl0'.propagated_le,
        hl0'.values_len, hl0'.flags_len, hl0'.level_len, hl0'.reason_len, hl0'.trail_len,
        hl0'.trail_pos_len, hl0'.frame_trail_len, hl0'.watch_vec_len, hl0'.arena_len_arr,
        hl0'.watch_stk_len, hl0'.phases_len, hl0'.phases_target_len, hl0'.phases_best_len,
        hl0'.heap_len_arr, hl0'.pos_len, hl0'.q_prev_len, hl0'.q_next_len, hl0'.q_stamp_len,
        hl0'.wsort_len, hl0'.score_len, hl0'.glue_used_len, hl0'.last_learned_len,
        hl0'.delayed_len_arr, hl0'.scratch_buf_len⟩,
       hl0'.red_cap_lt, hl0'.extend_cap_lt, hl0'.extend_len_le, hl0'.mv_le_max, hl0'.bva_cap_eq,
       hl0'.frame_dec_len, hl0'.walk_best_len,
       hpst.ws1_len.trans hl0'.work_stk1_len, hl0'.work_stk2_len, hl0'.red_refs_len,
       hl0'.extend_stk_len⟩,
      hl0'.tmp_len_le, hl0'.lit_mark_len, hl0'.tmp_lits_len⟩,
     hl0'.min_clr_len_le, hpst.mrk_len.trans hl0'.mark_len, hl0'.min_clr_len_arr, hl0'.repr_len,
     hl0'.shrink_stk_len⟩
  have hi' : AnalyzeOtfsInvW F0 F_cur hp h' ext' vs' :=
    ⟨hpst.m6, hl',
     learnOtfsCoreInvW_congr_vals (vs₁ := vs) (vs₂ := vs') rfl rfl rfl rfl rfl rfl rfl rfl rfl
       (learnOtfsCoreInvW_congr_hdr (h := h) (h' := h') rfl hi.core),
     lastLearnedWf_congr_hdr (h := h) (h' := h') rfl hi.last_learned, hi.first_red_ok,
     hi.frame_dec_ok, hpst.mrk_zero, hi.lit_mark_zero⟩
  refine hQ h' ext' vs' m' hf rfl rfl rfl rfl hi' hpst.probing_zero ?_
  rw [analyzeMem_carve_reasons, hrest_eq, ← hF hp h h' rfl rfl]
  simpa only [h', vs', arrset_simp, sep_assoc] using hm'

public theorem acHdrVoidSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop} {ea : List Ty}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (acHdrVoidSpecWith F ea).Le (hdrScratchVoidSpec ea) := by
  intro args m Q X ⟨F0, F_cur, h, ext, vs, R, hi, hm, hQ⟩
  dsimp only [AnalyzeMem] at hm
  refine ⟨h, (array64 (args.1 - 2304#64) ext ⋆ ArrSet h analyzeArrays vs) ⋆ F args.1 h ⋆ R,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro h' m' hf hmcl hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hf.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hf.core
  refine hQ h' vs m' hf hmcl rfl rfl rfl rfl rfl
    (analyzeOtfsInvW_congr_hdr hf (by rw [hmcl, hmv]; exact hi.lengths.min_clr_len_le) hi.m6 hi) ?_
  dsimp only [AnalyzeMem]
  rw [ArrSet.congr_hdr hf.cfg.symm, ← hF args.1 h h' hf.cfg hcv]
  simpa only [sep_assoc] using hm'

public theorem acLearnSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (acLearnSpecWith F).Le Spec.Learn.learnClauseSpec := by
  rintro ⟨hp, glue, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hi, hpos, htl1, htlle, hnd, hfals, htail, hent, hm, hQ⟩
  rw [analyzeMem_carve_learnClause] at hm
  refine ⟨F0, F_cur, h, ext, vs, ArrSet h analyzeLearnRestTags vs ⋆ F hp h ⋆ R,
    ⟨hi.toLearnClause, hpos, ⟨htl1, htlle⟩, hnd, hfals, htail, hent⟩,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  let vs'' := patchArrVals learnClauseArrays vs vs'
  have hin := patchArrVals_in learnClauseArrays vs vs'
  have hout := patchArrVals_out learnClauseArrays vs vs'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hpst.cfg_eq
  have hfd_v : vs''.frame_dec = vs'.frame_dec := hin .frame_dec (by decide)
  have hmk_v : vs''.mark = vs.mark := hout .mark (by decide)
  have hlm_v : vs''.lit_mark = vs'.lit_mark := hin .lit_mark (by decide)
  have hlc_eq : ArrSet h' learnClauseArrays vs'' = ArrSet h' learnClauseArrays vs' :=
    ArrSet.congr_vals hin
  have hrest_eq : ArrSet h' analyzeLearnRestTags vs'' = ArrSet h analyzeLearnRestTags vs := by
    rw [ArrSet.congr_hdr hpst.cfg_eq.symm]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [analyzeLearnRestTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  have mkSp : LearnClauseSparseInvW F0 F_cur hp h' ext' vs' →
      AnalyzeSparseInvW F0 F_cur hp h' ext' vs'' := fun hs =>
    let hl := hs.lengths
    ⟨hs.m6,
     ⟨⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
         hl.cur_vars_le, hl.arena_len_le, hl.wlen_le, hl.trail_end_le, hl.propagated_le,
         eq_len (hin .values (by decide)) hl.values_len,
         eq_len (hin .flags (by decide)) hl.flags_len,
         eq_len (hin .level (by decide)) hl.level_len,
         eq_len (hin .reason (by decide)) hl.reason_len,
         eq_len (hin .trail (by decide)) hl.trail_len,
         eq_len (hin .trail_pos (by decide)) hl.trail_pos_len,
         eq_len (hin .frame_trail (by decide)) hl.frame_trail_len,
         eq_len (hin .watch_vec (by decide)) hl.watch_vec_len,
         eq_len (hin .arena (by decide)) hl.arena_len_arr,
         eq_len (hin .watch_stk (by decide)) hl.watch_stk_len,
         eq_len (hin .phases (by decide)) hl.phases_len,
         eq_len (hin .phases_target (by decide)) hl.phases_target_len,
         eq_len (hin .phases_best (by decide)) hl.phases_best_len,
         eq_len (hin .heap (by decide)) hl.heap_len_arr,
         eq_len (hin .pos (by decide)) hl.pos_len,
         eq_len (hin .q_prev (by decide)) hl.q_prev_len,
         eq_len (hin .q_next (by decide)) hl.q_next_len,
         eq_len (hin .q_stamp (by decide)) hl.q_stamp_len,
         eq_len (hin .wsort (by decide)) hl.wsort_len,
         eq_len (hin .score (by decide)) hl.score_len,
         eq_len (hin .glue_used (by decide)) hl.glue_used_len,
         eq_len (hin .last_learned (by decide)) hl.last_learned_len,
         eq_len (hin .delayed (by decide)) hl.delayed_len_arr,
         eq_len (hin .scratch_buf (by decide)) hl.scratch_buf_len⟩,
        hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
        eq_len (hin .frame_dec (by decide)) hl.frame_dec_len,
        eq_len (hin .walk_best (by decide)) hl.walk_best_len,
        eq_len (hin .work_stk1 (by decide)) hl.work_stk1_len,
        eq_len (hin .work_stk2 (by decide)) hl.work_stk2_len,
        eq_len (hin .red_refs (by decide)) hl.red_refs_len,
        eq_len (hin .extend_stk (by decide)) hl.extend_stk_len⟩,
       hl.tmp_len_le, eq_len (hin .lit_mark (by decide)) hl.lit_mark_len,
       eq_len (hin .tmp_lits (by decide)) hl.tmp_lits_len⟩,
      hpst.min_clr_len_eq.symm ▸ hmv.symm ▸ hi.lengths.min_clr_len_le,
      eq_len (hout .mark (by decide)) (hmv.symm ▸ hi.lengths.mark_len),
      eq_len (hout .min_clr (by decide)) (hmv.symm ▸ hi.lengths.min_clr_len_arr),
      eq_len (hout .repr (by decide)) (hmv.symm ▸ hi.lengths.repr_len),
      eq_len (hout .shrink_stk (by decide)) (hmv.symm ▸ hi.lengths.shrink_stk_len)⟩,
     reduceSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
       (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
       (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
       (hin .watch_stk (by decide)) (hin .last_learned (by decide)) hs.core,
     by
       have har_v : vs''.arena = vs'.arena := hin .arena (by decide)
       rw [har_v]; exact hs.first_red_ok,
     by rw [hfd_v]; exact hs.frame_dec_ok,
     fun v hv => by rw [hmk_v]; exact hi.mrk_zero v (hmv ▸ hv),
     by rw [hlm_v]; exact hs.lit_mark_zero⟩
  refine hQ r h' ext' vs'' m' hpst.cfg_eq hpst.ret_cases hpst.cur_vars_eq hpst.fuel_le
    hpst.probing_eq hpst.min_clr_len_eq
    ((hin .work_stk1 (by decide)).trans hpst.work_stk1_eq)
    ((congrArg (fun x => x[23]?) (hin .glue_used (by decide))).trans hpst.glue_used23_eq)
    (fun h20 => let ⟨hu, hs, hcl⟩ := hpst.on_20 h20; ⟨hu, mkSp hs, hcl⟩)
    (fun h0 => mkSp (hpst.on_0 h0))
    (fun h1 => let ⟨hs, hcl⟩ := hpst.on_1 h1; ⟨mkSp hs, hcl⟩) ?_
  rw [analyzeMem_carve_learnClause, ← hF hp h h' hpst.cfg_eq hpst.cur_vars_eq]
  dsimp only [LearnClauseMem] at hm' ⊢
  rw [hlc_eq, hrest_eq]
  simpa only [sep_assoc] using hm'

public theorem acBumpFalseSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (acBumpFalseSpecWith F).Le bumpAnalyzedSpec := by
  rintro ⟨hp, ar, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, rfl, hi, hmcl_le, hws1, hm, hQ⟩
  rw [analyzeMem_carve_restoreBump] at hm
  refine ⟨h, ext, vs, ArrSet h analyzeRestoreBumpRestTags vs ⋆ F hp h ⋆ R,
    hi.m6, hi.lengths.toFailedLit.toRestoreBumpLengthsOk, ⟨hmcl_le, hws1⟩,
    by simpa only [analyzeEmpFrame, sep_emp, sep_assoc] using hm, ?_⟩
  intro h' ext' vs' m' hpst hm'
  obtain ⟨hmrk_eq, hmcl_eq, hext_eq, _⟩ := hpst.no_reasons rfl
  let vs'' := patchArrVals restoreBumpArrays vs vs'
  have hin := patchArrVals_in restoreBumpArrays vs vs'
  have hout := patchArrVals_out restoreBumpArrays vs vs'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hpst.hdr.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hpst.hdr.core
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hpst.hdr.core
  have hfr : h'.first_reducible = h.first_reducible :=
    congrArg CoreHdrExceptMcl.first_reducible hpst.hdr.core
  have hcl : h'.cur_level = h.cur_level := congrArg CoreHdrExceptMcl.cur_level hpst.hdr.core
  have hfd_v : vs''.frame_dec = vs.frame_dec := hout .frame_dec (by decide)
  have hmk_v : vs''.mark = vs'.mark := hin .mark (by decide)
  have hlm_v : vs''.lit_mark = vs.lit_mark := hout .lit_mark (by decide)
  have hrb_eq : ArrSet h' restoreBumpArrays vs'' = ArrSet h' restoreBumpArrays vs' :=
    ArrSet.congr_vals hin
  have hrest_eq : ArrSet h' analyzeRestoreBumpRestTags vs'' =
      ArrSet h analyzeRestoreBumpRestTags vs := by
    rw [ArrSet.congr_hdr hpst.hdr.cfg.symm]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [analyzeRestoreBumpRestTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  have hi' : AnalyzeSparseInvW F0 F_cur hp h' ext vs'' :=
    ⟨hi.m6, analyzeLengthsOk_patch_restoreBump hpst.hdr hi.lengths hpst.lengths,
     reduceSparseCoreInvW_congr_vals
       ((hin .values (by decide)).trans hpst.values_eq)
       ((hin .level (by decide)).trans hpst.level_eq)
       ((hin .reason (by decide)).trans hpst.reason_eq)
       (hout .trail (by decide)) (hout .trail_pos (by decide)) (hout .frame_trail (by decide))
       (hout .watch_vec (by decide)) ((hin .arena (by decide)).trans hpst.arena_eq)
       (hout .watch_stk (by decide)) (hout .last_learned (by decide))
       (reduceSparseCoreInvW_congr_hdr hpst.hdr.core hi.core),
     by
       have har_v : vs''.arena = vs.arena := (hin .arena (by decide)).trans hpst.arena_eq
       rw [har_v]
       exact firstReducibleOk_congr_hdr hal hfr hi.first_red_ok,
     fun L h1 hle => by rw [hfd_v, hcv]; exact hi.frame_dec_ok L h1 (hcl ▸ hle),
     fun v hv => by rw [hmk_v, hmrk_eq]; exact hi.mrk_zero v (hmv ▸ hv),
     fun l hl => by rw [hlm_v]; exact hi.lit_mark_zero l (hmv ▸ hl)⟩
  refine hQ h' vs'' m' hpst.hdr hmcl_eq
    (congrArg (fun x => x[23]?) (hout .glue_used (by decide))) hi' ?_
  rw [analyzeMem_carve_restoreBump, ← hF hp h h' hpst.hdr.cfg hcv]
  dsimp only [RestoreBumpMem] at hm' ⊢
  rw [hrb_eq, hrest_eq, ← hext_eq]
  simpa only [analyzeEmpFrame, sep_emp, sep_assoc] using hm'

public theorem acResetSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (acResetSpecWith F).Le resetAnalyzedSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hi, hm, hQ⟩
  rw [analyzeMem_carve_reset] at hm
  refine ⟨h, vs.mark, vs.work_stk1,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeResetRestTags vs) ⋆ F hp h ⋆ R,
    hi.lengths.max_vars_lt, hi.lengths.cur_vars_le, hi.lengths.min_clr_len_le,
    hi.lengths.mark_len, hi.lengths.work_stk1_len,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro mrk' m' hml hpres _ hm'
  let h' := h.set_min_clr_len 0#64
  let vs' := vs.set .mark mrk'
  have hrest_eq : ArrSet h' analyzeResetRestTags vs' = ArrSet h analyzeResetRestTags vs := by
    rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
    exact ArrSet.congr_vals fun _ ha =>
      ArrVals.get_set_of_not_mem (a := .mark) (by decide)
        (of_decide_eq_true (List.mem_filter.mp ha).2)
  have hl0' := analyzeLengthsOk_congr_hdr (h := h) (h' := h') ⟨rfl, rfl, rfl⟩
    (by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _) hi.lengths
  have hl' : AnalyzeLengthsOk h' vs' :=
    ⟨⟨⟨⟨hl0'.max_vars_lt, hl0'.arena_cap_lt, hl0'.wcap_lt, hl0'.delayed_cap_lt, hl0'.scratch_cap_lt,
        hl0'.cur_vars_le, hl0'.arena_len_le, hl0'.wlen_le, hl0'.trail_end_le, hl0'.propagated_le,
        hl0'.values_len, hl0'.flags_len, hl0'.level_len, hl0'.reason_len, hl0'.trail_len,
        hl0'.trail_pos_len, hl0'.frame_trail_len, hl0'.watch_vec_len, hl0'.arena_len_arr,
        hl0'.watch_stk_len, hl0'.phases_len, hl0'.phases_target_len, hl0'.phases_best_len,
        hl0'.heap_len_arr, hl0'.pos_len, hl0'.q_prev_len, hl0'.q_next_len, hl0'.q_stamp_len,
        hl0'.wsort_len, hl0'.score_len, hl0'.glue_used_len, hl0'.last_learned_len,
        hl0'.delayed_len_arr, hl0'.scratch_buf_len⟩,
       hl0'.red_cap_lt, hl0'.extend_cap_lt, hl0'.extend_len_le, hl0'.mv_le_max, hl0'.bva_cap_eq,
       hl0'.frame_dec_len, hl0'.walk_best_len,
       hl0'.work_stk1_len, hl0'.work_stk2_len, hl0'.red_refs_len, hl0'.extend_stk_len⟩,
      hl0'.tmp_len_le, hl0'.lit_mark_len, hl0'.tmp_lits_len⟩,
     by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _,
     hml, hl0'.min_clr_len_arr, hl0'.repr_len, hl0'.shrink_stk_len⟩
  have hi' : AnalyzeSparseInvW F0 F_cur hp h' ext vs' :=
    ⟨hi.m6, hl',
     reduceSparseCoreInvW_congr_vals (vs₁ := vs) (vs₂ := vs') rfl rfl rfl rfl rfl rfl rfl rfl
       rfl rfl (reduceSparseCoreInvW_congr_hdr (h := h) (h' := h') rfl hi.core),
     hi.first_red_ok, hi.frame_dec_ok, fun v hv => hpres v hv (hi.mrk_zero v hv),
     hi.lit_mark_zero⟩
  refine hQ mrk' m' hi' ?_
  change (AnalyzeMem hp h' ext vs' ⋆ F hp h' ⋆ R) m'
  rw [analyzeMem_carve_reset, hrest_eq, ← hF hp h h' rfl rfl]
  simpa only [h', vs', arrset_simp, FullHdr.set_min_clr_len, sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
