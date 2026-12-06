/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_set_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_compute_and_set_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_isqrt
public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_log10_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_div
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_classify
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters1Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic

/-!
# Shard 3 `Spec.Le` Adapters — Part 1 (`Parse`, `Compact`, `Reduce`, `Lucky`)

Provides canonical `localDepSpec.Le Spec.<Callee>.<fn>Spec` adapters for the
`Parse`, `Compact`, `Reduce`, and `Lucky` Kissat hubs, re-exported by `Adapters3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 3. `Parse` Adapters -/

public theorem parse_assignAtLevel_le :
    Proofs.Parse.assignAtLevelSpec.Le Spec.Backtrack.assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hl, hm, hQ⟩
  dsimp only [Spec.Parse.ParseClauseMem, Proofs.Parse.parseEmpFrame] at hm
  refine assignAtLevel_deact_core_le (as := Spec.Parse.parseClauseArrs) (R := R) (by decide)
    (by decide) (dimacs2_lt_i31 hb.dense.max_vars_lt) hb.dense.cur_vars_le hl (sep_norm hm)
    (fun hif => by simpa only [hif, ↓reduceIte] using hQ) ?_
  intro hnot flags' unass' qsi' qss' qf' ql' hl' qp' qn' hp' ps' phases' m'
    hfl' hph' hqp' hqn' hhp' hps' hnz h' vs' hm'
  simp only [hnot, ↓reduceIte] at hQ
  exact hQ flags' unass' qsi' qss' qf' ql' hl' qp' qn' hp' ps' phases' m'
    hfl' hph' hqp' hqn' hhp' hps' hnz (sep_norm hm' (by
      simp only [Spec.Parse.ParseClauseMem, Proofs.Parse.parseEmpFrame, sep_emp, sep_assoc]
      try ac_rfl))

public theorem parse_newClause_le :
    Proofs.Parse.newClauseSpec.Le Spec.Clause.newClauseSpec := by
  rintro ⟨hp, len, glue, red, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, vs, R, hb, hl, hcw, hdw, hl0, hdm, hlen_le, hlits, hm, hQ⟩
  have hsub : Spec.Clause.newClauseArrs ⊆ Spec.Parse.parseClauseArrs := by decide
  have hnd_as : Spec.Parse.parseClauseArrs.Nodup := by decide
  have hnd_sub : Spec.Clause.newClauseArrs.Nodup := by decide
  dsimp only [Spec.Parse.ParseClauseMem, Proofs.Parse.parseEmpFrame] at hm
  have hm0 := arrSet_carve_mem hsub hnd_as hnd_sub hp h vs
    (sep_norm (Q := Eq (h.At hp) ⋆ ArrSet h Spec.Parse.parseClauseArrs vs ⋆ R) hm)
  have hwat : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have := hcw.watches; rw [hdm] at this; exact this
  have hlen_sub := arrLensOk_sub hsub hl
  refine ⟨F_cur, h, vs,
    ArrSet h (Spec.Parse.parseClauseArrs.filter (· ∉ Spec.Clause.newClauseArrs)) vs ⋆ R,
    ⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt, hb.dense.cur_vars_le,
      hb.dense.arena_len_le, hb.dense.wlen_le, hdm, hlen_sub, hcw.arena, hwat⟩,
    ⟨hlen_le, hlits⟩, by simpa only [sep_assoc] using hm0, ?_⟩
  have mkPb : ∀ (h' : FullHdr), h.CfgEq h' → h'.cur_vars = h.cur_vars →
      h'.trail_end = h.trail_end → h'.propagated = h.propagated →
      h'.arena_len.toNat ≤ h'.arena_cap.toNat → h'.wlen.toNat ≤ h'.wcap.toNat →
      h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len → h'.extend_len = h.extend_len →
      Spec.Parse.ParseHdrBounds h' := fun h' hcf hcv hte hpr hal hwle htp _ hext =>
    have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcf
    have hex : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcf
    have hmv_d : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hcf
    have hnc : h'.d.nc = h.d.nc := congrArg FullHdrCfg.nc hcf
    have hdel : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcf
    ⟨denseHdrBounds_of_cfg_len hcf hb.dense
      (by rw [hte, hcv]; exact hb.dense.trail_end_le)
      (by rw [hpr, hte]; exact hb.dense.propagated_le) hcv hal hwle,
      hmv_d ▸ hb.mv_lt, hmv_d ▸ hmx ▸ hb.mv_le_max, hnc ▸ hb.nc_lt, hdel ▸ hb.delayed_cap_lt,
      hex ▸ hb.extend_cap_lt, by rw [hext, hex]; exact hb.extend_len_le,
      by rw [htp, hmx]; exact hb.tmp_len_le⟩
  by_cases hlt2 : len.toNat < 2
  · simp only [hlt2, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [hlt2, ↓reduceIte] at hQ ⊢
    by_cases heq2 : len.toNat = 2
    · simp only [heq2, ↓reduceIte] at hQ ⊢
      intro r wlen' wu' nb' vs_nc' m' hpost hm'
      have hret := hpost.ret; have hok' := hpost.ok
      have har_eq := hpost.arena_eq; have htmp_eq := hpost.tmp_eq
      let h' := Spec.Clause.newClauseBinHdr h wlen' wu' nb'
      let vs' : ArrVals :=
        { vs with
          flags := vs_nc'.flags, watch_vec := vs_nc'.watch_vec
          watch_stk := vs_nc'.watch_stk, wsort := vs_nc'.wsort, glue_used := vs_nc'.glue_used }
      have hmeq : ∀ a ∈ Spec.Clause.newClauseArrs, vs' a = vs_nc' a := fun a ha => by
        cases a <;> first
          | exact absurd ha (by decide) | rfl | exact har_eq.symm | exact htmp_eq.symm
      have hm1 : ((Eq (h'.At hp) ⋆ ArrSet h' Spec.Clause.newClauseArrs vs') ⋆
          (ArrSet h (Spec.Parse.parseClauseArrs.filter (· ∉ Spec.Clause.newClauseArrs)) vs ⋆
            R)) m' := by rw [ArrSet.congr_vals hmeq]; exact sep_norm hm'
      have hm2 := arrSet_merge_eq hsub hnd_as hnd_sub hp (h := h) (h' := h') rfl
        (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm1
      obtain ⟨_, _, _, _, _, hwl_le', _, hl_nc, har_nc, hwat_nc⟩ := hok'
      have hl' := arrLensOk_patch (as := Spec.Parse.parseClauseArrs) (h := h) (h' := h') rfl
        (fun a ha => by rw [hmeq a ha]; exact hl_nc a ha) hl
      rw [patchArr_eq (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)] at hl'
      obtain ⟨hsrch', hdw'⟩ := Proofs.Clause.newClauseBin_srch_watchOk
        (h' := h') hwat hcw.srch_ok hdw rfl rfl rfl rfl hpost
      have hcw' : CoreWitnessInv F0 F_cur h' vs' :=
        coreWitness_preserve_level0_watches hcw hl0 hdm rfl rfl
          (by change ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
              rw [← har_eq]; exact har_nc)
          (by dsimp only [ModeWatchesInv]
              simp only [show h'.dense_mode = 0#64 from hdm, ↓reduceIte]
              dsimp only [vs']; rw [← har_eq]; exact hwat_nc)
          (by dsimp only [vs']; rw [← har_eq]; exact hsrch')
          rfl rfl rfl rfl rfl rfl rfl hl0
      have hdw_out : DenseWatchLargeOk h'
          { vs with
            flags := vs_nc'.flags, watch_vec := vs_nc'.watch_vec
            watch_stk := vs_nc'.watch_stk, wsort := vs_nc'.wsort
            glue_used := vs_nc'.glue_used } := fun hdm' l hl_lt => by
        dsimp only; rw [← har_eq]; exact hdw' hdm' l hl_lt
      exact hQ r vs_nc'.flags vs_nc'.watch_vec vs_nc'.watch_stk wlen' wu' nb' vs_nc'.wsort
        vs_nc'.glue_used m' hret
        (mkPb h' rfl rfl rfl rfl hb.dense.arena_len_le hwl_le' rfl rfl rfl) hl' hcw' hdw_out
        hpost.glue_used_23_eq
        (sep_norm hm2 (by
          simp only [Spec.Parse.ParseClauseMem, Proofs.Parse.parseEmpFrame, sep_emp, sep_assoc]
          try ac_rfl))
    · simp only [heq2, ↓reduceIte] at hQ ⊢
      intro r alen' wlen' wu' fred' ni' nr' vs_nc' m' hpost hm'
      have hret := hpost.ret; have hok' := hpost.ok
      have htmp_eq := hpost.tmp_eq; have href_pres := hpost.old_refs
      have hnd_pres := hpost.nodup_pres; have hnew := hpost.on_ok
      let h' := Spec.Clause.newClauseLargeHdr h alen' wlen' wu' fred' ni' nr'
      let vs' : ArrVals :=
        { vs with
          flags := vs_nc'.flags, arena := vs_nc'.arena, watch_vec := vs_nc'.watch_vec
          watch_stk := vs_nc'.watch_stk, wsort := vs_nc'.wsort, glue_used := vs_nc'.glue_used }
      have hmeq : ∀ a ∈ Spec.Clause.newClauseArrs, vs' a = vs_nc' a := fun a ha => by
        cases a <;> first | exact absurd ha (by decide) | rfl | exact htmp_eq.symm
      have hm1 : ((Eq (h'.At hp) ⋆ ArrSet h' Spec.Clause.newClauseArrs vs') ⋆
          (ArrSet h (Spec.Parse.parseClauseArrs.filter (· ∉ Spec.Clause.newClauseArrs)) vs ⋆
            R)) m' := by rw [ArrSet.congr_vals hmeq]; exact sep_norm hm'
      have hm2 := arrSet_merge_eq hsub hnd_as hnd_sub hp (h := h) (h' := h') rfl
        (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm1
      obtain ⟨_, _, _, _, hal_le', hwl_le', _, hl_nc, har_nc, hwat_nc⟩ := hok'
      have hl' := arrLensOk_patch (as := Spec.Parse.parseClauseArrs) (h := h) (h' := h') rfl
        (fun a ha => by rw [hmeq a ha]; exact hl_nc a ha) hl
      rw [patchArr_eq (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)] at hl'
      obtain ⟨hsrch', hdw'⟩ := Proofs.Clause.newClauseLarge_srch_watchOk hlen_sub hcw.arena hwat
        hcw.srch_ok hdw ⟨hlen_le, hlits⟩ (by omega) hpost.on_fail_alen
        (fun hrok => (hnew hrok).1) rfl rfl rfl rfl hpost
      have hcw' : CoreWitnessInv F0 F_cur h' vs' :=
        coreWitness_preserve_level0_watches hcw hl0 hdm rfl rfl har_nc
          (by dsimp only [ModeWatchesInv]
              simp only [show h'.dense_mode = 0#64 from hdm, ↓reduceIte]
              dsimp only [vs']; exact hwat_nc)
          hsrch' rfl rfl rfl rfl rfl rfl rfl hl0
      exact hQ r vs_nc'.flags vs_nc'.arena alen' vs_nc'.watch_vec vs_nc'.watch_stk wlen' wu'
        fred' ni' nr' vs_nc'.wsort vs_nc'.glue_used m' hret
        (mkPb h' rfl rfl rfl rfl hal_le' hwl_le' rfl rfl rfl) hl' hcw' hdw'
        (fun ref href => (href_pres ref href).1) hnd_pres hnew hpost.glue_used_23_eq
        (sep_norm hm2 (by
          simp only [Spec.Parse.ParseClauseMem, Proofs.Parse.parseEmpFrame, sep_emp, sep_assoc]
          try ac_rfl))

public theorem parse_defragVectors_le :
    Proofs.Parse.defragVectorsSpec.Le Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, hb, hl, hlay, hm, hQ⟩
  dsimp only [Spec.Parse.ParseM6Mem, Proofs.Parse.parseEmpFrame] at hm
  refine defragVectors_core_le (as := Spec.Parse.parseArrs) (R := array64 (hp - 2304#64) ext ⋆ R)
    (by decide) (by decide) (watchHdrBounds_of_dense hb.dense) hl hlay (sep_norm hm) ?_
  intro wlen' wvec' wstk' wsort' m' hb' hl' hlay' hge1 hpres hm'
  let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hvs' : { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } = vs' := by
    cases vs; rfl
  refine hQ wlen' wvec' wstk' wsort' m' hb'.wlen_le
    (hl' .watch_vec (by decide)) (hl' .watch_stk (by decide)) (hl' .wsort (by decide))
    hlay' hge1 hpres ?_
  rw [hvs']
  exact sep_norm hm' (by
    simp only [Spec.Parse.ParseM6Mem, Proofs.Parse.parseEmpFrame, sep_emp, sep_assoc]; try ac_rfl)

/-! ## 4. `Compact` Adapters -/

public theorem compact_pushWatch_le :
    Proofs.Dense.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, wsort, R, hmv, hwc, hcv, hwl, hwv_l, hws_l, hwo_l, hlay, h1, h2, hm, hQ⟩
  let vs : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk, wsort := wsort }
  refine pushWatch_core (vs := vs) rfl hmv hwc hcv hwl hwv_l hws_l hwo_l hlay h1 h2
    (by rw [watchPushArrs_mem_iff]; exact hm)
    fun ok wvec' wstk' wsort' wlen' wu' m' hwl' hwv' hws' hwo' hlay' hoth hok1 hok0 hmem' => ?_
  rw [watchPushArrs_mem_iff] at hmem'
  exact hQ ok wlen' wu' wvec' wstk' wsort' m'
    ⟨hwl', hwv', hws', hwo', hlay', hoth, hok1, hok0⟩ hmem'

public theorem compact_defragVectors_le :
    Proofs.Learn.defragVectorsSpec.Le Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hlay, hm, hQ⟩
  exact defrag_core rfl hok.max_vars_lt hok.wcap_lt hok.cur_vars_le hok.wlen_le
    hok.watch_vec_len hok.watch_stk_len hok.wsort_len
    ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, hlay.no_sentinel⟩ hm
    fun wlen' wvec' wstk' wsort' m' hwl' hw1 hwv' hws' hwo' hlay' hpres hmem' =>
      hQ wvec' wstk' wsort' wlen' m'
        ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hwl', hwv', hws', hwo'⟩
        ⟨hlay'.bounds, hlay'.pos_off, hlay'.disjoint, hlay'.no_sentinel⟩ hw1 hpres hmem'

public theorem compact_rewatch_le :
    Proofs.Compact.compactRewatchSpec.Le Spec.Collect.rewatchArenaSpec := by
  rintro ⟨hp, dst, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hwb, hl, hdst, hdm, hnd, hsrch, hdwl, hnil, har, hwat, hgarb, hm, hQ⟩
  have hsub : Spec.Collect.collectRewatchArrs ⊆ Spec.Compact.compactArrs := by decide
  have hnd_as : Spec.Compact.compactArrs.Nodup := by decide
  have hnd_sub : Spec.Collect.collectRewatchArrs.Nodup := by decide
  dsimp only [Proofs.Compact.compactEmpFrame] at hm
  have hm0 := arrSet_carve_mem hsub hnd_as hnd_sub hp h vs
    (sep_norm (Q := Eq (h.At hp) ⋆ ArrSet h Spec.Compact.compactArrs vs ⋆ R) hm)
  have hg' : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseGarb vs.arena r = false ∧ arenaHdr vs.arena r &&& 8388608#32 = 0#32 := fun r hr =>
    ⟨(hgarb r hr).1, (hgarb r hr).2⟩
  refine ⟨h, F_cur, vs,
    ArrSet h (Spec.Compact.compactArrs.filter (· ∉ Spec.Collect.collectRewatchArrs)) vs ⋆ R,
    hwb, arrLensOk_sub hsub hl, hdst, hdm, hnd, hsrch, hdwl, hnil, har, hwat, hg',
    by simpa only [sep_assoc] using hm0, ?_⟩
  intro ok ar' wvec' wstk' wsort' wlen' wu' oom' m' h'_def vs'_def hwb' hl' har' hwat' hperm
    hhdr_eq hsrch' hdwl' ho0 ho1 hm'
  let h' := Spec.Collect.collectRewatchHdr h wlen' wu' oom'
  let vs' : ArrVals :=
    { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hm_eq : ∀ a ∈ Spec.Collect.collectRewatchArrs, vs' a =
      (((vs.set .arena ar').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' a :=
    fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl
  have hm1 : ((Eq (h'.At hp) ⋆ ArrSet h' Spec.Collect.collectRewatchArrs vs') ⋆
      (ArrSet h (Spec.Compact.compactArrs.filter (· ∉ Spec.Collect.collectRewatchArrs)) vs ⋆
        R)) m' := by
    dsimp only [h'_def, vs'_def] at hm'
    rw [ArrSet.congr_vals hm_eq]; exact sep_cast hm' (by ac_rfl)
  have hm2 := arrSet_merge_eq hsub hnd_as hnd_sub hp (h := h) (h' := h') rfl
    (fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl) hm1
  have hl_out := arrLensOk_patch (as := Spec.Compact.compactArrs) (h := h) (h' := h') rfl
    (fun a ha => by rw [hm_eq a ha]; exact hl' a ha) hl
  rw [patchArr_eq (fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl)] at hl_out
  exact hQ ok ar' wvec' wstk' wsort' wlen' wu' oom' m' hwb' hl_out har' hwat' hperm hhdr_eq
    hsrch' hdwl' ho0 ho1
    (sep_norm hm2 (by simp only [Proofs.Compact.compactEmpFrame, sep_emp, sep_assoc]; try ac_rfl))

/-! ## 5. `Reduce` Adapters -/

public theorem tiers_wmSet_le :
    Spec.Tiers.wmSetSpec.Le Spec.Tiers.setWatermarkSpec := by
  rintro ⟨h, kind, val, ⟨⟩⟩ m Q X hPre
  dsimp only [Spec.Tiers.setWatermarkSpec]
  by_cases hk : kind.toNat < 8
  · simp only [hk, ↓reduceIte]; exact hPre
  · obtain ⟨_, _, _, _, hlt, _⟩ := hPre; exact absurd hlt hk

public theorem reduce_isqrt_le : Proofs.Reduce.pure1Spec.Le Spec.Limits.isqrtSpec := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ r _ _ _; exact hQ r

public theorem reduce_backtrack_le :
    Proofs.Reduce.backtrackSpec.Le Spec.Backtrack.backtrackSpec := by
  rintro ⟨hp, tlvl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hok, hrc, _htl, _, hm, hQ⟩
  obtain ⟨hmv, hcv, hte, hpr, hvl, hfl, hlv, hrs, htrl, htp, hft, hpt, hpb, hhp, hps, hqs, hsc⟩ :=
    hok
  have hcw := Proofs.Search.reduceCore_to_coreWitness hrc
  have hl : ArrLensOk h Proofs.Reduce.backtrackArrays vs := fun a ha => by
    cases a <;>
      first
      | exact absurd ha (by decide) | exact hvl | exact hfl | exact hlv
      | exact hrs | exact htrl | exact htp | exact hft | exact hpt | exact hpb
      | exact hhp | exact hps | exact hqs | exact hsc
  refine backtrack_cw_le (as := Proofs.Reduce.backtrackArrays) (R := R) (by decide) (by decide)
    (dimacs2_lt_i31 hmv) hcv hte hpr hl hcw hm ?_
  intro h' vs' m' bm hl' hcw' hun hm'
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars bm.df.cfg
  have hok' : Proofs.Reduce.BacktrackLengthsOk h' vs' :=
    ⟨hmx ▸ hmv, by rw [hmx, bm.df.cur_vars]; exact hcv,
      (by have := bm.te_le; rw [bm.df.cur_vars]; omega), bm.pr_le,
      hl' .values (by decide), hl' .flags (by decide), hl' .level (by decide),
      hl' .reason (by decide), hl' .trail (by decide), hl' .trail_pos (by decide),
      hl' .frame_trail (by decide), hl' .phases_target (by decide),
      hl' .phases_best (by decide), hl' .heap (by decide), hl' .pos (by decide),
      hl' .q_stamp (by decide), hl' .score (by decide)⟩
  have hun' : ∀ a, a ∉ Proofs.Reduce.backtrackArrays → vs' a = vs a := fun a ha =>
    hun a (fun hba => ha (by cases a <;> first | exact absurd hba (by decide) | decide))
  have har_eq : vs'.arena = vs.arena := hun .arena (by decide)
  have hll_eq : vs'.last_learned = vs.last_learned := hun .last_learned (by decide)
  have hwv_eq : vs'.watch_vec = vs.watch_vec := hun .watch_vec (by decide)
  have hws_eq : vs'.watch_stk = vs.watch_stk := hun .watch_stk (by decide)
  have hwat' : DenseWatchLargeOk h' vs' := by
    unfold DenseWatchLargeOk
    intro _ l hl
    have h0 := hrc.watches.large_pairs_ok l (bm.df.cur_vars ▸ hl)
    have hr := Proofs.Search.reduce_arenaClauseRefs_eq_dense h vs.arena
    rw [hr] at h0
    dsimp only [Spec.Reduce.watchOff, Spec.Reduce.watchSize] at h0
    rwa [bm.oom, bm.df.cur_vars, har_eq, hwv_eq, hws_eq, bm.al]
  have hrc' : Spec.Reduce.ReduceSparseCoreInvW F0 F_cur h' vs' :=
    Proofs.Search.coreWitnessInv_toReduceCore hcw' hwat' (bm.dm ▸ hrc.dense_zero)
      (by rw [har_eq, bm.al]; exact Proofs.Search.reduceArenaNodup_to_dense hrc.arena_nodup)
      (by rw [har_eq, hll_eq, bm.al]
          exact Proofs.Search.reduceLastLearned_to_dense hrc.last_learned)
  exact hQ h' vs' m' ⟨bm.df.cfg, hok', hun', hrc', bm.cl_min, bm.te_le, bm.df.cur_vars, bm.al,
    bm.wl, bm.fl, bm.oom, bm.df.tmp_len, bm.prb, bm.df.min_clr_len, bm.df.extend_len, bm.unf⟩ hm'

public theorem reduce_tierLimits_le :
    Proofs.Reduce.tierLimitsSpec.Le Spec.Tiers.computeAndSetTierLimitsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  exact ⟨h, ext, R, hm6, hm, fun t1' t2' ext' m' hm6' _ _ hm' => hQ t1' t2' ext' m' hm6' hm'⟩

public theorem reduce_log10_le : Proofs.Reduce.pure1Spec.Le Spec.Float64.f64uLog10U64Spec := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ r; exact hQ r

public theorem reduce_sub_le : Proofs.Reduce.pure2Spec.Le Spec.Float64.f64uSubSpec := by
  rintro ⟨x, y, ⟨⟩⟩ m Q X hQ r; exact hQ r

public theorem reduce_div_le : Proofs.Reduce.pure2Spec.Le Spec.Float64.f64uDivSpec := by
  rintro ⟨x, y, ⟨⟩⟩ m Q X hQ r; exact hQ r

public theorem reduce_toU64_le : Proofs.Reduce.pure1Spec.Le Spec.Float64.f64uToU64Spec := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ r; exact hQ r

public theorem reduce_mul_le : Proofs.Reduce.pure2Spec.Le Spec.Float64.f64uMulSpec := by
  rintro ⟨x, y, ⟨⟩⟩ m Q X hQ r; exact hQ r

public theorem reduce_fromU64_le : Proofs.Reduce.pure1Spec.Le Spec.Float64.f64uFromU64Spec := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ r; exact hQ r

public theorem reduce_classify_le :
    Proofs.Reduce.classifySpec.Le Spec.Internal.kissatClassifySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  refine ⟨h, ext, R, hm6, hm, fun ext' m' hext' hm' => hQ ext' m' ⟨hm6.1, ?_⟩ hm'⟩
  rw [hext']; dsimp only [Spec.Float64.wm4Write]; split <;> simp [hm6.2]

public theorem reduce_decClauseCount_le :
    Proofs.Reduce.decClauseCountSpec.Le Spec.Limits.decClauseCountSpec := by
  rintro ⟨hp, hdr, ⟨⟩⟩ m Q X ⟨h, R, hm, hQ⟩
  refine ⟨h, R, hm, fun m' hm' => ?_⟩
  unfold Spec.Limits.decClauseCountHdr at hm'
  split at hm'
  · exact hQ h m' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl hm'
  · split at hm' <;> split at hm'
    · exact hQ (h.set_num_redundant (h.num_redundant - 1#64)) m' (by cases h; rfl)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm'
    · exact hQ h m' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl hm'
    · exact hQ (h.set_num_irred (h.num_irred - 1#64)) m' (by cases h; rfl)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm'
    · exact hQ h m' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl hm'

private theorem reduce_sparseCollectArrs_eq {h : FullHdr} {vs : ArrVals} :
    ArrSet h Proofs.Reduce.sparseCollectArrays vs =
      ArrSet h Spec.Collect.sparseCollectArrs vs := by
  apply ArrSet.perm
  decide

public theorem reduce_sparseCollectReduce_le :
    Proofs.Reduce.sparseCollectReduceSpec.Le Spec.Collect.sparseCollectReduceSpec := by
  rintro ⟨hp, _b, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hl, hrc, hmrk, hm, hQ⟩
  have hdb : Spec.Dense.DenseHdrBounds h :=
    { max_vars_lt := hl.max_vars_lt, arena_cap_lt := hl.arena_cap_lt, wcap_lt := hl.wcap_lt
      cur_vars_le := hl.cur_vars_le, arena_len_le := hl.arena_len_le, wlen_le := hl.wlen_le
      trail_end_le := hl.trail_end_le, propagated_le := hl.propagated_le }
  have hlen : Spec.Dense.ArrLensOk h Spec.Collect.sparseCollectArrs vs := fun a ha => by
    cases a <;> first
      | exact absurd ha (by decide) | exact hl.values_len | exact hl.flags_len
      | exact hl.level_len | exact hl.reason_len | exact hl.trail_len | exact hl.trail_pos_len
      | exact hl.frame_trail_len | exact hl.watch_vec_len | exact hl.arena_len_arr
      | exact hl.watch_stk_len | exact hl.phases_len | exact hl.phases_target_len
      | exact hl.phases_best_len | exact hl.heap_len_arr | exact hl.pos_len
      | exact hl.q_prev_len | exact hl.q_next_len | exact hl.q_stamp_len | exact hl.wsort_len
      | exact hl.score_len | exact hl.last_learned_len | exact hl.scratch_buf_len
  have hcw := Proofs.Search.reduceCore_to_coreWitness hrc
  have hdw := Proofs.Search.reduceCore_to_denseWatchLargeOk hrc
  have hnd := Proofs.Search.reduceArenaNodup_to_dense hrc.arena_nodup
  have hm_pre : (Eq (h.At hp) ⋆ ArrSet h Spec.Collect.sparseCollectArrs vs ⋆ R) m := by
    rw [← reduce_sparseCollectArrs_eq]; exact hm
  have hmk : 0 < h.cur_level.toNat → Spec.Collect.CollectReasonsMarked h vs := by
    intro hpos idx hidx v rsn hlv hrsn
    have hne : rsn ≠ 0xFFFFFFFF#32 := fun heq => by rw [heq] at hrsn; simp at hrsn
    exact hmrk hpos idx hidx hlv hne hrsn
  refine ⟨h, F0, F_cur, vs, R, hdb, hl.scratch_cap_lt, hlen,
    ⟨h.dense_mode, h.oom, fun _ => ⟨hrc.dense_zero, rfl⟩, by cases h; exact hcw⟩,
    fun _ => hdw, hnd, hrc.dense_zero, hmk, hm_pre, ?_⟩
  intro r h' vs' m' hfr hb' hlen' hun_c hret hll' hcw' hdw' hnd' _hgarb' _h0garb
    hcl_le h01 hpos_c _hte_le h1 hvp h1u h2 h3 hm'
  have hcf : h.CfgEq h' := hfr.cfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcf
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcf
  have hsl' : Proofs.Reduce.SparseCollectLengthsOk h' vs' :=
    { max_vars_lt := hb'.max_vars_lt, arena_cap_lt := hb'.arena_cap_lt, wcap_lt := hb'.wcap_lt
      delayed_cap_lt := hdc ▸ hl.delayed_cap_lt, scratch_cap_lt := hsc ▸ hl.scratch_cap_lt
      cur_vars_le := hb'.cur_vars_le, arena_len_le := hb'.arena_len_le, wlen_le := hb'.wlen_le
      trail_end_le := hb'.trail_end_le, propagated_le := hb'.propagated_le
      values_len := hlen' .values (by decide), flags_len := hlen' .flags (by decide)
      level_len := hlen' .level (by decide), reason_len := hlen' .reason (by decide)
      trail_len := hlen' .trail (by decide), trail_pos_len := hlen' .trail_pos (by decide)
      frame_trail_len := hlen' .frame_trail (by decide)
      watch_vec_len := hlen' .watch_vec (by decide), arena_len_arr := hlen' .arena (by decide)
      watch_stk_len := hlen' .watch_stk (by decide), phases_len := hlen' .phases (by decide)
      phases_target_len := hlen' .phases_target (by decide)
      phases_best_len := hlen' .phases_best (by decide)
      q_prev_len := hlen' .q_prev (by decide), q_next_len := hlen' .q_next (by decide)
      q_stamp_len := hlen' .q_stamp (by decide), heap_len_arr := hlen' .heap (by decide)
      pos_len := hlen' .pos (by decide), score_len := hlen' .score (by decide)
      wsort_len := hlen' .wsort (by decide), last_learned_len := hlen' .last_learned (by decide)
      scratch_buf_len := hlen' .scratch_buf (by decide) }
  have hun' : ∀ a, a ∉ Proofs.Reduce.sparseCollectArrays → vs' a = vs a := fun a ha =>
    hun_c a (fun hc => ha (by cases a <;> first | exact absurd hc (by decide) | decide))
  have hdm' : h'.dense_mode = 0#64 := hfr.dense_mode.trans hrc.dense_zero
  have hrc' : Spec.Reduce.ReduceSparseCoreInvW F0 F_cur h' vs' :=
    Proofs.Search.coreWitnessInv_toReduceCore hcw' hdw' hdm' hnd' hll'
  have hm_out : (Eq (h'.At hp) ⋆ ArrSet h' Proofs.Reduce.sparseCollectArrays vs' ⋆ R) m' := by
    rw [reduce_sparseCollectArrs_eq]; exact hm'
  exact hQ r h' vs' m'
    ⟨hcf, hsl', hun', hrc', hret, hcl_le, hfr.cur_vars, hfr.fuel, hfr.tmp_len, hfr.probing,
     hfr.min_clr_len, hfr.extend_len, h01,
     fun hp0 => let ⟨a, b, c, d, e, f, g, h_, _⟩ := hpos_c hp0; ⟨c, a, b, d, e, f, g, h_⟩,
     hvp, fun hr1 => ⟨(h1 hr1).1, h1u hr1⟩, h2, h3⟩ hm_out

public theorem reduce_sparseCollect_le :
    Proofs.Reduce.sparseCollectSpec.Le Spec.Collect.sparseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X hpre
  exact reduce_sparseCollectReduce_le (hp, false, ()) m Q X hpre

/-! ## 6. `Lucky` Adapters -/

public theorem luckyLengthsOk_arrLensOk {h : FullHdr} {vs : ArrVals}
    (hl : Spec.Lucky.LuckyLengthsOk h vs) : ArrLensOk h Spec.Lucky.luckyArrays vs := by
  have hb := Proofs.Lucky.luckyLengthsOk_toBase hl; intro a ha
  cases a <;>
    first
    | exact absurd ha (by decide) | exact hb.values_len | exact hb.lit_mark_len
    | exact hb.mark_len | exact hb.flags_len | exact hb.level_len | exact hb.reason_len
    | exact hb.trail_len | exact hb.trail_pos_len | exact hb.tmp_lits_len | exact hb.min_clr_len_arr
    | exact hb.frame_trail_len | exact hb.frame_dec_len | exact hb.watch_vec_len | exact hb.repr_len
    | exact hb.arena_len_arr | exact hb.watch_stk_len | exact hb.phases_len
    | exact hb.phases_target_len | exact hb.phases_best_len | exact hb.walk_best_len
    | exact hb.heap_len_arr | exact hb.pos_len | exact hb.shrink_stk_len | exact hb.q_prev_len
    | exact hb.q_next_len | exact hb.q_stamp_len | exact hb.wsort_len | exact hb.work_stk1_len
    | exact hb.work_stk2_len | exact hb.tarjan_mark_len | exact hb.tarjan_reach_len
    | exact hb.score_len | exact hb.glue_used_len | exact hb.last_learned_len
    | exact hb.delayed_len_arr | exact hb.red_refs_len | exact hb.extend_stk_len
    | exact hb.scratch_buf_len

public theorem luckyLengthsOk_of_arrLensOk {h h' : FullHdr} {vs vs' : ArrVals}
    (hc : h.CfgEq h') (hl0 : Spec.Lucky.LuckyLengthsOk h vs)
    (hl' : ArrLensOk h' Spec.Lucky.luckyArrays vs')
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end.toNat ≤ h'.cur_vars.toNat)
    (hpr : h'.propagated.toNat ≤ h'.trail_end.toNat) (htmp : h'.tmp_len = h.tmp_len)
    (hmcl : h'.min_clr_len = h.min_clr_len) (hext : h'.extend_len = h.extend_len) :
    Spec.Lucky.LuckyLengthsOk h' vs' := by
  have hb := Proofs.Lucky.luckyLengthsOk_toBase hl0
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have har : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hc
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hc
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hc
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hc
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hc
  have hbc : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hc
  exact Proofs.Lucky.LuckyBaseLengthsOk.toLucky
    { max_vars_lt := hmax ▸ hb.max_vars_lt, arena_cap_lt := har ▸ hb.arena_cap_lt
      wcap_lt := hwc ▸ hb.wcap_lt, delayed_cap_lt := hdc ▸ hb.delayed_cap_lt
      scratch_cap_lt := hsc ▸ hb.scratch_cap_lt, red_cap_lt := hrc ▸ hb.red_cap_lt
      extend_cap_lt := hec ▸ hb.extend_cap_lt
      cur_vars_le := by rw [hcv, hmax]; exact hb.cur_vars_le
      arena_len_le := by rw [hal, har]; exact hb.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hb.wlen_le
      trail_end_le := hte, propagated_le := hpr
      tmp_len_le := by rw [htmp, hmax]; exact hb.tmp_len_le
      min_clr_len_le := by rw [hmcl, hmax]; exact hb.min_clr_len_le
      mv_le_max := by rw [hmv, hmax]; exact hb.mv_le_max
      bva_cap_eq := by rw [hbc, hmax, hmv]; exact hb.bva_cap_eq
      values_len := hl' .values (by decide), lit_mark_len := hl' .lit_mark (by decide)
      mark_len := hl' .mark (by decide), flags_len := hl' .flags (by decide)
      level_len := hl' .level (by decide), reason_len := hl' .reason (by decide)
      trail_len := hl' .trail (by decide), trail_pos_len := hl' .trail_pos (by decide)
      tmp_lits_len := hl' .tmp_lits (by decide), min_clr_len_arr := hl' .min_clr (by decide)
      frame_trail_len := hl' .frame_trail (by decide), frame_dec_len := hl' .frame_dec (by decide)
      watch_vec_len := hl' .watch_vec (by decide), repr_len := hl' .repr (by decide)
      arena_len_arr := hl' .arena (by decide), watch_stk_len := hl' .watch_stk (by decide)
      phases_len := hl' .phases (by decide), phases_target_len := hl' .phases_target (by decide)
      phases_best_len := hl' .phases_best (by decide), walk_best_len := hl' .walk_best (by decide)
      heap_len_arr := hl' .heap (by decide), pos_len := hl' .pos (by decide)
      shrink_stk_len := hl' .shrink_stk (by decide), q_prev_len := hl' .q_prev (by decide)
      q_next_len := hl' .q_next (by decide), q_stamp_len := hl' .q_stamp (by decide)
      wsort_len := hl' .wsort (by decide), work_stk1_len := hl' .work_stk1 (by decide)
      work_stk2_len := hl' .work_stk2 (by decide), tarjan_mark_len := hl' .tarjan_mark (by decide)
      tarjan_reach_len := hl' .tarjan_reach (by decide), score_len := hl' .score (by decide)
      glue_used_len := hl' .glue_used (by decide), last_learned_len := hl' .last_learned (by decide)
      delayed_len_arr := hl' .delayed (by decide), red_refs_len := hl' .red_refs (by decide)
      extend_stk_len := hl' .extend_stk (by decide), scratch_buf_len :=
        hl' .scratch_buf (by decide) } (by rw [hext, hec]; exact hl0.extend_len_le)

private theorem sep_lucky_swap (A B C D : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ emp ⋆ D) = (A ⋆ C ⋆ (B ⋆ D)) := by simp only [sep_emp, sep_assoc]; ac_rfl

public theorem lucky_assign_le :
    Proofs.Lucky.luckyAssignSpec.Le Spec.Backtrack.assignSpec := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, hl, hcl32, hclnz, hlit_lt, hte_lt, hval0,
    hm, hQ⟩
  dsimp only [Proofs.Lucky.luckyEmpFrame] at hm; rw [Proofs.Lucky.luckyMem_eq] at hm
  have hsub : assignArrs ⊆ Spec.Lucky.luckyArrays := by decide
  have hnd : Spec.Lucky.luckyArrays.Nodup := by decide
  have hm0 := arrSet_carve_mem hsub hnd assignArrs_nodup hp h vs
    (sep_cast hm (sep_lucky_swap _ _ _ _))
  rw [← assignMem_eq_arrSet] at hm0
  let alvl := BitVec.ofNat 32 h.cur_level.toNat
  have halvl_nz : alvl ≠ 0#32 := fun hz => hclnz (BitVec.eq_of_toNat_eq
    (by have := congrArg BitVec.toNat hz; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl32] at this))
  have hif : ¬ (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8) := by
    intro hbad
    rcases hbad with h1 | h2 | h3
    · omega
    · omega
    · exact h3 hval0
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos,
    ArrSet h (Spec.Lucky.luckyArrays.filter (· ∉ assignArrs)) vs ⋆ (array64 (hp - 2304#64) ext ⋆ R),
    ⟨hl.cur_vars_le, dimacs2_lt_i31 hl.max_vars_lt,
      hl.values_len ▸ Nat.mul_le_mul_left 2 hl.cur_vars_le, hl.phases_len ▸ hl.cur_vars_le,
      hl.flags_len ▸ hl.cur_vars_le, hl.level_len ▸ hl.cur_vars_le, hl.reason_len ▸ hl.cur_vars_le,
      hl.trail_pos_len ▸ hl.cur_vars_le, hl.trail_len ▸ Nat.le_refl _⟩, ?_⟩
  simp only [hif, show BitVec.ofNat 32 h.cur_level.toNat ≠ 0#32 from halvl_nz, ne_eq,
    not_false_eq_true, or_true, ↓reduceIte]
  refine ⟨hm0, fun m' hm' => ?_⟩
  dsimp only [Spec.Backtrack.assignPostMem] at hm'
  have halvl_sw : alvl = h.cur_level.setWidth 32 := BitVec.eq_of_toNat_eq (by
    dsimp only [alvl]; rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth])
  have hte_sw : BitVec.ofNat 32 h.trail_end.toNat = h.trail_end.setWidth 32 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth])
  let v := lit.toNat / 2
  let unass' := if (vs.flags[v]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat then
      h.unassigned - 1#64 else h.unassigned
  let ph' := if h.probing = 0#64 then
      vs.phases.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else vs.phases
  let h' : FullHdr := { h with trail_end := h.trail_end + 1#64, unassigned := unass' }
  let vs' : ArrVals :=
    { vs with
      values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8, flags := vs.flags
      level := vs.level.set v (h.cur_level.setWidth 32), reason := vs.reason.set v rsn
      trail := vs.trail.set h.trail_end.toNat lit
      trail_pos := vs.trail_pos.set v (h.trail_end.setWidth 32), phases := ph' }
  have hh' : Spec.Backtrack.assignHdrSet h lit vs.flags alvl = h' := by
    dsimp only [Spec.Backtrack.assignHdrSet]; rw [ite_eq_right halvl_nz]; cases h; rfl
  have hm1 : ((Eq (h'.At hp) ⋆ ArrSet h' assignArrs vs') ⋆
      (ArrSet h (Spec.Lucky.luckyArrays.filter (· ∉ assignArrs)) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m' := by
    have hsw_nz : h.cur_level.setWidth 32 ≠ 0#32 := halvl_sw ▸ halvl_nz
    rw [← assignMem_eq_arrSet hp h' vs']
    rw [show BitVec.ofNat 32 h.cur_level.toNat = alvl from rfl] at hm'
    rw [hh', halvl_sw, hte_sw] at hm'
    simp only [ite_eq_right hsw_nz] at hm'; simpa only [h', vs', unass', ph', v] using hm'
  have hm2 := arrSet_merge_eq hsub hnd assignArrs_nodup hp (h := h) (h' := h') rfl
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm1
  refine hQ vs.flags ph' unass' m' hl.flags_len (by dsimp [ph']; split <;> simp [hl.phases_len]) ?_
  rw [Proofs.Lucky.luckyMem_eq]; dsimp only [Proofs.Lucky.luckyEmpFrame]
  exact sep_cast hm2 (sep_lucky_swap _ _ _ _).symm

public theorem lucky_backtrack_le :
    Proofs.Lucky.luckyBacktrackSpec.Le Spec.Backtrack.backtrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hinv, htl, htl_lt, hm, hQ⟩
  dsimp only [Proofs.Lucky.luckyEmpFrame] at hm; rw [Proofs.Lucky.luckyMem_eq] at hm
  have hsub : backtrackArrs ⊆ Spec.Lucky.luckyArrays := by decide
  have hnd : Spec.Lucky.luckyArrays.Nodup := by decide
  have hls := luckyLengthsOk_arrLensOk hinv.lengths
  have hm_pre : (Eq (h.At hp) ⋆ ArrSet h Spec.Lucky.luckyArrays vs ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := sep_cast hm (sep_lucky_swap _ _ _ _)
  refine backtrack_raw_le hnd hsub (dimacs2_lt_i31 hinv.lengths.max_vars_lt)
    hinv.lengths.cur_vars_le
    hinv.lengths.trail_end_le hinv.lengths.propagated_le htl_lt hls hm_pre ?_
  intro h' vs' m' bm hl' hun ⟨hle_fn, hlt_fn⟩ hm2
  by_cases hle : h.cur_level.toNat ≤ tl.toNat
  · rcases hle_fn hle with ⟨rfl, rfl⟩
    have hcl_eq : h'.cur_level = tl := BitVec.eq_of_toNat_eq (by omega)
    have hvals_eq : ∀ l < 2 * h'.cur_vars.toNat, vs'.values[l]?.getD 0#8 =
        if (vs'.level[l / 2]?.getD 0#32).toNat ≤ tl.toNat then
          vs'.values[l]?.getD 0#8 else 0#8 := by
      intro l hl
      by_cases h0 : (vs'.level[l / 2]?.getD 0#32).toNat ≤ tl.toNat
      · simp [h0]
      · rcases hinv.core.vals_domain l hl with hz | ht | hf
        · simp [hz]
        · have := hinv.core.vals_lvl_le l hl ht; omega
        · have h1 := (hinv.core.vals_neg_iff l hl).mp hf
          have hlt1 : l ^^^ 1 < 2 * h'.cur_vars.toNat := by
            have hx : l ^^^ 1 = litNeg l := rfl; rw [hx, litNeg_eq]; split <;> omega
          have := hinv.core.vals_lvl_le (l ^^^ 1) hlt1 h1
          rw [Proofs.Common.nat_xor1_div2] at this; omega
    refine hQ h' vs' m' rfl rfl rfl rfl hcl_eq hinv.lengths hvals_eq
      (fun hs => hs) (fun hlt => absurd hlt (by omega))
      (fun h0 => Proofs.Lucky.luckyOtfsInvW_toSparse_of_level0 hinv (hcl_eq.trans h0)) rfl ?_
    rw [Proofs.Lucky.luckyMem_eq]; dsimp only [Proofs.Lucky.luckyEmpFrame]
    exact sep_cast hm2 (sep_lucky_swap _ _ _ _).symm
  · have hlt : tl.toNat < h.cur_level.toNat := by omega
    obtain ⟨hbp, heq⟩ := hlt_fn hlt
    have hraw := hbp.2.2
    obtain ⟨_, _, _, htrl_len, _, _, _, _, _, _⟩ := id hraw
    have hte_cur : h'.trail_end.toNat ≤ h'.cur_vars.toNat := by
      have := hinv.lengths.trail_end_le; have := bm.te_le; rw [bm.df.cur_vars]; omega
    have hl'_lucky := luckyLengthsOk_of_arrLensOk bm.df.cfg hinv.lengths hl' bm.df.cur_vars bm.al
      bm.wl hte_cur bm.pr_le bm.df.tmp_len bm.df.min_clr_len bm.df.extend_len
    have htrl_le0 : h.trail_end.toNat ≤ vs.trail.length := by
      have := hinv.lengths.trail_end_le; have := hinv.lengths.cur_vars_le
      have := hinv.lengths.trail_len; omega
    have har' : vs'.arena = vs.arena := hun .arena (by decide)
    have hwv' : vs'.watch_vec = vs.watch_vec := hun .watch_vec (by decide)
    have hws' : vs'.watch_stk = vs.watch_stk := hun .watch_stk (by decide)
    have hll' : vs'.last_learned = vs.last_learned := hun .last_learned (by decide)
    have hfd' : vs'.frame_dec = vs.frame_dec := hun .frame_dec (by decide)
    have hmk' : vs'.mark = vs.mark := hun .mark (by decide)
    have hlm' : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
    have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars bm.df.cfg
    have hrc' : Spec.Reduce.ReduceSparseCoreInvW F0 F_cur h' vs' :=
      heq ▸ otfs_backtrack_to_reduceCore (ta' := h'.target_assigned) (ba' := h'.best_assigned)
        hinv.core hinv.last_learned htrl_le0 hlt har' hwv' hws' bm.ftr hll' hraw
    have hinv_sp' : Spec.Lucky.LuckySparseInvW F0 F_cur hp h' ext vs' :=
      ⟨hinv.m6, hl'_lucky, hrc', fun L h1 hL => by
        rw [hfd', bm.df.cur_vars]; exact hinv.frame_dec_ok L h1 (by have := bm.cl_min; omega),
       by unfold Spec.Lucky.MarkZero; rw [hmk', hmx]; exact hinv.mark_zero,
       by unfold Spec.Learn.LitMarkZero; rw [hlm', hmx]; exact hinv.lit_mark_zero⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv_fn⟩ := id hraw
    have hvals_eq := (hinv_fn ((BtPre.of_otfs hinv.core).toTrailInv htrl_le0)).2.2.2.1
    refine hQ h' vs' m' bm.df.cfg bm.df.cur_vars bm.fl bm.prb
      (BitVec.eq_of_toNat_eq (by have := bm.cl_min; rw [this]; omega))
      hl'_lucky hvals_eq (fun _ => hinv_sp') (fun _ => hinv_sp') (fun _ => hinv_sp')
      (congrArg (·[23]?) (hun .glue_used (by decide))) ?_
    rw [Proofs.Lucky.luckyMem_eq]; dsimp only [Proofs.Lucky.luckyEmpFrame]
    exact sep_cast hm2 (sep_lucky_swap _ _ _ _).symm

end LeanQbe.T.Examples.Kissat.Proofs.Full
