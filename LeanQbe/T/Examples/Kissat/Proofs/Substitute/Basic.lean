/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Substitute.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Extend.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Pure Helpers & Invariants for `Proofs.Substitute` (`Proofs.Substitute.Basic`)

Provides:
1. Footprint `Nodup` / subset / `ArrSet` carving & merging lemmas (`mergeArrVals`,
   `substMem_carve_sub`, `substM6Mem_carve_sub`, `arrLensOk_merge_sub`).
2. `SubstHdrBounds`, `SubstHdrFrame`, `CoreWitnessInv`, `SubstCoreInvW`, `SubstRewriteInvW`,
   and `SubstSparseInvW` transport helpers.
3. Pure `BitVec`, indexing, CNF/BIG/equivalence (`binReach_failed_of_pair`, `litEquiv_contra_unsat`,
   `entails_bin_subst`, `entails_unit_of_dup`, `entails_clause_subst`, `entails_taut`),
   `WatchSliceOk` compaction/relocation, and `arenaSkipShrk` sentinel lemmas.

`set_option framecalc.check true`, zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`,
zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Array Footprints, `mergeArrVals` & Spatial Carving Helpers -/

public theorem tarjanPopArrs_nodup : tarjanPopArrs.Nodup := by decide
public theorem tarjanSccArrs_nodup : tarjanSccArrs.Nodup := by decide
public theorem substElimArrs_nodup : substElimArrs.Nodup := by decide
public theorem substBinsArrs_nodup : substBinsArrs.Nodup := by decide
public theorem substClausesArrs_nodup : substClausesArrs.Nodup := by decide
public theorem substArrs_nodup : substArrs.Nodup := by decide

public theorem tarjanPop_sub_tarjanScc : tarjanPopArrs ⊆ tarjanSccArrs := by decide
public theorem tarjanScc_sub_subst : tarjanSccArrs ⊆ substArrs := by decide
public theorem substElim_sub_subst : substElimArrs ⊆ substArrs := by decide
public theorem substBins_sub_subst : substBinsArrs ⊆ substArrs := by decide
public theorem substClauses_sub_subst : substClausesArrs ⊆ substArrs := by decide
public theorem denseUnit_sub_substElim : denseUnitArrs ⊆ substElimArrs := by decide
public theorem denseUnit_sub_substBins : denseUnitArrs ⊆ substBinsArrs := by decide
public theorem denseUnit_sub_substClauses : denseUnitArrs ⊆ substClausesArrs := by decide
public theorem denseUnit_sub_subst : denseUnitArrs ⊆ substArrs := by decide

/-- Merge updated array contents on `sub` with preserved array contents on the complement. -/
@[expose] public def mergeArrVals (sub : List ArrayFieldTag) (vs' vs : ArrVals) : ArrVals :=
  { values := if .values ∈ sub then vs'.values else vs.values
    lit_mark := if .lit_mark ∈ sub then vs'.lit_mark else vs.lit_mark
    mark := if .mark ∈ sub then vs'.mark else vs.mark
    flags := if .flags ∈ sub then vs'.flags else vs.flags
    level := if .level ∈ sub then vs'.level else vs.level
    reason := if .reason ∈ sub then vs'.reason else vs.reason
    trail := if .trail ∈ sub then vs'.trail else vs.trail
    trail_pos := if .trail_pos ∈ sub then vs'.trail_pos else vs.trail_pos
    tmp_lits := if .tmp_lits ∈ sub then vs'.tmp_lits else vs.tmp_lits
    min_clr := if .min_clr ∈ sub then vs'.min_clr else vs.min_clr
    frame_trail := if .frame_trail ∈ sub then vs'.frame_trail else vs.frame_trail
    frame_dec := if .frame_dec ∈ sub then vs'.frame_dec else vs.frame_dec
    watch_vec := if .watch_vec ∈ sub then vs'.watch_vec else vs.watch_vec
    repr := if .repr ∈ sub then vs'.repr else vs.repr
    min_stk := if .min_stk ∈ sub then vs'.min_stk else vs.min_stk
    arena := if .arena ∈ sub then vs'.arena else vs.arena
    watch_stk := if .watch_stk ∈ sub then vs'.watch_stk else vs.watch_stk
    walk_vals := if .walk_vals ∈ sub then vs'.walk_vals else vs.walk_vals
    phases := if .phases ∈ sub then vs'.phases else vs.phases
    phases_target := if .phases_target ∈ sub then vs'.phases_target else vs.phases_target
    phases_best := if .phases_best ∈ sub then vs'.phases_best else vs.phases_best
    walk_best := if .walk_best ∈ sub then vs'.walk_best else vs.walk_best
    heap := if .heap ∈ sub then vs'.heap else vs.heap
    pos := if .pos ∈ sub then vs'.pos else vs.pos
    shrink_stk := if .shrink_stk ∈ sub then vs'.shrink_stk else vs.shrink_stk
    q_prev := if .q_prev ∈ sub then vs'.q_prev else vs.q_prev
    q_next := if .q_next ∈ sub then vs'.q_next else vs.q_next
    q_stamp := if .q_stamp ∈ sub then vs'.q_stamp else vs.q_stamp
    wsort := if .wsort ∈ sub then vs'.wsort else vs.wsort
    work_stk1 := if .work_stk1 ∈ sub then vs'.work_stk1 else vs.work_stk1
    work_stk2 := if .work_stk2 ∈ sub then vs'.work_stk2 else vs.work_stk2
    tarjan_mark := if .tarjan_mark ∈ sub then vs'.tarjan_mark else vs.tarjan_mark
    tarjan_reach := if .tarjan_reach ∈ sub then vs'.tarjan_reach else vs.tarjan_reach
    score := if .score ∈ sub then vs'.score else vs.score
    sim_sig := if .sim_sig ∈ sub then vs'.sim_sig else vs.sim_sig
    glue_used := if .glue_used ∈ sub then vs'.glue_used else vs.glue_used
    last_learned := if .last_learned ∈ sub then vs'.last_learned else vs.last_learned
    delayed := if .delayed ∈ sub then vs'.delayed else vs.delayed
    red_refs := if .red_refs ∈ sub then vs'.red_refs else vs.red_refs
    extend_stk := if .extend_stk ∈ sub then vs'.extend_stk else vs.extend_stk
    scratch_buf := if .scratch_buf ∈ sub then vs'.scratch_buf else vs.scratch_buf }

public theorem mergeArrVals_mem {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ sub) :
    (mergeArrVals sub vs' vs).get a = vs'.get a := by
  cases a <;> (simp only [mergeArrVals, ArrVals.get, ha, ↓reduceIte]; rfl)

public theorem mergeArrVals_not_mem {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ sub) :
    (mergeArrVals sub vs' vs).get a = vs.get a := by
  cases a <;> (simp only [mergeArrVals, ArrVals.get, ha, ↓reduceIte]; rfl)

public theorem mergeArrVals_eq_of_unowned {sub : List ArrayFieldTag} {vs vs' : ArrVals}
    (hun : ∀ a, a ∉ sub → vs' a = vs a) : mergeArrVals sub vs' vs = vs' := by
  have e : ∀ a : ArrayFieldTag, (if a ∈ sub then vs'.get a else vs.get a) = vs'.get a := fun a => by
    by_cases h : a ∈ sub
    · simp [h]
    · simp only [h, ↓reduceIte]; exact (hun a h).symm
  cases vs; cases vs'
  simp only [mergeArrVals, ArrVals.mk.injEq]
  exact ⟨e .values, e .lit_mark, e .mark, e .flags, e .level, e .reason, e .trail,
    e .trail_pos, e .tmp_lits, e .min_clr, e .frame_trail, e .frame_dec, e .watch_vec,
    e .repr, e .min_stk, e .arena, e .watch_stk, e .walk_vals, e .phases, e .phases_target,
    e .phases_best, e .walk_best, e .heap, e .pos, e .shrink_stk, e .q_prev, e .q_next,
    e .q_stamp, e .wsort, e .work_stk1, e .work_stk2, e .tarjan_mark, e .tarjan_reach,
    e .score, e .sim_sig, e .glue_used, e .last_learned, e .delayed, e .red_refs,
    e .extend_stk, e .scratch_buf⟩

public theorem substMem_carve_sub {as sub : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : sub ⊆ as) (hsub_nd : sub.Nodup)
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (Rest : Mem 64 → Prop) {m : Mem 64}
    (hm : (SubstMem hp h as vs ⋆ Rest) m) :
    (SubstMem hp h sub vs ⋆ ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest) m := by
  unfold SubstMem at hm ⊢
  rw [ArrSet.carve (h := h) (as := as) (vs := vs) sub hsub hnd hsub_nd] at hm
  framecalc using hm

public theorem substMem_merge_sub {as sub : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : sub ⊆ as) (hsub_nd : sub.Nodup)
    (hp : BitVec 64) {h h' : FullHdr} (hc : h.CfgEq h') {vs vs' : ArrVals}
    {Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (SubstMem hp h' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest) m') :
    (SubstMem hp h' as (mergeArrVals sub vs' vs) ⋆ Rest) m' := by
  let vs'' := mergeArrVals sub vs' vs
  have h1 : ArrSet h' sub vs'' = ArrSet h' sub vs' :=
    ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
  have h2 : ArrSet h' (as.filter (· ∉ sub)) vs'' = ArrSet h (as.filter (· ∉ sub)) vs := by
    rw [ArrSet.congr_hdr hc.symm]
    exact ArrSet.congr_vals fun a ha =>
      mergeArrVals_not_mem (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)
  unfold SubstMem at hm' ⊢
  rw [ArrSet.carve (h := h') (as := as) (vs := vs'') sub hsub hnd hsub_nd, h1, h2]
  framecalc using hm'

public theorem substM6Mem_carve_sub {as sub : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : sub ⊆ as) (hsub_nd : sub.Nodup)
    (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (Rest : Mem 64 → Prop) {m : Mem 64}
    (hm : (SubstM6Mem hp h ext as vs ⋆ Rest) m) :
    (SubstM6Mem hp h ext sub vs ⋆ ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest) m := by
  unfold SubstM6Mem at hm ⊢
  rw [ArrSet.carve (h := h) (as := as) (vs := vs) sub hsub hnd hsub_nd] at hm
  framecalc using hm

public theorem substM6Mem_merge_sub {as sub : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : sub ⊆ as) (hsub_nd : sub.Nodup)
    (hp : BitVec 64) {h h' : FullHdr} (hc : h.CfgEq h') {ext' : List (BitVec 64)}
    {vs vs' : ArrVals} {Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (SubstM6Mem hp h' ext' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs ⋆ Rest) m') :
    (SubstM6Mem hp h' ext' as (mergeArrVals sub vs' vs) ⋆ Rest) m' := by
  let vs'' := mergeArrVals sub vs' vs
  have h1 : ArrSet h' sub vs'' = ArrSet h' sub vs' :=
    ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
  have h2 : ArrSet h' (as.filter (· ∉ sub)) vs'' = ArrSet h (as.filter (· ∉ sub)) vs := by
    rw [ArrSet.congr_hdr hc.symm]
    exact ArrSet.congr_vals fun a ha =>
      mergeArrVals_not_mem (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)
  unfold SubstM6Mem at hm' ⊢
  rw [ArrSet.carve (h := h') (as := as) (vs := vs'') sub hsub hnd hsub_nd, h1, h2]
  framecalc using hm'

public theorem substM6Mem_to_wmMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (as : List ArrayFieldTag) (vs : ArrVals) (R : Mem 64 → Prop) :
    (SubstM6Mem hp h ext as vs ⋆ R) =
      (Spec.Config.wmMem false hp h.switched ext ⋆
        ((bytes hp ((FullHdr.toBytes h).take 560) ⋆
          bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568)) ⋆
          ArrSet h as vs ⋆ R)) := by
  unfold SubstM6Mem
  rw [Proofs.Tiers.fullHdr_eq_switched_sep h hp, Proofs.Tiers.wmMem_false_eq]
  funext m
  exact propext ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

public theorem arrLensOk_merge_sub {as sub : List ArrayFieldTag} {h h' : FullHdr}
    (hc : h.CfgEq h') {vs vs' : ArrVals}
    (hl' : ArrLensOk h' sub vs') (hl : ArrLensOk h as vs) :
    ArrLensOk h' as (mergeArrVals sub vs' vs) := fun a ha => by
  by_cases hs : a ∈ sub
  · rw [show (mergeArrVals sub vs' vs) a = vs' a from mergeArrVals_mem hs]
    exact hl' a hs
  · rw [show (mergeArrVals sub vs' vs) a = vs a from mergeArrVals_not_mem hs,
        expectedArrLen_congr_hdr hc]
    exact hl a ha

/-! ## 2. `SubstHdrFrame`, `SubstHdrBounds` & Witness Transport Helpers -/

public theorem substHdrFrame_refl (h : FullHdr) : SubstHdrFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem substHdrFrame_trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : SubstHdrFrame h₁ h₂) (h₂₃ : SubstHdrFrame h₂ h₃) : SubstHdrFrame h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars, h₂₃.tmp_len.trans h₁₂.tmp_len,
   h₂₃.min_clr_len.trans h₁₂.min_clr_len, h₂₃.d_cur.trans h₁₂.d_cur, h₂₃.d_val.trans h₁₂.d_val⟩

public theorem substHdrFrame_of_dense {h h' : FullHdr} (hd : DenseHdrFrame h h') :
    SubstHdrFrame h h' :=
  ⟨hd.cfg, hd.cur_vars, hd.tmp_len, hd.min_clr_len, hd.d_cur, hd.d_val⟩

public theorem substHdrBounds_of_denseFrame {h h' : FullHdr} (hfr : DenseHdrFrame h h')
    (hd' : DenseHdrBounds h') (hb : SubstHdrBounds h) : SubstHdrBounds h' :=
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hfr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr.cfg
  { dense := hd'
    caps := ⟨hdc.symm ▸ hb.caps.delayed_cap_lt, hsc.symm ▸ hb.caps.scratch_cap_lt⟩
    tmp_len_le := by rw [hfr.tmp_len, hmv]; exact hb.tmp_len_le
    min_clr_len_le := by rw [hfr.min_clr_len, hmv]; exact hb.min_clr_len_le
    extend_cap_lt := by rw [hec]; exact hb.extend_cap_lt
    extend_len_le := by rw [hfr.extend_len, hec]; exact hb.extend_len_le }

public theorem coreWitnessInv_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : CoreWitnessInv F0 F_cur h vs₁) : CoreWitnessInv F0 F_cur h vs₂ :=
  { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
    arena := har.symm ▸ hw.arena, watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
    cur_level_le := hw.cur_level_le, trail_lits_lt := htr.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hw.trail_vars_nodup, vals_domain := hva.symm ▸ hw.vals_domain
    vals_neg_iff := hva.symm ▸ hw.vals_neg_iff
    trail_vals_true := hva.symm ▸ htr.symm ▸ hw.trail_vals_true
    vals_pos_on_trail := hva.symm ▸ hlv.symm ▸ htr.symm ▸ hw.vals_pos_on_trail
    vals_lvl_le := hva.symm ▸ hlv.symm ▸ hw.vals_lvl_le
    dec_earliest := hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hw.dec_earliest
    levels_inhabited := hlv.symm ▸ htr.symm ▸ hw.levels_inhabited
    vals_level0_sound := hva.symm ▸ hlv.symm ▸ hw.vals_level0_sound
    trail_pos_inv := htp.symm ▸ htr.symm ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hva.symm ▸ hlv.symm ▸ hrs.symm ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft.symm ▸ hw.frame_trail_lt
    frame_trail_mono := hft.symm ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft.symm ▸ hlv.symm ▸ htr.symm ▸ hw.frame_trail_before_lt
    reason_inv := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hva.symm ▸ hw.reason_inv
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem
    srch_ok := har.symm ▸ hw.srch_ok }

public theorem coreWitnessInv_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₁ h₂ : FullHdr} {vs : ArrVals}
    (hcv : h₂.cur_vars = h₁.cur_vars) (hinc : h₂.inconsistent = h₁.inconsistent)
    (hal : h₂.arena_len = h₁.arena_len) (hwl : h₂.wlen = h₁.wlen)
    (hdm : h₂.dense_mode = h₁.dense_mode) (hcl : h₂.cur_level = h₁.cur_level)
    (hte : h₂.trail_end = h₁.trail_end)
    (hw : CoreWitnessInv F0 F_cur h₁ vs) : CoreWitnessInv F0 F_cur h₂ vs :=
  { ext_sound := hcv.symm ▸ hw.ext_sound
    inconsistent_sound := hinc.symm ▸ hw.inconsistent_sound
    arena := hcv.symm ▸ hal.symm ▸ hw.arena
    watches := hcv.symm ▸ hal.symm ▸ hwl.symm ▸ hdm.symm ▸ hw.watches
    cur_level_le := hcl.symm ▸ hte.symm ▸ hw.cur_level_le
    trail_lits_lt := hte.symm ▸ hcv.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := hte.symm ▸ hw.trail_vars_nodup
    vals_domain := hcv.symm ▸ hw.vals_domain
    vals_neg_iff := hcv.symm ▸ hw.vals_neg_iff
    trail_vals_true := hte.symm ▸ hw.trail_vals_true
    vals_pos_on_trail := hcv.symm ▸ hte.symm ▸ hw.vals_pos_on_trail
    vals_lvl_le := hcv.symm ▸ hcl.symm ▸ hw.vals_lvl_le
    dec_earliest := hte.symm ▸ hw.dec_earliest
    levels_inhabited := hcl.symm ▸ hte.symm ▸ hw.levels_inhabited
    vals_level0_sound := hcv.symm ▸ hw.vals_level0_sound
    trail_pos_inv := hte.symm ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hcv.symm ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hcl.symm ▸ hte.symm ▸ hw.frame_trail_lt
    frame_trail_mono := hcl.symm ▸ hw.frame_trail_mono
    frame_trail_before_lt := hcl.symm ▸ hw.frame_trail_before_lt
    reason_inv := hte.symm ▸ hcv.symm ▸ hal.symm ▸ hw.reason_inv
    reason_lit_mem := hte.symm ▸ hw.reason_lit_mem
    srch_ok := hal.symm ▸ hw.srch_ok }

public theorem coreWitnessInv_set_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {inc' : BitVec 64} (hu : inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) :
    CoreWitnessInv F0 F_cur (h.set_inconsistent inc') vs :=
  { hw with inconsistent_sound := hu }

public theorem arenaPermEq_pres_nodup {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hnd : ArenaVarsNodup alen ar) :
    ArenaVarsNodup alen ar' := fun r hr hng => by
  rw [hperm.1] at hr
  obtain ⟨_, hg, hp⟩ := hperm.2 r hr
  rw [hg] at hng
  exact (hp.map (· / 2)).nodup_iff.mpr (hnd r hr hng)

public theorem arenaPermEq_pres_lastLearned {alen : Nat} {ar ar' ll : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hll : LastLearnedWf alen ar ll) :
    LastLearnedWf alen ar' ll := fun i hi => by
  rw [hperm.1]; exact hll i hi

public theorem lastLearnedWf_of_refs_eq {alen alen' : Nat} {ar ar' ll : List (BitVec 32)}
    (hrefs : arenaClauseRefs ar' alen' = arenaClauseRefs ar alen)
    (hll : LastLearnedWf alen ar ll) : LastLearnedWf alen' ar' ll := fun i hi => by
  rw [hrefs]; exact hll i hi

public theorem substRewriteInvW_set_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hinv : SubstRewriteInvW F0 F_cur h vs) (oom' : BitVec 64) :
    SubstRewriteInvW F0 F_cur (h.set_oom oom') vs :=
  { core :=
      { witness := coreWitnessInv_congr_hdr (h₁ := h) (h₂ := h.set_oom oom')
          rfl rfl rfl rfl rfl rfl rfl hinv.core.witness
        cur_level_zero := hinv.core.cur_level_zero
        arena_nodup := hinv.core.arena_nodup
        dense_zero := hinv.core.dense_zero }
    lit_mark_zero := hinv.lit_mark_zero }

public theorem substRewriteInvW_set_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hinv : SubstRewriteInvW F0 F_cur h vs)
    {inc' : BitVec 64} (hu : inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) :
    SubstRewriteInvW F0 F_cur (h.set_inconsistent inc') vs :=
  { core :=
      { witness := coreWitnessInv_set_inconsistent hinv.core.witness hu
        cur_level_zero := hinv.core.cur_level_zero
        arena_nodup := hinv.core.arena_nodup
        dense_zero := hinv.core.dense_zero }
    lit_mark_zero := hinv.lit_mark_zero }

/-! ## 3. Pure `BitVec`, List & Indexing Helpers -/

public theorem bv64_add_toNat {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by grind

public theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add_toNat h

public theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by grind

public theorem bv32_add2_toNat {x : BitVec 32} (h : x.toNat + 2 < 2 ^ 32) :
    (x + 2#32).toNat = x.toNat + 2 := by grind

public theorem bv64_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by grind

public theorem bv64_mul4_div4 (p : BitVec 64) (hp : p.toNat < 2 ^ 61) :
    (p * 4#64).toNat / 4 = p.toNat := by grind

public theorem bv32_zext_mul4_div4 (x : BitVec 32) :
    (x.setWidth 64 * 4#64).toNat / 4 = x.toNat := by grind

public theorem bv64_add3_zext_toNat {p : BitVec 64} {k : BitVec 32}
    (h : p.toNat + 3 + k.toNat < 2 ^ 64) :
    (p + 3#64 + k.setWidth 64).toNat = p.toNat + 3 + k.toNat := by grind

public theorem bv64_add3_zext_mul4_div4 {p : BitVec 64} {k : BitVec 32}
    (h : p.toNat + 3 + k.toNat < 2 ^ 61) :
    ((p + 3#64 + k.setWidth 64) * 4#64).toNat / 4 = p.toNat + 3 + k.toNat := by grind

public theorem nat_two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem litNeg_lt_two_mul {l cv : Nat} (hl : l < 2 * cv) : l ^^^ 1 < 2 * cv := by
  have hdiv : (l ^^^ 1) / 2 = l / 2 := litVar_litNeg l
  omega

public theorem bv32_and_litMask_lt (w0 : BitVec 32) :
    (w0 &&& 0x7FFFFFFF#32).toNat < 0x80000000 := by grind

public theorem bv32_bit31_eq_zero_of_lt {x : BitVec 32} (h : x.toNat < 0x80000000) :
    (x &&& 0x80000000#32) = 0#32 := by grind

public theorem bv8_or1_ne0 (x : BitVec 8) : (x ||| 1#8) ≠ 0#8 := by revert x; decide
public theorem bv8_or2_ne0 (x : BitVec 8) : (x ||| 2#8) ≠ 0#8 := by revert x; decide

public theorem bit23_or_shrk (x : BitVec 32) :
    ((x ||| 0x00800000#32) &&& 0x00800000#32) ≠ 0#32 := by
  intro heq; have h23 := congrArg (fun v : BitVec 32 => v.getLsbD 23) heq; simp at h23

public theorem bit19_or_shrk (x : BitVec 32) :
    ((x ||| 0x00800000#32) &&& 0x00080000#32) = (x &&& 0x00080000#32) := by
  ext i hi
  have hdisj : ((0x00800000#32 : BitVec 32) &&& 0x00080000#32) = 0#32 := by decide
  have hi0 := congrArg (·[i]) hdisj
  simp only [BitVec.getElem_and, BitVec.getElem_zero] at hi0
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  rw [Bool.and_or_distrib_right, hi0, Bool.or_false]

public theorem bit23_or_garb (x : BitVec 32) :
    ((x ||| 0x00080000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) :=
  (bv32_or_garb_bits x).2.2

public theorem bit19_or_garb_ne0 (x : BitVec 32) :
    ((x ||| 0x00080000#32) &&& 0x00080000#32) ≠ 0#32 :=
  (bv32_or_garb_bits x).1

public theorem getElem_congr_idx {α : Type} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst hij; rfl

public theorem list_set_getElem_self_eq {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) :
    xs.set i (xs[i]'hi) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj1 _; by_cases hji : j = i
    · subst hji; rw [List.getElem_set_self (by omega)]
    · rw [List.getElem_set_ne (Ne.symm hji)]

public theorem list_drop_take_map_toNat_eq_range {ar : List (BitVec 32)} {off n : Nat}
    (h : off + n ≤ ar.length) :
    ((ar.drop off).take n).map BitVec.toNat =
      (List.range n).map (fun j => (ar[off + j]?.getD 0#32).toNat) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (show n ≤ ar.length - off by omega)]
  · intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    have hlt : off + j < ar.length := by simp at hj2; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]

public theorem nodup_range_map_of_pairwise {n : Nat} {f : Nat → Nat}
    (h : ∀ i j, i < j → j < n → f i ≠ f j) : ((List.range n).map f).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih fun i j hij hjk => h i j hij (by omega), by simp, ?_⟩
    intro a ha b hb hab
    rw [List.mem_map] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [List.mem_range] at hi
    rw [List.mem_singleton] at hb
    subst hb
    exact h i k hi (Nat.lt_succ_self k) hab

/-! ## 4. CNF, BIG & Literal Equivalence Helpers -/

public theorem binReach_failed_of_pair {f : CNF Nat} {r x : Nat}
    (h1 : BinReach f r x) (h2 : BinReach f r (litNeg x)) :
    f.EntailsClause (cnfClause [litNeg r]) := by
  have e1 := binReach_sound h1; have e2 := binReach_sound h2
  rw [CNF.entails_clause_def] at e1 e2 ⊢; intro α hα
  have s1 := (clauseEvalVal_iff α _).mpr (e1 α hα)
  have s2 := (clauseEvalVal_iff α _).mpr (e2 α hα); rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false, evalLitVal_litNeg]
    at s1 s2 ⊢
  cases hr : evalLitVal α r <;> cases hx : evalLitVal α x <;> simp_all

public theorem litEquiv_contra_unsat {f : CNF Nat} {a b : Nat}
    (h1 : LitEquiv f a b) (h2 : LitEquiv f (litNeg a) b) : f.Unsat := by
  rw [CNF.unsat_iff_not_sat]; intro α hα
  have e1 := litEquiv_eval hα h1; have e2 := litEquiv_eval hα h2
  rw [evalLitVal_litNeg] at e2; cases ha : evalLitVal α a <;> simp_all

public theorem reprEquiv_litEquiv {F_cur : List (List Nat)} {cv : Nat} {repr : List (BitVec 32)}
    (h : ReprEquiv F_cur cv repr) {l : Nat} (hl : l < 2 * cv) :
    LitEquiv (cnfOfClauses F_cur) l (repr[l]?.getD 0#32).toNat :=
  ⟨(h l hl).2.2, (h l hl).2.1⟩

public theorem reprEquiv_lt {F_cur : List (List Nat)} {cv : Nat} {repr : List (BitVec 32)}
    (h : ReprEquiv F_cur cv repr) {l : Nat} (hl : l < 2 * cv) :
    (repr[l]?.getD 0#32).toNat < 2 * cv :=
  (h l hl).1

public theorem entails_bin_subst {f : CNF Nat} {a b a' b' : Nat}
    (ha : LitEquiv f a a') (hb : LitEquiv f b b')
    (hc : f.EntailsClause (cnfClause [a, b])) :
    f.EntailsClause (cnfClause [a', b']) := by
  rw [CNF.entails_clause_def] at hc ⊢
  intro α hα
  have h1 := (clauseEvalVal_iff α _).mpr (hc α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at h1 ⊢
  rw [← litEquiv_eval hα ha, ← litEquiv_eval hα hb]; exact h1

public theorem entails_unit_of_dup {f : CNF Nat} {a : Nat}
    (hc : f.EntailsClause (cnfClause [a, a])) :
    f.EntailsClause (cnfClause [a]) := by
  rw [CNF.entails_clause_def] at hc ⊢
  intro α hα
  have h1 := (clauseEvalVal_iff α _).mpr (hc α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at h1 ⊢
  simpa using h1

public theorem entails_clause_subst {f : CNF Nat} {cs cs' : List Nat}
    (hmap : ∀ l ∈ cs, ∃ l' ∈ cs', LitEquiv f l l')
    (hc : f.EntailsClause (cnfClause cs)) :
    f.EntailsClause (cnfClause cs') := by
  rw [CNF.entails_clause_def] at hc ⊢
  intro α hα
  have h1 := (clauseEvalVal_iff α _).mpr (hc α hα)
  rw [← clauseEvalVal_iff]
  rw [clauseEvalVal, List.any_eq_true] at h1 ⊢
  obtain ⟨l, hl, hsat⟩ := h1
  obtain ⟨l', hl', heq⟩ := hmap l hl
  exact ⟨l', hl', by rw [← litEquiv_eval hα heq]; exact hsat⟩

public theorem entails_taut {f : CNF Nat} {l : Nat} :
    f.EntailsClause (cnfClause [l, l ^^^ 1]) := by
  rw [CNF.entails_clause_def]
  intro τ _
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false]
  by_cases hp : l % 2 = 0
  · have hle : l = 2 * (l / 2) := by omega
    have hx : l ^^^ 1 = 2 * (l / 2) + 1 :=
      (congrArg (· ^^^ 1) hle).trans (nat_two_mul_xor_one (l / 2))
    rw [hx, hle]
    simp only [evalLitVal, litVar, litSign, Nat.mul_mod_right,
      Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_add_mod,
      Nat.mul_add_div (by decide : 0 < 2)]
    cases τ (l / 2) <;> decide
  · have hlo : l = 2 * (l / 2) + 1 := by omega
    have h0 := nat_two_mul_xor_one (l / 2)
    have hx : l ^^^ 1 = 2 * (l / 2) := by
      have h1 : (2 * (l / 2) + 1) ^^^ 1 = 2 * (l / 2) := by
        rw [← h0, Nat.xor_assoc]; simp
      exact (congrArg (· ^^^ 1) hlo).trans h1
    rw [hx, hlo]
    simp only [evalLitVal, litVar, litSign, Nat.mul_mod_right,
      Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_add_mod,
      Nat.mul_add_div (by decide : 0 < 2)]
    cases τ (l / 2) <;> decide

public theorem reprEquiv_reset_pair {F_cur : List (List Nat)} {cv v : Nat}
    {repr : List (BitVec 32)} (hrepr : ReprEquiv F_cur cv repr)
    (hrlen : 2 * cv ≤ repr.length) (hv : v < cv) (hcv32 : 2 * cv < 2 ^ 32) :
    ReprEquiv F_cur cv
      ((repr.set (2 * v) (BitVec.ofNat 32 (2 * v))).set
        (2 * v + 1) (BitVec.ofNat 32 (2 * v + 1))) := by
  intro l hl
  by_cases h1 : l = 2 * v + 1
  · subst h1
    rw [show ((repr.set (2 * v) (BitVec.ofNat 32 (2 * v))).set (2 * v + 1)
        (BitVec.ofNat 32 (2 * v + 1)))[2 * v + 1]?.getD 0#32 = BitVec.ofNat 32 (2 * v + 1) by
      rw [List.getElem?_set_self (by simp; omega), Option.getD_some]]
    rw [show (BitVec.ofNat 32 (2 * v + 1)).toNat = 2 * v + 1 by grind]
    exact ⟨hl, entails_taut,
      entails_swap2 (by simpa [litNeg_litNeg] using entails_taut (l := 2 * v + 1))⟩
  · rw [List.getElem?_set_ne (Ne.symm h1)]
    by_cases h0 : l = 2 * v
    · subst h0
      rw [List.getElem?_set_self (by omega), Option.getD_some,
        show (BitVec.ofNat 32 (2 * v)).toNat = 2 * v by grind]
      exact ⟨hl, entails_taut,
        entails_swap2 (by simpa [litNeg_litNeg] using entails_taut (l := 2 * v))⟩
    · rw [List.getElem?_set_ne (Ne.symm h0)]
      exact hrepr l hl

/-! ## 5. Watch-Slice Scanning, Compaction & Arena Sentinel Helpers -/

/-- Extract all binary-watch target literals from a `WatchSliceOk` watch slice. -/
@[expose] public def sliceBinsFrom (wstk : List (BitVec 32)) : Nat → Nat → List Nat
  | _, 0 => []
  | p, rem + 1 =>
    let w0 := wstk[p]?.getD 0#32
    if (w0 &&& 0x80000000#32) ≠ 0#32 then
      (w0 &&& 0x7FFFFFFF#32).toNat :: sliceBinsFrom wstk (p + 1) rem
    else match rem with
      | 0 => []
      | rem' + 1 => sliceBinsFrom wstk (p + 2) rem'

public theorem watchSlice_step_nonbin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {nl p rem : Nat}
    (h : WatchSliceOk F_cur cv al ar wstk nl p rem) (hpos : 0 < rem)
    (hflag : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32) :
    ∃ w0 cref, 2 ≤ rem ∧ wstk[p]? = some w0 ∧ wstk[p + 1]? = some cref ∧
      (w0 &&& 0x80000000#32) = 0#32 ∧ cref.toNat < 0x80000000 ∧
      cref.toNat ∈ arenaClauseRefs ar al ∧ WatchSliceOk F_cur cv al ar wstk nl (p + 2) (rem - 2) ∧
      sliceBinsFrom wstk p rem = sliceBinsFrom wstk (p + 2) (rem - 2) := by
  cases h with
  | empty => omega
  | @bin _ r w0 hp hf => rw [hp, Option.getD_some] at hflag; exact absurd hflag hf
  | @large _ r w0 cref hp hp1 hf hlt href hrest =>
    refine ⟨w0, cref, by omega, hp, hp1, hf, hlt, href, by simpa using hrest, ?_⟩
    change sliceBinsFrom wstk p (r + 1 + 1) = sliceBinsFrom wstk (p + 2) (r + 2 - 2)
    conv => lhs; unfold sliceBinsFrom
    simp [hp, hf]

public theorem watchSlice_step_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {nl p rem : Nat}
    (h : WatchSliceOk F_cur cv al ar wstk nl p rem) (hpos : 0 < rem)
    (hflag : (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) :
    ∃ w0, wstk[p]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [nl, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
      WatchSliceOk F_cur cv al ar wstk nl (p + 1) (rem - 1) ∧
      sliceBinsFrom wstk p rem =
        (w0 &&& 0x7FFFFFFF#32).toNat :: sliceBinsFrom wstk (p + 1) (rem - 1) := by
  cases h with
  | empty => omega
  | @bin _ r w0 hp hf hne hlt hent hrest =>
    refine ⟨w0, hp, hf, hne, hlt, hent, by simpa using hrest, ?_⟩
    conv => lhs; unfold sliceBinsFrom
    simp [hp, hf]
  | @large _ _ w0 _ hp _ hf => rw [hp, Option.getD_some] at hflag; exact absurd hf hflag

public theorem watchSlice_mem_sliceBinsFrom {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {nl p rem : Nat}
    (h : WatchSliceOk F_cur cv al ar wstk nl p rem) :
    ∀ ot ∈ sliceBinsFrom wstk p rem,
      ot < 2 * cv ∧ BinEdge (cnfOfClauses F_cur) (nl ^^^ 1) ot := by
  induction h with
  | empty => intro _ hm; simp [sliceBinsFrom] at hm
  | @bin p r w0 hp hf _ hlt hent _ ih =>
    intro ot hm
    have heq : sliceBinsFrom wstk p (r + 1) =
        (w0 &&& 0x7FFFFFFF#32).toNat :: sliceBinsFrom wstk (p + 1) r := by
      conv => lhs; unfold sliceBinsFrom
      simp [hp, hf]
    rw [heq, List.mem_cons] at hm; rcases hm with rfl | hm'
    · refine ⟨hlt, ?_⟩; unfold BinEdge; have hnn : litNeg (nl ^^^ 1) = nl := litNeg_litNeg nl
      rwa [hnn]
    · exact ih ot hm'
  | @large p r w0 _ hp _ hf _ _ _ ih =>
    intro ot hm
    have heq : sliceBinsFrom wstk p (r + 2) = sliceBinsFrom wstk (p + 2) r := by
      change sliceBinsFrom wstk p (r + 1 + 1) = _; conv => lhs; unfold sliceBinsFrom
      simp [hp, hf]
    rw [heq] at hm; exact ih ot hm

public theorem wsAppendBin {F_cur : List (List Nat)} {cv cv' al al' : Nat}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hvars : cv ≤ cv')
    (hsub : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al')
    (hwstk : ∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0)
    (hflag : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv')
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchSliceOk F_cur cv' al' ar' wstk' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => exact .bin (by simpa using hw0) hflag hne hlt hent .empty
  | @bin p rem w hp hf hn hl he _ ih =>
    refine .bin (by simpa using (hwstk 0 (by omega)).trans hp) hf hn (by omega) he ?_
    exact ih (p' := p' + 1)
      (fun idx hi => by simpa [show p' + 1 + idx = p' + (idx + 1) by omega,
        show p + 1 + idx = p + (idx + 1) by omega] using hwstk (idx + 1) (by omega))
      (by simpa [show p' + 1 + rem = p' + (rem + 1) by omega] using hw0)
  | @large p rem w cref hp hp1 hf hl href _ ih =>
    refine .large (by simpa using (hwstk 0 (by omega)).trans hp)
      (by simpa using (hwstk 1 (by omega)).trans hp1) hf hl (hsub _ href) ?_
    exact ih (p' := p' + 2)
      (fun idx hi => by simpa [show p' + 2 + idx = p' + (idx + 2) by omega,
        show p + 2 + idx = p + (idx + 2) by omega] using hwstk (idx + 2) (by omega))
      (by simpa [show p' + 2 + rem = p' + (rem + 2) by omega] using hw0)

public theorem wsBinLtOfFlag {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    ∀ c, p ≤ c → c < p + rem →
      (wstk[c]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 →
      (wstk[c]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat < 2 * cv := by
  induction h with
  | empty => intro c hc1 hc2; omega
  | @bin p r w0 hp _ _ hlt _ _ ih =>
    intro c hc1 hc2 hf
    by_cases hcp : c = p
    · subst hcp; rw [hp, Option.getD_some]; exact hlt
    · exact ih c (by omega) (by omega) hf
  | @large p r w0 cr hp hp1 hfw hlt _ _ ih =>
    intro c hc1 hc2 hf
    by_cases hcp : c = p
    · subst hcp; rw [hp, Option.getD_some] at hf; exact absurd hfw hf
    · by_cases hcp1 : c = p + 1
      · subst hcp1; rw [hp1, Option.getD_some] at hf
        exact absurd (bv32_bit31_eq_zero_of_lt hlt) hf
      · exact ih c (by omega) (by omega) hf

public theorem watchSliceOk_no_sentinel {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 := by
  induction h with
  | empty => intro _ hi; omega
  | @bin p r w0 hp _ hne _ _ _ ih =>
    intro idx hi
    cases idx with
    | zero => simpa [hp] using hne
    | succ k =>
      have hk := ih k (by omega)
      simpa [show p + (k + 1) = p + 1 + k by omega] using hk
  | @large p r w0 cr hp hp1 hfw hlt _ _ ih =>
    intro idx hi
    cases idx with
    | zero =>
      simpa [hp] using fun (heq : w0 = 0xFFFFFFFF#32) => by
        rw [heq] at hfw; revert hfw; decide
    | succ k =>
      cases k with
      | zero =>
        simpa [hp1] using fun (heq : cr = 0xFFFFFFFF#32) => by
          rw [heq] at hlt; revert hlt; decide
      | succ k' =>
        have hk := ih k' (by omega)
        simpa [show p + (k' + 1 + 1) = p + 2 + k' by omega] using hk

public theorem watchesInv_update_slice {F_cur : List (List Nat)} {cv al wl max_vars : Nat}
    {ar wvec wstk wstk' : List (BitVec 32)} {l q : Nat}
    (hwat : WatchesInv F_cur cv al wl ar wvec wstk)
    (hcv_le : cv ≤ max_vars) (hwvl : wvec.length = 4 * max_vars)
    (hl : l < 2 * cv)
    (hq_lo : watchOff wvec l ≤ q) (hq_hi : q ≤ watchOff wvec l + watchSize wvec l)
    (hwstk_out : ∀ idx, (idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx) →
      wstk'[idx]? = wstk[idx]?)
    (hwstk_slice : WatchSliceOk F_cur cv al ar wstk' l (watchOff wvec l) (q - watchOff wvec l)) :
    WatchesInv F_cur cv al wl ar
      (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - watchOff wvec l))) wstk' := by
  let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - watchOff wvec l))
  have hsz_l' : watchSize wvec' l = q - watchOff wvec l := by
    unfold watchSize at *; have := (wvec[2 * l + 1]?.getD 0#32).isLt; grind
  have hoff_l' : watchOff wvec' l = watchOff wvec l := by
    unfold watchOff; dsimp only [wvec']
    rw [List.getElem?_set_ne (by omega)]
  have hother_w : ∀ l' ≠ l,
      watchOff wvec' l' = watchOff wvec l' ∧ watchSize wvec' l' = watchSize wvec l' := by
    intro l' hne; unfold watchOff watchSize; dsimp only [wvec']
    exact ⟨by rw [List.getElem?_set_ne (by omega)], by rw [List.getElem?_set_ne (by omega)]⟩
  have hrefl : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  have hslices : ∀ l' < 2 * cv,
      WatchSliceOk F_cur cv al ar wstk' l' (watchOff wvec' l') (watchSize wvec' l') := by
    intro l' hl'
    by_cases hll : l' = l
    · rw [hll, hoff_l', hsz_l']; exact hwstk_slice
    · obtain ⟨ho, hs⟩ := hother_w l' hll; rw [ho, hs]
      by_cases hsz0 : watchSize wvec l' = 0
      · rw [hsz0]; exact .empty
      · by_cases hszl0 : watchSize wvec l = 0
        · exact watchSliceOk_mono hrefl (Nat.le_refl _) (fun _ hr => hr)
            (fun j hj => hwstk_out (watchOff wvec l' + j) (by omega)) (hwat.slices l' hl')
        · have hd := hwat.layout.disjoint l' l hl' hl hll (by omega) (by omega)
          exact watchSliceOk_mono hrefl (Nat.le_refl _) (fun _ hr => hr)
            (fun j hj => hwstk_out (watchOff wvec l' + j) (by rcases hd with hlt | hgt <;> omega))
            (hwat.slices l' hl')
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hslices⟩
  · intro l' hl'
    change watchOff wvec' l' + watchSize wvec' l' ≤ wl
    by_cases hll : l' = l
    · rw [hll, hoff_l', hsz_l']; have := hwat.layout.bounds l hl; omega
    · obtain ⟨ho, hs⟩ := hother_w l' hll; rw [ho, hs]; exact hwat.layout.bounds l' hl'
  · intro l' hl' hp
    change 0 < watchSize wvec' l' at hp
    change 1 ≤ watchOff wvec' l'
    by_cases hll : l' = l
    · rw [hll, hoff_l']; rw [hll, hsz_l'] at hp
      exact hwat.layout.pos_off l hl (by omega)
    · obtain ⟨ho, hs⟩ := hother_w l' hll; rw [ho]; rw [hs] at hp
      exact hwat.layout.pos_off l' hl' hp
  · intro l1 l2 h1 h2 hne hp1 hp2
    change 0 < watchSize wvec' l1 at hp1
    change 0 < watchSize wvec' l2 at hp2
    change watchOff wvec' l1 + watchSize wvec' l1 ≤ watchOff wvec' l2 ∨
      watchOff wvec' l2 + watchSize wvec' l2 ≤ watchOff wvec' l1
    have hle1 : watchOff wvec' l1 = watchOff wvec l1 ∧
        watchSize wvec' l1 ≤ watchSize wvec l1 ∧ 0 < watchSize wvec l1 := by
      by_cases h1l : l1 = l
      · rw [h1l, hoff_l', hsz_l']; rw [h1l, hsz_l'] at hp1; exact ⟨rfl, by omega, by omega⟩
      · obtain ⟨ho, hs⟩ := hother_w l1 h1l; rw [ho, hs]; exact ⟨rfl, by omega, by omega⟩
    have hle2 : watchOff wvec' l2 = watchOff wvec l2 ∧
        watchSize wvec' l2 ≤ watchSize wvec l2 ∧ 0 < watchSize wvec l2 := by
      by_cases h2l : l2 = l
      · rw [h2l, hoff_l', hsz_l']; rw [h2l, hsz_l'] at hp2; exact ⟨rfl, by omega, by omega⟩
      · obtain ⟨ho, hs⟩ := hother_w l2 h2l; rw [ho, hs]; exact ⟨rfl, by omega, by omega⟩
    have hd := hwat.layout.disjoint l1 l2 h1 h2 hne hle1.2.2 hle2.2.2
    omega
  · intro l' hl' idx hidx
    exact watchSliceOk_no_sentinel (hslices l' hl') idx hidx

public theorem arenaSkipShrk_of_first_sentinel {ar : List (BitVec 32)} {alen t : Nat} :
    ∀ {fuel p : Nat}, p ≤ t → t < alen → ar[t]? = some 0xFFFFFFFF#32 →
      (∀ i, p ≤ i → i < t → ar[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) →
      t - p + 1 ≤ fuel → arenaSkipShrk ar alen p fuel = t + 1
  | 0, _, _, _, _, _, hf => by omega
  | fuel + 1, p, hpt, hta, hsent, hne_lt, hf => by
    have hpa : p < alen := by omega
    unfold arenaSkipShrk; simp only [hpa, ↓reduceIte]
    by_cases hpeq : p = t
    · subst p; simp [hsent]
    · have hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
        hne_lt p (Nat.le_refl p) (by omega)
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact arenaSkipShrk_of_first_sentinel (by omega) hta hsent
        (fun i hi1 hi2 => hne_lt i (by omega) hi2) (by omega)

public theorem arenaSkipShrk_first_sentinel {ar : List (BitVec 32)} {alen t : Nat} :
    ∀ {fuel p : Nat}, p ≤ t → t < alen → ar[t]? = some 0xFFFFFFFF#32 →
      t - p + 1 ≤ fuel →
      ∃ t0, p ≤ t0 ∧ t0 ≤ t ∧ arenaSkipShrk ar alen p fuel = t0 + 1 ∧
        ar[t0]? = some 0xFFFFFFFF#32 ∧
        (∀ i, p ≤ i → i < t0 → ar[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
  | 0, _, _, _, _, hf => by omega
  | fuel + 1, p, hpt, hta, hsent, hf => by
    have hpa : p < alen := by omega
    unfold arenaSkipShrk; simp only [hpa, ↓reduceIte]; split
    · rename_i hne
      have hp_ne : p ≠ t := by rintro rfl; simp [hsent] at hne
      obtain ⟨t0, h1, h2, h3, h4, h5⟩ := arenaSkipShrk_first_sentinel (ar := ar)
        (alen := alen) (t := t) (fuel := fuel) (p := p + 1) (by omega) hta hsent (by omega)
      refine ⟨t0, by omega, h2, h3, h4, fun i hi1 hi2 => ?_⟩
      by_cases hip : i = p
      · subst i; exact hne
      · exact h5 i (by omega) hi2
    · rename_i heq
      have heqv : ar[p]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
        Classical.byContradiction fun hn => heq hn
      have hlen_t : t < ar.length := (List.getElem?_eq_some_iff.mp hsent).1
      have hp_some : ar[p]? = some (ar[p]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [hp_some, Option.getD_some] at heqv
      exact ⟨p, Nat.le_refl p, hpt, rfl, by rw [hp_some, heqv], fun _ h1 h2 => by omega⟩

public theorem arenaClauseRefs_next_or_end {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar) {p : Nat}
    (hp : p ∈ arenaClauseRefs ar al) :
    arenaNextOff ar al p = al ∨ arenaNextOff ar al p ∈ arenaClauseRefs ar al :=
  arenaClauseRefs_next_mem ha hp

public theorem denseWatchLargeOk_set_oom_congr {h h' : FullHdr} {vs vs' : ArrVals}
    (hwat : DenseWatchLargeOk (h.set_oom 1#64) vs)
    (hdm : h'.dense_mode = h.dense_mode) (hcv : h'.cur_vars = h.cur_vars)
    (hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk) :
    DenseWatchLargeOk (h'.set_oom 1#64) vs' := by
  intro hdm' l hl
  have h0 := hwat (by change h.dense_mode = 0#64; rw [← hdm]; exact hdm') l
    (by change l < 2 * h.cur_vars.toNat; rw [← hcv]; exact hl)
  change arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena 1#64
    h'.cur_vars.toNat l (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
      (watchSize vs'.watch_vec l))
  rw [hrefs, hcv, hwv, hws]
  refine ⟨h0.1, fun pr hmem => ⟨(h0.2 pr hmem).1, (h0.2 pr hmem).2.1, fun h1 => ?_⟩⟩
  cases h1

public theorem denseWatchLargeOk_of_oom_nz_set_oom {h : FullHdr} {vs : ArrVals}
    (hwat : DenseWatchLargeOk (h.set_oom 1#64) vs) (hoom : h.oom ≠ 0#64) :
    DenseWatchLargeOk h vs := by
  intro hdm l hl
  have h0 := hwat hdm l hl
  exact ⟨h0.1, fun pr hmem => ⟨(h0.2 pr hmem).1, (h0.2 pr hmem).2.1,
    fun hz => absurd hz hoom⟩⟩

public theorem arenaWatchLargePairs_append_bin_of_ws {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {p rem : Nat} {w : BitVec 32},
      WatchSliceOk F_cur cv al ar wstk lit p rem →
      wstk[p + rem]? = some w → (w &&& 0x80000000#32) ≠ 0#32 →
      arenaWatchLargePairs wstk p (rem + 1) = arenaWatchLargePairs wstk p rem
  | p, 0, w, .empty, hwp, hbin => by
    simp only [Nat.add_zero] at hwp
    unfold arenaWatchLargePairs
    simp only [hwp, Option.getD_some, hbin, ↓reduceIte]
    rfl
  | _, rem + 1, w, .bin hw0 hfl _ _ _ hrest, hwp, hbin => by
    unfold arenaWatchLargePairs
    simp only [hw0, Option.getD_some, hfl, ↓reduceIte]
    exact arenaWatchLargePairs_append_bin_of_ws hrest
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwp) hbin
  | _, rem + 2, w, .large hw0 _ hfl _ _ hrest, hwp, hbin => by
    unfold arenaWatchLargePairs
    simp only [hw0, Option.getD_some, hfl, ↓reduceIte]
    exact congrArg (_ :: ·) (arenaWatchLargePairs_append_bin_of_ws hrest
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwp) hbin)

public theorem arenaWatchLargePairs_append_large_of_ws {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {p rem : Nat} {w0 cref : BitVec 32},
      WatchSliceOk F_cur cv al ar wstk lit p rem →
      wstk[p + rem]? = some w0 → wstk[p + rem + 1]? = some cref →
      (w0 &&& 0x80000000#32) = 0#32 →
      arenaWatchLargePairs wstk p (rem + 2) = arenaWatchLargePairs wstk p rem ++ [(w0, cref)]
  | p, 0, w0, cref, .empty, hwp, hcp, hz => by
    simp only [Nat.add_zero] at hwp hcp
    unfold arenaWatchLargePairs
    simp only [hwp, hcp, Option.getD_some, hz, ↓reduceIte]
    rfl
  | _, rem + 1, w0, cref, .bin hw0 hfl _ _ _ hrest, hwp, hcp, hz => by
    unfold arenaWatchLargePairs
    simp only [hw0, Option.getD_some, hfl, ↓reduceIte]
    exact arenaWatchLargePairs_append_large_of_ws hrest
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwp)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcp) hz
  | _, rem + 2, w0, cref, .large hw0 _ hfl _ _ hrest, hwp, hcp, hz => by
    unfold arenaWatchLargePairs
    simp only [hw0, Option.getD_some, hfl, ↓reduceIte]
    exact congrArg (_ :: ·) (arenaWatchLargePairs_append_large_of_ws hrest
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwp)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcp) hz)

public theorem denseWatchLargeOk_set_oom_of_sublist {h h' : FullHdr} {vs vs' : ArrVals}
    (hwat : DenseWatchLargeOk (h.set_oom 1#64) vs)
    (hdm : h'.dense_mode = h.dense_mode) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (har : vs'.arena = vs.arena)
    (hsub : ∀ l < 2 * h.cur_vars.toNat,
      (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l)).Sublist
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))) :
    DenseWatchLargeOk (h'.set_oom 1#64) vs' :=
  denseWatchLargeOk_of_sublist hwat hdm hcv hal rfl har hsub

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
