/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_search
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# `SearchMem` Call Wrappers & Termination Measure (`Proofs.Search.SearchCalls`)

Adapts `luckySpec`, `searchPropagateSpec`, `analyzeSpec`, `reduceSpec`, and `simplifySpec` to
`SearchMem` (`40` arrays + `M6HdrExt`), plus `searchMeasure` monotonicity lemmas
(`set_option framecalc.check true`, zero `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Spec.Search

private theorem luckyArrays_subset_searchArrs : luckyArrays ⊆ searchArrs := by decide
private theorem luckyArrays_subset_preprocessArrs : luckyArrays ⊆ preprocessArrs := by decide
private theorem reduceArrays_subset_searchArrs : reduceArrays ⊆ searchArrs := by decide
private theorem analyzeArrays_subset_searchArrs : analyzeArrays ⊆ searchArrs := by decide
private theorem compactArrs_subset_preprocessArrs : compactArrs ⊆ preprocessArrs := by decide
private theorem compactArrs_subset_analyzeArrays : compactArrs ⊆ analyzeArrays := by decide
private theorem compactArrs_subset_reduceArrays : compactArrs ⊆ reduceArrays := by decide
private theorem flushTrailArrs_subset_searchArrs :
    Spec.PropSearch.flushTrailArrs ⊆ searchArrs := by decide

/-- Loop invariant package carried around `kissat_search`'s `while (true)` loop. -/
public def SearchInv (F0 : CNF Nat) (hp : BitVec 64) (h0 h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop :=
  M6Geom hp ext ∧ CompactCfgCompat h0 h ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
    SearchSparseInv F0 h vs

/-- Lexicographic termination measure for `kissat_search`:
`fuel * (2 * max_vars + 4) + (if cur_level = 0 then max_vars + 2 else 0) + (max_vars + 1 -
trail_end)`. -/
@[expose] public def searchMeasure (h : FullHdr) : Nat :=
  h.fuel.toNat * (2 * h.max_vars.toNat + 4) +
    (if h.cur_level = 0#64 then h.max_vars.toNat + 2 else 0) +
    (h.max_vars.toNat + 1 - h.trail_end.toNat)

public theorem searchMeasure_lt_of_fuel {h h' : FullHdr} (hc : CompactCfgCompat h h')
    (hb' : SearchHdrBounds h') (hfl : h'.fuel.toNat < h.fuel.toNat) :
    searchMeasure h' < searchMeasure h := by
  unfold searchMeasure
  have h1 := hb'.dense.trail_end_le
  have h2 := hb'.dense.cur_vars_le
  rw [hc.max_vars_eq] at h2 ⊢
  have hm : h'.fuel.toNat + 1 ≤ h.fuel.toNat := hfl
  have hmul := Nat.mul_le_mul_right (2 * h.max_vars.toNat + 4) hm
  rw [Nat.add_mul, Nat.one_mul] at hmul
  split <;> split <;> omega

public theorem searchMeasure_lt_of_trail {h h' : FullHdr} (hc : CompactCfgCompat h h')
    (hb' : SearchHdrBounds h') (hfl : h'.fuel.toNat ≤ h.fuel.toNat)
    (hc0 : h'.cur_level ≠ 0#64) (hte : h.cur_level = 0#64 ∨ h.trail_end.toNat < h'.trail_end.toNat)
      :
    searchMeasure h' < searchMeasure h := by
  unfold searchMeasure
  have h1 := hb'.dense.trail_end_le
  have h2 := hb'.dense.cur_vars_le
  rw [hc.max_vars_eq] at h2 ⊢
  rcases Nat.eq_or_lt_of_le hfl with heq | hlt
  · rw [heq, ite_eq_right hc0]
    rcases hte with hc_eq | hlt_te
    · rw [hc_eq, ite_eq_left rfl]; omega
    · split <;> omega
  · have hm : h'.fuel.toNat + 1 ≤ h.fuel.toNat := hlt
    have hmul := Nat.mul_le_mul_right (2 * h.max_vars.toNat + 4) hm
    rw [Nat.add_mul, Nat.one_mul] at hmul
    split <;> split <;> omega

private theorem searchSparseInvW_congr_prep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} (heq : ∀ a ∈ preprocessArrs, vs' a = vs a)
    (hw : SearchSparseInvW F0 F_cur h vs) :
    SearchSparseInvW F0 F_cur h vs' :=
  have hc : ∀ a ∈ compactArrs, vs' a = vs a := fun a ha =>
    heq a (compactArrs_subset_preprocessArrs ha)
  have hfd : vs'.frame_dec = vs.frame_dec := heq .frame_dec (by decide)
  have hmk : vs'.mark = vs.mark := heq .mark (by decide)
  have hlm : vs'.lit_mark = vs.lit_mark := heq .lit_mark (by decide)
  have har : vs'.arena = vs.arena := heq .arena (by decide)
  have hll : vs'.last_learned = vs.last_learned := heq .last_learned (by decide)
  have hgu : vs'.glue_used = vs.glue_used := heq .glue_used (by decide)
  { witness := coreWitnessInv_congr_compact hc hw.witness
    watch_ok := Proofs.Dense.denseWatchLargeOk_congr hw.watch_ok rfl rfl rfl rfl har
      (heq .watch_vec (by decide)) (heq .watch_stk (by decide))
    frame_dec_ok := hfd ▸ hw.frame_dec_ok
    marks_clear := ⟨hmk ▸ hw.marks_clear.1, hlm ▸ hw.marks_clear.2⟩
    arena_nodup := har ▸ hw.arena_nodup
    last_learned := har ▸ hll ▸ hw.last_learned
    extend_len_le := hw.extend_len_le
    dense_zero := hw.dense_zero
    swp_sched_len_le := hgu ▸ hw.swp_sched_len_le }

private theorem coreWitnessInv_congr_flush {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals}
    (heq : ∀ a ∈ Spec.PropSearch.flushTrailArrs, vs' a = vs a)
    (hw : CoreWitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h vs' :=
  have hv : vs'.values = vs.values := heq .values (by decide)
  have hl : vs'.level = vs.level := heq .level (by decide)
  have hr : vs'.reason = vs.reason := heq .reason (by decide)
  have ht : vs'.trail = vs.trail := heq .trail (by decide)
  have htp : vs'.trail_pos = vs.trail_pos := heq .trail_pos (by decide)
  have hft : vs'.frame_trail = vs.frame_trail := heq .frame_trail (by decide)
  have hwv : vs'.watch_vec = vs.watch_vec := heq .watch_vec (by decide)
  have ha : vs'.arena = vs.arena := heq .arena (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := heq .watch_stk (by decide)
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := ha ▸ hw.arena
    watches := ha ▸ hwv ▸ hws ▸ hw.watches
    cur_level_le := hw.cur_level_le
    trail_lits_lt := ht ▸ hw.trail_lits_lt
    trail_vars_nodup := ht ▸ hw.trail_vars_nodup
    vals_domain := hv ▸ hw.vals_domain
    vals_neg_iff := hv ▸ hw.vals_neg_iff
    trail_vals_true := hv ▸ ht ▸ hw.trail_vals_true
    vals_pos_on_trail := hv ▸ hl ▸ ht ▸ hw.vals_pos_on_trail
    vals_lvl_le := hv ▸ hl ▸ hw.vals_lvl_le
    dec_earliest := ht ▸ hl ▸ hr ▸ hw.dec_earliest
    levels_inhabited := ht ▸ hl ▸ hw.levels_inhabited
    vals_level0_sound := hv ▸ hl ▸ hw.vals_level0_sound
    trail_pos_inv := ht ▸ htp ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hv ▸ hl ▸ hr ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft ▸ hw.frame_trail_lt
    frame_trail_mono := hft ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft ▸ ht ▸ hl ▸ hw.frame_trail_before_lt
    reason_inv := hv ▸ hr ▸ ht ▸ hl ▸ ha ▸ hw.reason_inv
    reason_lit_mem := ht ▸ hr ▸ ha ▸ hw.reason_lit_mem
    srch_ok := ha ▸ hw.srch_ok }

private theorem learnConflictOkW_congr {F_cur : List (List Nat)} {h : FullHdr}
    {vs vs' : ArrVals} (hv : vs'.values = vs.values) (ha : vs'.arena = vs.arena)
    (hc : LearnConflictOkW F_cur h vs) : LearnConflictOkW F_cur h vs' := by
  rcases hc with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl ⟨h1, h2, h3, hv ▸ h4, hv ▸ h5, h6⟩
  · exact .inr ⟨h1, ha ▸ h2, ha ▸ h3, fun l hl => hv ▸ h4 l (ha ▸ hl)⟩

private theorem lift_search_sep {A F F' R : Mem 64 → Prop} (hF : ∀ x, F x → F' x) {m : Mem 64}
    (hm : (A ⋆ (F ⋆ R)) m) : (A ⋆ F' ⋆ R) m :=
  sep_cast (sep_mono_r (P := A) (Q := F ⋆ R) (Q' := F' ⋆ R)
    (fun _ hx => sep_mono hF hx) hm) (by ac_rfl)

/-- Refines `prepLuckySpecWith F` into `Spec.Lucky.luckySpec` for any `CompactCfgFrame F`. -/
public theorem prepLuckySpecWith_of_spec
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F) :
    (prepLuckySpecWith F).Le luckySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  have hgu0 : (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 := by
    obtain ⟨_, hw0⟩ := hsp; exact hw0.swp_sched_len_le
  have hm_carved : (LuckyMem hp h ext vs ⋆
      (ArrSet h (preprocessArrs.filter (· ∉ luckyArrays)) vs ⋆ swpSchedRegion h ⋆
        F hp h ⋆ R)) m := by
    unfold LuckyMem
    unfold SearchPrepMem at hm
    rw [ArrSet.carve luckyArrays luckyArrays_subset_preprocessArrs preprocessArrs_nodup
      luckyArrays_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  refine ⟨F0, h, ext, vs,
    ArrSet h (preprocessArrs.filter (· ∉ luckyArrays)) vs ⋆ swpSchedRegion h ⋆ F hp h ⋆ R,
    searchSparseInv_toLucky hm6 hb hl hsp, hm_carved,
    fun r h' ext' vs' m' post hgu23 hm' => ?_⟩
  let vs'' : ArrVals := ArrVals.ofFn fun a => if a ∈ luckyArrays then vs' a else vs a
  have heq_sub : ∀ a ∈ luckyArrays, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ luckyArrays, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' luckyArrays vs' = ArrSet h' luckyArrays vs'' :=
    ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
  have hset_rest : ArrSet h (preprocessArrs.filter (· ∉ luckyArrays)) vs =
      ArrSet h' (preprocessArrs.filter (· ∉ luckyArrays)) vs'' := by
    rw [ArrSet.congr_hdr post.cfg_eq]
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_out a ha.2).symm
  have hm_prep : (SearchPrepMem hp h' ext' vs'' ⋆ F hp h' ⋆ R) m' := by
    have hm1 : (SearchPrepMem hp h' ext' vs'' ⋆ (F hp h ⋆ R)) m' := by
      unfold SearchPrepMem
      rw [← ArrSet.merge luckyArrays luckyArrays_subset_preprocessArrs preprocessArrs_nodup
        luckyArrays_nodup, ← hset_in, ← hset_rest, swpSchedRegion_cfgEq post.cfg_eq]
      unfold LuckyMem at hm'
      exact sep_cast hm' (by ac_rfl)
    exact lift_search_sep (hF hp h h' (.of_cfgEq post.cfg_eq)) hm1
  have hb' := searchHdrBounds_of_cfgEq_lucky post.cfg_eq post.cur_vars_eq hb post.lengths
  have hl' : ArrLensOk h' preprocessArrs vs'' := by
    intro a ha
    by_cases hmem : a ∈ luckyArrays
    · rw [heq_sub a hmem]
      have hll := post.lengths
      cases a <;> first
        | exact absurd hmem (by decide)
        | (dsimp only [expectedArrLen]; first
            | exact hll.values_len | exact hll.lit_mark_len | exact hll.mark_len
            | exact hll.flags_len | exact hll.level_len | exact hll.reason_len
            | exact hll.trail_len | exact hll.trail_pos_len | exact hll.tmp_lits_len
            | exact hll.min_clr_len_arr | exact hll.frame_trail_len | exact hll.frame_dec_len
            | exact hll.watch_vec_len | exact hll.repr_len | exact hll.arena_len_arr
            | exact hll.watch_stk_len | exact hll.phases_len | exact hll.phases_target_len
            | exact hll.phases_best_len | exact hll.walk_best_len | exact hll.heap_len_arr
            | exact hll.pos_len | exact hll.shrink_stk_len | exact hll.q_prev_len
            | exact hll.q_next_len | exact hll.q_stamp_len | exact hll.wsort_len
            | exact hll.work_stk1_len | exact hll.work_stk2_len | exact hll.tarjan_mark_len
            | exact hll.tarjan_reach_len | exact hll.score_len | exact hll.glue_used_len
            | exact hll.last_learned_len | exact hll.delayed_len_arr | exact hll.red_refs_len
            | exact hll.extend_stk_len | exact hll.scratch_buf_len)
    · rw [heq_out a hmem, expectedArrLen_congr_hdr post.cfg_eq a]
      exact hl a ha
  refine hQ r h' ext' vs'' m' post.m6 post.cfg_eq hb' hl' post.ret_cases post.fuel_le
    post.unsat_of_20 (fun h02 => ?_) (fun _ => post.lengths.extend_len_le) hm_prep
  have ⟨hsp_lk, hcl_lk⟩ := post.on_02 h02
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars post.cfg_eq
  have hgu' : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
    rw [hgu23, hmax]; exact hgu0
  exact ⟨searchSparseInv_congr_lucky heq_sub (heq_sub .glue_used (by decide))
    (searchSparseInv_ofLucky hgu' hsp_lk), hcl_lk⟩

/-- Refines `searchLuckySpecWith F` into `Spec.Lucky.luckySpec` for any `CompactCfgFrame F`. -/
public theorem searchLuckySpecWith_of_spec
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F) :
    (searchLuckySpecWith F).Le luckySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  have hgu0 : (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 := by
    obtain ⟨_, hw0⟩ := hsp; exact hw0.swp_sched_len_le
  have hm_carved : (LuckyMem hp h ext vs ⋆
      (ArrSet h (searchArrs.filter (· ∉ luckyArrays)) vs ⋆ swpSchedRegion h ⋆
        F hp h ⋆ R)) m := by
    unfold LuckyMem
    unfold SearchMem at hm
    rw [ArrSet.carve luckyArrays luckyArrays_subset_searchArrs searchArrs_nodup
      luckyArrays_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  have hl_prep := arrLensOk_subset preprocessArrs_subset_searchArrs hl
  refine ⟨F0, h, ext, vs,
    ArrSet h (searchArrs.filter (· ∉ luckyArrays)) vs ⋆ swpSchedRegion h ⋆ F hp h ⋆ R,
    searchSparseInv_toLucky hm6 hb hl_prep hsp, hm_carved,
    fun r h' ext' vs' m' post hgu23 hm' => ?_⟩
  let vs'' : ArrVals := ArrVals.ofFn fun a => if a ∈ luckyArrays then vs' a else vs a
  have heq_sub : ∀ a ∈ luckyArrays, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ luckyArrays, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' luckyArrays vs' = ArrSet h' luckyArrays vs'' :=
    ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
  have hset_rest : ArrSet h (searchArrs.filter (· ∉ luckyArrays)) vs =
      ArrSet h' (searchArrs.filter (· ∉ luckyArrays)) vs'' := by
    rw [ArrSet.congr_hdr post.cfg_eq]
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_out a ha.2).symm
  have hm_srch : (SearchMem hp h' ext' vs'' ⋆ F hp h' ⋆ R) m' := by
    have hm1 : (SearchMem hp h' ext' vs'' ⋆ (F hp h ⋆ R)) m' := by
      unfold SearchMem
      rw [← ArrSet.merge luckyArrays luckyArrays_subset_searchArrs searchArrs_nodup
        luckyArrays_nodup, ← hset_in, ← hset_rest, swpSchedRegion_cfgEq post.cfg_eq]
      unfold LuckyMem at hm'
      exact sep_cast hm' (by ac_rfl)
    exact lift_search_sep (hF hp h h' (.of_cfgEq post.cfg_eq)) hm1
  have hb' := searchHdrBounds_of_cfgEq_lucky post.cfg_eq post.cur_vars_eq hb post.lengths
  have hl_lk : ArrLensOk h' luckyArrays vs'' := by
    intro a ha
    rw [heq_sub a ha]
    have hll := post.lengths
    cases a <;> first
      | exact absurd ha (by decide)
      | (dsimp only [expectedArrLen]; first
          | exact hll.values_len | exact hll.lit_mark_len | exact hll.mark_len
          | exact hll.flags_len | exact hll.level_len | exact hll.reason_len
          | exact hll.trail_len | exact hll.trail_pos_len | exact hll.tmp_lits_len
          | exact hll.min_clr_len_arr | exact hll.frame_trail_len | exact hll.frame_dec_len
          | exact hll.watch_vec_len | exact hll.repr_len | exact hll.arena_len_arr
          | exact hll.watch_stk_len | exact hll.phases_len | exact hll.phases_target_len
          | exact hll.phases_best_len | exact hll.walk_best_len | exact hll.heap_len_arr
          | exact hll.pos_len | exact hll.shrink_stk_len | exact hll.q_prev_len
          | exact hll.q_next_len | exact hll.q_stamp_len | exact hll.wsort_len
          | exact hll.work_stk1_len | exact hll.work_stk2_len | exact hll.tarjan_mark_len
          | exact hll.tarjan_reach_len | exact hll.score_len | exact hll.glue_used_len
          | exact hll.last_learned_len | exact hll.delayed_len_arr | exact hll.red_refs_len
          | exact hll.extend_stk_len | exact hll.scratch_buf_len)
  have hl' : ArrLensOk h' searchArrs vs'' :=
    arrLensOk_compat_merge (.of_cfgEq post.cfg_eq) hl_lk hl heq_out
  refine hQ r h' ext' vs'' m' post.m6 post.cfg_eq hb' hl' post.ret_cases post.unsat_of_20
    (fun h02 => ?_) (fun _ => post.lengths.extend_len_le) hm_srch
  have ⟨hsp_lk, hcl_lk⟩ := post.on_02 h02
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars post.cfg_eq
  have hgu' : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
    rw [hgu23, hmax]; exact hgu0
  exact ⟨searchSparseInv_congr_lucky heq_sub (heq_sub .glue_used (by decide))
    (searchSparseInv_ofLucky hgu' hsp_lk), hcl_lk⟩

/-- Refines `searchPropagateSrchSpecWith F` into `searchPropagateSpec`. -/
public theorem searchPropagateSrchSpecWith_of_spec
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F) :
    (searchPropagateSrchSpecWith F).Le searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hw, hm, hQ⟩
  have hm_carved : (SearchPrepMem hp h ext vs ⋆
      (ArrSet h (searchArrs.filter (· ∉ preprocessArrs)) vs ⋆ F hp h ⋆ R)) m := by
    unfold SearchPrepMem
    unfold SearchMem at hm
    rw [searchArrs_carve_preprocess] at hm
    exact sep_cast hm (by ac_rfl)
  have hl_prep := arrLensOk_subset preprocessArrs_subset_searchArrs hl
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (searchArrs.filter (· ∉ preprocessArrs)) vs ⋆ F hp h ⋆ R,
    hm6, hb, hl_prep, hw, hm_carved,
    fun r h' ext' vs' m' hm6' hc' hb' hl' hw' _ _ hfl' hte' _hvp' hr' _ h1' _ hm' => ?_⟩
  let vs'' : ArrVals := ArrVals.ofFn fun a => if a ∈ preprocessArrs then vs' a else vs a
  have heq_sub : ∀ a ∈ preprocessArrs, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ preprocessArrs, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' preprocessArrs vs' = ArrSet h' preprocessArrs vs'' :=
    ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
  have hset_rest : ArrSet h (searchArrs.filter (· ∉ preprocessArrs)) vs =
      ArrSet h' (searchArrs.filter (· ∉ preprocessArrs)) vs'' := by
    rw [ArrSet.congr_hdr hc']
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_out a ha.2).symm
  have hm_srch : (SearchMem hp h' ext' vs'' ⋆ F hp h' ⋆ R) m' := by
    have hm1 : (SearchMem hp h' ext' vs'' ⋆ (F hp h ⋆ R)) m' := by
      unfold SearchMem
      rw [← ArrSet.merge preprocessArrs preprocessArrs_subset_searchArrs searchArrs_nodup
        preprocessArrs_nodup, ← hset_in, ← hset_rest]
      unfold SearchPrepMem at hm'
      exact sep_cast hm' (by ac_rfl)
    exact lift_search_sep (hF hp h h' (.of_cfgEq hc')) hm1
  have hl'' : ArrLensOk h' searchArrs vs'' :=
    arrLensOk_compat_merge (.of_cfgEq hc')
      (fun a ha => by rw [heq_sub a ha]; exact hl' a ha) hl heq_out
  have hw'' := searchSparseInvW_congr_prep heq_sub hw'
  refine hQ r h' ext' vs'' m' hm6' hc' hb' hl'' hw'' hfl' hte' hr' (fun eq1 => ?_) hm_srch
  have ⟨hflt, hoom0, hconfl⟩ := h1' eq1
  exact ⟨hflt, hoom0, learnConflictOkW_congr (heq_sub .values (by decide))
    (heq_sub .arena (by decide)) hconfl⟩

/-- Refines `searchAnalyzeSpecWith F` into `Spec.Analyze.analyzeSpec`. -/
public theorem searchAnalyzeSpecWith_of_spec
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F) :
    (searchAnalyzeSpecWith F).Le analyzeSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hw, hoom, hconfl, hm, hQ⟩
  have hm_carved : (AnalyzeMem hp h ext vs ⋆
      (ArrSet h (searchArrs.filter (· ∉ analyzeArrays)) vs ⋆ swpSchedRegion h ⋆
        F hp h ⋆ R)) m := by
    unfold AnalyzeMem
    unfold SearchMem at hm
    rw [ArrSet.carve analyzeArrays analyzeArrays_subset_searchArrs searchArrs_nodup
      analyzeArrays_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  have hl_prep := arrLensOk_subset preprocessArrs_subset_searchArrs hl
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (searchArrs.filter (· ∉ analyzeArrays)) vs ⋆ swpSchedRegion h ⋆ F hp h ⋆ R,
    ⟨hoom, searchSparseInvW_toAnalyze hm6 hb hl_prep hw, hconfl⟩, hm_carved,
    fun r h' ext' vs' m' post hm' => ?_⟩
  let vs'' : ArrVals := ArrVals.ofFn fun a => if a ∈ analyzeArrays then vs' a else vs a
  have heq_sub : ∀ a ∈ analyzeArrays, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ analyzeArrays, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' analyzeArrays vs' = ArrSet h' analyzeArrays vs'' :=
    ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
  have hset_rest : ArrSet h (searchArrs.filter (· ∉ analyzeArrays)) vs =
      ArrSet h' (searchArrs.filter (· ∉ analyzeArrays)) vs'' := by
    rw [ArrSet.congr_hdr post.cfg_eq]
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_out a ha.2).symm
  have hm_srch : (SearchMem hp h' ext' vs'' ⋆ F hp h' ⋆ R) m' := by
    have hm1 : (SearchMem hp h' ext' vs'' ⋆ (F hp h ⋆ R)) m' := by
      unfold SearchMem
      rw [← ArrSet.merge analyzeArrays analyzeArrays_subset_searchArrs searchArrs_nodup
        analyzeArrays_nodup, ← hset_in, ← hset_rest, swpSchedRegion_cfgEq post.cfg_eq]
      unfold AnalyzeMem at hm'
      exact sep_cast hm' (by ac_rfl)
    exact lift_search_sep (hF hp h h' (.of_cfgEq post.cfg_eq)) hm1
  have hotfs := post.otfsInvW
  have hb' := searchHdrBounds_of_analyze post.cfg_eq post.cur_vars_eq hb hotfs.lengths
  have hl_an : ArrLensOk h' analyzeArrays vs'' := by
    intro a ha
    rw [heq_sub a ha]
    have hll := hotfs.lengths
    cases a <;> first
      | exact absurd ha (by decide)
      | (dsimp only [expectedArrLen]; first
          | exact hll.values_len | exact hll.lit_mark_len | exact hll.mark_len
          | exact hll.flags_len | exact hll.level_len | exact hll.reason_len
          | exact hll.trail_len | exact hll.trail_pos_len | exact hll.tmp_lits_len
          | exact hll.min_clr_len_arr | exact hll.frame_trail_len | exact hll.frame_dec_len
          | exact hll.watch_vec_len | exact hll.repr_len | exact hll.arena_len_arr
          | exact hll.watch_stk_len | exact hll.phases_len | exact hll.phases_target_len
          | exact hll.phases_best_len | exact hll.walk_best_len | exact hll.heap_len_arr
          | exact hll.pos_len | exact hll.shrink_stk_len | exact hll.q_prev_len
          | exact hll.q_next_len | exact hll.q_stamp_len | exact hll.wsort_len
          | exact hll.work_stk1_len | exact hll.work_stk2_len | exact hll.score_len
          | exact hll.glue_used_len | exact hll.last_learned_len | exact hll.delayed_len_arr
          | exact hll.red_refs_len | exact hll.extend_stk_len | exact hll.scratch_buf_len)
  have hl' := arrLensOk_compat_merge (.of_cfgEq post.cfg_eq) hl_an hl heq_out
  refine hQ r h' ext' vs'' m' hotfs.m6 post.cfg_eq hb' hl' post.ret_cases post.fuel_le
    (fun eq20 => (post.on_20 eq20).1) (fun eq1 => ?_) hm_srch
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars post.cfg_eq
  have hgu' : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
    rw [post.glue_used23_eq, hmax]
    exact hw.swp_sched_len_le
  obtain ⟨F_cur', hwa⟩ := searchSparseInv_of_analyze hgu' (post.on_1 eq1).1
  have hfc : vs''.frame_dec = vs'.frame_dec := heq_sub .frame_dec (by decide)
  have hmk : vs''.mark = vs'.mark := heq_sub .mark (by decide)
  have hlm : vs''.lit_mark = vs'.lit_mark := heq_sub .lit_mark (by decide)
  have har : vs''.arena = vs'.arena := heq_sub .arena (by decide)
  have hll : vs''.last_learned = vs'.last_learned := heq_sub .last_learned (by decide)
  have hgu : vs''.glue_used = vs'.glue_used := heq_sub .glue_used (by decide)
  exact ⟨F_cur',
    { witness := coreWitnessInv_congr_compact
        (fun a ha => heq_sub a (compactArrs_subset_analyzeArrays ha)) hwa.witness
      watch_ok := Proofs.Dense.denseWatchLargeOk_congr hwa.watch_ok rfl rfl rfl rfl har
        (heq_sub .watch_vec (by decide)) (heq_sub .watch_stk (by decide))
      frame_dec_ok := hfc ▸ hwa.frame_dec_ok
      marks_clear := ⟨hmk ▸ hwa.marks_clear.1, hlm ▸ hwa.marks_clear.2⟩
      arena_nodup := har ▸ hwa.arena_nodup
      last_learned := har ▸ hll ▸ hwa.last_learned
      extend_len_le := hwa.extend_len_le
      dense_zero := hwa.dense_zero
      swp_sched_len_le := hgu ▸ hwa.swp_sched_len_le }⟩

/-- Refines `searchReduceSpecWith F` into `Spec.Reduce.reduceSpec`. -/
public theorem searchReduceSpecWith_of_spec
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F) :
    (searchReduceSpecWith F).Le reduceSpec := by
  rintro ⟨hp, _, ⟨⟩⟩ m Q X ⟨rfl, F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hsp
  have hm_carved : (ReduceMem hp h ext vs ⋆
      (ArrSet h (searchArrs.filter (· ∉ reduceArrays)) vs ⋆ F hp h ⋆ R)) m := by
    unfold ReduceMem
    unfold SearchMem at hm
    rw [ArrSet.carve reduceArrays reduceArrays_subset_searchArrs searchArrs_nodup
      reduceArrays_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  have hl_prep := arrLensOk_subset preprocessArrs_subset_searchArrs hl
  refine ⟨F0, F_cur, h, ext, vs, ArrSet h (searchArrs.filter (· ∉ reduceArrays)) vs ⋆ F hp h ⋆ R,
    searchSparseInvW_toReduceInvW hm6 hb hl_prep hw, fun _ => hb.delayed_cap_lt, hm_carved,
    fun r h' ext' vs' m' hrc hinv' hr _ hfl' htl' hmc' h20 _ _ hgu hm' => ?_⟩
  obtain ⟨F_cur', hw'⟩ := hinv'
  let vs'' : ArrVals := ArrVals.ofFn fun a => if a ∈ reduceArrays then vs' a else vs a
  have heq_sub : ∀ a ∈ reduceArrays, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ reduceArrays, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' reduceArrays vs' = ArrSet h' reduceArrays vs'' :=
    ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
  have hset_rest : ArrSet h (searchArrs.filter (· ∉ reduceArrays)) vs =
      ArrSet h' (searchArrs.filter (· ∉ reduceArrays)) vs'' := by
    rw [hrc.arrSet_eq]
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_out a ha.2).symm
  have hmv_max : h.d.mv.toNat ≤ h.max_vars.toNat := by
    have := hb.bva_sum
    omega
  have hcomp := reduceCfgCompat_to_compact hrc hmv_max
  have hm_srch : (SearchMem hp h' ext' vs'' ⋆ F hp h' ⋆ R) m' := by
    have hm1 : (SearchMem hp h' ext' vs'' ⋆ (F hp h ⋆ R)) m' := by
      unfold SearchMem
      rw [← ArrSet.merge reduceArrays reduceArrays_subset_searchArrs searchArrs_nodup
        reduceArrays_nodup, ← hset_in, ← hset_rest]
      simp only [Bool.false_eq_true, ↓reduceIte] at hm'
      unfold ReduceMem at hm'
      exact sep_cast hm' (by ac_rfl)
    exact lift_search_sep (hF hp h h' hcomp) hm1
  have hb' := searchHdrBounds_of_reduce hrc hb hw'.lengths htl' hmc'
  have hl_rd : ArrLensOk h' reduceArrays vs'' := by
    intro a ha
    rw [heq_sub a ha]
    have hll := hw'.lengths
    cases a <;> first
      | exact absurd ha (by decide)
      | (dsimp only [expectedArrLen]; first
          | exact hll.values_len | exact hll.flags_len | exact hll.level_len
          | exact hll.reason_len | exact hll.trail_len | exact hll.trail_pos_len
          | exact hll.frame_trail_len | exact hll.frame_dec_len | exact hll.watch_vec_len
          | exact hll.arena_len_arr | exact hll.watch_stk_len | exact hll.phases_len
          | exact hll.phases_target_len | exact hll.phases_best_len | exact hll.walk_best_len
          | exact hll.heap_len_arr | exact hll.pos_len | exact hll.q_prev_len
          | exact hll.q_next_len | exact hll.q_stamp_len | exact hll.wsort_len
          | exact hll.work_stk1_len | exact hll.work_stk2_len | exact hll.score_len
          | exact hll.glue_used_len | exact hll.last_learned_len | exact hll.delayed_len_arr
          | exact hll.red_refs_len | exact hll.extend_stk_len | exact hll.scratch_buf_len)
  have hl' := arrLensOk_compat_merge hcomp hl_rd hl heq_out
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hrc.cfg_eq
  have hmk_eq : vs''.mark = vs.mark := heq_out .mark (by decide)
  have hlm_eq : vs''.lit_mark = vs.lit_mark := heq_out .lit_mark (by decide)
  have hfd_eq : vs''.frame_dec = vs'.frame_dec := heq_sub .frame_dec (by decide)
  have har_eq : vs''.arena = vs'.arena := heq_sub .arena (by decide)
  have hll_eq : vs''.last_learned = vs'.last_learned := heq_sub .last_learned (by decide)
  have hgu_eq : vs''.glue_used = vs'.glue_used := heq_sub .glue_used (by decide)
  have hsp' : SearchSparseInv F0 h' vs'' :=
    ⟨F_cur',
      { witness := coreWitnessInv_congr_compact
          (fun a ha => heq_sub a (compactArrs_subset_reduceArrays ha))
          (reduceCore_to_coreWitness hw'.core)
        watch_ok := Proofs.Dense.denseWatchLargeOk_congr
          (reduceCore_to_denseWatchLargeOk hw'.core) rfl rfl rfl rfl har_eq
          (heq_sub .watch_vec (by decide)) (heq_sub .watch_stk (by decide))
        frame_dec_ok := hfd_eq ▸ hw'.frame_dec_ok
        marks_clear := ⟨fun v hv => by rw [hmk_eq]; exact hw.marks_clear.1 v (hmax ▸ hv),
          fun l hl => by rw [hlm_eq]; exact hw.marks_clear.2 l (hmax ▸ hl)⟩
        arena_nodup := har_eq ▸ reduceArenaNodup_to_dense hw'.core.arena_nodup
        last_learned := har_eq ▸ hll_eq ▸ reduceLastLearned_to_dense hw'.core.last_learned
        extend_len_le := hw'.lengths.extend_len_le
        dense_zero := hw'.core.dense_zero
        swp_sched_len_le := hgu_eq ▸ hgu hw.swp_sched_len_le }⟩
  exact hQ r h' ext' vs'' m' hw'.m6 hcomp hb' hl' hsp' hr hfl' h20 hm_srch

/-- Refines `searchFlushTrailSpecWith F` into `Spec.PropSearch.flushTrailSpec`. -/
public theorem searchFlushTrailSpecWith_of_spec
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F) :
    (searchFlushTrailSpecWith F).Le Spec.PropSearch.flushTrailSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl0, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hsp
  have hm_carved : (Spec.PropSearch.FlushTrailM6Mem hp h ext vs ⋆
      (ArrSet h (searchArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs ⋆ swpSchedRegion h ⋆
        F hp h ⋆ R)) m := by
    unfold Spec.PropSearch.FlushTrailM6Mem
    unfold SearchMem at hm
    rw [ArrSet.carve Spec.PropSearch.flushTrailArrs flushTrailArrs_subset_searchArrs
      searchArrs_nodup Spec.PropSearch.flushTrailArrs_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  have hpb : Spec.PropSearch.PropSearchHdrBounds h :=
    { dense := hb.dense
      delayed_cap_lt := by have := hb.delayed_cap_lt; unfold Ref.dimacsBound at *; omega }
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (searchArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs ⋆ swpSchedRegion h ⋆
      F hp h ⋆ R,
    hm6, hpb, arrLensOk_subset flushTrailArrs_subset_searchArrs hl,
    hw.witness, fun _ => hw.watch_ok, hw.arena_nodup, hw.dense_zero, hm_carved, ?_⟩
  intro r h' ext' vs' m' hm6' _ hpres hpb' hl' _ hgu23 _ hcw' _ hwat' hnd' hperm hr hcl' hfl'
    _ _ _ h20 _ _ hm'
  let vs'' : ArrVals :=
    ArrVals.ofFn fun a => if a ∈ Spec.PropSearch.flushTrailArrs then vs' a else vs a
  have hce' : h.CfgEq h' := hpres.cfg
  have heq_sub : ∀ a ∈ Spec.PropSearch.flushTrailArrs, vs'' a = vs' a :=
    fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ Spec.PropSearch.flushTrailArrs, vs'' a = vs a :=
    fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' Spec.PropSearch.flushTrailArrs vs' =
      ArrSet h' Spec.PropSearch.flushTrailArrs vs'' :=
    ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
  have hset_rest : ArrSet h (searchArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs =
      ArrSet h' (searchArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs'' := by
    rw [ArrSet.congr_hdr hce']
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_out a ha.2).symm
  have hm_srch : (SearchMem hp h' ext' vs'' ⋆ F hp h' ⋆ R) m' := by
    have hm1 : (SearchMem hp h' ext' vs'' ⋆ (F hp h ⋆ R)) m' := by
      unfold SearchMem
      rw [← ArrSet.merge Spec.PropSearch.flushTrailArrs flushTrailArrs_subset_searchArrs
        searchArrs_nodup Spec.PropSearch.flushTrailArrs_nodup, ← hset_in, ← hset_rest,
        swpSchedRegion_cfgEq hce']
      unfold Spec.PropSearch.FlushTrailM6Mem at hm'
      exact sep_cast hm' (by ac_rfl)
    exact lift_search_sep (hF hp h h' (.of_cfgEq hce')) hm1
  have hb' : SearchHdrBounds h' :=
    { dense := hpb'.dense
      tmp_len_le := by rw [hpres.exact_eq]; exact hb.tmp_len_le
      min_clr_len_le := by rw [hpres.exact_eq]; exact hb.min_clr_len_le
      mv_lt := by rw [hpres.exact_eq]; exact hb.mv_lt
      nc_lt := by rw [hpres.exact_eq]; exact hb.nc_lt
      bva_sum := by rw [hpres.exact_eq]; exact hb.bva_sum
      delayed_cap_lt := by rw [hpres.exact_eq]; exact hb.delayed_cap_lt
      red_cap_lt := by rw [hpres.exact_eq]; exact hb.red_cap_lt
      extend_cap_lt := by rw [hpres.exact_eq]; exact hb.extend_cap_lt
      scratch_cap_lt := by rw [hpres.exact_eq]; exact hb.scratch_cap_lt }
  have hl'' : ArrLensOk h' searchArrs vs'' :=
    arrLensOk_compat_merge (.of_cfgEq hce')
      (fun a ha => by rw [heq_sub a ha]; exact hl' a ha) hl heq_out
  refine hQ r h' ext' vs'' m' hm6' hce' hb' hl'' hr hfl' (fun eq20 => (h20 eq20).1)
    (fun hne20 => ?_) hm_srch
  have hcl0' : h'.cur_level = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hcl0] at hcl'
    simpa using hcl'
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hce'
  have hmk_eq : vs''.mark = vs.mark := heq_out .mark (by decide)
  have hlm_eq : vs''.lit_mark = vs.lit_mark := heq_out .lit_mark (by decide)
  have hll_eq : vs''.last_learned = vs.last_learned := heq_out .last_learned (by decide)
  have har_eq : vs''.arena = vs'.arena := heq_sub .arena (by decide)
  have hgu_eq : vs''.glue_used = vs'.glue_used := heq_sub .glue_used (by decide)
  have hsp' : SearchSparseInv F0 h' vs'' :=
    ⟨F_cur,
      { witness := coreWitnessInv_congr_flush heq_sub (hcw' hne20)
        watch_ok := Proofs.Dense.denseWatchLargeOk_congr (hwat'.1 hw.watch_ok) rfl rfl rfl rfl
          har_eq
          (heq_sub .watch_vec (by decide)) (heq_sub .watch_stk (by decide))
        frame_dec_ok := searchFrameDecOk_of_zero hcl0' vs''.frame_dec
        marks_clear := ⟨fun v hv => by rw [hmk_eq]; exact hw.marks_clear.1 v (hmax ▸ hv),
          fun l hl => by rw [hlm_eq]; exact hw.marks_clear.2 l (hmax ▸ hl)⟩
        arena_nodup := har_eq ▸ hnd'
        last_learned := by
          rw [har_eq, hll_eq, hpres.arena_len]
          intro i hi; rw [hperm.1]; exact hw.last_learned i hi
        extend_len_le := by
          have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hce'
          rw [hpres.extend_len, hec]; exact hw.extend_len_le
        dense_zero := by rw [hpres.dense_mode]; exact hw.dense_zero
        swp_sched_len_le := by rw [hgu_eq, hgu23, hmax]; exact hw.swp_sched_len_le }⟩
  exact ⟨hsp', hcl0'⟩

/-- Refines `searchSimplifySpecWith F` into `Spec.Search.simplifySpec`. -/
public theorem searchSimplifySpecWith_of_spec
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F) :
    (searchSimplifySpecWith F).Le simplifySpec := by
  rintro ⟨hp, dp, de, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  have hm_carved : (SearchPrepMem hp h ext vs ⋆
      (ArrSet h (searchArrs.filter (· ∉ preprocessArrs)) vs ⋆ F hp h ⋆ R)) m := by
    unfold SearchPrepMem
    unfold SearchMem at hm
    rw [searchArrs_carve_preprocess] at hm
    exact sep_cast hm (by ac_rfl)
  have hl_prep := arrLensOk_subset preprocessArrs_subset_searchArrs hl
  refine ⟨F0, h, ext, vs, ArrSet h (searchArrs.filter (· ∉ preprocessArrs)) vs ⋆ F hp h ⋆ R,
    hm6, hb, hl_prep, hsp, hm_carved,
    fun r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' h20' h1' hm' => ?_⟩
  let vs'' : ArrVals := ArrVals.ofFn fun a => if a ∈ preprocessArrs then vs' a else vs a
  have heq_sub : ∀ a ∈ preprocessArrs, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ preprocessArrs, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' preprocessArrs vs' = ArrSet h' preprocessArrs vs'' :=
    ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
  have hset_rest : ArrSet h (searchArrs.filter (· ∉ preprocessArrs)) vs =
      ArrSet h' (searchArrs.filter (· ∉ preprocessArrs)) vs'' := by
    rw [hc'.arrSet_congr]
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_out a ha.2).symm
  have hm_srch : (SearchMem hp h' ext' vs'' ⋆ F hp h' ⋆ R) m' := by
    have hm1 : (SearchMem hp h' ext' vs'' ⋆ (F hp h ⋆ R)) m' := by
      unfold SearchMem
      rw [← ArrSet.merge preprocessArrs preprocessArrs_subset_searchArrs searchArrs_nodup
        preprocessArrs_nodup, ← hset_in, ← hset_rest]
      unfold SearchPrepMem at hm'
      exact sep_cast hm' (by ac_rfl)
    exact lift_search_sep (hF hp h h' hc') hm1
  have hl'' : ArrLensOk h' searchArrs vs'' :=
    arrLensOk_compat_merge hc' (fun a ha => by rw [heq_sub a ha]; exact hl' a ha) hl heq_out
  refine hQ r h' ext' vs'' m' hm6' hc' hb' hl'' hr' hfl' h20' (fun eq1 => ?_) hm_srch
  obtain ⟨⟨F_cur', hw'⟩, hcl'⟩ := h1' eq1
  exact ⟨⟨F_cur', searchSparseInvW_congr_prep heq_sub hw'⟩, hcl'⟩

/-- Discharges `kissat_lucky(hp)` over `SearchMem`. -/
public theorem search_call_lucky {Γ : Env}
    (hLucky : Γ.Has "kissat_lucky" luckySpec)
    {hp : BitVec 64} {F0 : CNF Nat} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs)
    (hm : (SearchMem hp h ext vs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
      (r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) →
      (r = 0#64 ∨ r = 2#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
      (SearchMem hp h' ext' vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "kissat_lucky" (Arg.var hp, ()) k) m := by
  have hm0 : (SearchMem hp h ext vs ⋆ empHdrFrame hp h ⋆ R) m := by
    unfold empHdrFrame; rw [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]; exact hm
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply (hLucky.of_le (searchLuckySpecWith_of_spec empHdrFrame_ok))
  exact ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm0,
    fun r h' ext' vs' m' hm6' hc' hb' hl' hr' h20 h02 hex hm' =>
      hk r h' ext' vs' m' hm6' hc' hb' hl' hr' h20 h02 hex (by
        unfold empHdrFrame at hm'; rw [sep_emp] at hm'; exact hm')⟩

/-- Discharges `kissat_search_propagate(hp)` over `SearchMem`. -/
public theorem search_call_propagate {Γ : Env}
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hw : SearchSparseInvW F0 F_cur h vs)
    (hm : (SearchMem hp h ext vs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
      SearchSparseInvW F0 F_cur h' vs' →
      h'.fuel.toNat ≤ h.fuel.toNat →
      (h.cur_level ≠ 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
      (r = 1#64 → h'.fuel.toNat < h.fuel.toNat ∧ h'.oom = 0#64 ∧ LearnConflictOkW F_cur h' vs') →
      (SearchMem hp h' ext' vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X
      (.call (as := [i64]) (bs := [i64]) "kissat_search_propagate" (Arg.var hp, ()) k) m := by
  have hm0 : (SearchMem hp h ext vs ⋆ empHdrFrame hp h ⋆ R) m := by
    unfold empHdrFrame; rw [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]; exact hm
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply (hProp.of_le (searchPropagateSrchSpecWith_of_spec empHdrFrame_ok))
  exact ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hw, hm0,
    fun r h' ext' vs' m' hm6' hc' hb' hl' hw' hfl' hte' hr' h1' hm' =>
      hk r h' ext' vs' m' hm6' hc' hb' hl' hw' hfl' hte' hr' h1' (by
        unfold empHdrFrame at hm'; rw [sep_emp] at hm'; exact hm')⟩

/-- Discharges `kissat_analyze(hp)` over `SearchMem`. -/
public theorem search_call_analyze {Γ : Env}
    (hAnalyze : Γ.Has "kissat_analyze" analyzeSpec)
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hw : SearchSparseInvW F0 F_cur h vs) (hoom : h.oom = 0#64)
      (hconfl : LearnConflictOkW F_cur h vs)
    (hm : (SearchMem hp h ext vs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs') →
      (SearchMem hp h' ext' vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "kissat_analyze" (Arg.var hp, ()) k) m := by
  have hm0 : (SearchMem hp h ext vs ⋆ empHdrFrame hp h ⋆ R) m := by
    unfold empHdrFrame; rw [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]; exact hm
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply (hAnalyze.of_le (searchAnalyzeSpecWith_of_spec empHdrFrame_ok))
  exact ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hw, hoom, hconfl, hm0,
    fun r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' h20' h1' hm' =>
      hk r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' h20' h1' (by
        unfold empHdrFrame at hm'; rw [sep_emp] at hm'; exact hm')⟩

/-- Discharges `kissat_reduce(hp, false)` over `SearchMem`. -/
public theorem search_call_reduce {Γ : Env}
    (hReduce : Γ.Has "kissat_reduce" reduceSpec)
    {hp : BitVec 64} {F0 : CNF Nat} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs)
    (hm : (SearchMem hp h ext vs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → CompactCfgCompat h h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
      SearchSparseInv F0 h' vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (SearchMem hp h' ext' vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, .bool]) (bs := [i64]) "kissat_reduce"
      (Arg.var hp, Arg.imm false, ()) k) m := by
  have hm0 : (SearchMem hp h ext vs ⋆ empHdrFrame hp h ⋆ R) m := by
    unfold empHdrFrame; rw [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]; exact hm
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply (hReduce.of_le (searchReduceSpecWith_of_spec empHdrFrame_ok))
  exact ⟨rfl, F0, h, ext, vs, R, hm6, hb, hl, hsp, hm0,
    fun r h' ext' vs' m' hm6' hcomp hb' hl' hsp' hr' hfl' h20' hm' =>
      hk r h' ext' vs' m' hm6' hcomp hb' hl' hsp' hr' hfl' h20' (by
        unfold empHdrFrame at hm'; rw [sep_emp] at hm'; exact hm')⟩

/-- Discharges `kissat_simplify(hp, dp, de)` over `SearchMem`. -/
public theorem search_call_simplify {Γ : Env}
    (hSimp : Γ.Has "kissat_simplify" simplifySpec)
    (dp de : Bool)
    {hp : BitVec 64} {F0 : CNF Nat} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs)
    (hm : (SearchMem hp h ext vs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → CompactCfgCompat h h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ (dp = true → h'.cur_level = 0#64)) →
      (SearchMem hp h' ext' vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, .bool, .bool]) (bs := [i64]) "kissat_simplify"
      (Arg.var hp, Arg.imm dp, Arg.imm de, ()) k) m := by
  have hm0 : (SearchMem hp h ext vs ⋆ empHdrFrame hp h ⋆ R) m := by
    unfold empHdrFrame; rw [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]; exact hm
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply (hSimp.of_le (searchSimplifySpecWith_of_spec empHdrFrame_ok))
  exact ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm0,
    fun r h' ext' vs' m' hm6' hcomp hb' hl' hr' hfl' h20' h1' hm' =>
      hk r h' ext' vs' m' hm6' hcomp hb' hl' hr' hfl' h20' h1' (by
        unfold empHdrFrame at hm'; rw [sep_emp] at hm'; exact hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Search
