/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Compact.Spec
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_variables
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue_sift
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap_sift
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_variables
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_queue_sift
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_queue
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_heap_sift
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_heap
import LeanQbe.T.Examples.Kissat.Proof.Compact.Inv
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet

/-!
# Legacy-to-Canonical Spec Bridges & Thin Wrappers for `Compact-A` (`Proof.Compact.ShimA`)

Bridges legacy `FullContract`/`FullCfgContract`/`FnContract` obligations in `Proof.Compact.Spec`
to the canonical `Spec.Compact.*` contracts for the `5` migrated Tier-0 Compact functions and
provides thin (`<= 3`-line) `*_wp` wrappers for `Proof.Compact.Cert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Compact.ShimA

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

private def varsArrFields : List ArrayField :=
  [.vals, .flags, .lvl, .rsns, .frame_trail, .frame_dec, .phases,
   .phases_target, .phases_best, .walk_best, .score, .q_stamp, .q_prev, .q_next,
   .pos, .work_stk2]

private theorem vars_arrLensOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) :
    ArrLensOk (toFullHdr c s) compactVarsArrs (toArrVals s) := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hmv : (toFullHdr c s).max_vars.toNat = c.max_vars := by
    dsimp only [toFullHdr]; exact bv64_ofNat_toNat (by omega)
  intro a ha
  simp only [compactVarsArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [toArrVals, ArrVals.get, expectedArrLen] <;>
    try rw [hmv]
  · exact hlen.core_ok.vals_len
  · exact hlen.core_ok.flags_len
  · exact hlen.core_ok.lvl_len
  · exact hlen.core_ok.rsns_len
  · exact hlen.core_ok.frame_trail_len
  · exact hlen.core_ok.frame_dec_len
  · exact hlen.scratch_ok.phases_len
  · exact hlen.scratch_ok.phases_target_len
  · exact hlen.scratch_ok.phases_best_len
  · exact hlen.scratch_ok.walk_best_len
  · exact hlen.scratch_ok.score_len
  · exact hlen.scratch_ok.q_stamp_len
  · exact hlen.scratch_ok.q_prev_len
  · exact hlen.scratch_ok.q_next_len
  · exact hlen.scratch_ok.pos_len
  · exact hlen.scratch_ok.work_stk2_len

private theorem compactVars_legacy_le :
    (Proof.Compact.Spec.compactVarsSpec : Spec [i64, i64, i64] []).Le compactVarsSpec := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X ⟨c, s, _, Rf, rfl, hlen, hpre, hm, hQ⟩
  dsimp only [compactVarsSpec]
  legacy_open [.vals, .flags, .lvl, .rsns, .frame_trail, .frame_dec, .phases,
    .phases_target, .phases_best, .walk_best, .score, .q_stamp, .q_prev, .q_next,
    .pos, .work_stk2] at hm
  have hmv : (toFullHdr c s).max_vars.toNat = c.max_vars := by
    have := c.hmaxv; unfold dimacsBound at this
    dsimp only [toFullHdr]; exact bv64_ofNat_toNat (by omega)
  have hcv : (toFullHdr c s).cur_vars = old_cv := by
    have := hlen.core_ok.cur_vars_le; have := c.hmaxv; unfold dimacsBound at this
    have hcur_nat : s.core.cur_vars = old_cv.toNat := hpre.1
    dsimp only [toFullHdr]; rw [hcur_nat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmax_bd : (toFullHdr c s).max_vars.toNat < 2 * dimacsBound := hmv ▸ c.hmaxv
  have hold_le : old_cv.toNat ≤ (toFullHdr c s).max_vars.toNat := by
    rw [hmv, ← hpre.1]; exact hlen.core_ok.cur_vars_le
  refine ⟨toFullHdr c s, toArrVals s, hole c s varsArrFields ⋆ Rf,
    hmax_bd, hcv, hold_le, hpre.2.1, vars_arrLensOk_of_legacy hlen, hpre.2.2, ?_, ?_⟩
  · rw [Proofs.Compact.compactVars_arrSet_eq]
    dsimp only [toFullHdr, toArrVals, varsArrFields]
    simp only [sep_assoc] at hm ⊢
    exact hm
  · intro tgt_asg bst_asg vs' m' hlens' hft' hfd' hvals' hwk' hm'
    have hmax_lt : c.max_vars < 2 ^ 64 := by
      have := c.hmaxv; unfold dimacsBound at this; omega
    have hmv_lt : c.mv < 2 ^ 64 := by
      have := c.hmv; unfold dimacsBound at this; omega
    have hncv_lt : ncv.toNat < 2 ^ 64 := by
      have := c.hmaxv; unfold dimacsBound at this; omega
    let c' : FullCfg :=
      if hlt : ncv.toNat < c.mv then
        { c with
          mv := ncv.toNat,
          bva_cap := c.max_vars - ncv.toNat,
          hbva := by have := c.hbva; omega,
          hmv := by have := c.hmv; omega }
      else c
    let s' : FullState :=
      { core :=
          { s.core with
            vals := vs'.values, flags := vs'.flags, lvl := vs'.level, rsns := vs'.reason,
            frame_trail := vs'.frame_trail, frame_dec := vs'.frame_dec,
            trail_end := 0, propagated := 0, cur_level := 0, unflushed := 0#64,
            confl_ref := 4294967295#64, confl_type := 0#64,
            cur_vars := ncv.toNat, unassigned := ncv }
        scratch :=
          { s.scratch with
            phases := vs'.phases, phases_target := vs'.phases_target,
            phases_best := vs'.phases_best, walk_best := vs'.walk_best,
            score := vs'.score, q_stamp := vs'.q_stamp,
            q_prev := vs'.q_prev, q_next := vs'.q_next, pos := vs'.pos,
            target_assigned := tgt_asg, best_assigned := bst_asg } }
    have hc'_max : c'.max_vars = c.max_vars := by dsimp [c']; split <;> rfl
    have hc'_mv_le : c'.mv ≤ ncv.toNat := by
      dsimp [c']; split
      · exact Nat.le_refl _
      · omega
    have hcompat : FullCfgCompat c c' :=
      { hdr := by by_cases h : ncv.toNat < c.mv <;> simp [c', h]
        avail := by by_cases h : ncv.toNat < c.mv <;> simp [c', h]
        mv_le := by
          by_cases h : ncv.toNat < c.mv <;> simp [c', h]
          exact Nat.le_of_lt h
        max_vars := hc'_max
        nc := by by_cases h : ncv.toNat < c.mv <;> simp [c', h]
        arena_cap := by by_cases h : ncv.toNat < c.mv <;> simp [c', h]
        wcap := by by_cases h : ncv.toNat < c.mv <;> simp [c', h]
        delayed_cap := by by_cases h : ncv.toNat < c.mv <;> simp [c', h]
        red_cap := by by_cases h : ncv.toNat < c.mv <;> simp [c', h]
        extend_cap := by by_cases h : ncv.toNat < c.mv <;> simp [c', h]
        scratch_cap := by by_cases h : ncv.toNat < c.mv <;> simp [c', h] }
    have hc'_mv_eq : (compactVarsUpdHdr (toFullHdr c s) ncv tgt_asg bst_asg).max_vars.toNat =
        c.max_vars := by
      rw [← hmv]; dsimp only [compactVarsUpdHdr]; split <;> rfl
    refine hQ () c' s' m' hcompat ?_ ?_ ?_
    · by_cases hlt : ncv.toNat < c.mv <;> simp only [c', hlt, ↓reduceDIte] <;>
      · refine ⟨?_, ?_⟩
        · exact
            { hlen.core_ok with
              cur_vars_ge := Nat.zero_le _
              cur_vars_le := by dsimp [s']; have := c.hmaxv; omega
              trail_end_le := by dsimp [s']; exact Nat.zero_le _
              propagated_le := by dsimp [s']; exact Nat.zero_le _
              vals_len := by
                have ht := hlens' .values (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              flags_len := by
                have ht := hlens' .flags (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              lvl_len := by
                have ht := hlens' .level (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              rsns_len := by
                have ht := hlens' .reason (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              frame_trail_len := by
                have ht := hlens' .frame_trail (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              frame_dec_len := by
                have ht := hlens' .frame_dec (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht }
        · exact
            { hlen.scratch_ok with
              phases_len := by
                have ht := hlens' .phases (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              phases_target_len := by
                have ht := hlens' .phases_target (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              phases_best_len := by
                have ht := hlens' .phases_best (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              walk_best_len := by
                have ht := hlens' .walk_best (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              score_len := by
                have ht := hlens' .score (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              q_stamp_len := by
                have ht := hlens' .q_stamp (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              q_prev_len := by
                have ht := hlens' .q_prev (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              q_next_len := by
                have ht := hlens' .q_next (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht
              pos_len := by
                have ht := hlens' .pos (by decide)
                dsimp [expectedArrLen] at ht; rw [hc'_mv_eq] at ht; exact ht }
    · constructor
      · rfl
      · dsimp [s']; exact hft'
      · exact ⟨4294967295#32, by dsimp [s']; exact hfd'⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · intro l hl1 hl2; exact hvals' l (by omega) hl2
      · exact ⟨rfl, rfl⟩
      · rfl
      · rfl
    · have hmv_hdr : (toFullHdr c s).d.mv.toNat = c.mv := by
        dsimp only [toFullHdr, toKissatDimacs]; exact bv64_ofNat_toNat hmv_lt
      have hbva_sub :
          BitVec.ofNat 64 c.max_vars - ncv = BitVec.ofNat 64 (c.max_vars - ncv.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have := c.hbva
        have hle : ncv.toNat ≤ c.max_vars := by omega
        simp [BitVec.toNat_sub, bv64_ofNat_toNat hmax_lt]
        omega
      have hhdr_eq :
          toFullHdr c' s' = compactVarsUpdHdr (toFullHdr c s) ncv tgt_asg bst_asg := by
        dsimp only [compactVarsUpdHdr]
        rw [hmv_hdr]
        by_cases hlt : ncv.toNat < c.mv
        · simp only [hlt, ↓reduceIte, toFullHdr, c', s', ↓reduceDIte,
            BitVec.ofNat_toNat, BitVec.setWidth_eq, hbva_sub]
          rfl
        · simp only [hlt, ↓reduceIte, toFullHdr, c', s', ↓reduceDIte,
            BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hhole_eq : hole c' s' varsArrFields = hole c s varsArrFields := by
        by_cases hlt : ncv.toNat < c.mv
        · simp only [hole, ArrayField.all, varsArrFields, c', s', hlt, ↓reduceDIte]; rfl
        · simp only [hole, ArrayField.all, varsArrFields, c', s', hlt, ↓reduceDIte]; rfl
      rw [Proofs.Compact.compactVars_arrSet_eq, ← hhdr_eq, ← hhole_eq, ← hcompat.hdr] at hm'
      rw [hwk', array64_eq_array] at hm'
      rw [fullMem_open c' s' varsArrFields (by decide) Rf]
      dsimp only [varsArrFields, List.map, arrAt, ArrayField.ptr, ArrayField.get, sepL_with]
      dsimp only [toFullHdr, toArrVals, varsArrFields, s'] at hm' ⊢
      simp only [sep_assoc] at hm' ⊢
      exact hm'

private theorem compactSiftQ_legacy_le :
    (Proof.Compact.Spec.compactSiftQSpec : Spec [i64, i64, i64, i64] []).Le compactSiftQSpec := by
  rintro ⟨links, stamp, x, parent, ⟨⟩⟩ m Q X ⟨⟨qs, ws⟩, R, ⟨h1, h2, h3, h4⟩, hm, hQ⟩
  exact ⟨qs, ws, R, h1, h2, h3, h4, hm, fun ws' m' hlen hk1 hk2 hm' =>
    hQ () ws' m' ⟨hlen, hk1, hk2⟩ hm'⟩

private theorem compactSiftQ_rev_le :
    compactSiftQSpec.Le (Proof.Compact.Spec.compactSiftQSpec : Spec [i64, i64, i64, i64] []) := by
  rintro ⟨links, stamp, x, parent, ⟨⟩⟩ m Q X ⟨qs, ws, R, h1, h2, h3, h4, hm, hQ⟩
  exact ⟨⟨qs, ws⟩, R, ⟨h1, h2, h3, h4⟩, hm, fun _ ws' m' ⟨hlen, hk1, hk2⟩ hm' =>
    hQ ws' m' hlen hk1 hk2 hm'⟩

private theorem compactQueue_legacy_le :
    (Proof.Compact.Spec.compactHeurSpec : Spec [i64, i64] []).Le compactQueueSpec := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨c, s, _, Rf, rfl, hlen, hpre, hm, hQ⟩
  dsimp only [compactQueueSpec]
  legacy_open [.q_stamp, .q_prev, .q_next, .wsort] at hm
  have hncv_le : ncv.toNat ≤ c.max_vars := Nat.le_trans hpre hlen.core_ok.cur_vars_le
  have hncv_bd : ncv.toNat < 2 ^ 32 := by
    have := c.hmaxv; unfold dimacsBound at this; omega
  have hok : CompactQueueOk ncv s.scratch.q_stamp s.scratch.q_prev s.scratch.q_next
      s.scratch.wsort :=
    ⟨hncv_bd, by have := hlen.scratch_ok.q_stamp_len; omega,
      by have := hlen.scratch_ok.q_prev_len; omega,
      by have := hlen.scratch_ok.q_next_len; omega,
      by have := hlen.scratch_ok.wsort_len; omega⟩
  refine ⟨toFullHdr c s, s.scratch.q_stamp, s.scratch.q_prev, s.scratch.q_next, s.scratch.wsort,
    hole c s [.q_stamp, .q_prev, .q_next, .wsort] ⋆ Rf, hok, ?_, ?_⟩
  · dsimp only [toFullHdr]
    simp only [sep_assoc] at hm ⊢
    exact hm
  intro qf' ql' qsi' qss' qcs' qs' qp' qn' ws' m' h1 h2 h3 h4 hm'
  let s' : FullState :=
    { s with scratch :=
      { s.scratch with
        q_first := qf', q_last := ql', q_search_idx := qsi',
        q_search_stamp := qss', q_cur_stamp := qcs',
        q_stamp := qs', q_prev := qp', q_next := qn', wsort := ws' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok,
      { hlen.scratch_ok with
        q_stamp_len := h1.trans hlen.scratch_ok.q_stamp_len
        q_prev_len := h2.trans hlen.scratch_ok.q_prev_len
        q_next_len := h3.trans hlen.scratch_ok.q_next_len
        wsort_len := h4.trans hlen.scratch_ok.wsort_len }⟩
  have hpost : CorePres s s' ∧ FullExtScratchPres s s' ∧
      s'.scratch.work_stk1 = s.scratch.work_stk1 ∧ s'.scratch.work_stk2 = s.scratch.work_stk2 :=
    ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  refine hQ () s' m' hlen' hpost ?_
  legacy_close [.q_stamp, .q_prev, .q_next, .wsort] (s' := s') at hm'

private theorem compactSiftH_legacy_le :
    (Proof.Compact.Spec.compactSiftHSpec : Spec [i64, i64, i64, i64, i64] []).Le
      compactSiftHSpec := by
  rintro ⟨hp, score, stack, pos, var, ⟨⟩⟩ m Q X
    ⟨⟨sc, hp1, ps⟩, R, ⟨h1, h2, h3, h4, h5⟩, hm, hQ⟩
  exact ⟨sc, hp1, ps, R, h1, h2, h3, h4, h5, hm, fun hp' ps' m' hl1 hl2 hk1 hk2 hm' =>
    hQ () (hp', ps') m' ⟨hl1, hl2, hk1, hk2⟩ hm'⟩

private theorem compactSiftH_rev_le :
    compactSiftHSpec.Le
      (Proof.Compact.Spec.compactSiftHSpec : Spec [i64, i64, i64, i64, i64] []) := by
  rintro ⟨hp, score, stack, pos, var, ⟨⟩⟩ m Q X
    ⟨sc, hp1, ps, R, h1, h2, h3, h4, h5, hm, hQ⟩
  exact ⟨⟨sc, hp1, ps⟩, R, ⟨h1, h2, h3, h4, h5⟩, hm, fun _ ⟨hp', ps'⟩ m' ⟨hl1, hl2, hk1, hk2⟩ hm' =>
    hQ hp' ps' m' hl1 hl2 hk1 hk2 hm'⟩

private theorem compactHeap_legacy_le :
    (Proof.Compact.Spec.compactHeurSpec : Spec [i64, i64] []).Le compactHeapSpec := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨c, s, _, Rf, rfl, hlen, hpre, hm, hQ⟩
  dsimp only [compactHeapSpec]
  legacy_open [.score, .heap, .pos] at hm
  have hncv_le : ncv.toNat ≤ c.max_vars := Nat.le_trans hpre hlen.core_ok.cur_vars_le
  have hncv_bd : ncv.toNat < 2 ^ 32 := by
    have := c.hmaxv; unfold dimacsBound at this; omega
  have hok : CompactHeapOk ncv s.scratch.score s.scratch.heap s.scratch.pos :=
    ⟨hncv_bd, by have := hlen.scratch_ok.score_len; omega,
      by have := hlen.scratch_ok.heap_len_arr; omega,
      by have := hlen.scratch_ok.pos_len; omega⟩
  refine ⟨toFullHdr c s, s.scratch.score, s.scratch.heap, s.scratch.pos,
    hole c s [.score, .heap, .pos] ⋆ Rf, hok, ?_, ?_⟩
  · dsimp only [toFullHdr]
    simp only [sep_assoc] at hm ⊢
    exact hm
  · intro hparr' ps' m' h1 h2 hm'
    let s1 := HdrWordField.heap_len.set s ncv
    let s' := ArrayField.pos.set (ArrayField.heap.set s1 hparr') ps'
    have hlen' : s'.LengthsOk c :=
      ⟨hlen.core_ok,
        { hlen.scratch_ok with
          heap_len_arr := h1.trans hlen.scratch_ok.heap_len_arr
          pos_len := h2.trans hlen.scratch_ok.pos_len }⟩
    have hpost : CorePres s s' ∧ FullExtScratchPres s s' ∧
        s'.scratch.work_stk1 = s.scratch.work_stk1 ∧ s'.scratch.work_stk2 = s.scratch.work_stk2 :=
      ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
    refine hQ () s' m' hlen' hpost ?_
    have hhdr : (toFullHdr c s).set_heap_len ncv = toFullHdr c s' := by
      have := toFullHdr_setWord .heap_len (by decide) c s ncv
      exact this
    rw [hhdr] at hm'
    legacy_close [.score, .heap, .pos] (s' := s') at hm'

/-- Thin legacy-contract wrapper for `kissat_compact_variables`. -/
public theorem kissat_compact_variables_impl (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactVarsSpec a m Q X →
      Func.wp Γ kissat_compact_variables_body a m Q X :=
  fun a m Q X h =>
    Proofs.Compact.kissat_compact_variables_wp Γ a m Q X (compactVars_legacy_le a m Q X h)

/-- Thin legacy-contract wrapper for `kissat_compact_queue_sift`. -/
public theorem kissat_compact_queue_sift_impl (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactSiftQSpec a m Q X →
      Func.wp Γ kissat_compact_queue_sift_body a m Q X :=
  fun a m Q X h =>
    Proofs.Compact.kissat_compact_queue_sift_wp Γ a m Q X (compactSiftQ_legacy_le a m Q X h)

/-- Thin legacy-contract wrapper for `kissat_compact_queue`. -/
public theorem kissat_compact_queue_impl (Γ : Env)
    (hSiftQ : Γ.Has "kissat_compact_queue_sift" Proof.Compact.Spec.compactSiftQSpec) :
    ∀ a m Q X, Proof.Compact.Spec.compactHeurSpec a m Q X →
      Func.wp Γ kissat_compact_queue_body a m Q X :=
  fun a m Q X h =>
    Proofs.Compact.kissat_compact_queue_wp Γ (hSiftQ.of_le compactSiftQ_rev_le) a m Q X
      (compactQueue_legacy_le a m Q X h)

/-- Thin legacy-contract wrapper for `kissat_compact_heap_sift`. -/
public theorem kissat_compact_heap_sift_impl (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactSiftHSpec a m Q X →
      Func.wp Γ kissat_compact_heap_sift_body a m Q X :=
  fun a m Q X h =>
    Proofs.Compact.kissat_compact_heap_sift_wp Γ a m Q X (compactSiftH_legacy_le a m Q X h)

/-- Thin legacy-contract wrapper for `kissat_compact_heap`. -/
public theorem kissat_compact_heap_impl (Γ : Env)
    (hSiftH : Γ.Has "kissat_compact_heap_sift" Proof.Compact.Spec.compactSiftHSpec) :
    ∀ a m Q X, Proof.Compact.Spec.compactHeurSpec a m Q X →
      Func.wp Γ kissat_compact_heap_body a m Q X :=
  fun a m Q X h =>
    Proofs.Compact.kissat_compact_heap_wp Γ (hSiftH.of_le compactSiftH_rev_le) a m Q X
      (compactHeap_legacy_le a m Q X h)

end LeanQbe.T.Examples.Kissat.Proof.Compact.ShimA
